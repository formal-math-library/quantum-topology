import Canon.Lemmas.WFoam.StrandMap.Cable
import Canon.Lemmas.WFoam.Structure.TreeClass
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Cabling of tuples of strand words

For a map `f` of strands, an end standing alone on strand `i` is cabled to the sum of that end
standing alone on the strands of the fibre of `i`. This extends to an algebra map of the
algebras of tuples of words, and it computes the cabling of arrow diagrams.

## Main definitions

* `WFoamB.StrandWords.cableWords`: cabling on the algebra of tuples of words.

## Main results

* `WFoamB.StrandWords.cls_cableWords`: the class map intertwines the two cablings.
-/

namespace WFoamB

namespace StrandWords

open StrandDiagram (endOf endOf_injective liftAt liftAt_endOf IsLift liftTo liftTo_val)

variable {n m d : ℕ} {K : Type*} [Field K]

/-! ### Tuples of words as products of single ends -/

/-- The product of the ends `e x` standing on the strands `c x`, along a list. -/
def pointProd {ι : Type*} (c : ι → Fin n) (e : ι → Letter) (l : List ι) : Words n :=
  (l.map fun x => point (c x) (e x)).prod

theorem toLists_pointProd {ι : Type*} (c : ι → Fin n) (e : ι → Letter) (l : List ι) (i : Fin n) :
    toLists (pointProd c e l) i = (l.filter fun x => c x = i).map e := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold pointProd at ih ⊢
    rw [List.map_cons, List.prod_cons, toLists_mul, ih, toLists_point, List.filter_cons]
    by_cases h : c a = i
    · simp [h]
    · simp [h, Ne.symm h]

theorem toLists_injective : Function.Injective (toLists (n := n)) := fun _ _ h =>
  funext fun i => FreeMonoid.toList.injective (congrFun h i)

/-- A list sorted by strands gives back the part of every strand. -/
theorem filter_ends_of_forall {α : Type*} (W : Fin n → List α) (p : α → Bool) (i₀ : Fin n)
    (h : ∀ i, i ≠ i₀ → ∀ z ∈ W i, p z = false) :
    ((List.finRange n).flatMap W).filter p = (W i₀).filter p := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem (List.mem_finRange i₀)
  have hnd : (a ++ i₀ :: b).Nodup := hab ▸ List.nodup_finRange n
  have hnd' := List.nodup_append.1 hnd
  have key : ∀ l : List (Fin n), i₀ ∉ l → (l.flatMap W).filter p = [] := fun l hl => by
    refine List.filter_eq_nil_iff.2 fun z hz => ?_
    obtain ⟨i, hi, hzi⟩ := List.mem_flatMap.1 hz
    simp [h i (fun e => hl (e ▸ hi)) z hzi]
  rw [hab, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
    key a fun ha => hnd'.2.2 i₀ ha i₀ List.mem_cons_self rfl,
    key b (List.nodup_cons.1 hnd'.2.1).1, List.nil_append, List.append_nil]

theorem exists_eq_pointProd (w : Words n) :
    ∃ l : List (Fin n × Letter), w = pointProd Prod.fst Prod.snd l := by
  refine ⟨(List.finRange n).flatMap fun i => (toLists w i).map (i, ·),
    toLists_injective (funext fun i => ?_)⟩
  rw [toLists_pointProd, filter_ends_of_forall _ _ i]
  · rw [List.filter_eq_self.2 fun z hz => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
      simp, List.map_map]
    simp [Function.comp_def]
  · intro k hk z hz
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
    simpa using hk

theorem single_pointProd {ι : Type*} (c : ι → Fin n) (e : ι → Letter) (l : List ι) :
    (MonoidAlgebra.single (pointProd c e l) 1 : WordAlg K n) =
      (l.map fun x => (MonoidAlgebra.single (point (c x) (e x)) 1 : WordAlg K n)).prod := by
  rw [← MonoidAlgebra.of_apply, pointProd, map_list_prod, List.map_map]
  rfl

/-- A product of sums over an enumeration of the factors is the sum over the choices. -/
theorem prod_map_sum {ι κ A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra K A]
    {l : List ι} (hn : l.Nodup) (hl : ∀ x, x ∈ l) (S : ι → Finset κ) (g : ι → κ → A) :
    (l.map fun x => ∑ j ∈ S x, g x j).prod =
      ∑ L ∈ Fintype.piFinset S, (l.map fun x => g x (L x)).prod := by
  classical
  let e : Fin l.length ≃ ι := hn.getEquivOfForallMemList l hl
  have hget : ∀ h : ι → A, List.ofFn (fun i => h (e i)) = l.map h := fun h =>
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp [e]
  have h1 := (MultilinearMap.mkPiAlgebraFin K l.length A).map_sum_finset
    (fun i j => g (e i) j) (fun i => S (e i))
  rw [MultilinearMap.mkPiAlgebraFin_apply, hget fun x => ∑ j ∈ S x, g x j] at h1
  rw [h1]
  refine Finset.sum_equiv (Equiv.arrowCongr e (Equiv.refl κ)) (fun L => ?_) fun L _ => ?_
  · simp only [Fintype.mem_piFinset]
    exact ⟨fun h x => by simpa using h (e.symm x), fun h i => by simpa using h (e i)⟩
  · rw [MultilinearMap.mkPiAlgebraFin_apply, ← hget]
    simp

/-! ### Cabling -/

variable (K) in
/-- An end on strand `i` goes to the sum of its copies on the fibre of `i`. -/
noncomputable def fibreHom (f : Fin m → Fin n) (i : Fin n) : FreeMonoid Letter →* WordAlg K m :=
  FreeMonoid.lift fun z => ∑ j with f j = i, MonoidAlgebra.single (point j z) 1

theorem commute_fibreHom (f : Fin m → Fin n) :
    Pairwise fun i k => ∀ x y, Commute (fibreHom K f i x) (fibreHom K f k y) := by
  intro i k hik x y
  have hz : ∀ z y, Commute (fibreHom K f i (FreeMonoid.of z)) (fibreHom K f k y) := by
    intro z y
    induction y using FreeMonoid.inductionOn' with
    | one => rw [map_one]; exact Commute.one_right _
    | of_mul a y ih =>
      rw [map_mul]
      refine Commute.mul_right ?_ ih
      simp only [fibreHom, FreeMonoid.lift_eval_of]
      refine Commute.sum_left _ _ _ fun p hp => Commute.sum_right _ _ _ fun q hq => ?_
      refine commute_single (commute_point ?_ _ _) _ _
      rintro rfl
      exact hik ((Finset.mem_filter.1 hp).2.symm.trans (Finset.mem_filter.1 hq).2)
  induction x using FreeMonoid.inductionOn' with
  | one => rw [map_one]; exact Commute.one_left _
  | of_mul a x ih =>
    rw [map_mul]
    exact (hz a y).mul_left ih

variable (K) in
/-- Cabling along `f` on the algebra of tuples of words. -/
noncomputable def cableWords (f : Fin m → Fin n) : WordAlg K n →ₐ[K] WordAlg K m :=
  MonoidAlgebra.lift K (WordAlg K m) (Words n)
    (MonoidHom.noncommPiCoprod (fibreHom K f) (commute_fibreHom f))

theorem cableWords_point (f : Fin m → Fin n) (i : Fin n) (z : Letter) :
    cableWords K f (MonoidAlgebra.single (point i z) 1) =
      ∑ j with f j = i, MonoidAlgebra.single (point j z) 1 := by
  unfold cableWords point
  rw [MonoidAlgebra.lift_single, one_smul, MonoidHom.noncommPiCoprod_mulSingle, fibreHom,
    FreeMonoid.lift_eval_of]
  rfl

theorem cableWords_pointProd {ι : Type*} (f : Fin m → Fin n) (c : ι → Fin n) (e : ι → Letter)
    (l : List ι) :
    cableWords K f (MonoidAlgebra.single (pointProd c e l) 1) =
      (l.map fun x => ∑ j with f j = c x,
        (MonoidAlgebra.single (point j (e x)) 1 : WordAlg K m)).prod := by
  rw [single_pointProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => cableWords_point f _ _)

theorem cableWords_relabel (f : Fin m → Fin n) (σ : ℕ → ℕ) (x : WordAlg K n) :
    cableWords K f (relabel K σ x) = relabel K σ (cableWords K f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w c =>
    obtain ⟨l, rfl⟩ := exists_eq_pointProd w
    have hw : relabelHom σ (pointProd Prod.fst Prod.snd l) =
        pointProd Prod.fst (fun x => Sum.map σ σ x.2) l := by
      rw [pointProd, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun x _ => relabel_point σ _ _)
    rw [← mul_one c, ← MonoidAlgebra.smul_single', map_smul, map_smul, map_smul, map_smul]
    refine congrArg _ ?_
    have hrel : relabel K σ (MonoidAlgebra.single (pointProd Prod.fst Prod.snd l) 1) =
        MonoidAlgebra.single (pointProd Prod.fst (fun x => Sum.map σ σ x.2) l) 1 := by
      rw [relabel, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, hw]
    rw [hrel, cableWords_pointProd, cableWords_pointProd, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
    rw [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [relabel, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, relabel_point]

theorem cableWords_mem_withLetters (f : Fin m → Fin n) (w : Words n) :
    cableWords K f (MonoidAlgebra.single w 1) ∈ withLetters K (letters w) := by
  obtain ⟨l, rfl⟩ := exists_eq_pointProd w
  rw [cableWords_pointProd]
  induction l with
  | nil =>
    rw [pointProd, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, letters_one]
    exact one_mem_withLetters
  | cons x l ih =>
    rw [pointProd, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, letters_point]
    refine mul_mem_withLetters (Submodule.sum_mem _ fun j _ =>
      Submodule.subset_span ⟨_, by rw [letters_point], rfl⟩) ih

/-- The class of the cabled words of a diagram is the sum of its lifts. -/
theorem cls_cableWords_diagram (f : Fin m → Fin n) (D : StrandDiagram n) :
    cls K (cableWords K f (MonoidAlgebra.single (fun i => FreeMonoid.ofList (D.1 i)) 1)) =
      ArrowAlgebra.cable K f (ArrowAlgebra.of K D) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, D.degree = d := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : List (Fin d ⊕ Fin d), l.map endOf = ArrowWord.ends D.1 := by
    have : ArrowWord.ends D.1 ∈ Set.range (List.map (endOf (d := d))) := by
      rw [Set.range_list_map]
      intro z hz
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hz
      exact StrandDiagram.exists_endOf_of_mem hd hi
    exact this
  have hn : l.Nodup := List.Nodup.of_map endOf (hl ▸ D.2.nodup)
  have hmem : ∀ x, x ∈ l := fun x =>
    (List.mem_map_of_injective endOf_injective).1 (hl ▸ StrandDiagram.endOf_mem_ends hd x)
  choose str hstr using StrandDiagram.exists_strand_endOf hd
  have huniq : ∀ i (x : Fin d ⊕ Fin d), endOf x ∈ D.1 i → str x = i := fun i x hi => by
    by_contra h
    have hpw := (List.nodup_flatMap.1 D.2.nodup).2
    have : Std.Symm (Function.onFun List.Disjoint D.1) := ⟨fun _ _ h => h.symm⟩
    exact hpw.forall (List.mem_finRange (str x)) (List.mem_finRange i) h (hstr x) hi
  have hiff : ∀ {k : ℕ} (g : Fin k → Fin n) (L : Fin d ⊕ Fin d → Fin k),
      IsLift g L D ↔ ∀ x, g (L x) = str x := fun g L => by
    refine ⟨fun h x => ?_, fun h i z hz => ?_⟩
    · have := h _ _ (hstr x)
      rwa [liftAt_endOf, Option.map_some, Option.some_inj] at this
    · obtain ⟨x, rfl⟩ := StrandDiagram.exists_endOf_of_mem hd hz
      rw [liftAt_endOf, Option.map_some, h x, huniq i x hz]
  have hlift : ∀ {k : ℕ} (g : Fin k → Fin n) (L : Fin d ⊕ Fin d → Fin k), IsLift g L D →
      toLists (pointProd L endOf l) =
        fun j => (D.1 (g j)).filter fun z => decide (liftAt L z = some j) := fun g L h => by
    funext j
    rw [toLists_pointProd]
    have e : (l.filter fun x => L x = j).map endOf =
        (ArrowWord.ends D.1).filter fun z => decide (liftAt L z = some j) := by
      rw [← hl, List.filter_map]
      refine congrArg _ (List.filter_congr fun x _ => ?_)
      simp
    rw [e]
    refine filter_ends_of_forall _ _ (g j) fun i hi z hz => ?_
    have hz' := h i z hz
    refine decide_eq_false fun e' => hi ?_
    rw [e', Option.map_some, Option.some_inj] at hz'
    exact hz'.symm
  have hw : (fun i => FreeMonoid.ofList (D.1 i)) = pointProd str endOf l := by
    refine toLists_injective ?_
    rw [hlift (fun i => i) str ((hiff _ _).2 fun _ => rfl)]
    funext i
    change D.1 i = _
    symm
    refine List.filter_eq_self.2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := StrandDiagram.exists_endOf_of_mem hd hz
    simp [huniq i x hz]
  rw [hw, cableWords_pointProd, prod_map_sum (K := K) hn hmem, map_sum,
    ArrowAlgebra.cable_of f D hd]
  refine Finset.sum_congr ?_ fun L hL => ?_
  · ext L
    simp [hiff]
  · have hL' : IsLift f L D := (Finset.mem_filter.1 hL).2
    have hword : pointProd L endOf l = fun j => FreeMonoid.ofList ((liftTo f L D).1 j) := by
      refine toLists_injective ?_
      rw [hlift f L hL', ← liftTo_val hL']
      rfl
    rw [← single_pointProd, cls_single, one_smul, hword, wordClass_diagram]

/-- The class map intertwines the two cablings. -/
theorem cls_cableWords (f : Fin m → Fin n) (x : WordAlg K n) :
    cls K (cableWords K f x) = ArrowAlgebra.cable K f (cls K x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w c =>
    rw [← mul_one c, ← MonoidAlgebra.smul_single', map_smul, map_smul, map_smul, map_smul]
    refine congrArg _ ?_
    rw [cls_single, one_smul]
    by_cases hc : Complete w
    swap
    · rw [wordClass_of_not_complete K hc, map_zero]
      refine Submodule.span_induction (p := fun y _ => cls K y = 0) ?_ (by simp)
        (fun _ _ _ _ h h' => by rw [map_add, h, h', add_zero])
        (fun r _ _ h => by rw [map_smul, h, smul_zero]) (cableWords_mem_withLetters f w)
      rintro _ ⟨w', hw', rfl⟩
      rw [cls_single, wordClass_of_not_complete K, smul_zero]
      exact fun h => hc ((complete_iff_of_perm (Multiset.coe_eq_coe.1 hw')).1 h)
    set D : StrandDiagram n := ⟨_, isValid_number hc⟩
    set M := (labels w).sum + 1
    set τ : ℕ → ℕ := fun k => if h : k < (labels w).length then (labels w)[k] else k + M with hτ
    have hlt : ∀ k (h : k < (labels w).length), (labels w)[k] < M := fun k h =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (List.getElem_mem h))
    have hinj : Function.Injective τ := fun a b hab => by
      simp only [hτ] at hab
      split_ifs at hab with ha hb hb
      · exact (nodup_labels hc).getElem_inj_iff.1 hab
      · have := hlt a ha; omega
      · have := hlt b hb; omega
      · omega
    have hD : relabelHom τ (fun i => FreeMonoid.ofList (D.1 i)) = w := by
      refine toLists_injective ?_
      rw [toLists_relabelHom]
      funext i
      change (((toLists w i).map (Sum.map (number w) (number w)))).map (Sum.map τ τ) = _
      rw [List.map_map]
      refine (List.map_congr_left fun z hz => ?_).trans (List.map_id _)
      have h := hc.elim_mem (mem_letters_of_mem hz)
      have key : ∀ a ∈ labels w, τ (number w a) = a := fun a ha => by
        simp only [hτ, number, List.idxOf_lt_length_of_mem ha, ↓reduceDIte, List.getElem_idxOf]
      cases z with
      | inl a => simp [key a h]
      | inr a => simp [key a h]
    have hsingle : (MonoidAlgebra.single w 1 : WordAlg K n) =
        relabel K τ (MonoidAlgebra.single (fun i => FreeMonoid.ofList (D.1 i)) 1) := by
      rw [relabel, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, hD]
    rw [hsingle, cableWords_relabel, cls_relabel hinj, cls_cableWords_diagram,
      ← wordClass_diagram, ← wordClass_relabelHom hinj, hD]

end StrandWords

end WFoamB
