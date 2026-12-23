import Canon.Lemmas.KashiwaraVergne.TupleDegree
import Canon.Lemmas.WFoam.Eval.CableSeries
import Canon.Lemmas.WFoam.StrandMap.CableWords
import Canon.Lemmas.WFoam.Structure.Components

/-!
# Cabling of trees and wheels

Cabling along `f` sends the trees of a Lie polynomial with heads on strand `i` to the trees,
with heads on the strands over `i`, of the polynomial in which every letter is replaced by the
sum of the letters over it: the terms with heads on several copies cancel in every bracket. A
wheel goes to the wheels of the lifted cyclic words.

## Main definitions

* `WFoamB.StrandWords.cablePoly`: the substitution of the sums of the letters over a letter.

## Main results

* `WFoamB.StrandWords.cable_treeMap`: the cabling of trees.
* `WFoamB.StrandWords.cable_wheelMap`: the cabling of wheels.
* `WFoamB.StrandWords.cableSeries_upper`, `cableSeries_wheelSum`: cabling of `u(D, α)` and of
  `ι(b)`, by the substitution `x_i ↦ ∑ x_j` over the strands `j` over `i`.
-/

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {n m : ℕ} {K : Type*} [Field K]

/-! ### Colourings over a colouring -/

/-- A choice of strands on a finite set of labels, continued by `j₀`. -/
def extendColour {S : Finset ℕ} (j₀ : Fin m) (r : S → Fin m) (a : ℕ) : Fin m :=
  if h : a ∈ S then r ⟨a, h⟩ else j₀

/-- A product of sums over the labels of a set is the sum over the choices. -/
theorem prod_map_label_sum {A : Type*} [Ring A] [Algebra K A] {S : Finset ℕ} {l : List ℕ}
    (hl : l.Nodup) (hmem : ∀ a, a ∈ l ↔ a ∈ S) (F : ℕ → Finset (Fin m)) (g : ℕ → Fin m → A)
    (j₀ : Fin m) :
    (l.map fun a => ∑ j ∈ F a, g a j).prod =
      ∑ r ∈ Fintype.piFinset (fun a : S => F a),
        (l.map fun a => g a (extendColour j₀ r a)).prod := by
  set l' : List S := l.pmap (fun a h => ⟨a, h⟩) fun a h => (hmem a).1 h with hl'
  have hval : l'.map (fun a : S => (a : ℕ)) = l := by
    rw [hl', List.map_pmap, List.pmap_eq_map, List.map_id']
  have hn : l'.Nodup := List.Nodup.of_map (fun a : S => (a : ℕ)) (hval ▸ hl)
  have hall : ∀ a : S, a ∈ l' := fun a =>
    List.mem_pmap.2 ⟨a.1, (hmem a.1).2 a.2, rfl⟩
  have e := prod_map_sum (K := K) hn hall (fun a => F a) fun a j => g a j
  conv_lhs => rw [← hval, List.map_map]
  refine e.trans (Finset.sum_congr rfl fun r _ => ?_)
  conv_rhs => rw [← hval, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => by
    rw [Function.comp_apply, extendColour, dif_pos a.2])

theorem cableWords_tail (f : Fin m → Fin n) (i : Fin n) (a : ℕ) :
    cableWords K f (tail K i a) = ∑ j with f j = i, tail K j a :=
  cableWords_point f i _

theorem cableWords_tailProd (f : Fin m → Fin n) (c : ℕ → Fin n) (l : List ℕ) :
    cableWords K f (tailProd K c l) =
      (l.map fun a => ∑ j with f j = c a, tail K j a).prod := by
  unfold tailProd
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => cableWords_tail f _ _)

/-- The heads of a bracket are cabled together. -/
theorem cableWords_heads (f : Fin m → Fin n) (i : Fin n) {S : Finset ℕ} {X : HeadAlg K}
    (hX : LieOn S X) :
    cableWords K f (heads K i X) = ∑ j with f j = i, heads K j X := by
  induction hX with
  | gen a =>
    rw [heads_gen]
    exact (cableWords_point f i _).trans (Finset.sum_congr rfl fun j _ => (heads_gen j a).symm)
  | br _ _ _ hX hY =>
    rw [map_br, map_br, hX, hY, br, Finset.sum_mul_sum, Finset.sum_mul_sum]
    conv_lhs => rw [Finset.sum_comm (f := fun p q => heads K p _ * heads K q _),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p, map_br, br]
    · intro q _ hq
      rw [(commute_heads_heads hq _ _).eq, sub_self]
    · exact fun h => absurd hp h
  | zero S => simp
  | add _ _ hX hY => simp only [map_add, hX, hY, Finset.sum_add_distrib]
  | smul r _ hX => simp only [map_smul, hX, Finset.smul_sum]

variable (K) in
/-- Every letter goes to the sum of the letters over it. -/
noncomputable def cablePoly (f : Fin m → Fin n) :
    FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K (Fin m) :=
  FreeAlgebra.lift K fun i => ∑ j with f j = i, FreeAlgebra.ι K j

theorem cablePoly_ι (f : Fin m → Fin n) (i : Fin n) :
    cablePoly K f (FreeAlgebra.ι K i) = ∑ j with f j = i, FreeAlgebra.ι K j := by
  rw [cablePoly, FreeAlgebra.lift_ι_apply]

theorem colour_prod_gen (c : ℕ → Fin n) (l : List ℕ) :
    colour c (l.map (gen K)).prod = (l.map fun a => FreeAlgebra.ι K (c a)).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => colour_gen c a)

/-- The substitution of a coloured word is the sum over the colourings over it. -/
theorem cablePoly_colour_prod_gen (f : Fin m → Fin n) (c : ℕ → Fin n) {S : Finset ℕ}
    {l : List ℕ} (hl : l.Nodup) (hmem : ∀ a, a ∈ l ↔ a ∈ S) (j₀ : Fin m) :
    cablePoly K f (colour c (l.map (gen K)).prod) =
      ∑ r ∈ Fintype.piFinset (fun a : S => ({j | f j = c a} : Finset (Fin m))),
        colour (extendColour j₀ r) (l.map (gen K)).prod := by
  rw [colour_prod_gen, map_list_prod, List.map_map]
  simp only [Function.comp_def, cablePoly_ι, colour_prod_gen]
  exact prod_map_label_sum (K := K) hl hmem (fun a => {j | f j = c a})
    (fun _ j => FreeAlgebra.ι K j) j₀

/-- Cabled tails and heads on one strand make the trees of the substituted word. -/
theorem cls_cableWords_tailProd_mul_heads (f : Fin m → Fin n) (c : ℕ → Fin n) (S : Finset ℕ)
    (j : Fin m) {Y : HeadAlg K} (hY : Y ∈ permSpan K S.val) :
    cls K (cableWords K f (tailProd K c S.toList) * heads K j Y) =
      treeMap K j (cablePoly K f (colour c Y)) := by
  induction hY using Submodule.span_induction with
  | zero => simp
  | add Y Y' _ _ h h' => simp only [map_add, mul_add, h, h']
  | smul r Y _ h => simp only [map_smul, mul_smul_comm, h]
  | mem Y hY =>
    obtain ⟨u, hu, rfl⟩ := hY
    have hp : u.Perm S.toList := by
      rw [← Multiset.coe_eq_coe, hu, Finset.coe_toList]
    have hnd : u.Nodup := hp.nodup_iff.2 S.nodup_toList
    have hmem : ∀ a, a ∈ u ↔ a ∈ S := fun a => hp.mem_iff.trans Finset.mem_toList
    rw [← prod_map_gen, cableWords_tailProd,
      prod_map_label_sum (K := K) S.nodup_toList (fun a => Finset.mem_toList) _ _ j,
      cablePoly_colour_prod_gen f c hnd hmem j, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have e := cls_tailProd_perm hp (extendColour j r) (K := K) 1 (heads K j (u.map (gen K)).prod)
    rw [one_mul, one_mul] at e
    refine e.symm.trans ?_
    rw [prod_map_gen, tailProd_eq_single, heads_single_ofList, MonoidAlgebra.single_mul_single,
      mul_one, cls_single, one_smul, colour_single, treeMap_basis, wordClass_tree hnd]

/-- Cabling of the trees of a homogeneous Lie polynomial. -/
theorem cable_treeMap (f : Fin m → Fin n) (i : Fin n) {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hl : p ∈ liePolynomials K n) (hd : p ∈ FreeAlgebra.gradedPart K (Fin n) d) :
    ArrowAlgebra.cable K f (treeMap K i p) =
      ∑ j with f j = i, treeMap K j (cablePoly K f p) := by
  have key := mem_lieColour hl hd
  clear hl hd
  induction key using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq, Finset.sum_add_distrib]
  | smul r p _ hp => simp only [map_smul, hp, Finset.smul_sum]
  | mem p hp =>
    obtain ⟨S, c, X, -, hX, rfl⟩ := hp
    rw [← cls_treeRep c i hX, ← cls_cableWords, treeRep, map_mul, cableWords_heads f i hX,
      Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      cls_cableWords_tailProd_mul_heads f c S j hX.mem_permSpan

/-! ### Wheels -/

/-- Cabling of the wheel of a word. -/
theorem cable_wheelClass (f : Fin m → Fin n) (v : List (Fin n)) :
    ArrowAlgebra.cable K f (wheelClass K v) =
      wheelMap K (cablePoly K f
        (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList v))) := by
  obtain rfl | ⟨v', x, rfl⟩ := List.eq_nil_or_concat v
  · have h0 : ∀ k, wheelClass K ([] : List (Fin k)) = 0 := fun k => rfl
    rw [h0, map_zero, FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.ofList_nil, map_one,
      map_one, ← h0 m, ← wheelMap_basis, FreeAlgebra.basisFreeMonoid_apply,
      FreeMonoid.ofList_nil, map_one]
  rw [List.concat_eq_append]
  set k := v'.length with hk
  set u := List.range k with hu
  set c : ℕ → Fin n := fun p => (v' ++ [x]).getD p x with hc
  have hl : u ++ [k] = List.range (k + 1) := by rw [hu, List.range_succ]
  have hn : (u ++ [k]).Nodup := hl ▸ List.nodup_range
  have hv : (u ++ [k]).map c = v' ++ [x] := by
    rw [hl]
    refine List.ext_getElem (by simp [hk]) fun p h₁ h₂ => ?_
    simp [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  have hmem : ∀ a, a ∈ u ++ [k] ↔ a ∈ (u ++ [k]).toFinset := fun a => List.mem_toFinset.symm
  have hX : LieOn (insert k u.toFinset) (comb K u k) := lieOn_comb hn
  rw [← hv, ← wheelWord_eq hn c, wheelWord, ← cls_cableWords, map_mul, map_br, cableWords_heads
    f _ hX, cableWords_tail, cableWords_tailProd, ← colour_single, ← prod_map_gen]
  have hbr : br (∑ j with f j = c k, heads K j (comb K u k)) (∑ j with f j = c k, tail K j k) =
      ∑ j with f j = c k, br (heads K j (comb K u k)) (tail K j k) := by
    rw [br, Finset.sum_mul_sum, Finset.sum_mul_sum]
    conv_lhs => rw [Finset.sum_comm (f := fun p q => tail K p _ * heads K q _),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p, br]
    · intro q _ hq
      rw [(commute_heads_tail (Ne.symm hq) _ _).eq, sub_self]
    · exact fun h => absurd hp h
  rw [hbr]
  rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨j₀⟩⟩
  · rw [colour_prod_gen, map_list_prod, List.map_map, List.map_append, List.prod_append]
    simp [cablePoly_ι]
  set G : ℕ → Fin m → WordAlg K m := fun a j =>
    if a = k then br (heads K j (comb K u k)) (tail K j k) else tail K j a with hG
  have hku : ∀ a ∈ u, a ≠ k := fun a ha => (List.mem_range.1 ha).ne
  have hLHS : (u.map fun a => ∑ j with f j = c a, tail K j a).prod *
        (∑ j with f j = c k, br (heads K j (comb K u k)) (tail K j k)) =
      ((u ++ [k]).map fun a => ∑ j with f j = c a, G a j).prod := by
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun a ha => ?_)) ?_
    · simp [hG, hku a ha]
    · simp [hG]
  rw [hLHS, prod_map_label_sum (K := K) hn hmem _ G j₀,
    cablePoly_colour_prod_gen f c hn hmem j₀, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [prod_map_gen, colour_single, wheelMap_basis, ← wheelWord_eq hn, wheelWord, tailProd,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  refine congrArg (cls K) (congrArg₂ (· * ·)
    (congrArg List.prod (List.map_congr_left fun a ha => ?_)) ?_)
  · simp [hG, hku a ha]
  · simp [hG]

/-- Cabling of wheels. -/
theorem cable_wheelMap (f : Fin m → Fin n) (p : FreeAlgebra K (Fin n)) :
    ArrowAlgebra.cable K f (wheelMap K p) = wheelMap K (cablePoly K f p) := by
  have : (ArrowAlgebra.cable K f).toLinearMap ∘ₗ wheelMap K =
      wheelMap K ∘ₗ (cablePoly K f).toLinearMap := by
    refine (FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun w => ?_
    obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, wheelMap_basis, cable_wheelClass]
  exact LinearMap.congr_fun this p

/-! ### Single arrows -/

theorem tree_singleton (i j : Fin n) : StrandDiagram.tree j [i] = StrandDiagram.arrow i j := by
  refine Subtype.ext ?_
  rw [(StrandDiagram.tree_val j [i]).1]
  have e : (fun m : Fin n => StrandDiagram.tailWords [i] [i].length m ++
      StrandDiagram.wordsOn j ((List.range [i].length).map Sum.inr) m) =
      fun m => (if m = i then [(Sum.inl 0 : ℕ ⊕ ℕ)] else []) ++
        (if m = j then [Sum.inr 0] else []) := by
    funext m
    by_cases h : m = i <;>
      simp [StrandDiagram.tailWords, StrandDiagram.wordsOn, List.range_succ, h, Ne.symm]
  have hv := (StrandDiagram.tree j [i]).2
  rw [(StrandDiagram.tree_val j [i]).1, e] at hv
  rw [e]
  exact (StrandDiagram.ofWord_val hv).symm

/-- An arrow is cabled to the arrows between the strands over its two strands. -/
theorem cable_arrow (f : Fin m → Fin n) (i j : Fin n) :
    ArrowAlgebra.cable K f (ArrowAlgebra.of K (StrandDiagram.arrow i j)) =
      ∑ q with f q = j, ∑ p with f p = i, ArrowAlgebra.of K (StrandDiagram.arrow p q) := by
  have hb : ∀ {k : ℕ} (p : Fin k), FreeAlgebra.ι K p =
      FreeAlgebra.basisFreeMonoid K (Fin k) (FreeMonoid.ofList [p]) := fun p => by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.ofList_singleton, FreeMonoid.lift_eval_of]
  have hd : FreeAlgebra.ι K i ∈ FreeAlgebra.gradedPart K (Fin n) 1 := by
    rw [hb]
    exact FreeAlgebra.basisFreeMonoid_mem_gradedPart (FreeMonoid.ofList [i])
  rw [← tree_singleton, ← treeMap_basis, ← hb,
    cable_treeMap f j (LieSubalgebra.subset_lieSpan (Set.mem_range_self i)) hd]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cablePoly_ι, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [hb, treeMap_basis, tree_singleton]

/-! ### Cabling of series of trees and of wheels -/

open GradedCompletion (component)

/-- Substituting sums of letters degree by degree. -/
theorem component_subst_strandSum (f : Fin m → Fin n) (g : KV.Ass K (Fin n)) (d : ℕ) :
    component (FreeAlgebra.gradedPart K (Fin m)) d
        (KV.Ass.subst (KV.strandSum K fun j => some (f j)) g) =
      cablePoly K f (component (FreeAlgebra.gradedPart K (Fin n)) d g) := by
  have hmem : ∀ e (a : FreeAlgebra K (Fin n)), a ∈ FreeAlgebra.gradedPart K (Fin n) e →
      cablePoly K f a ∈ FreeAlgebra.gradedPart K (Fin m) e := fun e a ha => by
    rw [FreeAlgebra.gradedPart_eq_span_basis] at ha
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha
    | mem a ha =>
      obtain ⟨w, hw, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
      obtain rfl : v.length = e := hw
      rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList,
        map_list_prod, List.map_map]
      clear g d
      induction v with
      | nil => simpa using SetLike.one_mem_graded (FreeAlgebra.gradedPart K (Fin m))
      | cons x v ih =>
        rw [List.map_cons, List.prod_cons, Function.comp_apply, cablePoly_ι, List.length_cons,
          add_comm]
        refine SetLike.mul_mem_graded (Submodule.sum_mem _ fun j _ => ?_) ih
        have := FreeAlgebra.basisFreeMonoid_mem_gradedPart (K := K) (FreeMonoid.ofList [j])
        simpa [FreeAlgebra.basisFreeMonoid_apply] using this
  have hlift : ∀ a : FreeAlgebra K (Fin n),
      FreeAlgebra.lift K (fun l => KV.strandSum K (fun j => some (f j)) l -
          algebraMap K (KV.Ass K (Fin m))
            (KV.Ass.coeff [] (KV.strandSum K (fun j => some (f j)) l))) a =
        FreeAlgebra.lift K KV.Ass.gen (cablePoly K f a) := fun a => by
    refine DFunLike.congr_fun (?_ : _ = (FreeAlgebra.lift K KV.Ass.gen).comp (cablePoly K f)) a
    refine FreeAlgebra.hom_ext (funext fun l => ?_)
    simp [cablePoly_ι, KV.strandSum, map_sum, KV.Ass.coeff_gen]
  have hcomp : ∀ e, component (FreeAlgebra.gradedPart K (Fin m)) d
      (FreeAlgebra.lift K KV.Ass.gen
        (cablePoly K f (component (FreeAlgebra.gradedPart K (Fin n)) e g))) =
      if d = e then cablePoly K f (component (FreeAlgebra.gradedPart K (Fin n)) e g) else 0 :=
    fun e => KV.Ass.component_lift_gen_of_mem (hmem e _ (KV.Ass.component_mem e g)) d
  change component (FreeAlgebra.gradedPart K (Fin m)) d (KV.Ass.sum fun e => _) = _
  rw [KV.Ass.component_sum]
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hlift, hcomp]
  rw [Finset.sum_eq_single d (fun e _ he => by rw [if_neg (Ne.symm he)])
    fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) h, if_pos rfl]

/-- Cabling of `u(D, α)`. The arrows between two copies of one strand are trees of `D'`. -/
theorem cableSeries_upper (f : Fin m → Fin n) (D : KV.tder K n) (α : Fin n → K)
    (D' : KV.tder K m)
    (hD' : ∀ j, (D' : Fin m → KV.Ass K (Fin m)) j =
      KV.Ass.subst (KV.strandSum K fun i => some (f i)) ((D : Fin n → KV.Ass K (Fin n)) (f j)) +
        α (f j) • (KV.strandSum K (fun i => some (f i)) (f j) - KV.Ass.gen j)) :
    ArrowAlgebra.cableSeries K f (ArrowAlgebra.upper D α) =
      ArrowAlgebra.upper D' (fun j => α (f j)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [ArrowAlgebra.component_cableSeries, component_upper, component_upper, map_sum,
    ← Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cable_treeMap f i (KV.mem_lie_iff.1 (upper_series_mem_lie D α i) d)
    (KV.Ass.component_mem d _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain rfl := (Finset.mem_filter.1 hj).2
  rw [← component_subst_strandSum, map_add, map_smul,
    KV.Ass.subst_gen_of_coeff_nil (KV.coeff_nil_strandSum _ _), hD', smul_sub]
  congr 2
  abel

/-- Cabling of `u(D)`. -/
theorem cableSeries_upper_zero (f : Fin m → Fin n) (D : KV.tder K n) :
    ArrowAlgebra.cableSeries K f (ArrowAlgebra.upper D 0) =
      ArrowAlgebra.upper ⟨KV.ins (fun j => some (f j)) D, KV.ins_mem_tder _ D.2⟩ 0 := by
  refine cableSeries_upper f D 0 _ fun j => ?_
  have h : KV.ins (fun i => some (f i)) (D : Fin n → KV.Ass K (Fin n)) j =
      KV.Ass.subst (KV.strandSum K fun i => some (f i)) ((D : Fin n → KV.Ass K (Fin n)) (f j)) :=
    KV.ins_apply_of_eq_some _ rfl
  rw [show (0 : Fin n → K) (f j) = 0 from rfl, zero_smul, add_zero]
  exact h

/-- Cabling of `ι(b)`. -/
theorem cableSeries_wheelSum [CharZero K] (f : Fin m → Fin n) (g : KV.Ass K (Fin n)) :
    ArrowAlgebra.cableSeries K f (ArrowAlgebra.wheelsOfTr (KV.tr.mk g)) =
      ArrowAlgebra.wheelsOfTr
        (KV.tr.mk (KV.Ass.subst (KV.strandSum K fun j => some (f j)) g)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [ArrowAlgebra.component_cableSeries, component_wheelSum, component_wheelSum,
    component_subst_strandSum, cable_wheelMap]

end StrandWords

end WFoamB
