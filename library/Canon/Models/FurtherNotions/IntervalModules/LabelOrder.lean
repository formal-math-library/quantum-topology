import Canon.Models.FurtherNotions.IntervalModules.LabelRows

/-!
# The order of the factors in the algebra of a pair on an interval

Two open intervals side by side in a third form a morphism of rows, on which the algebra of a monoid
multiplies in increasing order.  So the functor of first labels on `[-1, 1]` agrees on the rows with
the monoid of first labels, and not with its opposite.

## Main results

* `ComparisonTheorems.IntervalModules.exists_bijective_of_areNaturallyEquivalentOver`: if the functor of
  first labels agrees with a monoid, then the products agree up to bijections.
* `ComparisonTheorems.IntervalModules.not_areNaturallyEquivalentOver_opposite`: the functor does not agree
  with the opposite monoid.
-/

open CategoryTheory Limits InfinityCat FoundationalLemmas FactorizationHomology Set Simplicial
open FactorizationHomology.IntervalOp (constLabelling constLabelling_apply IsLabelling IsBasic)

namespace ComparisonTheorems.IntervalModules

section Product

variable {G : Type} [Monoid G]

/-- The element of a chain of two morphisms is the product of their elements, in this order. -/
theorem value_seg_two {m : ℕ} {v : Fin (m + 1) → SelfCollage G} {P : Fin m → Prop}
    (x : ∀ c : Fin m, P c → (v c.castSucc ⟶ v c.succ)) {a b : Fin (m + 1)} {c₀ c₁ : Fin m}
    (ha : a = c₀.castSucc) (h₀₁ : c₀.succ = c₁.castSucc) (hb : b = c₁.succ) (h : a ≤ b)
    (hP : Chain.Covers P a b) (h₀ : P c₀) (h₁ : P c₁) :
    SelfCollage.value (Chain.seg x a b h hP) =
      SelfCollage.value (x c₀ h₀) * SelfCollage.value (x c₁ h₁) := by
  have key : ∀ (d : Fin (m + 1)) (_ : d = c₀.succ) (h : c₀.castSucc ≤ d)
      (hP : Chain.Covers P c₀.castSucc d),
      SelfCollage.value (Chain.seg x c₀.castSucc d h hP) = SelfCollage.value (x c₀ h₀) := by
    rintro _ rfl h hP
    rw [Chain.seg_single]
  subst ha hb
  rw [Chain.seg_succ x c₁ (h₀₁ ▸ Fin.castSucc_le_succ c₀), SelfCollage.value_comp, key _ h₀₁.symm]

end Product

/-- The row of the open intervals `U 0, …, U (m - 1)`, in increasing order. -/
def IntervalRow.inner {m : ℕ} (U : Fin m → Set ℝ) (hU : ∀ i, IntervalRow.IsPart 1 1 (U i))
    (hlt : ∀ i j, i < j → ∀ x ∈ U i, ∀ y ∈ U j, x < y) : IntervalRow.{0} :=
  ⟨⟨⟨Over.mk (Y := DeltaN.of fun _ => ⦋m⦌) (fun _ => SimplexCategory.const ⦋m⦌ ⦋2⦌ 1 :
    (DeltaN.of fun _ => ⦋m⦌) ⟶ DeltaN.of DeltaN.two), fun _ _ => Nat.le_succ _⟩, fun c => U (c 0)⟩,
    fun c => hU (c 0), fun c c' h => hlt _ _ h⟩

theorem IntervalRow.partAt_inner {m : ℕ} {U : Fin m → Set ℝ}
    (hU : ∀ i, IntervalRow.IsPart 1 1 (U i)) (hlt : ∀ i j, i < j → ∀ x ∈ U i, ∀ y ∈ U j, x < y)
    (i : Fin m) : (IntervalRow.inner U hU hlt).partAt (Chain.num i) = U i :=
  congrArg U (Chain.cell_num (I := fun _ => ⦋m⦌) i)

section Join

variable {U : Fin 2 → Set ℝ} {V : Fin 1 → Set ℝ} (hU : ∀ i, IntervalRow.IsPart 1 1 (U i))
  (hlt : ∀ i j, i < j → ∀ x ∈ U i, ∀ y ∈ U j, x < y) (hV : ∀ i, IntervalRow.IsPart 1 1 (V i))
  (hVlt : ∀ i j, i < j → ∀ x ∈ V i, ∀ y ∈ V j, x < y) (hUV : ∀ i, U i ⊆ V 0)

/-- The inclusion of two intervals side by side in a third, as a morphism of rows. -/
def IntervalRow.join : IntervalRow.inner U hU hlt ⟶ IntervalRow.inner V hV hVlt :=
  ⟨ObjectProperty.homMk (Over.homMk (fun _ => SimplexCategory.δ 1 :
    (DeltaN.of fun _ => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋2⦌) rfl), fun c d _ => by
      obtain h : d 0 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (hUV (c 0)).trans (congrArg V h).symm.subset⟩

variable (G : Type) [Monoid G]

/-- The join of two intervals covers both. -/
theorem index_monoidChains_join (j : Fin (DeltaN.numCells (IntervalRow.inner V hV hVlt).shape))
    (i : Fin (DeltaN.numCells (IntervalRow.inner U hU hlt).shape)) :
    ((monoidChains G).map (IntervalRow.join hU hlt hV hVlt hUV)).index i = some j := by
  have hj : Chain.cell j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (Chain.cut_map_eq_some_iff _ _ _).2 ⟨?_, ?_⟩
  · exact (congrArg (fun c : Fin 1 => (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom c.castSucc)
      hj).trans_le (Fin.zero_le _)
  · exact (Fin.le_last _).trans_eq (congrArg (fun c : Fin 1 =>
      (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom c.succ) hj).symm

/-- Two intervals side by side in a third multiply in increasing order. -/
theorem value_monoidChains_join (j : Fin (DeltaN.numCells (IntervalRow.inner V hV hVlt).shape))
    (y : ∀ i, ((monoidChains G).map (IntervalRow.join hU hlt hV hVlt hUV)).index i = some j →
      ((monoidChains G).obj (IntervalRow.inner U hU hlt)).mem i) (h₀ h₁) :
    SelfCollage.value ((((monoidChains G).map (IntervalRow.join hU hlt hV hVlt hUV)).map j y)) =
      SelfCollage.value (y (Chain.num (0 : Fin 2)) h₀) *
        SelfCollage.value (y (Chain.num (1 : Fin 2)) h₁) := by
  have hj : Chain.cell j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (SelfCollage.value_eqToHom_comp _ _ _).trans
    ((value_seg_two _ (c₀ := (0 : Fin 2)) (c₁ := (1 : Fin 2)) ?_ rfl ?_ _ _ h₀ h₁).trans
      (congrArg₂ (· * ·) (SelfCollage.value_eqToHom_comp _ _ _)
        (SelfCollage.value_eqToHom_comp _ _ _)))
  · exact congrArg (fun c : Fin 1 => (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom c.castSucc) hj
  · exact congrArg (fun c : Fin 1 => (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom c.succ) hj

end Join

/-- An isomorphism over the identity of pointed finite sets is a family of bijections. -/
theorem exists_bijective_of_isIso {n : ℕ} {A B : Fin n → Type}
    (f : (⟨n, A⟩ : TypeProd) ⟶ ⟨n, B⟩) (hi : IsIso f) (hf : f.index = some) :
    ∃ c : ∀ j, A j → B j, (∀ j, Function.Bijective (c j)) ∧
      ∀ (j : Fin n) (x : ∀ i, f.index i = some j → A i), f.map j x = c j (x j (congrFun hf j)) := by
  obtain ⟨c, hc⟩ := TypeProd.exists_map_eq_of_index_eq_some f hf
  refine ⟨c, fun j => ?_, hc⟩
  have hev : Function.Bijective fun x : ∀ i, f.index i = some j → A i => x j (congrFun hf j) :=
    ⟨fun x x' h => funext fun i => funext fun hi => by
      obtain rfl := Option.some.inj ((congrFun hf i).symm.trans hi)
      exact h, fun a => ⟨fun i hi => Option.some.inj ((congrFun hf i).symm.trans hi) ▸ a, rfl⟩⟩
  have hj : f.map j = c j ∘ fun x => x j (congrFun hf j) := funext (hc j)
  exact (Function.Bijective.of_comp_iff (c j) hev).1 (hj ▸ TypeProd.bijective_map_of_isIso f j)

/-- A labelling of an interval is its value at a point. -/
theorem bijective_eval {S : Type} {U : Set ℝ} (hU : U.OrdConnected) {p : ℝ} (hp : p ∈ U) :
    Function.Bijective fun g : {g : ℝ → Option S // IsLabelling U g} => g.1 p := by
  refine ⟨fun g g' h => Subtype.ext (funext fun t => ?_), fun a =>
    ⟨constLabelling U a, constLabelling_apply a hp⟩⟩
  by_cases ht : t ∈ U
  · exact (g.2.2 t p (hU.uIcc_subset ht hp)).trans
      (h.trans (g'.2.2 t p (hU.uIcc_subset ht hp)).symm)
  · exact (g.2.eq_none ht).trans (g'.2.eq_none ht).symm

/-- If a monoid `G`, which is its own right and left module, agrees on the rows of intervals with
the functor of first labels, then its product is that of first labels up to three bijections: the
left one of two intervals gives the first factor. -/
theorem exists_bijective_of_areNaturallyEquivalentOver {S G : Type} [Monoid G]
    (h : AreNaturallyEquivalentOver TypeProd.proj
      (nerveMap IntervalRow.toCells ≫ Chain.alg (sides G) ≫ pullback.fst _ _)
      (IntervalRow.famMap ≫ IntervalOp.firstLabel S (Icc (-1) 1))) :
    ∃ c₀ c₁ c₂ : G → Labels S, Function.Bijective c₀ ∧ Function.Bijective c₁ ∧
      Function.Bijective c₂ ∧ ∀ g g', c₂ (g * g') = c₀ g * c₁ g' := by
  rw [Chain.alg_fst] at h
  obtain ⟨e, he⟩ := (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index
    (F := monoidChains G) (G := rowLabels S)).1 h
  have hidx : ∀ r, (e.hom.app r).index = some := fun r => by
    obtain ⟨h1, hm⟩ := he r
    funext i
    exact (congrFun hm i).trans (FinPtd.eqToHom_apply h1 i)
  let U : Fin 2 → Set ℝ := ![Ioo (-1) 0, Ioo 0 1]
  let V : Fin 1 → Set ℝ := fun _ => Ioo (-1) 1
  have hU : ∀ i, IntervalRow.IsPart 1 1 (U i) := fun i => IntervalRow.isPart_one_one_iff.2 (by
    fin_cases i
    · exact ⟨-1, 0, le_rfl, by norm_num, by norm_num, rfl⟩
    · exact ⟨0, 1, by norm_num, by norm_num, le_rfl, rfl⟩)
  have hlt : ∀ i j, i < j → ∀ x ∈ U i, ∀ y ∈ U j, x < y := fun i j hij x hx y hy => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact hx.2.trans hy.1
  have hV : ∀ i, IntervalRow.IsPart 1 1 (V i) := fun _ =>
    IntervalRow.isPart_one_one_iff.2 ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩
  have hVlt : ∀ i j, i < j → ∀ x ∈ V i, ∀ y ∈ V j, x < y := fun i j hij =>
    absurd (Subsingleton.elim i j) hij.ne
  have hUV : ∀ i, U i ⊆ V 0 := fun i => by
    fin_cases i
    · exact Ioo_subset_Ioo_right (by norm_num)
    · exact Ioo_subset_Ioo_left (by norm_num)
  let r := IntervalRow.inner U hU hlt
  let s := IntervalRow.inner V hV hVlt
  let f : r ⟶ s := IntervalRow.join hU hlt hV hVlt hUV
  let i₀ : Fin (DeltaN.numCells r.shape) := Chain.num (0 : Fin 2)
  let i₁ : Fin (DeltaN.numCells r.shape) := Chain.num (1 : Fin 2)
  let j : Fin (DeltaN.numCells s.shape) := Chain.num (0 : Fin 1)
  obtain ⟨cr, hcr, hr⟩ := exists_bijective_of_isIso (e.hom.app r)
    (inferInstanceAs (IsIso (e.hom.app _))) (hidx _)
  obtain ⟨cs, hcs, hs⟩ := exists_bijective_of_isIso (e.hom.app s)
    (inferInstanceAs (IsIso (e.hom.app _))) (hidx _)
  have hp₀ : (-1 / 2 : ℝ) ∈ r.partAt i₀ := by
    rw [IntervalRow.partAt_inner]
    exact ⟨by norm_num, by norm_num⟩
  have hp₁ : (1 / 2 : ℝ) ∈ r.partAt i₁ := by
    rw [IntervalRow.partAt_inner]
    exact ⟨by norm_num, by norm_num⟩
  have hp : (0 : ℝ) ∈ s.partAt j := by
    rw [IntervalRow.partAt_inner]
    exact ⟨by norm_num, by norm_num⟩
  refine ⟨fun g => (cr i₀ g).1 (-1 / 2), fun g => (cr i₁ g).1 (1 / 2), fun g => (cs j g).1 0,
    ?_, ?_, ?_, fun g g' => ?_⟩
  · exact (bijective_eval (r.ordConnected_part _) hp₀).comp (hcr i₀)
  · exact (bijective_eval (r.ordConnected_part _) hp₁).comp (hcr i₁)
  · exact (bijective_eval (s.ordConnected_part _) hp).comp (hcs j)
  let x : ∀ i, ((monoidChains G).obj r).mem i := fun i => (![g, g'] (Chain.cell i) : G)
  have hx : ∀ i : Fin 2, SelfCollage.value (x (Chain.num i)) = ![g, g'] i := fun i =>
    congrArg ![g, g'] (Chain.cell_num (I := fun _ => ⦋2⦌) i)
  have hmul : ((monoidChains G).map f).map j (fun i _ => x i) = (g * g' : G) :=
    (value_monoidChains_join hU hlt hV hVlt hUV G j (fun i _ => x i)
      (index_monoidChains_join hU hlt hV hVlt hUV G j _)
      (index_monoidChains_join hU hlt hV hVlt hUV G j _)).trans
      (congrArg₂ (· * ·) (hx 0) (hx 1))
  have hnat : cs j (((monoidChains G).map f).map j fun i _ => x i) =
      ((rowLabels S).map f).map j fun i _ => cr i (x i) := by
    refine (hs j _).symm.trans ((TypeProd.map_eq_of_eq (e.hom.naturality f) j
      fun i _ => x i).trans ?_)
    exact congrArg (((rowLabels S).map f).map j) (funext fun i => funext fun _ => hr i _)
  have hi : ∀ i : Fin (DeltaN.numCells r.shape), i = i₀ ∨ i = i₁ := fun i => by
    rw [← Chain.num_cell i]
    exact (Fin.exists_fin_two.1 ⟨Chain.cell i, rfl⟩).imp (congrArg Chain.num) (congrArg Chain.num)
  have hlab : (((rowLabels S).map f).map j fun i _ => cr i (x i)).1 0 =
      ((cr i₀ (x i₀)).1 (-1 / 2)).orElse fun _ => (cr i₁ (x i₁)).1 (1 / 2) :=
    IntervalOp.Fam.labelFunctor_map_apply (IntervalRow.toFam.map f) j
      (index_monoidChains_join hU hlt hV hVlt hUV G j i₀)
      (index_monoidChains_join hU hlt hV hVlt hUV G j i₁) (fun i _ => hi i)
      (r.ordConnected_part ((DeltaN.cellEquiv r.shape).symm i₀))
      (r.ordConnected_part ((DeltaN.cellEquiv r.shape).symm i₁))
      (s.ordConnected_part ((DeltaN.cellEquiv s.shape).symm j)) hp₀ hp₁ (by norm_num) _ hp
  exact (congrArg (fun a : G => (cs j a).1 0) hmul.symm).trans
    ((congrArg (fun y => y.1 0) hnat).trans (hlab.trans (congrArg₂ (fun a b : G =>
      ((cr i₀ a).1 (-1 / 2)).orElse fun _ => (cr i₁ b).1 (1 / 2)) (hx 0) (hx 1))))

/-- The opposite of the monoid of first labels, the monoid of last labels, does not agree with the
functor of first labels, for two labels: the left one of two intervals gives the first factor. -/
theorem not_areNaturallyEquivalentOver_opposite :
    ¬ AreNaturallyEquivalentOver TypeProd.proj
      (nerveMap IntervalRow.toCells ≫ Chain.alg (sides (Labels Bool)ᵐᵒᵖ) ≫ pullback.fst _ _)
      (IntervalRow.famMap ≫ IntervalOp.firstLabel Bool (Icc (-1) 1)) := by
  intro h
  obtain ⟨c₀, c₁, c₂, h₀, -, h₂, hmul⟩ := exists_bijective_of_areNaturallyEquivalentOver h
  obtain ⟨g, hg⟩ := h₀.2 (Labels.of true)
  have key : ∀ b, c₂ (MulOpposite.op (Labels.of b)) = Labels.of true := fun b => by
    have hb : MulOpposite.op (Labels.of b) = g * MulOpposite.op (Labels.of b) := rfl
    rw [hb, hmul, hg]
    rfl
  have := MulOpposite.op_injective (h₂.1 ((key true).trans (key false).symm))
  exact absurd (Option.some.inj this) (by decide)

end ComparisonTheorems.IntervalModules
