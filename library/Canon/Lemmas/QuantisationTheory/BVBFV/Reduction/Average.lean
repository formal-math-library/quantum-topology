/-
Gaussian averages along reductions commute with the boundary operator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.GaussianStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Transform

/-!
# Averages and the boundary operator

A product with a functional of the lines alone, restricted along a reduction and contracted, is a
combination, with coefficients free of the vertex variable, of derivatives along residual
coordinates of total degree zero followed by a substitution.  So truncated Gaussian averages
commute with the boundary operator.

## Main definitions

* `QuantisationTheory.BVBFV.weightedAverage`: the truncated average of a product.
* `QuantisationTheory.BVBFV.IsResidualCombination`: such combinations.

## Main results

* `QuantisationTheory.BVBFV.isResidualCombination_weightedAverage`: averages are combinations.
* `QuantisationTheory.BVBFV.truncatedOperator_weightedAverage`: they commute with `Ω`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Lines

variable {m : ℕ} {de : Fin m → ℤ} {G : GradedSpace.{0}}

/-- A product with a functional of the lines alone, on parameters. -/
theorem mul_map_parameter (E X : List (G.prod (lineSpace de)).Point → StateRing)
    (hE : ∀ k, (∃ x ∈ k, Sum.isLeft x.1 = true) → E k = 0) (l : List G.Point) :
    mul E X (l.map (parameter de G)) = E [] * X (l.map (parameter de G)) := by
  induction l generalizing E X with
  | nil => simp
  | cons x l ih =>
    have h0 : insertion (parameter de G x) E = 0 :=
      funext fun k => hE _ ⟨_, List.mem_cons_self, rfl⟩
    rw [List.map_cons, mul_cons, h0, zero_mul', Pi.zero_apply, zero_add, ih _ _ fun k hk => by
      rw [twist, hE k hk, mul_zero]]
    simp [twist, GradedSpace.listDegree, insertion]

/-- A product with a functional of the lines alone, on lines followed by parameters. -/
theorem mul_lines_parameter (E X : List (G.prod (lineSpace de)).Point → StateRing)
    (hE : ∀ k, (∃ x ∈ k, Sum.isLeft x.1 = true) → E k = 0)
    (a : List (G.prod (lineSpace de)).Point) (l : List G.Point) :
    mul E X (a ++ l.map (parameter de G)) =
      splitSum (fun S T => E S * X (T ++ l.map (parameter de G))) a := by
  induction a generalizing E X with
  | nil => simpa using mul_map_parameter E X hE l
  | cons x a ih =>
    have h₁ : ∀ k, (∃ y ∈ k, Sum.isLeft y.1 = true) → insertion x E k = 0 :=
      fun k ⟨y, hy, h⟩ => hE _ ⟨y, List.mem_cons_of_mem _ hy, h⟩
    have h₂ : ∀ k, (∃ y ∈ k, Sum.isLeft y.1 = true) →
        twist ((G.prod (lineSpace de)).degree x.1) E k = 0 :=
      fun k hk => by rw [twist, hE k hk, mul_zero]
    rw [List.cons_append, mul_cons, ih _ _ h₁, ih _ _ h₂, splitSum_cons]
    refine congrArg (_ + ·) (splitSum_congr fun S T _ => ?_)
    simp only [twist, insertion, List.cons_append]
    ring

end Lines

/-- A list sum of functionals, at a list. -/
theorem list_sum_map_apply {α β R : Type*} [AddCommMonoid R] (xs : List α) (f : α → β → R) (l : β) :
    (xs.map f).sum l = (xs.map fun x => f x l).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The entries of the second part of a division are entries of the list. -/
theorem mem_of_mem_splits_snd {A : GradedSpace.{0}} {R : Type*} [CommRing R] {l : List A.Point}
    {s : List A.Point × List A.Point × R} (hs : s ∈ splits R l) : ∀ x ∈ s.2.1, x ∈ l := by
  induction l generalizing s with
  | nil =>
    obtain rfl : s = ([], [], 1) := by simpa [splits] using hs
    simp
  | cons y l ih =>
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> intro x hx
    · exact List.mem_cons_of_mem _ (ih ht x hx)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ht x hx)

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {m : ℕ} (de : Fin m → ℤ) (e : Fin m → Bool × ι × W.Res → ℝ)
  (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) (q : Matrix (Fin m) (Fin m) ℝ)
  (E : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing)

/-- The truncated average of the product with `E` of a restricted functional. -/
def weightedAverage (N : ℕ) (F : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W'.gaugeData.variables ι).Point → StateRing :=
  truncatedExpectation de q (W'.gaugeData.variables ι) N
    (mul E (comap (fibreMap n P.aPart W.deg W'.deg de e M) F))

/-- A restricted functional on a concatenation. -/
theorem comap_append {A B : GradedSpace.{0}} {R : Type*} [CommRing R] (L : GradedMap A B 0)
    (F : List B.Point → R) (a b : List A.Point) : comap L F (a ++ b) =
      ((L.choices a).map fun r => comap L (fun k => F (r ++ k)) b).sum := by
  induction a generalizing F with
  | nil => simp [GradedMap.choices]
  | cons x a ih =>
    rw [List.cons_append, comap_cons]
    simp only [GradedMap.choices, List.flatMap_def, List.map_flatten, List.map_map,
      List.sum_flatten, Function.comp_def]
    exact congrArg List.sum (List.map_congr_left fun y _ => ih (insertion y F))

/-- A restricted functional on parameters is the substituted one. -/
theorem comap_map_parameter (F : List (W.gaugeData.variables ι).Point → StateRing)
    (l : List (W'.gaugeData.variables ι).Point) :
    comap (fibreMap n P.aPart W.deg W'.deg de e M) F (l.map (parameter de _)) =
      comap (substitutionMap M) F l := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, comap_cons, comap_cons, show
      (fibreMap n P.aPart W.deg W'.deg de e M).apply (parameter de _ x) =
        (substitutionMap M).apply x by obtain ⟨x | a, v⟩ := x <;> rfl]
    exact congrArg List.sum (List.map_congr_left fun y _ => ih (insertion y F))

/-- Choices of images keep the degree. -/
theorem listDegree_of_mem_choices {A B : GradedSpace.{0}} (L : GradedMap A B 0) {a : List A.Point}
    {k : List B.Point} (hk : k ∈ L.choices a) : B.listDegree k = A.listDegree a := by
  induction a generalizing k with
  | nil =>
    obtain rfl : k = [] := by simpa [GradedMap.choices] using hk
    rfl
  | cons x a ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    rw [listDegree_cons, listDegree_cons, ih hk', L.degree_of_mem_apply hy, add_zero]

/-- The pull-back along a map of degree zero keeps the degree. -/
theorem hasDegree_comap {A B : GradedSpace.{0}} (L : GradedMap A B 0)
    {F : List B.Point → StateRing} {a : ℤ} (hF : HasDegree a F) :
    HasDegree a (comap L F) := fun l hl => by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  exact hF k (by rw [listDegree_of_mem_choices _ hk]; exact hl)

/-- The images of lines are residual coordinates. -/
theorem block_of_mem_choices {a : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point}
    (ha : ∀ x ∈ a, Sum.isRight x.1 = true) {k : List (W.gaugeData.variables ι).Point}
    (hk : k ∈ (fibreMap n P.aPart W.deg W'.deg de e M).choices a) :
    ∀ y ∈ k, CompositeIndex.block? y.1 = none := by
  induction a generalizing k with
  | nil =>
    obtain rfl : k = [] := by simpa [GradedMap.choices] using hk
    simp
  | cons x a ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    refine List.forall_mem_cons.2 ⟨?_, ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)) hk'⟩
    obtain ⟨i | r, v⟩ := x
    · exact absurd (ha _ List.mem_cons_self) (by simp)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
      rfl

/-- An operation which is a combination, with coefficients free of the vertex variable, of
derivatives along residual coordinates of total degree zero followed by the substitution. -/
def IsResidualCombination (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)
    (Φ : (List (W.gaugeData.variables ι).Point → StateRing) →
      List (W'.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∃ as : List (LaurentPolynomial ℂ × List (W.gaugeData.variables ι).Point),
    (∀ c ∈ as, (∀ x ∈ c.2, CompositeIndex.block? x.1 = none) ∧
      (W.gaugeData.variables ι).listDegree c.2 = 0) ∧
    ∀ G l, Φ G l = (as.map fun c =>
      PowerSeries.C c.1 * comap (substitutionMap M) (fun k => G (c.2 ++ k)) l).sum

variable {M}

theorem IsResidualCombination.list_sum {α : Type*} (xs : List α)
    {Φ : α → (List (W.gaugeData.variables ι).Point → StateRing) →
      List (W'.gaugeData.variables ι).Point → StateRing}
    (h : ∀ x ∈ xs, IsResidualCombination M (Φ x)) :
    IsResidualCombination M fun G l => (xs.map fun x => Φ x G l).sum := by
  induction xs with
  | nil => exact ⟨[], by simp, fun G l => by simp⟩
  | cons x xs ih =>
    obtain ⟨as, ha, hΦ⟩ := h x List.mem_cons_self
    obtain ⟨bs, hb, hΨ⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨as ++ bs, fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c), fun G l => ?_⟩
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hΦ, hΨ]

theorem IsResidualCombination.const_mul
    {Φ : (List (W.gaugeData.variables ι).Point → StateRing) →
      List (W'.gaugeData.variables ι).Point → StateRing}
    (h : IsResidualCombination M Φ) {c : StateRing}
    (hc : c ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range) :
    IsResidualCombination M fun G l => c * Φ G l := by
  obtain ⟨z, rfl⟩ := hc
  obtain ⟨as, ha, hΦ⟩ := h
  refine ⟨as.map fun a => (z * a.1, a.2), fun a h' => ?_, fun G l => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h'
    exact ha b hb
  · simp only [hΦ, List.map_map, ← List.sum_map_mul_left, Function.comp_def, map_mul, mul_assoc]

/-- A real number is free of the vertex variable. -/
theorem algebraMap_mem_range (t : ℝ) :
    algebraMap ℝ StateRing t ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range :=
  ⟨algebraMap ℝ (LaurentPolynomial ℂ) t, (PowerSeries.algebraMap_apply (r := t)).symm⟩

/-- The signs of divisions are free of the vertex variable. -/
theorem sign_mem_range {A : GradedSpace.{0}} {l : List A.Point}
    {s : List A.Point × List A.Point × StateRing} (hs : s ∈ splits StateRing l) :
    s.2.2 ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range := by
  induction l generalizing s with
  | nil =>
    obtain rfl : s = ([], [], 1) := by simpa [splits] using hs
    exact Subring.one_mem _
  | cons x l ih =>
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    exacts [(ih ht :), Subring.mul_mem _ (by rw [koszulSign]; exact intCast_mem _ _) (ih ht :)]

variable (M) (a : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point)
  (ha : ∀ x ∈ a, Sum.isRight x.1 = true)

include ha

/-- A restriction behind lines of total degree zero is a combination. -/
theorem isResidualCombination_restriction
    (hdeg : ((W'.gaugeData.variables ι).prod (lineSpace de)).listDegree a = 0) :
    IsResidualCombination M fun G (l : List (W'.gaugeData.variables ι).Point) =>
      comap (fibreMap n P.aPart W.deg W'.deg de e M) G (a ++ l.map (parameter de _)) := by
  refine ⟨((fibreMap n P.aPart W.deg W'.deg de e M).choices a).map fun r => (1, r),
    fun c hc => ?_, fun G l => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    exact ⟨block_of_mem_choices de e M ha hr,
      (listDegree_of_mem_choices _ hr).trans hdeg⟩
  · simp only [List.map_map, Function.comp_def, map_one, one_mul]
    rw [comap_append]
    exact congrArg List.sum (List.map_congr_left fun r _ => comap_map_parameter de e M _ l)

variable (hE : ∀ k, (∃ x ∈ k, Sum.isLeft x.1 = true) → E k = 0) (hE0 : HasDegree 0 E)
  (hEC : ∀ k, E k ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range)

include hE hE0 hEC

/-- The product with a weight of degree zero of the lines is a combination. -/
theorem isResidualCombination_weightedRestriction
    (hdeg : ((W'.gaugeData.variables ι).prod (lineSpace de)).listDegree a = 0) :
    IsResidualCombination M fun G (l : List (W'.gaugeData.variables ι).Point) =>
      mul E (comap (fibreMap n P.aPart W.deg W'.deg de e M) G) (a ++ l.map (parameter de _)) := by
  simp only [mul_lines_parameter E _ hE, splitSum, ← mul_assoc]
  refine IsResidualCombination.list_sum _ fun s hs => ?_
  by_cases h : E s.1 = 0
  · exact ⟨[], by simp, fun G l => by simp [h]⟩
  have hs' := (length_and_degree_of_mem_splits hs).2
  refine (isResidualCombination_restriction de e M s.2.1
    (fun x hx => ha x (mem_of_mem_splits_snd hs x hx)) ?_).const_mul
      (Subring.mul_mem _ (sign_mem_range hs) (hEC _))
  rw [hdeg, show _ = (0 : ℤ) from not_not.1 fun h' => h (hE0 s.1 h'), zero_add] at hs'
  exact hs'

variable (hdet : q.det ≠ 0) (hdq : ∀ r s, de r + de s ≠ 0 → q r s = 0)

include hdet hdq

/-- Contractions of a weighted restriction are combinations. -/
theorem isResidualCombination_iterate_seriesContraction (j : ℕ)
    (hdeg : ((W'.gaugeData.variables ι).prod (lineSpace de)).listDegree a = 0) :
    IsResidualCombination M fun G (l : List (W'.gaugeData.variables ι).Point) =>
      (seriesContraction de q _)^[j] (mul E (comap (fibreMap n P.aPart W.deg W'.deg de e M) G))
        (a ++ l.map (parameter de _)) := by
  induction j generalizing a with
  | zero => exact isResidualCombination_weightedRestriction de e M E a ha hE hE0 hEC hdeg
  | succ j ih =>
    have hsum : ∀ (X : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing) k,
        (seriesContraction de q _)^[j + 1] X k =
          ((Finset.univ : Finset (Fin m × Fin m)).toList.map fun rs =>
            algebraMap ℝ StateRing (q⁻¹ rs.1 rs.2) * (seriesContraction de q _)^[j] X
              (unitLine de _ rs.1 :: unitLine de _ rs.2 :: k)).sum := by
      intro X k
      rw [Function.iterate_succ_apply', Finset.sum_map_toList, Fintype.sum_prod_type]
      simp only [seriesContraction, Algebra.smul_def]
    simp only [hsum]
    refine IsResidualCombination.list_sum _ fun rs _ => ?_
    by_cases h : q⁻¹ rs.1 rs.2 = 0
    · exact ⟨[], by simp, fun G l => by simp [h]⟩
    refine (ih (unitLine de _ rs.1 :: unitLine de _ rs.2 :: a) ?_ ?_).const_mul
      (algebraMap_mem_range _)
    · simpa using ⟨rfl, rfl, ha⟩
    · rw [listDegree_cons, listDegree_cons, hdeg, add_zero]
      exact degree_add_eq_zero_of_inv_ne_zero hdet
        (fun a b hab => by_contra fun h' => hab (hdq a b h')) h

omit ha

omit a in
/-- **Truncated averages are combinations** of residual derivatives and the substitution. -/
theorem isResidualCombination_weightedAverage (N : ℕ) :
    IsResidualCombination M (weightedAverage de e M q E N) := by
  have h := IsResidualCombination.list_sum (M := M) (List.range N) fun j _ =>
    (isResidualCombination_iterate_seriesContraction de e M q E [] (by simp) hE hE0 hEC hdet hdq j
      rfl).const_mul (c := wickCoefficient j) ⟨_, rfl⟩
  convert h using 1
  funext G l
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

omit hE hE0 hEC hdet hdq

variable (V : Interaction n P.M ι) (oN : Manifold.Orientation (𝓡 n) P.N) (hA : IsClopen P.aPart)
  (K : ℕ)

/-- The truncated operator as a linear map. -/
def truncatedLinear (G : GaugeData n P.M P.N) (hG : IsClopen G.aPart) :
    (List (G.variables ι).Point → StateRing) →ₗ[StateRing]
      (List (G.variables ι).Point → StateRing) where
  toFun := truncatedOperator G V hG oN K
  map_add' f g := by simpa using truncatedOperator_smul_add G V hG oN K 1 1 f g
  map_smul' c f := by simpa using truncatedOperator_smul_add G V hG oN K c 0 f f

/-- **Combinations commute with `Ω`** to every order. -/
theorem IsResidualCombination.truncatedOperator_comm
    {Φ : (List (W.gaugeData.variables ι).Point → StateRing) →
      List (W'.gaugeData.variables ι).Point → StateRing}
    (h : IsResidualCombination M Φ) (hn : n ≠ 0)
    {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    truncatedOperator { W'.gaugeData with eta := W.propagator } V hA oN K (Φ F) =
      Φ (truncatedOperator W.gaugeData V hA oN K F) := by
  obtain ⟨as, has, hΦ⟩ := h
  have hsum : ∀ G, Φ G = (as.map fun c =>
      PowerSeries.C c.1 • comap (substitutionMap M) fun k => G (c.2 ++ k)).sum := fun G =>
    funext fun l => by rw [hΦ, list_sum_map_apply]; rfl
  rw [hsum, hsum]
  show truncatedLinear V oN K { W'.gaugeData with eta := W.propagator } hA _ = _
  rw [map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  refine (map_smul _ _ _).trans (congrArg (_ • ·) ?_)
  refine (truncatedOperator_comap M V oN hA K W.propagator _).trans
    (congrArg (comap (substitutionMap M)) ?_)
  funext k
  rw [truncatedOperator_prefix V oN hA K hn c.2 (has c hc).1 hF k, (has c hc).2,
    koszulSign_zero_right, one_mul]

include hE hE0 hEC hdet hdq

omit a in
/-- **Truncated averages commute with `Ω`** to every order. -/
theorem truncatedOperator_weightedAverage (hn : n ≠ 0)
    {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (N : ℕ) :
    truncatedOperator { W'.gaugeData with eta := W.propagator } V hA oN K
        (weightedAverage de e M q E N F) =
      weightedAverage de e M q E N (truncatedOperator W.gaugeData V hA oN K F) :=
  (isResidualCombination_weightedAverage de e M q E hE hE0 hEC hdet hdq N).truncatedOperator_comm M
    V oN hA K hn hF

end QuantisationTheory.BVBFV
