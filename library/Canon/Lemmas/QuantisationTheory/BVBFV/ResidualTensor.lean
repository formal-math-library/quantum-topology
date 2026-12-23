/-
States times functions of the residual coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteTensor

/-!
# States times functions of the residual coordinates

A state without residual coordinates, multiplied by a formal function of residual coordinates
alone, is a state with these coordinates.  On given coordinates and fields the product is the value
of the function on the coordinates times that of the state on the fields, so the form under its
integrals is multiplied by a function of the residual fields.

## Main definitions

* `QuantisationTheory.BVBFV.fieldProjection`: the fields among the variables.
* `QuantisationTheory.BVBFV.withResidual`: the product.

## Main results

* `QuantisationTheory.BVBFV.withResidual_append`: its values.
* `QuantisationTheory.BVBFV.withResidual_mem_stateSpace`: **it is a state.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-! ### Functions of different variables -/

/-- **The product of functions of different variables** on variables of the first followed by
variables of the second. -/
theorem mul_append_of_separated {W : GradedSpace.{0}} {R : Type*} [CommRing R] {p : W.Point → Prop}
    {f g : List W.Point → R} (hf : ∀ l, (∃ x ∈ l, ¬ p x) → f l = 0)
    (hg : ∀ l, (∃ x ∈ l, p x) → g l = 0) {l m : List W.Point} (hl : ∀ x ∈ l, p x)
    (hm : ∀ x ∈ m, ¬ p x) : mul f g (l ++ m) = f l * g m := by
  induction l generalizing f with
  | nil =>
    clear hl
    induction m generalizing f g with
    | nil => exact mul_nil f g
    | cons x m ih =>
      have hx := hm x List.mem_cons_self
      rw [List.nil_append, mul_cons, show insertion x f = 0 from
        funext fun l => hf _ ⟨x, List.mem_cons_self, hx⟩, zero_mul', Pi.zero_apply, zero_add]
      refine (ih (f := BVBFV.twist (W.degree x.1) f) (g := insertion x g) (fun l h => ?_)
        (fun y hy => hm y (List.mem_cons_of_mem _ hy)) fun l h => ?_).trans ?_
      · obtain ⟨y, hy, h⟩ := h
        exact hg _ ⟨y, List.mem_cons_of_mem _ hy, h⟩
      · rw [BVBFV.twist, hf l h, mul_zero]
      · simp [BVBFV.twist, GradedSpace.listDegree, insertion]
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    rw [List.cons_append, mul_cons, show insertion x g = 0 from
      funext fun l => hg _ ⟨x, List.mem_cons_self, hx⟩, mul_zero', Pi.zero_apply, add_zero]
    refine ih (fun l h => ?_) fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨y, hy, h⟩ := h
    exact hf _ ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- **A linear function of one vector** is a formal functional. -/
theorem mem_formalFunctionals_of_length {W : GradedSpace.{0}} {R : Type*} [CommRing R]
    [Algebra ℝ R] {f : List W.Point → R} (hlen : ∀ l, l.length ≠ 1 → f l = 0)
    (hadd : ∀ i v v', f [⟨i, v + v'⟩] = f [⟨i, v⟩] + f [⟨i, v'⟩])
    (hsmul : ∀ i (c : ℝ) v, f [⟨i, c • v⟩] = c • f [⟨i, v⟩]) : f ∈ formalFunctionals W R := by
  have hl : ∀ pre post x, ¬(pre = [] ∧ post = []) → f (pre ++ x :: post) = 0 := fun pre post x h =>
    hlen _ fun hx => h (by
      simp only [List.length_append, List.length_cons] at hx
      exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩)
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · by_cases h : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := h
      exact hadd i v v'
    · rw [hl _ _ _ h, hl _ _ _ h, hl _ _ _ h, add_zero]
  · by_cases h : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := h
      exact hsmul i c v
    · rw [hl _ _ _ h, hl _ _ _ h, smul_zero]
  · rw [hlen _ (by simp; omega), hlen _ (by simp; omega), mul_zero]

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The projection of the variables to the boundary fields among them. -/
def fieldProjection :
    GradedMap (compositeSpace n N ι ρ aPart deg) (boundarySpace n N ι aPart) 0 where
  components
    | Sum.inl _ => []
    | Sum.inr c => [⟨Sum.inr c, (LinearMap.id : (compositeFields n N ι aPart).space c →ₗ[ℝ] _)⟩]
  degree_eq
    | Sum.inl _, _, h => absurd h List.not_mem_nil
    | Sum.inr c, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

/-- A boundary field as a variable besides residual coordinates. -/
def fieldPoint : (boundarySpace n N ι aPart).Point → (compositeSpace n N ι ρ aPart deg).Point
  | ⟨Sum.inl r, _⟩ => r.2.2.elim
  | ⟨Sum.inr c, α⟩ => ⟨Sum.inr c, α⟩

/-- The functional `E` of residual coordinates times the functional `F` of boundary fields. -/
def withResidual {R : Type*} [CommRing R]
    (E : List (compositeSpace n N ι ρ aPart deg).Point → R)
    (F : List (boundarySpace n N ι aPart).Point → R) :
    List (compositeSpace n N ι ρ aPart deg).Point → R :=
  mul E (comap fieldProjection F)

variable {R : Type} [CommRing R]

/-- A list with a residual coordinate is projected to nothing. -/
theorem comap_fieldProjection_eq_zero (F : List (boundarySpace n N ι aPart).Point → R)
    {l : List (compositeSpace n N ι ρ aPart deg).Point}
    (h : ∃ x ∈ l, CompositeIndex.block? x.1 = none) : comap fieldProjection F l = 0 := by
  suffices hc : (fieldProjection (n := n) (N := N) (ι := ι) (ρ := ρ) (aPart := aPart)
      (deg := deg)).choices l = [] by rw [comap, hc, List.map_nil, List.sum_nil]
  induction l with
  | nil => exact absurd h (by simp)
  | cons x l ih =>
    obtain ⟨r | c, α⟩ := x
    · rfl
    · obtain ⟨y, hy, hy'⟩ := h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hy' (Option.some_ne_none _)
      · rw [GradedMap.choices, ih ⟨y, hy, hy'⟩]
        simp

/-- A list of boundary fields is kept. -/
theorem comap_fieldProjection_map (F : List (boundarySpace n N ι aPart).Point → R)
    (l : List (boundarySpace n N ι aPart).Point) :
    comap (fieldProjection (ρ := ρ) (deg := deg)) F (l.map fieldPoint) = F l := by
  suffices hc : (fieldProjection (n := n) (N := N) (ι := ι) (ρ := ρ) (aPart := aPart)
      (deg := deg)).choices (l.map fieldPoint) = [l] by
    rw [comap, hc, List.map_singleton, List.sum_singleton]
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
    · exact r.elim
    · rw [List.map_cons, GradedMap.choices, ih]
      rfl

/-- A list without residual coordinates is one of boundary fields. -/
theorem exists_map_fieldPoint {l : List (compositeSpace n N ι ρ aPart deg).Point}
    (h : ∀ x ∈ l, CompositeIndex.block? x.1 ≠ none) :
    ∃ l' : List (boundarySpace n N ι aPart).Point, l = l'.map fieldPoint := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨l', rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨r | c, α⟩ := x
    · exact absurd rfl (h _ List.mem_cons_self)
    · exact ⟨⟨Sum.inr c, α⟩ :: l', rfl⟩

variable {E : List (compositeSpace n N ι ρ aPart deg).Point → R}
  {F : List (boundarySpace n N ι aPart).Point → R}

/-- **The product on residual coordinates followed by boundary fields** is the value on the
coordinates times the value on the fields. -/
theorem withResidual_append (hE : ∀ l, (∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) → E l = 0)
    (r : List ((Bool × ι × ρ) × ℝ)) (l : List (boundarySpace n N ι aPart).Point) :
    withResidual E F (r.map residualVariable ++ l.map fieldPoint) =
      E (r.map residualVariable) * F l := by
  rw [withResidual, mul_append_of_separated (p := fun x => CompositeIndex.block? x.1 = none) hE
    (fun l h => comap_fieldProjection_eq_zero F h), comap_fieldProjection_map]
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    rfl
  · intro x hx
    obtain ⟨⟨⟨_, _, t⟩ | c, α⟩, -, rfl⟩ := List.mem_map.1 hx
    · exact t.elim
    · exact Option.some_ne_none _

/-- Residual coordinates followed by composite fields. -/
theorem variableList_eq_append {k : ℕ} (r : List ((Bool × ι × ρ) × ℝ)) (c : Fin k → FieldKind ι)
    (β : ∀ a, KindForms n N aPart (c a)) :
    (variableList r c β : List (compositeSpace n N ι ρ aPart deg).Point) =
      r.map residualVariable ++
        (variableList [] c β : List (boundarySpace n N ι aPart).Point).map fieldPoint := by
  simp only [variableList, List.map_nil, List.nil_append, List.map_ofFn]
  rfl

/-! ### States -/

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}
  {E : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
  {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}

/-- **A state times a function of residual coordinates is a state** with these coordinates. -/
theorem withResidual_mem_stateSpace
    (hEm : E ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hE : ∀ l, (∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) → E l = 0)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) :
    withResidual E F ∈ stateSpace ι aPart ρ deg oN := by
  have hcm := comap_mem (fieldProjection (ρ := ρ) (deg := deg)) hF.1
  refine ⟨mul_mem hEm hcm, isLetterSymmetric_mul hEm hcm (fun pre post inA u v a b q α => ?_)
    (fun pre post inA u v a b q α => ?_), fun r k c => ?_⟩
  · rw [hE _ ⟨_, List.mem_append_right _ List.mem_cons_self, by simp [CompositeIndex.block?]⟩,
      hE _ ⟨_, List.mem_append_right _ List.mem_cons_self, by simp [CompositeIndex.block?]⟩,
      mul_zero]
  · by_cases h : ∀ x ∈ pre ++ post, CompositeIndex.block? x.1 ≠ none
    · obtain ⟨pre, rfl⟩ := exists_map_fieldPoint fun x hx => h x (List.mem_append_left _ hx)
      obtain ⟨post, rfl⟩ := exists_map_fieldPoint fun x hx => h x (List.mem_append_right _ hx)
      have hmap : ∀ (w : {I : List ι // I ≠ []}),
          pre.map fieldPoint ++ ⟨Sum.inr (inA, w, q), α⟩ :: post.map fieldPoint =
            (pre ++ (⟨Sum.inr (inA, w, q), α⟩ : (boundarySpace n N ι aPart).Point) :: post).map
              (fieldPoint (ρ := ρ) (deg := deg)) := fun w => by
        rw [List.map_append, List.map_cons]
        rfl
      rw [hmap, hmap, comap_fieldProjection_map, comap_fieldProjection_map]
      exact hF.2.1 pre post inA u v a b q α
    · push Not at h
      obtain ⟨x, hx, hx'⟩ := h
      have hmem : ∀ y, x ∈ pre ++ y :: post := fun y => by
        rcases List.mem_append.1 hx with h | h
        exacts [List.mem_append_left _ h, List.mem_append_right _ (List.mem_cons_of_mem _ h)]
      rw [comap_fieldProjection_eq_zero F ⟨x, hmem _, hx'⟩,
        comap_fieldProjection_eq_zero F ⟨x, hmem _, hx'⟩, mul_zero]
  · obtain ⟨⟨e₀, he⟩, hs⟩ := hF.2.2.smul (E (r.map residualVariable)) [] k c
    have hv : ∀ e, orderCoefficient (withResidual E F) r c e =
        orderCoefficient (E (r.map residualVariable) • F) [] c e :=
      fun e => funext fun q => funext fun β => congrArg (HahnSeries.coeff · e)
        ((congrArg _ (variableList_eq_append r _ β)).trans (withResidual_append hE r _))
    simp only [hv]
    exact ⟨⟨e₀, he⟩, hs⟩

end QuantisationTheory.BVBFV

end
