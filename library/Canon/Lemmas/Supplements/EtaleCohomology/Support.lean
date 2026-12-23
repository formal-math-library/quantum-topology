import Canon.Lemmas.Supplements.EtaleCohomology.BoundedFlasque

/-!
# Complexes with support

Let `G` be a complex of functors on `R`-algebras. The iterated mapping cones of `G` along the
localisations at elements `x₁, …, xₙ` of `R` are the complex of the sections of `G` with support in
the common zeros of these elements.

## Main definitions

* `EtaleCohomology.support G l`: the complex for a list `l` of elements.

## Main results

* `EtaleCohomology.isExact_support`: there are no sections with support, if there are no common
  zeros.
-/

universe u v

open CategoryTheory MonoidalCategory StatementNotions StatementNotions.EtaleCohomology
open StatementNotions.EtaleCohomology.FunctorComplex TensorProduct

namespace Supplements.EtaleCohomology

variable {R : Type u} [CommRing R] (G : FunctorComplex.{v} (CommAlgCat.{u} R))

/-- The sections of a complex with support in the common zeros of the elements of a list. -/
noncomputable def support : List R → FunctorComplex.{v} (CommAlgCat.{u} R)
  | [] => G
  | x :: l => (support l).cone (toTensorRight (.of R (Localization.Away x)))

variable {G}

theorem IsBoundedFlasque.support (hG : IsBoundedFlasque G) : ∀ l : List R,
    IsBoundedFlasque (support G l)
  | [] => hG
  | _ :: l => (hG.support l).cone _

theorem isIso_toObj_away (A : Type u) [CommRing A] [Algebra R A] {x : R}
    (h : IsUnit (algebraMap R A x)) :
    IsIso (toObj (toTensorRight (.of R (Localization.Away x))) (.of R A)) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (IsLocalization.atUnit A (A ⊗[R] Localization.Away x) (algebraMap R A x) h).bijective

/-- There are no sections with support in the zeros of a unit. -/
theorem isExact_support_of_isUnit (A : Type u) [CommRing A] [Algebra R A] {l : List R}
    (h : ∃ x ∈ l, IsUnit (algebraMap R A x)) : IsExact (support G l) (.of R A) := by
  induction l generalizing A with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨y, hy, hy'⟩ := h
    obtain rfl | hy := List.mem_cons.1 hy
    · have := isIso_toObj_away A hy'
      exact (isExact_cone_iff _).2 (isEquiv_of_isIso _)
    · refine (ih A ⟨y, hy, hy'⟩).cone _ (ih (A ⊗[R] Localization.Away x) ⟨y, hy, ?_⟩)
      rw [IsScalarTower.algebraMap_apply R A]
      exact hy'.map _

/-- There are no sections with support in the common zeros of elements that generate the unit
ideal. -/
theorem isExact_support (hG : IsBoundedFlasque G) {A : Type u} [CommRing A] [Algebra R A]
    {l : List R} (h : (Ideal.span {x | x ∈ l}).map (algebraMap R A) = ⊤) :
    IsExact (support G l) (.of R A) := by
  refine (hG.support l).isExact_of_isLocalRing fun C _ _ _ _ _ _ ↦ isExact_support_of_isUnit C ?_
  by_contra! h'
  have : (Ideal.span {x | x ∈ l}).map (algebraMap R C) ≤ IsLocalRing.maximalIdeal C :=
    Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun x hx ↦ h' x hx)
  rw [IsScalarTower.algebraMap_eq R A C, ← Ideal.map_map, h, Ideal.map_top, top_le_iff] at this
  exact (IsLocalRing.maximalIdeal.isMaximal C).ne_top this

end Supplements.EtaleCohomology
