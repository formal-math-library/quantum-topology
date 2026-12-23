/-
Orientation preserving diffeomorphisms between open subsets, and their inverses.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Inverses of orientation preserving diffeomorphisms between open subsets

Let `φ` be a map between manifolds which takes an open subset `A` of its source diffeomorphically
onto a subset `B` of its target, preserving orientation. We show in
`Manifold.Orientation.exists_inverse_of_bijOn` that the inverse `B → A` extends to a map on the
entire target, and that this inverse is again an orientation preserving diffeomorphism.
-/

open Set Filter
open scoped Topology ContDiff Manifold

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} {X : Type*} [TopologicalSpace X]
  [ChartedSpace G X] [IsManifold J ∞ X]

variable {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {L : Type*} [TopologicalSpace L]
  {K : ModelWithCorners ℝ W L} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace L Y] [IsManifold K ∞ Y]

/-- An orientation preserving diffeomorphism `φ` from an open subset `A` onto `B` has an inverse,
defined on the whole target manifold, which is an orientation preserving diffeomorphism from `B`
onto `A`. -/
theorem Orientation.exists_inverse_of_bijOn
    [Nonempty X] {oX : Orientation J X} {oY : Orientation K Y}
    {φ : X → Y} {A : Set X} {B : Set Y}
    (hA : IsOpen A) (hφ : IsLocalDiffeomorphOn J K ∞ φ A)
    (hAB : BijOn φ A B) (hor : ∀ a ∈ A, oX.PreservesAt oY φ a) :
    ∃ ψ : Y → X,
      IsLocalDiffeomorphOn K J ∞ ψ B ∧
      BijOn ψ B A ∧
      (∀ b ∈ B, oY.PreservesAt oX ψ b) ∧
      (∀ a ∈ A, ψ (φ a) = a) ∧
      ∀ b ∈ B, φ (ψ b) = b := by
  obtain ⟨ψ, hl, hr⟩ : ∃ ψ : Y → X, LeftInvOn ψ φ A ∧ RightInvOn ψ φ B :=
    ⟨_, hAB.injOn.leftInvOn_invFunOn, hAB.surjOn.rightInvOn_invFunOn⟩
  -- Write a point of `B` as `φ a`; near `a` the composite `ψ ∘ φ` is the identity.
  have loc : ∀ b ∈ B, IsLocalDiffeomorphAt K J ∞ ψ b ∧ oY.PreservesAt oX ψ b := by
    rintro b hbB
    rcases hAB.surjOn hbB with ⟨a, ha, rfl⟩
    have idAt : IsLocalDiffeomorphAt J J ∞ (id : X → X) a :=
      (Diffeomorph.refl J X ∞).isLocalDiffeomorph a
    have φAt : IsLocalDiffeomorphAt J K ∞ φ a := hφ ⟨a, ha⟩
    have cancel : ∀ᶠ u in 𝓝 a, ψ (φ u) = id u := by
      filter_upwards [hA.mem_nhds ha] with u hu using hl hu
    have ψAt : IsLocalDiffeomorphAt K J ∞ ψ (φ a) :=
      isLocalDiffeomorphAt_of_eventually_comp_eq φAt idAt cancel
    refine ⟨ψAt, (hor a ha).of_comp_right ?_
      (ψAt.mdifferentiableAt (by simp)) (φAt.mdifferentiableAt (by simp))⟩
    refine (oX.preservesAt_id a).congr_of_eventuallyEq ?_
    exact cancel.mono fun _ e => e.symm
  refine ⟨ψ, fun b => (loc b.1 b.2).1, hAB.symm ⟨hr, hl⟩, fun b h => (loc b h).2, ?_, ?_⟩
  · exact fun _ h => hl h
  · exact fun _ h => hr h

end Manifold
