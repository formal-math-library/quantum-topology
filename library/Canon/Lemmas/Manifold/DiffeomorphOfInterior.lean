/-
Manifolds which parametrise the interiors of diffeomorphic manifolds with boundary are
diffeomorphic.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# From a diffeomorphism of manifolds with boundary to a diffeomorphism of their interiors

Let `K : M → X` and `K' : M' → X'` be injective local diffeomorphisms onto the interiors of the
manifolds with boundary `X` and `X'`.  A diffeomorphism `ψ` from `X` onto `X'` maps the interior
onto the interior, so `K'⁻¹ ∘ ψ ∘ K` is a diffeomorphism from `M` onto `M'`.  If `K`, `K'` and
`ψ` preserve given orientations, so does this diffeomorphism.

## Main results

* `Manifold.exists_diffeomorph_of_range_eq_interior`: the diffeomorphism `Φ` with
  `K' ∘ Φ = ψ ∘ K`.
* `Manifold.Orientation.preserves_of_comp_eq`: a map `Φ` with `K' ∘ Φ = ψ ∘ K` preserves
  orientations when `K`, `K'` and `ψ` do.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Manifold

section Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {X : Type*} [TopologicalSpace X] [ChartedSpace G X]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G' : Type*} [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'} {X' : Type*} [TopologicalSpace X'] [ChartedSpace G' X']
  {n : WithTop ℕ∞}

/-- **Parametrisations of the interiors of diffeomorphic manifolds.**  Let `K : M → X` and
`K' : M' → X'` be injective local diffeomorphisms whose ranges are the interiors of `X` and of
`X'`, and `ψ` a diffeomorphism from `X` onto `X'`.  Then there is a diffeomorphism `Φ` from `M`
onto `M'` with `K' ∘ Φ = ψ ∘ K`. -/
theorem exists_diffeomorph_of_range_eq_interior [Nonempty M] (hn : n ≠ 0) {K : M → X}
    {K' : M' → X'} (hK : Injective K) (hKloc : IsLocalDiffeomorph I J n K)
    (hKr : range K = J.interior X) (hK' : Injective K')
    (hK'loc : IsLocalDiffeomorph I' J' n K') (hK'r : range K' = J'.interior X')
    (ψ : X ≃ₘ^n⟮J, J'⟯ X') : ∃ Φ : M ≃ₘ^n⟮I, I'⟯ M', ∀ x, K' (Φ x) = ψ (K x) := by
  have hψint : ∀ y, J.IsInteriorPoint y ↔ J'.IsInteriorPoint (ψ y) := fun y =>
    (ψ.isLocalDiffeomorph y).isInteriorPoint_iff hn
  have hex : ∀ x, ∃ x' ∈ (univ : Set M'), K' x' = ψ (K x) := fun x => by
    have h1 : K x ∈ J.interior X := hKr ▸ mem_range_self x
    have h2 : ψ (K x) ∈ range K' := by
      rw [hK'r]
      exact (hψint (K x)).1 h1
    obtain ⟨x', hx'⟩ := h2
    exact ⟨x', mem_univ x', hx'⟩
  have : Nonempty M' := by
    obtain ⟨x₀⟩ := ‹Nonempty M›
    obtain ⟨x', -, -⟩ := hex x₀
    exact ⟨x'⟩
  have hΦ : ∀ x, K' (invFunOn K' univ (ψ (K x))) = ψ (K x) := fun x => invFunOn_eq (hex x)
  have hloc : IsLocalDiffeomorph I I' n (invFunOn K' univ ∘ (ψ ∘ K)) := fun x => by
    have h1 : IsLocalDiffeomorphAt J' I' n (invFunOn K' univ) (ψ (K x)) := by
      rw [← hΦ x]
      exact isLocalDiffeomorphAt_invFunOn isOpen_univ hK'.injOn (mem_univ _) (hK'loc _)
    have h2 : IsLocalDiffeomorphAt I J' n (ψ ∘ K) x :=
      IsLocalDiffeomorphAt.comp J' X' (hKloc x) (ψ.isLocalDiffeomorph (K x))
    exact IsLocalDiffeomorphAt.comp I' M' h2 h1
  have hbij : Bijective (invFunOn K' univ ∘ (ψ ∘ K)) := by
    refine ⟨fun x y hxy => ?_, fun x' => ?_⟩
    · have h1 : ψ (K x) = ψ (K y) := by
        rw [← hΦ x, ← hΦ y]
        exact congrArg K' hxy
      exact hK (ψ.injective h1)
    · have h1 : K' x' ∈ J'.interior X' := hK'r ▸ mem_range_self x'
      have h2 : ψ.symm (K' x') ∈ range K := by
        rw [hKr]
        refine (hψint _).2 ?_
        rw [ψ.apply_symm_apply]
        exact h1
      obtain ⟨x, hx⟩ := h2
      refine ⟨x, ?_⟩
      show invFunOn K' univ (ψ (K x)) = x'
      rw [hx, ψ.apply_symm_apply]
      exact hK'.injOn.leftInvOn_invFunOn (mem_univ x')
  exact ⟨hloc.diffeomorphOfBijective hbij, hΦ⟩

end Diffeomorph

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {X : Type*} [TopologicalSpace X] [ChartedSpace G X]
  [IsManifold J 1 X]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G' : Type*} [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'} {X' : Type*} [TopologicalSpace X'] [ChartedSpace G' X']
  [IsManifold J' 1 X']

/-- A differentiable map `Φ` with `K' ∘ Φ = ψ ∘ K`, where `K`, `K'` and `ψ` are differentiable
and preserve orientations, preserves orientations. -/
theorem Orientation.preserves_of_comp_eq {o : Orientation I M} {o' : Orientation I' M'}
    {oX : Orientation J X} {oX' : Orientation J' X'} {K : M → X} {K' : M' → X'} {ψ : X → X'}
    {Φ : M → M'} (hK : o.Preserves oX K) (hK' : o'.Preserves oX' K') (hψ : oX.Preserves oX' ψ)
    (hKd : MDifferentiable I J K) (hK'd : MDifferentiable I' J' K')
    (hψd : MDifferentiable J J' ψ) (hΦd : MDifferentiable I I' Φ)
    (h : ∀ x, K' (Φ x) = ψ (K x)) : o.Preserves o' Φ := by
  intro x
  have hcomp : K' ∘ Φ = ψ ∘ K := funext h
  refine Orientation.PreservesAt.of_comp_left (g := K') (hK' (Φ x)) ?_ (hK'd (Φ x)) (hΦd x)
  rw [hcomp]
  exact Orientation.PreservesAt.comp (hψ (K x)) (hK x) (hψd (K x)) (hKd x)

end Orientation

end Manifold
