/-
Surfaces of finite type over the half-plane.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold.Orientation.ModelChange

/-!
# Surfaces of finite type over the half-plane

A surface of type `(g, 0, p)` over any model is diffeomorphic to one over the half-plane on a type
of the lowest universe.

* `Skein.exists_halfSpace_model`: the surface over the half-plane.
-/

open scoped Manifold ContDiff
open Set Module

universe u v w

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] {g p : ℕ}

/-- Every point of a surface of type `(g, 0, p)` has a neighbourhood homeomorphic to an open
subset of the plane. -/
theorem IsOfType.isPlanarAt (hF : IsOfType F g 0 p) (x : F) : IsPlanarAt x := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hF
  have hM : ∀ y : standard g, IsPlanarAt y := StandardModel.exists_chart g
  exact (forall_isPlanarAt_iff_of_homeomorph D P hM (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP e).2 rfl x

/-- A surface of any type has a countable basis of open sets: it is homeomorphic to a subspace of
`ℝ³`. -/
theorem IsOfType.secondCountableTopology {n : ℕ} (hF : IsOfType F g n p) :
    SecondCountableTopology F := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := hF
  exact e.secondCountableTopology

variable [ChartedSpace H F]

include I in
/-- A surface of type `(g, 0, p)` charted over a model with corners on `E` has `dim E = 2`. -/
theorem IsOfType.finrank_eq_two [FiniteDimensional ℝ E] (hF : IsOfType F g 0 p) :
    finrank ℝ E = 2 := by
  have := hF.connectedSpace
  obtain ⟨x⟩ : Nonempty F := inferInstance
  obtain ⟨e, hx⟩ := hF.isPlanarAt x
  rw [Brouwer.finrank_eq_of_mem_source I (𝓡 2) (chartAt H x) e (mem_chart_source H x) hx,
    finrank_euclideanSpace_fin]

/-- Every point of a surface of type `(g, 0, p)` charted over a model with corners is an interior
point. -/
theorem IsOfType.isInteriorPoint [FiniteDimensional ℝ E] (hF : IsOfType F g 0 p) (x : F) :
    I.IsInteriorPoint x :=
  (isPlanarAt_iff_isInteriorPoint I (hF.finrank_eq_two I)).1 (hF.isPlanarAt x)

/-- A surface of type `(g, 0, p)` charted over a model with corners is a manifold without
boundary. -/
theorem IsOfType.boundarylessManifold [FiniteDimensional ℝ E] (hF : IsOfType F g 0 p) :
    BoundarylessManifold I F :=
  ⟨hF.isInteriorPoint I⟩

end Surface

namespace Manifold

/-- An oriented smooth manifold without boundary over a model with corners on a space of
dimension `m ≠ 0` is diffeomorphic, by an orientation-preserving diffeomorphism, to an oriented
smooth manifold over the half-space of dimension `m`: the same space, each chart being followed
by the model with corners, a linear isomorphism onto `ℝ^m` and the chart of `ℝ^m` onto the open
half-space. -/
theorem exists_overHalfSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {m : ℕ} [NeZero m] (hE : finrank ℝ E = m) (o : Orientation I M) :
    ∃ (M' : Type v) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace m) M')
      (_ : IsManifold (𝓡∂ m) ∞ M') (o' : Orientation (𝓡∂ m) M') (Φ : M ≃ₘ^∞⟮I, 𝓡∂ m⟯ M'),
      o.Preserves o' Φ := by
  -- over the model vector space
  let Φ₁ : M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ OverVectorSpace I M := OverVectorSpace.diffeomorph I M ∞
  have h₁ : o.Preserves (OverVectorSpace.orientation o) Φ₁ := OverVectorSpace.preserves_equiv o
  -- over `ℝ^m`
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)
  let ψ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin m)) :=
    L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ∀ n : WithTop ℕ∞, ContMDiffOn 𝓘(ℝ, E) (𝓡 m) n ψ ψ.source := fun n =>
    L.contDiff.contMDiff.contMDiffOn
  have hψ' : ∀ n : WithTop ℕ∞, ContMDiffOn (𝓡 m) 𝓘(ℝ, E) n ψ.symm ψ.target := fun n =>
    L.symm.contDiff.contMDiff.contMDiffOn
  have hsrc : ∀ x : OverVectorSpace I M, chartAt E x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 m) ∞ (ModelChange ψ (OverVectorSpace I M) hsrc) :=
    ModelChange.isManifold 𝓘(ℝ, E) (𝓡 m) (hψ ∞) (hψ' ∞) _ hsrc
  let Φ₂ : OverVectorSpace I M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓡 m⟯ ModelChange ψ (OverVectorSpace I M) hsrc :=
    ModelChange.diffeomorph 𝓘(ℝ, E) (𝓡 m) (hψ ∞) (hψ' ∞) _ hsrc
  have h₂ : (OverVectorSpace.orientation o).Preserves
      (ModelChange.orientation (hψ 1) (hψ' 1) (OverVectorSpace.orientation o)) Φ₂ :=
    ModelChange.preserves_equiv (hψ 1) (hψ' 1) _
  -- over the half-space
  let Φ₃ := OverHalfSpace.diffeomorph m (ModelChange ψ (OverVectorSpace I M) hsrc) ∞
  have h₃ : (ModelChange.orientation (hψ 1) (hψ' 1) (OverVectorSpace.orientation o)).Preserves
      (OverHalfSpace.orientation m
        (ModelChange.orientation (hψ 1) (hψ' 1) (OverVectorSpace.orientation o))) Φ₃ :=
    ModelChange.preserves_equiv _ _ _
  exact ⟨OverHalfSpace m (ModelChange ψ (OverVectorSpace I M) hsrc), inferInstance, inferInstance,
    inferInstance, _, Φ₁.trans (Φ₂.trans Φ₃), h₁.diffeomorph_trans (h₂.diffeomorph_trans h₃)⟩

end Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] {g p : ℕ}

/-- An oriented smooth surface of type `(g, 0, p)`, charted over any model with corners and on a
type of any universe, is diffeomorphic by an orientation-preserving diffeomorphism to an oriented
smooth surface of type `(g, 0, p)` charted over the half-plane, on a type of the lowest
universe. -/
theorem exists_halfSpace_model (o : Manifold.Orientation I F) (hF : Surface.IsOfType F g 0 p) :
    ∃ (F₀ : Type) (_ : TopologicalSpace F₀) (_ : ChartedSpace (EuclideanHalfSpace 2) F₀)
      (_ : IsManifold (𝓡∂ 2) ∞ F₀) (o₀ : Manifold.Orientation (𝓡∂ 2) F₀)
      (Φ : F ≃ₘ^∞⟮I, 𝓡∂ 2⟯ F₀), Surface.IsOfType F₀ g 0 p ∧ o.Preserves o₀ Φ := by
  have := hF.boundarylessManifold I
  obtain ⟨M, _, _, _, oM, Φ, hΦ⟩ := Manifold.exists_overHalfSpace (hF.finrank_eq_two I) o
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := id hF
  obtain ⟨hc, hm, o₀, Ψ, -, hΨ⟩ := (e.symm.trans Φ.toHomeomorph).exists_orientation_pullback oM
  exact ⟨_, inferInstance, hc, hm, o₀, Φ.trans Ψ.symm, hF.of_homeomorph e,
    hΦ.diffeomorph_trans hΨ.diffeomorph_symm⟩

end Skein
