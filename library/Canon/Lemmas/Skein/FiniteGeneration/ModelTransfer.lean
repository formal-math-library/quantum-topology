/-
A surface of finite type over any model, as a surface over the half-plane on a type of the lowest
universe.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold.Orientation.ModelChange
import Mathlib.RingTheory.FiniteType

/-!
# Change of model and of universe for surfaces of finite type

The skein algebra is defined for an oriented surface charted over any model with corners, on a
type of any universe, while the constructions of surface topology in this library (bordisms,
Morse functions, collars) live on types of the lowest universe charted over the half-plane.
This file moves a surface of type `(g, 0, p)` from the first setting to the second.

A surface `F` of type `(g, 0, p)` charted over a model `I` on `E` has `dim E = 2` and all its
points are interior points.  So its charts can be followed by `I` and a linear isomorphism
`E ≃ ℝ²`, and then by the chart of the plane onto the open half-plane; this makes `F` a surface
over the half-plane model, diffeomorphic to the original one by the identity map.  Finally the
smooth structure and the orientation are carried along a homeomorphism to the subspace of the
standard surface given with the type of `F`.

## Main results

* `Surface.IsOfType.finrank_eq_two`, `Surface.IsOfType.isInteriorPoint`,
  `Surface.IsOfType.boundarylessManifold`: dimension and interior points of a surface of type
  `(g, 0, p)` over any model; `Surface.IsOfType.secondCountableTopology`.
* `Manifold.exists_overHalfSpace`: an oriented manifold without boundary of dimension `m` over
  any model is diffeomorphic, preserving orientation, to one over the half-space of dimension `m`.
* `Skein.exists_halfSpace_model`: the surface over the half-plane on a type of the lowest
  universe, with an orientation-preserving diffeomorphism from `F`.
* `Skein.SkeinAlgebra.finiteType_of_forall_halfSpace`: finite generation of the skein algebras
  of surfaces of type `(g, 0, p)` follows from the case of such surfaces.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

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

/-- Finite generation of the skein algebras of all oriented surfaces of type `(g, 0, p)` follows
from the case of the surfaces charted over the half-plane on a type of the lowest universe.  Such
a surface is Hausdorff, connected, locally compact, with a countable basis and without boundary,
and the hypothesis may use this. -/
theorem SkeinAlgebra.finiteType_of_forall_halfSpace [T2Space F] {R : Type*} [CommRing R] (A : Rˣ)
    (h : ∀ (F₀ : Type) [TopologicalSpace F₀] [T2Space F₀] [SecondCountableTopology F₀]
      [ConnectedSpace F₀] [LocallyCompactSpace F₀] [ChartedSpace (EuclideanHalfSpace 2) F₀]
      [IsManifold (𝓡∂ 2) ∞ F₀] [BoundarylessManifold (𝓡∂ 2) F₀]
      (o₀ : Manifold.Orientation (𝓡∂ 2) F₀),
      Surface.IsOfType F₀ g 0 p → Algebra.FiniteType R (SkeinAlgebra o₀ R A))
    (o : Manifold.Orientation I F) (hF : Surface.IsOfType F g 0 p) :
    Algebra.FiniteType R (SkeinAlgebra o R A) := by
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hF
  have := hF₀.t2Space
  have := hF₀.secondCountableTopology
  have := hF₀.connectedSpace
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have : LocallyCompactSpace F₀ := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  exact (h F₀ o₀ hF₀).equiv (SkeinAlgebra.mapAlgEquiv Φ hΦ).symm

end Skein
