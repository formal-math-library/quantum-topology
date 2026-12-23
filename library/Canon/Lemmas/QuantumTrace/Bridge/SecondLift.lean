/-
A second smooth ideal triangulation, lifted to the universal cover of the first.
-/
import Canon.Lemmas.QuantumTrace.Bridge.CoveringPart
import Canon.Lemmas.QuantumTrace.Bridge.Transport
import Canon.Lemmas.QuantumTrace.Orientation.FareyOrder

/-!
# The lift of a second smooth ideal triangulation

Let `lam` and `lam'` be two ideal triangulations of a connected oriented surface `S`, both
smooth for the orientation.  Each has its own universal cover of `S`, with its group of deck
transformations and its Farey set, in which it lifts to an ideal triangulation on the Farey set
(`T` for `lam`, `T'` for `lam'`).  This file reads the second triangulation in the universal
cover of the first: the two covers are homeomorphic over `S`
(`FareySet.IdealTriangulation.exists_homeomorph_mulEquiv_equiv`), the induced bijection of the
Farey sets preserves the cyclic order because both triangulations are positively oriented
(`FareySet.IdealTriangulation.sbtw_symm_of_isCorner_of_isSmooth`), and the labelling, the map of
corners and the lifts of the faces of `lam'` are carried along.

## Main statements

* `FareySet.IdealTriangulation.exists_isLabelling_isCornerMap_hasFaceLifts`: the second
  triangulation has a labelling of the pairs of cusps of the first Farey set, with the laws of a
  lifted triangulation, a map of corners and lifts of its faces.
-/

open Filter Topology Surface
open scoped Manifold ContDiff

namespace FareySet

namespace IdealTriangulation

variable {S X X' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace X] [TopologicalSpace X']
  {G G' : Type*} [Group G] [Group G'] [MulAction G X] [MulAction G' X']
  [SimplyConnectedSpace X] [SimplyConnectedSpace X'] {C C' : Type*} [CircularOrder C]
  [CircularOrder C'] [MulAction G C] [MulAction G' C'] {p : X → S} {p' : X' → S}
  {cusp : C → Filter X} {cusp' : C' → Filter X'} {ι ι' : Type*}

/-- **The second triangulation in the universal cover of the first.**  Let `T` and `T'` be
ideal triangulations on the Farey sets of two universal covers of the oriented surface `S`,
lifts of the ideal triangulations `lam` and `lam'` of `S` through maps of corners and lifts of
the faces, and let `lam` and `lam'` be smooth for the orientation.  Then the pairs of cusps of
the first Farey set have a labelling `label₁` with the laws of a lifted triangulation, which is
the lift of `lam'` to the first universal cover: it has a map of corners onto the corners of the
faces of `lam'`, and its faces are lifts of the faces of `lam'`. -/
theorem exists_isLabelling_isCornerMap_hasFaceLifts [LocallyPathConnectedSpace X]
    [LocallyPathConnectedSpace X'] {o : Manifold.Orientation (𝓡∂ 2) S}
    (T : IdealTriangulation G p cusp ι) {n : ℕ} {lam : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hπ : IsCornerMap G T.label lam.side π) (hL : HasFaceLifts p cusp T.label lam π)
    (T' : IdealTriangulation G' p' cusp' ι') {n' : ℕ}
    {lam' : Surface.IdealTriangulation S (Fin n') ι'} {π' : C' × C' × C' → Fin n' × Fin 3}
    (hlam' : lam'.IsSmooth (𝓡∂ 2) o) (hπ' : IsCornerMap G' T'.label lam'.side π')
    (hL' : HasFaceLifts p' cusp' T'.label lam' π') :
    ∃ (label₁ : Sym2 C → Option ι') (π₁ : C × C × C → Fin n' × Fin 3),
      IsLabelling G label₁ ∧ IsCornerMap G label₁ lam'.side π₁ ∧
        HasFaceLifts p cusp label₁ lam' π₁ := by
  obtain ⟨Ψ, ρ, φ, hΨ, -, hφ, hφρ⟩ := T.exists_homeomorph_mulEquiv_equiv T'
  have hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c :=
    T'.isLabelling.sbtw_equiv_iff_of_forall_isCorner φ fun v x y h =>
      T.sbtw_symm_of_isCorner_of_isSmooth hlam hlam' hπ hL hL' Ψ φ hΨ hφ h
  exact ⟨_, _, T'.isLabelling.comp_equiv ρ φ hφρ hord, hπ'.comp_equiv ρ φ hφρ hord,
    HasFaceLifts.comp_homeomorph hL' Ψ φ hΨ hφ hord⟩

end IdealTriangulation

end FareySet
