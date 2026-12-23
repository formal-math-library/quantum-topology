/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.GeomCount
import Canon.Lemmas.QuantumTrace.Lead.GeomPiece
import Canon.Lemmas.QuantumTrace.Lead.Height
import Canon.Lemmas.QuantumTrace.Lead.Separating
import Canon.Lemmas.QuantumTrace.Lead.Transverse

/-!
# A normal curve system, lifted to the faces

The leading term of the quantum trace of a multicurve in normal position is read on a lift of
the multicurve to the faces of the triangulation.  This file puts the multicurve in the position
in which the lift exists: the product of the curves with `[-1, 1]` is isotopic to the system of
vertical bands over the same curves whose heights separate the points of the curves on every
edge, and this system is cut by the edges into vertical bands over the arcs of the faces.

## Main statements

* `Skein.IsNormalParam.exists_isotopicB_plusLift`: the stated tangle of a normal curve system is
  isotopic to a stated tangle which is vertically transverse to all the inner edges at once and
  has a lift to the faces, all of whose ends have the state `+`, whose pieces are families of
  vertical arcs over the arcs of the faces; the state sum of a piece on a side is the number of
  points of the curves on the edge of this side.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E}

/-- Let `γ`, `α` be a normal curve system of a smooth triangulated surface without boundary,
with its arcs in the faces, and `K` the stated tangle whose bands are the product of the curves
with `[-1, 1]`.  Then `K` is isotopic to a stated tangle `K'` which is vertically transverse to
all the inner edges at once and has a lift `K₀` to the faces in which every piece is a family of
vertical arcs, with all states `+`, over the arcs of its face; the state sum of the piece `K₀ f`
on the side `i` is the number of points of the curves on the edge `lam.side f i`. -/
theorem IsNormalParam.exists_isotopicB_plusLift [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    (h : lam.IsSmooth (𝓡∂ 2) o) {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) {n : ℕ} {γ : Fin n → ℝ → S}
    {m : F → ℕ} {α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}} (hN : IsNormalParam lam χ γ α)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} (hK : K.1.1 = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1) :
    ∃ (K' : StatedSurfaceTangle (𝓡∂ 2) S)
      (K₀ : F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}) (η : ∀ f, Fin (m f) → ℝ → ℝ),
      K.IsotopicB K' ∧
      (K'.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) ∧
      K₀ ∈ IsTriangularDecomposition.lifts χ K' ∧
      (∀ f, IsPlusArcFamily (K₀ f) (α f) (η f) 1) ∧
      ∀ f i, (K₀ f).stateSum (ModelTriangle.triangulation.{u}.edgeSet i) =
        (((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f i)).ncard : ℤ) := by
  obtain ⟨g, hg, hgsep⟩ :=
    exists_contMDiff_separating (I := 𝓡∂ 2) (hN.finite_inter_edgeSet hχ)
  have hsep : ∀ e, ∀ p ∈ (⋃ i, range (γ i)) ∩ lam.edgeSet e,
      ∀ q ∈ (⋃ i, range (γ i)) ∩ lam.edgeSet e, p ≠ q → 2 < |g p - g q| :=
    fun e p hp q hq hpq => hgsep p ⟨hp.1, mem_iUnion.2 ⟨e, hp.2⟩⟩ q ⟨hq.1, mem_iUnion.2 ⟨e, hq.2⟩⟩
      hpq
  obtain ⟨hpar, hiso⟩ := exists_isotopicB_verticalBand_height hN.contMDiff hN.periodic
    hN.mfderiv_ne hN.eq_imp hK hg
  obtain ⟨K₀, hK₀, hpiece⟩ := hN.exists_plusLift h hχ hg hsep
    (K' := StatedTangle.ofParam hpar fun j _ => j.elim0) (by
      show bandSystemSet _ _ = _
      simp [bandSystemSet, arcBandSet])
  refine ⟨_, K₀, fun f j => g ∘ χ f ∘ α f j, hiso, ?_, hK₀, hpiece,
    fun f i => hN.stateSum_eq hχ f (hpiece f) i⟩
  exact isJointlyVerticallyTransverse_verticalBand hpar
    (fun i t e hmem => hN.transverse i t e.1 e.2 hmem) fun e => hsep e.1

end Skein
