/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.CutArcCover
import Canon.Lemmas.QuantumTrace.Lead.CutArcInj
import Canon.Lemmas.QuantumTrace.Lead.CutArcSmooth
import Canon.Lemmas.QuantumTrace.Lead.CutArcTrans
import Canon.Lemmas.QuantumTrace.Lead.Geom
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Surface.NormalCurveReturn

/-!
# A multicurve in normal position, lifted to the faces

The leading term of the quantum trace of a multicurve in normal position is read on a lift of
the multicurve to the faces of the triangulation.  This file produces the lift from the
two-dimensional predicate `Surface.IdealTriangulation.IsNormalCurve`: the edges cut every curve
of a normal system into pieces (`Surface.IdealTriangulation.IsCutStructure`), the pieces in a
face are arcs of the model triangle (`Surface.cutArc`), and the vertical bands over these arcs
are the pieces of a stated tangle isotopic to the product of the multicurve with `[-1, 1]`.

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_isNormalParam`: the arcs of the faces of a
  normal curve system, as a `Skein.IsNormalParam`.
* `Surface.IdealTriangulation.IsNormalCurve.exists_isotopicB_plusLift`: the stated tangle of a
  multicurve in normal position is isotopic to a stated tangle which is vertically transverse
  to all the inner edges at once and has a lift to the faces, all of whose ends have the state
  `+`, whose pieces are families of vertical arcs over arcs joining two different sides of the
  model triangle, transversally; the state sum of a piece on a side is the edge number of the
  edge of this side.
-/

open scoped Manifold ContDiff
open Set Skein

universe u v w

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S}

/-- **The arcs of the faces of a normal curve system.**  If every curve of a normal curve
system has a cut structure, the pieces of the curves in the face `f`, read in the model
triangle, are the arcs of a `Skein.IsNormalParam`. -/
theorem IsNormalSystem.exists_isNormalParam (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) {n : ℕ} {γ : Fin n → ℝ → S}
    (hN : lam.IsNormalSystem γ)
    (hcut : ∀ i, ∃ m t f a b y, lam.IsCutStructure (γ i) m t f a b y) :
    ∃ (m : F → ℕ) (α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}), IsNormalParam lam χ γ α := by
  classical
  choose m t fc a b y hc using hcut
  let P : F → Type := fun f => {p : (i : Fin n) × Fin (m i) // fc p.1 (p.2 : ℕ) = f}
  let e : ∀ f, P f ≃ Fin (Fintype.card (P f)) := fun f => Fintype.equivFin _
  refine ⟨fun f => Fintype.card (P f), fun f k =>
    cutArc.{u} (t ((e f).symm k).1.1) (y ((e f).symm k).1.1) (((e f).symm k).1.2 : ℕ), ?_⟩
  refine
    { contMDiff := hN.contMDiff
      periodic := hN.periodic
      mfderiv_ne := hN.mfderiv_ne_zero
      eq_imp := hN.eq_imp
      transverse := fun i s e _ hs => hN.isEdgeTransverse i s e hs
      arc_contMDiffOn := fun f k => (hc _).contMDiffOn_cutArc _
      arc_mfderivWithin_ne := fun f k τ hτ =>
        (hc _).mfderivWithin_cutArc_ne h hχ (hN.contMDiff _) (hN.mfderiv_ne_zero _) _ hτ
      arc_eq_imp := ?_
      arc_mem_boundary_iff := fun f k τ hτ => (hc _).cutArc_mem_boundary_iff _ hτ
      arc_sides := fun f k => ⟨_, _, (hc _).hasNoReturn_iff.1 (hN.hasNoReturn _) _,
        (hc _).cutArc_zero_mem_edgeSet _, (hc _).cutArc_one_mem_edgeSet _⟩
      arc_transverse := fun f k =>
        ⟨(hc _).isTransverseEnd_cutArc_zero _, (hc _).isTransverseEnd_cutArc_one _⟩
      preimage_eq := ?_ }
  · intro f k k' τ hτ τ' hτ' heq
    have key : ∀ p p' : P f, cutArc.{u} (t p.1.1) (y p.1.1) (p.1.2 : ℕ) τ =
        cutArc.{u} (t p'.1.1) (y p'.1.1) (p'.1.2 : ℕ) τ' → p = p' ∧ τ = τ' := by
      rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨i', j'⟩, hp'⟩ heq
      obtain ⟨rfl, hjj, hττ⟩ := IsCutStructure.cutArc_eq_imp hχ hN.eq_imp hc
        (j := (j : ℕ)) (j' := (j' : ℕ)) ⟨by positivity, by exact_mod_cast j.2⟩
        ⟨by positivity, by exact_mod_cast j'.2⟩ (hp.trans hp'.symm) hτ hτ' heq
      obtain rfl : j = j' := Fin.ext (by exact_mod_cast hjj)
      exact ⟨rfl, hττ⟩
    obtain ⟨h1, h2⟩ := key _ _ heq
    exact ⟨(e f).symm.injective h1, h2⟩
  · intro f
    rw [IsCutStructure.preimage_iUnion_range hχ hc f]
    exact ((e f).symm.surjective.iUnion_comp fun p : P f =>
      cutArc.{u} (t p.1.1) (y p.1.1) (p.1.2 : ℕ) '' Icc 0 1).symm

/-- **A multicurve in normal position, lifted to the faces.**  Let `C` be a system of curves in
normal position with the edge numbers `k` on a smooth triangulated surface without boundary,
and `K` the stated tangle whose bands are `C × [-1, 1]`.  Then `K` is isotopic to a stated
tangle `K'` which is vertically transverse to all the inner edges at once and has a lift `K₀`
to the faces every piece of which is a family of vertical arcs with all states `+` over arcs
which join two different sides of the model triangle and leave the boundary transversally, the
state sum of the piece `K₀ f` on the side `i` being the number `k (lam.side f i)`. -/
theorem IsNormalCurve.exists_isotopicB_plusLift [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) {C : Set S} {k : E → ℤ}
    (hC : lam.IsNormalCurve C k) {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.1.1 = C ×ˢ Icc (-1 : ℝ) 1) :
    ∃ (K' : StatedSurfaceTangle (𝓡∂ 2) S)
      (K₀ : F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}) (m : F → ℕ)
      (α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}) (η : ∀ f, Fin (m f) → ℝ → ℝ),
      K.IsotopicB K' ∧
      (K'.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) ∧
      K₀ ∈ IsTriangularDecomposition.lifts χ K' ∧
      (∀ f, IsPlusArcFamily (K₀ f) (α f) (η f) 1) ∧
      (∀ f j, ∃ a b : Fin 3, a ≠ b ∧ α f j 0 ∈ ModelTriangle.triangulation.{u}.edgeSet a ∧
        α f j 1 ∈ ModelTriangle.triangulation.{u}.edgeSet b) ∧
      (∀ f j, ∀ t ∈ ({0, 1} : Set ℝ), IsTransverseEnd (α f j) t) ∧
      ∀ f i, (K₀ f).stateSum (ModelTriangle.triangulation.{u}.edgeSet i) = k (lam.side f i) := by
  obtain ⟨n, γ, hN, rfl, hk⟩ := hC
  obtain ⟨m, α, hα⟩ := hN.exists_isNormalParam h hχ fun i =>
    (hN.isEdgeTransverse i).exists_isCutStructure h (hN.contMDiff i) (hN.periodic i)
      (hN.exists_mem_edgeSet i)
  obtain ⟨K', K₀, η, h1, h2, h3, h4, h5⟩ := hα.exists_isotopicB_plusLift h hχ hK
  refine ⟨K', K₀, m, α, η, h1, h2, h3, h4, hα.arc_sides, ?_, fun f i => ?_⟩
  · rintro f j t (rfl | rfl)
    · exact (hα.arc_transverse f j).1
    · exact (hα.arc_transverse f j).2
  · rw [h5, hk]

end IdealTriangulation

end Surface
