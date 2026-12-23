/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.ClassicalTrace.Components
import Canon.Lemmas.QuantumTrace.Classical.Adapter
import Canon.Lemmas.QuantumTrace.Classical.BandImage
import Canon.Lemmas.QuantumTrace.Classical.Heights
import Canon.Lemmas.QuantumTrace.Classical.ShortPieces
import Canon.Lemmas.QuantumTrace.Classical.SkeinSide
import Canon.Lemmas.QuantumTrace.Classical.VerticalKnot
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Lemmas.Teichmuller.LiftIsotopyFrame
import Canon.Teichmuller.ClassicalTrace

/-!
# The quantum trace at the parameter `1` is the classical trace

Let `K` be a knot with vertical framing over an immersed closed curve `γ` of a triangulated
surface without boundary, and let a hyperbolic structure with shear coordinates `x` be given by a
developing map.  The value of a quantum trace for the parameter `1` on the class of `K`,
evaluated at the positive square roots of the numbers `x e`, is the trace of the canonical lift to
`SL(2, ℝ)` of the holonomy along `γ`.

Both numbers are compared with a third one, the itinerary trace of a curve cut by the edges
(`Teichmuller.itineraryTrace`): the trace of the product of the diagonal matrices of the edges
crossed and of the turn matrices of the pieces of the curve in the faces.  The curve `γ` itself
may cross the edges badly and its pieces may wind, so it is first moved by a diffeomorphism
`φ` of the surface isotopic to the identity to a curve `φ ∘ γ` in short-piece position
(`Surface.IdealTriangulation.exists_diffeomorph_isCutStructure_short`): it crosses the edges
transversally, two consecutive pieces together form a simple arc, and two pieces which meet
have their heights wholly separated.

* The vertical band over `φ ∘ γ` with the heights of `K` is a knot with the class of `K`
  (`Skein.CoarseStatedSkein.exists_isVerticalKnot_comp_eq`); its heights are changed, without
  changing its class, so that it crosses the edges at different heights
  (`Surface.IdealTriangulation.IsCutStructure.exists_heights_isotopicB`), and then the state sum
  of the face trace is the itinerary trace
  (`Skein.IsFaceTrace.shearEval_mk_eq_itineraryTrace`).
* The lift of the holonomy is followed along the isotopy by means of secant directions, the
  moved curve being only continuous
  (`Teichmuller.IsHolonomyLift.exists_secantLift_of_isotopicB`), and the trace of the lift along
  a curve with short pieces is the itinerary trace
  (`Teichmuller.IsShearCoordinates.trace_eq_itineraryTrace_of_secantLift`).

## Main statements

* `Skein.IsQuantumTrace.isClassicalTrace`: every member of a quantum trace family for the
  parameter `1`, for a surface without boundary, is a classical trace.
-/

open scoped Manifold ContDiff MatrixGroups
open MulOpposite UpperHalfPlane Set

universe u v t

namespace Skein

open Teichmuller

/-- **A quantum trace for the parameter `1` is a classical trace.**  Let `Tr` be a quantum trace
family for the parameter `1`, and let `S` be an oriented surface without boundary with a smooth
ideal triangulation `lam`.  Then the homomorphism of the family for `(S, lam)` is a classical
trace in the sense of `Teichmuller.IsClassicalTrace`: for every knot `K` with vertical framing
over an immersed closed curve `γ`, and every hyperbolic structure with shear coordinates `x` on a
component of `S`, given by a developing map on a covering space of the component, the value of
`Tr [K]` at the positive square roots of the numbers `x e` is the trace of the canonical lift to
`SL(2, ℝ)` of the holonomy along `γ`.  Both are the itinerary trace of the image of `γ` under a diffeomorphism isotopic to the
identity which puts it in short-piece position. -/
theorem IsQuantumTrace.isClassicalTrace
    {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced (1 : ℂˣ) lam.side))}
    (hTr : IsQuantumTrace (1 : ℂˣ) Tr)
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F] [Fintype E]
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    Teichmuller.IsClassicalTrace o lam (Tr S o F E lam h) := by
  rintro K X _ π dev γ hK x _ ⟨hpos, C, hC, hπC, hx⟩ ⟨M, hM, rfl⟩
  have hT := hTr.isFaceTrace h
  have := lam.t2Space
  -- the band of the knot
  obtain ⟨η, r, hr, hp, hK1, hK2, hγ, hη, hper, hηper, hreg, hsep0, -⟩ :=
    hK.exists_pos_isTangleParam
  -- short-piece position
  obtain ⟨φ, m, t, f, a, b, y, hφo, hφi, htr, hcut, hinj, hsep⟩ :=
    Surface.IdealTriangulation.exists_diffeomorph_isCutStructure_short h hγ hper hreg
      hη.continuous hηper hsep0
  -- the knot over the moved curve
  obtain ⟨hp', -, hKeq⟩ :=
    CoarseStatedSkein.exists_isVerticalKnot_comp_eq o ℂ ((1 : ℂˣ)⁻¹ ^ 2) φ hφo hφi hp hK1
  have hinj' : ∀ j, Set.InjOn (φ ∘ γ) (Set.Icc (t j) (t (j + 2))) := fun j =>
    φ.injective.comp_injOn (hinj j)
  have hsep' : ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
      (φ ∘ γ) s = (φ ∘ γ) s' → (∃ n : ℤ, s' = s + n) ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u + 2 * r < η u') ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u' + 2 * r < η u) :=
    fun j j' s hs s' hs' e => hsep j j' s hs s' hs' (φ.injective e)
  have hK'1 : (StatedTangle.ofParam hp' fun j : Fin 0 => j.elim0 :
      StatedSurfaceTangle (𝓡∂ 2) S).1.1 = bandSet (fun _ : Fin 1 => verticalBand (φ ∘ γ) η r) := by
    change bandSystemSet _ _ = _
    simp [bandSystemSet, arcBandSet]
  have hK'2 : ∀ l, (StatedTangle.ofParam hp' fun j : Fin 0 => j.elim0 :
      StatedSurfaceTangle (𝓡∂ 2) S).1.2 l = ∅ := by
    intro l
    change bandEnds _ _ l = ∅
    simp [bandEnds]
  -- new heights, different at the crossings of the edges
  obtain ⟨η', hpar', -, -, hcross, hord, hiso, hKt⟩ :=
    hcut.exists_heights_isotopicB htr hr one_pos hp' hsep' hK'1 hK'2
  have hsep'' : ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
      (φ ∘ γ) s = (φ ∘ γ) s' → (∃ n : ℤ, s' = s + n) ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η' u + 2 * 1 < η' u') ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η' u' + 2 * 1 < η' u) := by
    intro j j' s hs s' hs' e
    rcases hsep' j j' s hs s' hs' e with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (hord j j' h1))
    · exact Or.inr (Or.inr fun u hu u' hu' =>
        hord j' j (fun v' hv' v hv => h1 v hv v' hv') u' hu' u hu)
  have hK''1 : (StatedTangle.ofParam hpar' fun j _ => j.elim0 :
      StatedSurfaceTangle (𝓡∂ 2) S).1.1 =
      bandSet (fun _ : Fin 1 => verticalBand (φ ∘ γ) η' 1) := by
    change bandSystemSet _ _ = _
    simp [bandSystemSet, arcBandSet]
  -- the skein side
  have hSK := hT.shearEval_mk_eq_itineraryTrace h hcut one_pos hpar' hcross hsep'' hK''1 hKt
    hpos
  have hiso' : CoarseStatedSkein.mk o ℂ ((1 : ℂˣ)⁻¹ ^ 2)
      (StatedTangle.ofParam hp' fun j : Fin 0 => j.elim0) =
      CoarseStatedSkein.mk o ℂ ((1 : ℂˣ)⁻¹ ^ 2) (StatedTangle.ofParam hpar' fun j _ => j.elim0) :=
    TangleSkein.mk_eq_of_isotopicB o _ ℤˣ ℂ _ hiso
  rw [← hiso', hKeq] at hSK
  -- the development side, on the component of the curve
  obtain ⟨κ', T, ε, hε, hκ', hπ, hT', hne, hlift⟩ := hM.exists_secantLift_of_isotopicB hφi
  have hφγ (s : ℝ) : (φ ∘ γ) s ∈ C := by
    have h := hπC (κ' s)
    rwa [hπ s] at h
  obtain ⟨hf, hcut'⟩ := FurtherNotions.ClassicalTrace.isCutStructure_restrictClopen hC hcut hφγ
  have hDE := hx.trace_eq_itineraryTrace_of_secantLift
    (FurtherNotions.ClassicalTrace.isDevelopment_codRestrict hπC hM.1 hx.1.2.1) hcut' hκ'
    (fun s => Subtype.ext (hπ s)) (fun j _ hs _ hs' e => hinj' j hs hs' (congrArg Subtype.val e))
    hT' hε hne hlift
  rw [hSK, hDE]
  rfl

end Skein
