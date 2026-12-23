/-
The sides of a smooth ideal triangulation as smooth curves.
-/
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Smooth
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The sides of a smooth ideal triangulation are smooth curves

Each side of a face of a smooth ideal triangulation, run through by the open unit interval, is a
smooth immersed curve.

## Main statement

* `Surface.IdealTriangulation.IsSmooth.exists_sideCurve`
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Surface.IdealTriangulation

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The plane coordinates of the side `k`. -/
private def planeSide (k : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[sideAt k t 1, sideAt k t 2]

private theorem planeToTriangle_planeSide (k : Fin 3) (t : ℝ) :
    planeToTriangle (planeSide k t) = sideAt k t := by
  funext j
  fin_cases j <;> fin_cases k <;>
    simp [planeToTriangle_apply_zero, planeToTriangle_apply_one, planeToTriangle_apply_two,
      planeSide, sideAt]

/-- **A side of a smooth ideal triangulation is a smooth immersed curve.** -/
theorem IsSmooth.exists_sideCurve {T : IdealTriangulation S F E}
    {o : Manifold.Orientation I S} (h : T.IsSmooth I o) (f : F) (k : Fin 3) :
    ∃ γ : ℝ → S,
      (∀ t (ht : t ∈ Ioo (0 : ℝ) 1),
        γ t = T.faceMap f ⟨sideAt k t, sideAt_mem k ht.1 ht.2⟩) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I γ t) := by
  obtain ⟨hdim, hf⟩ := h
  obtain ⟨g, hg, hsm, hb⟩ := hf f
  have hmem : MapsTo (planeSide k) (Ioo 0 1) (planeToTriangle ⁻¹' idealTriangle) :=
    fun t ht => by
      rw [mem_preimage, planeToTriangle_planeSide]
      exact sideAt_mem k ht.1 ht.2
  set B : EuclideanSpace ℝ (Fin 2) := planeSide k 1 - planeSide k 0 with hB
  have haff : planeSide k = fun t => planeSide k 0 + t • B := by
    funext t
    ext j
    fin_cases j <;> fin_cases k <;> simp [hB, planeSide, sideAt] <;> ring
  have hB0 : B ≠ 0 := fun e => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)) e
    fin_cases k <;> simp [hB, planeSide, sideAt] at h0
  have hu : ContDiff ℝ ∞ (planeSide k) := by
    rw [haff]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨g ∘ planeSide k, fun t ht => ?_, hsm.comp hu.contMDiff.contMDiffOn hmem,
    fun t ht => ?_⟩
  · rw [Function.comp_apply, hg _ (hmem ht)]
    exact congrArg _ (Subtype.ext (planeToTriangle_planeSide k t))
  · obtain ⟨b, hb1, -⟩ := hb _ (hmem ht)
    have hd : HasDerivAt (planeSide k) B t := by
      rw [haff]
      simpa using ((hasDerivAt_id t).smul_const B).const_add (planeSide k 0)
    rw [← mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht),
      mfderivWithin_comp t ((hsm _ (hmem ht)).mdifferentiableWithinAt (by simp))
        hd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hmem
        (isOpen_Ioo.uniqueMDiffWithinAt ht),
      mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht), mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    set L := mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
      (planeToTriangle ⁻¹' idealTriangle) (planeSide k t)
    have hL : Function.Injective L := by
      refine (injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 2)) hv => ?_
      have e : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext j; fin_cases j <;> simp
      have h0 : v 0 • b 0 + v 1 • b 1 = 0 := by
        rw [hb1, hb1, ← hv]
        conv_rhs => rw [e]
        exact ((map_add L _ _).trans (congrArg₂ (· + ·) (map_smul L _ _) (map_smul L _ _))).symm
      have hi := Fintype.linearIndependent_iff.1 b.linearIndependent ![v 0, v 1]
        (by simpa [Fin.sum_univ_two] using h0)
      change v = (0 : EuclideanSpace ℝ (Fin 2))
      ext j
      fin_cases j
      · simpa using hi 0
      · simpa using hi 1
    refine (hL.comp ?_)
    refine (injective_iff_map_eq_zero _).2 fun (x : ℝ) hx => ?_
    change x • B = 0 at hx
    exact (smul_eq_zero.1 hx).resolve_right hB0

end Surface.IdealTriangulation

end
