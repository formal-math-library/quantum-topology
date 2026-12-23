import Canon.Other.Proofs.Lemmas.Analysis.SemicircleBump
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SegmentPush
import Canon.Other.Proofs.Lemmas.Manifold.Chart.Move
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Bending a side to just outside a straightened half disc

In coordinates in which an arc of a triangle is a semicircle on its side, the side is bent to just
outside the semicircle by a push along segments, supported in any open set around the half disc.
The coordinates may be those of a parametrisation of part of a 3-manifold.

## Main results

* `Canon.Chartwise.exists_pushed_side`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The first two coordinates as a complex number. -/
private def planeOf (X : E3) : ℂ := ⟨X 0, X 1⟩

private lemma contDiff_planeOf : ContDiff ℝ ∞ planeOf :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)

/-- A diffeomorphism of the plane applied to the first two coordinates. -/
private def bend (F : ℂ → ℂ) (X : E3) : E3 := !₂[(F (planeOf X)).re, (F (planeOf X)).im, X 2]

private lemma contDiff_bend {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (bend F) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp (hF.comp contDiff_planeOf)
  · exact Complex.imCLM.contDiff.comp (hF.comp contDiff_planeOf)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

private lemma bend_bend {F G : ℂ → ℂ} (h : Function.LeftInverse G F) (X : E3) :
    bend G (bend F X) = X := by
  have hp : planeOf (bend F X) = F (planeOf X) := rfl
  refine PiLp.ext fun i => ?_
  fin_cases i
  · show (G (planeOf (bend F X))).re = X 0
    rw [hp, h]; rfl
  · show (G (planeOf (bend F X))).im = X 1
    rw [hp, h]; rfl
  · rfl

/-- The point of the first coordinate plane of space that a complex number gives. -/
def slicePoint (z : ℂ) : E3 := !₂[z.re, z.im, 0]

lemma slicePoint_two (z : ℂ) : slicePoint z 2 = 0 := rfl

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]

/-- A straightened half disc of a parametrised part of a manifold in an open set: a diffeomorphism
of the manifold supported in the set bends its diameter to just outside it. -/
theorem exists_pushed_side (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 N ∞) {F G : ℂ → ℂ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hGF : Function.LeftInverse G F)
    (hFG : Function.RightInverse G F) (hFax : ∀ z : ℂ, z.im = 0 → F z = z)
    (hFim : ∀ z : ℂ, 0 ≤ (F z).im ↔ 0 ≤ z.im) {m c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {U : Set N} (hU : IsOpen U)
    (hmem : ∀ z : ℂ, 0 ≤ z.im → ‖F z - m‖ ≤ c + δ / 2 →
      slicePoint z ∈ ψ.source ∧ ψ (slicePoint z) ∈ U) :
    ∃ (Φ : N ≃ N) (T : Set N), ContMDiff (𝓡 3) (𝓡 3) ∞ Φ ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ Φ.symm ∧ IsClosed T ∧ T ⊆ U ∧ (∀ Y ∉ T, Φ Y = Y) ∧
      ∀ t : ℝ, (|t - m| < c + δ / 4 → ∃ z : ℂ, 0 ≤ z.im ∧ c < ‖F z - m‖ ∧
          ‖F z - m‖ ≤ c + δ / 2 ∧ Φ (ψ (slicePoint t)) = ψ (slicePoint z)) ∧
        (c + δ / 4 ≤ |t - m| → slicePoint t ∈ ψ.source →
          Φ (ψ (slicePoint t)) = ψ (slicePoint t)) := by
  set Θ : E3 → E3 := bend G with hΘdef
  set Θi : E3 → E3 := bend F with hΘidef
  have hΘs : ContDiff ℝ ∞ Θ := contDiff_bend hG
  have hΘis : ContDiff ℝ ∞ Θi := contDiff_bend hF
  have hΘi : ∀ X, Θi (Θ X) = X := fun X => bend_bend hFG X
  have hΘ : ∀ Y, Θ (Θi Y) = Y := fun Y => bend_bend hGF Y
  have hΘplane : ∀ X : E3, X 2 = 0 → Θ X = slicePoint (G (planeOf X)) := fun X hX => by
    simp [Θ, bend, slicePoint, hX]
  obtain ⟨w, hw, hw0, hwfar, hwnear⟩ := exists_bump_over_semicircle hc hδ m
  set V : Set E3 := ψ.source ∩ ψ ⁻¹' U
  have hV : IsOpen V := ψ.toOpenPartialHomeomorph.isOpen_inter_preimage hU
  set D : E3 → E3 := fun X => w (X 0) • EuclideanSpace.single 1 (1 : ℝ)
  have hD : ContDiff ℝ ∞ D :=
    (hw.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul contDiff_const
  have hDconst : ∀ (X : E3) (a : ℝ), D (X + a • D X) = D X := fun X a => by simp [D]
  set axisPt : ℝ → E3 := fun t => EuclideanSpace.single 0 t
  set Q : Set E3 := axisPt '' Icc (m - (c + δ / 4)) (m + (c + δ / 4))
  have hQ : IsCompact Q := isCompact_Icc.image
    ((PiLp.continuous_toLp 2 _).comp (continuous_single (A := fun _ => ℝ) (0 : Fin 3)))
  have hpl : ∀ (t a : ℝ), (axisPt t + a • D (axisPt t)) 2 = 0 ∧
      planeOf (axisPt t + a • D (axisPt t)) = ⟨t, a * w t⟩ := fun t a => by
    constructor
    · simp [axisPt, D]
    · apply Complex.ext <;> simp [axisPt, D, planeOf]
  have hnorm : ∀ t a : ℝ, ‖F (G ⟨t, a⟩) - m‖ ^ 2 = (t - m) ^ 2 + a ^ 2 := fun t a => by
    rw [hFG, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have him : ∀ t a : ℝ, 0 ≤ a → 0 ≤ (G ⟨t, a⟩).im := fun t a ha => by
    rw [← hFim, hFG]; exact ha
  have hseg : ∀ X ∈ Q, ∀ a ∈ Icc (0 : ℝ) 1, X + a • D X ∈ Θ ⁻¹' V := by
    rintro _ ⟨t, ht, rfl⟩ a ha
    obtain ⟨h2, hp2⟩ := hpl t a
    show Θ _ ∈ V
    rw [hΘplane _ h2, hp2]
    refine hmem _ (him t _ (mul_nonneg ha.1 (hw0 t)))
      (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
    rw [hnorm]
    have h1 : (a * w t) ^ 2 ≤ w t ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha.1 ha.2)
    linarith [(hwnear t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1]
  obtain ⟨κ, hκQ, hκfix, Cs, hCs, hCsV, hκout⟩ := AmbientIsotopy.exists_segmentPush hD hDconst
    hQ (hV.preimage hΘs.continuous) hseg
  set k : E3 → E3 := fun Y => Θ (κ.toFun 1 (Θi Y)) with hk
  set k' : E3 → E3 := fun Y => Θ (κ.invFun 1 (Θi Y)) with hk'
  have hks : ContDiff ℝ ∞ k :=
    hΘs.comp ((κ.smooth.comp (contDiff_const.prodMk contDiff_id)).comp hΘis)
  have hks' : ContDiff ℝ ∞ k' :=
    hΘs.comp ((κ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).comp hΘis)
  have hkk : ∀ Y, k' (k Y) = Y := fun Y => by simp [k, k', hΘi, hΘ, κ.left_inv]
  have hkk' : ∀ Y, k (k' Y) = Y := fun Y => by simp [k, k', hΘi, hΘ, κ.right_inv]
  have hkC : ∀ Y ∉ Θ '' Cs, k Y = Y := fun Y hY => by
    show Θ (κ.toFun 1 (Θi Y)) = Y
    rw [hκout _ (fun h => hY ⟨_, h, hΘ Y⟩) 1, hΘ]
  have hkC' : ∀ Y ∉ Θ '' Cs, k' Y = Y := fun Y hY => by
    conv_lhs => rw [← hkC Y hY]
    exact hkk Y
  have hCsrc : Θ '' Cs ⊆ ψ.source := image_subset_iff.2 fun X hX => (hCsV hX).1
  have hmaps : ∀ {A A' : E3 → E3}, (∀ Y, A' (A Y) = Y) → (∀ Y ∉ Θ '' Cs, A' Y = Y) →
      MapsTo A ψ.source ψ.source := fun {A A'} hAA hA' Y hY => by_contra fun h => h (by
    have he := (hA' (A Y) fun hC => h (hCsrc hC)).symm.trans (hAA Y)
    rwa [he])
  have hmove : IsChartMove (𝓡 3) ψ.toPartialEquiv.symm univ ψ.source k k' (Θ '' Cs) :=
  {
    isOpen_source := ψ.open_target
    smooth := ψ.symm.contMDiffOn_toFun
    smooth_symm := ψ.contMDiffOn_toFun
    isOpen := isOpen_univ
    subset_target := subset_rfl
    mem_iff := fun y hy => iff_of_true (mem_univ y) (ψ.toPartialEquiv.symm.map_source hy)
    smoothOn := hks.contDiffOn
    smoothOn_inv := hks'.contDiffOn
    mapsTo := hmaps hkk hkC'
    mapsTo_inv := hmaps hkk' hkC
    left_inv := fun Y _ => hkk Y
    right_inv := fun Y _ => hkk' Y
    isCompact := hCs.image hΘs.continuous
    compact_subset := hCsrc
    eq_self := fun Y _ hY => hkC Y hY }
  let Φ : N ≃ N := ⟨chartMove ψ.toPartialEquiv.symm k, chartMove ψ.toPartialEquiv.symm k',
    fun y => hmove.left_inv_move (mem_univ y), fun y => hmove.symm.left_inv_move (mem_univ y)⟩
  have hΦψ : ∀ Y ∈ ψ.source, Φ (ψ Y) = ψ (k Y) := fun Y hY => by
    show chartMove ψ.toPartialEquiv.symm k (ψ Y) = _
    rw [chartMove_of_mem (show ψ Y ∈ ψ.toPartialEquiv.symm.source from ψ.map_source hY)]
    exact congrArg (fun X => ψ (k X)) (ψ.toPartialEquiv.left_inv hY)
  refine ⟨Φ, ψ '' (Θ '' Cs), contMDiffOn_univ.1 hmove.contMDiffOn_move,
    contMDiffOn_univ.1 hmove.symm.contMDiffOn_move, hmove.isClosed_image,
    image_subset_iff.2 (image_subset_iff.2 fun X hX => (hCsV hX).2),
    fun y hy => hmove.move_eq_self (mem_univ y) hy, fun t => ?_⟩
  have hGt : G (t : ℂ) = (t : ℂ) := by
    conv_lhs => rw [← hFax t (Complex.ofReal_im t), hGF]
  have hax : Θi (slicePoint t) = axisPt t := by
    have h := hpl t 0
    simp only [zero_smul, add_zero, zero_mul] at h
    rw [← hΘi (axisPt t), hΘplane _ h.1, h.2, show (⟨t, 0⟩ : ℂ) = (t : ℂ) from rfl, hGt]
  refine ⟨fun ht => ?_, fun ht hsrc => ?_⟩
  · obtain ⟨hsq, hsq'⟩ := hwnear t ht.le
    obtain ⟨h2, hp2⟩ := hpl t 1
    rw [one_smul] at h2 hp2
    refine ⟨G ⟨t, w t⟩, him t _ (hw0 t),
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [hnorm]; exact hsq'),
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [hnorm]; exact hsq), ?_⟩
    have hsrc : slicePoint t ∈ ψ.source := (hmem t (by simp) (by
      rw [hFax t (Complex.ofReal_im t), ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      linarith)).1
    rw [hΦψ _ hsrc]
    congr 1
    show Θ (κ.toFun 1 (Θi _)) = _
    rw [hax, hκQ _ ⟨t, ⟨by linarith [abs_lt.1 ht |>.1], by linarith [abs_lt.1 ht |>.2]⟩, rfl⟩,
      hΘplane _ h2, hp2, one_mul]
  · rw [hΦψ _ hsrc]
    congr 1
    show Θ (κ.toFun 1 (Θi _)) = _
    rw [hax, hκfix _ (by simp [D, axisPt, hwfar t ht]) 1, ← hax, hΘ]

end Canon.Chartwise

end
