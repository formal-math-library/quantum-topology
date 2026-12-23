/-
Uniqueness of solutions near vortices along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.ApproximateParity
import Canon.Lemmas.SeibergWitten.VortexLine.ClosedOrbit
import Canon.Lemmas.SeibergWitten.VortexLine.NearbySolution
import Canon.Lemmas.SeibergWitten.VortexLine.ParityDuality
import Canon.Lemmas.SeibergWitten.VortexLine.SolutionGauge
import Canon.Lemmas.SeibergWitten.VortexLine.Solutions

/-!
# Uniqueness of solutions near vortices along closed orbits

For a large perturbation two solutions of the Seiberg-Witten equations that are near the same
vortices along closed orbits, up to a small multiple of the size `ρ` of the spinors, are gauge
transforms of each other. One of them may be taken to be an approximate solution with the first
correction. After a gauge transformation the difference `V` solves `L V = s - Q V` for the extended
Hessian `L` there, a small field `s` and a quadratic form `Q`. The inverse of `L` is only bounded,
so `Q V` is not small compared with `V`; but near the orbits it respects the parity of pairs, and
that is enough.

## Main results

* `SeibergWitten.VortexLine.exists_gaugeField_eq_of_isApproximate`: solutions near an approximate
  solution.
* `SeibergWitten.VortexLine.exists_gaugeField_eq`: **uniqueness**.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.LargeField
open FarTopology.InstantonClosed (FrameFields meanNorm meanNorm_le_mul)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

/-- The quadratic part of the equations near the orbits. -/
theorem quadraticTerm_eq_pairTerm (V : SpinorPair) :
    quadraticTerm (imQ ![-1, 0, 0]) V V = (1 / 2 : ℝ) • pairTerm V V := by
  have h : star (imQ ![-1, 0, 0]) = -imQ ![-1, 0, 0] := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine pair_ext ?_ ?_
  · simp [quadraticTerm_apply, pairTerm_apply, massTerm_apply, star_mul, h, mul_assoc]
  · simp [quadraticTerm_apply, pairTerm_apply, massTerm_apply, ← two_smul ℝ, smul_smul, mul_assoc]

/-- The quadratic part of the equations is bounded by the square of the pair. -/
theorem norm_quadraticTerm_self_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (V : SpinorPair) :
    ‖quadraticTerm (imQ n) V V‖ ≤ ‖V‖ ^ 2 := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 (x := V), quadraticTerm_apply]
  change ‖(-(1 / 2) : ℝ) • (V.snd * imQ n * star V.snd)‖ ^ 2 + ‖V.fst * V.snd * imQ n‖ ^ 2 ≤ _
  rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_imQ hn]
  norm_num
  nlinarith [sq_nonneg (‖V.fst‖ ^ 2), sq_nonneg (‖V.snd‖ ^ 2),
    mul_nonneg (sq_nonneg ‖V.fst‖) (sq_nonneg ‖V.snd‖)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e}
  {κ δ ρ : ℝ} {q α : ι → ℂ → ℂ} {x w w' : MonopoleFloer.Field Y}

/-- Two pairs near the same vortices are close. -/
theorem IsNear.norm_sub_sub_le (h : IsNear T κ q α x δ ρ w) (h' : IsNear T κ q α x δ ρ w') (y : Y) :
    ‖w.1 y - w'.1 y‖ ≤ 4 * δ * ρ ∧ ‖w.2 y - w'.2 y‖ ≤ 4 * δ * ρ := by
  by_cases hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)
  · obtain ⟨h1, h2⟩ := h.norm_vacuum_le y hy
    obtain ⟨h3, h4⟩ := h'.norm_vacuum_le y hy
    have h5 := (norm_nonneg _).trans h1
    have h6 := norm_sub_le_norm_sub_add_norm_sub (w.1 y) (x.1 y) (w'.1 y)
    have h7 := norm_sub_le_norm_sub_add_norm_sub (w.2 y) ((ρ * √(2 * κ)) • x.2 y) (w'.2 y)
    rw [norm_sub_rev (x.1 y)] at h6
    rw [norm_sub_rev ((ρ * √(2 * κ)) • x.2 y)] at h7
    exact ⟨by linarith, by linarith⟩
  · push Not at hy
    obtain ⟨i, p, hp, rfl⟩ := hy
    have hp' : ‖p.2‖ < (T i).radius / 3 :=
      lt_trans (show ‖p.2‖ < _ from hp) (by linarith [(T i).radius_pos])
    have h1 := h.norm_sub_le i p hp'
    have h2 := h'.norm_sub_le i p hp'
    have h3 := norm_sub_le_norm_sub_add_norm_sub (extendedSection (0, w) (T i p))
      (pairValue !₂[ρ * q i (ρ * p.2), ρ * √(2 * κ) * α i (ρ * p.2)] 0)
      (extendedSection (0, w') (T i p))
    rw [norm_sub_rev (pairValue _ _)] at h3
    have h4 : extendedSection (0, w) (T i p) - extendedSection (0, w') (T i p) =
        extendedSection (0, w - w') (T i p) := by
      rw [← Pi.sub_apply, ← map_sub]
      simp
    obtain ⟨h5, h6⟩ := norm_le_extendedSection (0, w - w') (T i p)
    rw [h4] at h3
    have h7 := WithLp.norm_fst_le ℍ[ℝ] (extendedSection (0, w - w') (T i p))
    have h8 := WithLp.norm_snd_le ℍ[ℝ] (extendedSection (0, w - w') (T i p))
    have h9 := (norm_nonneg _).trans h1
    exact ⟨h5.trans (by linarith), h6.trans_le (by linarith)⟩

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] in
/-- The estimates with a larger constant. -/
theorem IsParityOperator.mono {K K' : ℝ} {χ : Y → ℝ} {W : Y → SpinorPair}
    {S : Y → SpinorPair →L[ℝ] SpinorPair} {L : Module.End ℝ (FrameFields he SpinorPair)}
    (hρ : 0 ≤ ρ) (hK : K ≤ K') (h : IsParityOperator K ρ χ W S L) :
    IsParityOperator K' ρ χ W S L where
  __ := h
  abs_frameDeriv_le k y := (h.abs_frameDeriv_le k y).trans hK
  norm_field_le y := ⟨(h.norm_field_le y).1.trans (mul_le_mul_of_nonneg_right hK hρ),
    (h.norm_field_le y).2.trans (mul_le_mul_of_nonneg_right hK hρ)⟩
  norm_sub_le y hy v := (h.norm_sub_le y hy v).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg v))
  le_even Z hZ h0 := (h.le_even Z hZ h0).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  le_off F h0 := (h.le_off F h0).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The difference of two solutions solves a quadratic equation. -/
theorem sliceOperator_sub_eq (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {r : ℝ}
    (hw : IsSmoothField w) (hg : gradient he u (perturbation v b r) w = 0)
    (hg' : gradient he u (perturbation v b r) w' = 0) {V : FrameFields he SpinorPair}
    (hV : ⇑V = extendedSection (0, w' - w)) (y : Y) :
    sliceOperator hn isSmoothMap_zero hw V y =
      extendedSection (orbitAdjoint he u w (w' - w), 0) y -
        quadraticTerm (imQ (direction he u y)) (V y) (V y) := by
  have h1 := extendedSection_gradient_add (v := v) (b := b) hn hw V r y
  rw [hV, LinearEquiv.symm_apply_apply, add_sub_cancel, hg, hg', orbitDirection_zero, add_zero,
    ← quadraticTerm_apply] at h1
  have h2 : extendedSection ((0, 0) : Extended Y) = 0 := map_zero _
  rw [hV, h1, h2, Pi.zero_apply, zero_add, add_sub_cancel_right]

/-- **Solutions near an approximate solution** that is a solution are its gauge transforms. -/
theorem exists_gaugeField_eq_of_isApproximate [Fintype ι] {d : ι → ℕ}
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hη : ∀ i, IsCorrection (T i) κ (q i) (α i) (η i))
    {n : ι → ℕ} (m : ∀ i, Module.Basis (Fin (n i)) ℂ (zeroModes κ (q i) (α i)))
    (hm : ∀ i j, IsDecaying fun _ => m i j)
    (hA : ∀ i, ∃ A N, IsModeFlow (T i) κ (q i) (α i) (η i) (m i) A N)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (x : MonopoleFloer.Field Y) (C : ℝ) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w w' : MonopoleFloer.Field Y,
      IsNear T κ q α x δ ρ w → IsApproximate T κ q α x η C ρ w' →
      gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w = 0 →
      gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w' = 0 →
      ∃ γ ∈ gaugeGroup Y, gaugeField he u γ w = w' := by
  have hη' (i : ι) := (hη i).isDecaying
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    have := direction_sq_add_sq_add_sq he u (hu0 y)
    rw [dotProduct, Fin.sum_univ_three]
    linarith
  obtain ⟨K, ρ₁, hK, h1⟩ := exists_isParityOperator hT hd hκ h hη' m hn hu0 x C
  obtain ⟨c, ρ₂, hc, h2⟩ := exists_norm_le_sliceOperator_of_isModeFlow hT hd hκ h hη m hm hA hn hu0
    x C
  have hK' : 0 ≤ K + c⁻¹ := by positivity
  obtain ⟨B, ε, ρ₃, hε, h3⟩ := exists_norm_le_of_pairTerm hK' he
  obtain ⟨A, ρ₄, hA', h4⟩ := exists_abs_frameCurl_sub_le hn hn1 hv hv1 hb hκ
  obtain ⟨R, ρ₅, hR, -, h5⟩ := IsApproximate.exists_forall (T := T) (κ := κ) (q := q) (α := α) hη' x
    C 1 one_pos
  obtain ⟨δ, ρ₆, hδ, h6⟩ := exists_gaugeField_sub_le hd hn hu0 hA' (one_pos.trans_le hR)
    (by positivity : 0 < √(2 * κ) / 2) hε
  obtain ⟨ρ₇, h7⟩ := exists_isNear_of_isApproximate (T := T) (x := x) h hη' C
    (by positivity : 0 < δ / 4)
  refine ⟨δ / 4, max 0 (max ρ₁ (max ρ₂ (max ρ₃ (max ρ₄ (max ρ₅ (max ρ₆ ρ₇)))))), by positivity,
    fun ρ hρ w w' hw hw' hg hg' => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ0, hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7⟩ := hρ
  have hs := hw.smooth
  have hs' := hw'.smooth
  have h8 (y : Y) : ‖w.1 y - w'.1 y‖ ≤ δ * ρ ∧ ‖w.2 y - w'.2 y‖ ≤ δ * ρ := by
    have := hw.norm_sub_sub_le (h7 ρ hρ7 w' hw') y
    rwa [mul_div_cancel₀ _ four_ne_zero] at this
  refine exists_gaugeField_eq_of_forall hn hu0 hs hs' fun μ hμ => ?_
  set N := |B| * meanNorm e fun _ : Y => (1 : ℝ) with hN
  have hN0 : 0 ≤ N := mul_nonneg (abs_nonneg B) ENNReal.toReal_nonneg
  obtain ⟨l, hl, h9⟩ := h6 ρ hρ6 w w' hs hs' (fun y => ⟨(h4 ρ hρ4 w w' hs hs' hg hg' y).1,
    (h4 ρ hρ4 w' w hs' hs hg' hg y).1, (h4 ρ hρ4 w w' hs hs' hg hg' y).2⟩) (fun y hy => by
      have := ((h5 ρ hρ5 w' hw').2 y hy).1
      linarith) h8 (μ / (N + 1)) (by positivity)
  refine ⟨l, hl, ?_⟩
  set w₂ := gaugeField he u (fun y => exp (I * l y)) w with hw₂
  have hl' : (fun y => exp (I * l y)) ∈ gaugeGroup Y := by
    simpa [mul_comm] using exp_mem_gaugeGroup hl 1
  have hs₂ : IsSmoothField w₂ := isSmoothField_gaugeField hn hl' hs
  have hg₂ : gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w₂ = 0 := by
    rw [hw₂, gradient_gaugeField_of_equivariant hu0 hn hl' hs, hg] <;>
      simp [turnField, perturbation, spinorSMul] <;> rfl
  have hd₂ : IsSmoothField (w₂ - w') := ⟨hs₂.1.sub hs'.1, hs₂.2.sub hs'.2⟩
  have ho : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (orbitAdjoint he u w' (w₂ - w')) :=
    (isSmoothExtended_pairHessian (he := he) hn isSmoothMap_zero hs' (w := (0, _))
      ⟨contMDiff_const, hd₂⟩).1
  set L := sliceOperator (he := he) hn isSmoothMap_zero hs'
  set V : FrameFields he SpinorPair := .mk he _ (contMDiff_extendedSection (w := (0, w₂ - w'))
    ⟨contMDiff_const, hd₂⟩) with hV
  set S : FrameFields he SpinorPair := .mk he _ (contMDiff_extendedSection
    (w := (orbitAdjoint he u w' (w₂ - w'), 0)) ⟨ho, contMDiff_const, contMDiff_const⟩) with hS
  have hq (y : Y) : (S - L V) y = quadraticTerm (imQ (direction he u y)) (V y) (V y) := by
    rw [FrameFields.coe_sub, Pi.sub_apply, sliceOperator_sub_eq hn hs' hg' hg₂ rfl]
    exact sub_sub_cancel _ _
  have h10 := h3 ρ _ _ _ L hρ3 ((h1 ρ hρ1 w' hw').mono hρ0 (by
    linarith [inv_pos.2 hc] : K ≤ K + c⁻¹)) (isSymmetric_sliceOperator hn isSmoothMap_zero hs'
      (isGradientOf_chernSimonsDirac he u hu hu0)) (surjective_sliceOperator hu hu0 hn hs'
        fun F hF => ?_) (fun F => ?_) V S (S - L V) (sub_sub_cancel _ _).symm
          fun y => ⟨(h9 y).1, ?_, fun hy => ?_⟩
  · have h11 : ‖S‖ ≤ μ / (N + 1) * meanNorm e fun _ : Y => (1 : ℝ) := by
      rw [S.norm_eq]
      refine meanNorm_le_mul he continuous_const (by positivity) fun y => ?_
      rw [norm_one, mul_one]
      refine le_trans (le_of_eq ?_) (h9 y).2
      refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
      rw [← real_inner_self_eq_norm_sq, sq_abs]
      refine (inner_extendedSection _ _ y).trans ?_
      simp [sq]
    have h12 := h10.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg S)).trans
      (mul_le_mul_of_nonneg_left h11 (abs_nonneg B)))
    rw [V.norm_eq] at h12
    refine h12.trans ?_
    have h13 : |B| * (μ / (N + 1) * meanNorm e fun _ : Y => (1 : ℝ)) = μ * N / (N + 1) := by
      rw [hN]
      ring
    rw [h13, div_le_iff₀ (by positivity)]
    linarith
  · have h11 := h2 ρ hρ2 w' hw' F
    rw [hF, norm_zero] at h11
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h11 hc)
  · have h11 := (le_inv_mul_iff₀ hc).2 (h2 ρ hρ2 w' hw' F)
    refine h11.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith
  · rw [hq]
    exact norm_quadraticTerm_self_le (hn1 y) _
  · rw [hq]
    obtain ⟨i, p, hp, rfl⟩ := exists_of_mem_tsupport_innerCutoff hd (subset_tsupport _ hy)
    rw [(hT i).direction_eq p (by linarith [(T i).radius_pos]), quadraticTerm_eq_pairTerm]

/-- **Uniqueness.** Two solutions near the same vortices along closed orbits and the same vacuum are
gauge transforms of each other. -/
theorem exists_gaugeField_eq [PreconnectedSpace Y] [Fintype ι] {d : ι → ℕ}
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    {X Z : ι → ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hXZ : ∀ i, IsFormalSolution κ (q i) (α i)
      (T i).period (T i).rotation (T i).shear (X i) (Z i))
    {n : ι → ℕ} (m : ∀ i, Module.Basis (Fin (n i)) ℂ (zeroModes κ (q i) (α i)))
    (hm : ∀ i j, IsDecaying fun _ => m i j)
    (hA : ∀ i, ∃ A N, IsModeFlow (T i) κ (q i) (α i) (Z i 1) (m i) A N)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0) {x : MonopoleFloer.Field Y}
    (hx : IsVacuum he u v (⋃ i, T i '' {p | p.2 = 0}) x)
    (hx' : ∀ i, ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < (T i).radius → x.2 (T i p) =
      ⟨0, 0, ((p.2 / ‖p.2‖) ^ d i).re, -((p.2 / ‖p.2‖) ^ d i).im⟩) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w w' : MonopoleFloer.Field Y,
      IsNear T κ q α x δ ρ w → IsNear T κ q α x δ ρ w' →
      gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w = 0 →
      gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w' = 0 →
      ∃ γ ∈ gaugeGroup Y, gaugeField he u γ w = w' := by
  obtain ⟨C, ρ₀, h1⟩ := exists_gradient_eq_zero hT hd hκ h hXZ m hm hA hu hu0 hn hv hb hb0 hx hx'
  obtain ⟨δ, ρ₁, hδ, h2⟩ := exists_gaugeField_eq_of_isApproximate hT hd hκ h
    (fun i => (hXZ i).isCorrection (h i).isVortex hκ.le) m hm hA hu hu0 hn hv.smooth
    hv.dotProduct_self hb x C
  refine ⟨δ, max ρ₀ ρ₁, hδ, fun ρ hρ w w' hw hw' hg hg' => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨w₀, hw₀, hg₀, -⟩ := h1 ρ hρ.1
  obtain ⟨γ, hγ, h3⟩ := h2 ρ hρ.2 w w₀ hw hw₀ hg hg₀
  obtain ⟨γ', hγ', h4⟩ := h2 ρ hρ.2 w' w₀ hw' hw₀ hg' hg₀
  refine ⟨_, mul_mem_gaugeGroup hγ (inv_mem_gaugeGroup hγ'), ?_⟩
  have h5 (y : Y) : γ' y * (γ' y)⁻¹ = 1 :=
    mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hγ'.2 y]))
  have h6 := gaugeField_gaugeField (he := he) hu0 (inv_mem_gaugeGroup hγ') hγ' w'
  rw [← gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hγ') hγ, h3, ← h4, h6]
  simp only [h5, gaugeField_one]

end SeibergWitten.VortexLine
