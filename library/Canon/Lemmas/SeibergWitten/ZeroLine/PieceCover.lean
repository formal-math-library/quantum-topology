/-
Pieces of different size near a zero of the perturbation.
-/
import Canon.Lemmas.Analysis.ScaleCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse
import Canon.Lemmas.SeibergWitten.VortexSurface.WeightedEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.Pieces
import Canon.Lemmas.SeibergWitten.ZeroLine.RegionEstimate

/-!
# Pieces near a zero of the perturbation

Near a zero of the perturbation we cut a function into pieces on which the size of the perturbation
is constant up to a factor. The linearised equations bound the square means on all pieces together,
each divided by the size of the piece.

## Main results

* `SeibergWitten.ZeroLine.exists_zeroPieces`: the pieces.
* `SeibergWitten.ZeroLine.exists_sum_meanOn_sq_le`: the square means.
-/

open Complex Function Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The part `β` of the spinor is at least the inverse of the size of the perturbation. -/
private theorem exists_norm_le_fieldSize_mul {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → ∀ z,
      ‖m‖ ≤ C * fieldSize c m z * ‖betaSection m g z‖ := by
  set t : ℝ := (2 / κ) ^ (1 / 3 : ℝ) with ht
  have ht0 : 0 < t := by positivity
  refine ⟨4 * (1 + κ) * (1 + t), by positivity, fun {c m g} hm h z => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  set l : ℝ := |c| + t * ‖m‖ ^ (2 / 3 : ℝ) with hl
  have hl0 : 0 < l := by positivity
  have h1 : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3 := by
    have h2 : (t * ‖m‖ ^ (2 / 3 : ℝ)) ^ 3 = 2 / κ * ‖m‖ ^ 2 := by
      rw [mul_pow, ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg m)]
      norm_num
    have h3 : (t * ‖m‖ ^ (2 / 3 : ℝ)) ^ 3 ≤ l ^ 3 :=
      pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (abs_nonneg c)) 3
    rw [h2, div_mul_eq_mul_div, div_le_iff₀ hκ] at h3
    linarith
  have h2 := h.exp_le hκ hm hl0 (le_add_of_nonneg_right (by positivity)) h1 z
  have hG := hl0.trans_le (le_growth l m z)
  have h3 : Real.exp (2 * g z) ≤ 16 * κ * growth l m z ^ 2 := by
    refine h2.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_right (sq_nonneg ‖z‖))).trans ?_)
    rw [div_inv_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (le_growth l m z) (show 0 ≤ 16 * κ * growth l m z by
      positivity)]
  have h4 : growth l m z ≤ (1 + t) * fieldSize c m z := by
    have h5 : growth l m z ≤ l + ‖m‖ * ‖z‖ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : 0 ≤ l * (‖m‖ * ‖z‖) := by positivity
      linarith
    have h6 : 0 ≤ t * (|c| + ‖m‖ * ‖z‖) := by positivity
    have h7 : 0 ≤ ‖m‖ ^ (2 / 3 : ℝ) := by positivity
    rw [fieldSize]
    linarith
  refine (abs_le_of_sq_le_sq' ?_ (by unfold fieldSize; positivity)).2
  have h5 : Real.exp (2 * g z) ≤ (4 * (1 + κ) * (1 + t) * fieldSize c m z) ^ 2 := by
    refine h3.trans ?_
    have h6 : κ ≤ (1 + κ) ^ 2 := by nlinarith
    have h7 := mul_le_mul h6 (pow_le_pow_left₀ hG.le h4 2) (by positivity) (by positivity)
    linarith
  rw [mul_pow _ ‖betaSection m g z‖, (norm_sections_sq m g z).2, ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)

/-- The size of the perturbation as a smooth function with bounded derivatives. -/
private theorem exists_contDiff_fieldSize {μ : ℂ} {c : ℝ → ℝ} (hμ : μ ≠ 0) (hc : ContDiff ℝ ∞ c)
    (hcμ : ∀ t, |deriv c t| ≤ ‖μ‖) : ∃ a : ℝ × ℂ → ℝ, ContDiff ℝ ∞ a ∧
      ∀ p, 0 < a p ∧ ‖fderiv ℝ a p‖ ≤ 2 ∧ ‖μ‖ * a p ≤ fieldSize (c p.1) μ p.2 ∧
        fieldSize (c p.1) μ p.2 ≤ 3 * (‖μ‖ * a p) := by
  have hμ0 := norm_pos_iff.2 hμ
  set r : ℝ := ‖μ‖ ^ (-(1 / 3) : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hμr : ‖μ‖ ^ (2 / 3 : ℝ) = ‖μ‖ * r := by
    rw [hr, ← Real.rpow_one_add' hμ0.le (by norm_num)]
    norm_num
  set b : ℝ × ℂ → ℝ := fun p => (c p.1 / ‖μ‖) ^ 2 + ‖p.2‖ ^ 2 + r ^ 2 with hb
  have hb0 (p : ℝ × ℂ) : 0 < b p := by positivity
  have hbs : ContDiff ℝ ∞ b := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => c p.1 := hc.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖p.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
    exact (((h1.div_const _).pow 2).add h2).add contDiff_const
  have hc1 (p : ℝ × ℂ) : |c p.1 / ‖μ‖| ≤ √(b p) := Real.abs_le_sqrt (by
    linarith [sq_nonneg ‖p.2‖, sq_nonneg r])
  have hc2 (p : ℝ × ℂ) : ‖p.2‖ ≤ √(b p) := Real.le_sqrt_of_sq_le (by
    linarith [sq_nonneg (c p.1 / ‖μ‖), sq_nonneg r])
  have hc3 (p : ℝ × ℂ) : |c p.1| = ‖μ‖ * |c p.1 / ‖μ‖| := by
    rw [abs_div, abs_norm, mul_div_cancel₀ _ hμ0.ne']
  refine ⟨fun p => √(b p), hbs.sqrt fun p => (hb0 p).ne', fun p => ⟨Real.sqrt_pos.2 (hb0 p), ?_, ?_,
    ?_⟩⟩
  · have h1 : HasFDerivAt (fun p : ℝ × ℂ => c p.1 / ‖μ‖)
        ((deriv c p.1 / ‖μ‖) • ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
      ((hc.differentiable (by simp) p.1).hasDerivAt.div_const ‖μ‖).comp_hasFDerivAt p
        hasFDerivAt_fst
    have h2 : HasFDerivAt b _ p :=
      ((h1.pow 2).add (hasFDerivAt_snd (p := p)).norm_sq).add_const (r ^ 2)
    have h3 : |deriv c p.1 / ‖μ‖| ≤ 1 := by
      rw [abs_div, abs_norm, div_le_one hμ0]
      exact hcμ _
    have h4 := Real.sqrt_pos.2 (hb0 p)
    rw [(h2.sqrt (hb0 p).ne').fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun q => ?_
    have h5 : |c p.1 / ‖μ‖ * (deriv c p.1 / ‖μ‖ * q.1)| ≤ √(b p) * ‖q‖ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hc1 p) ((mul_le_of_le_one_left (abs_nonneg _) h3).trans (norm_fst_le q))
        (by positivity) h4.le
    have h6 : |⟪p.2, q.2⟫| ≤ √(b p) * ‖q‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hc2 p) (norm_snd_le q) (norm_nonneg _) h4.le)
    refine (congrArg norm (?_ : _ = (√(b p))⁻¹ * (c p.1 / ‖μ‖ * (deriv c p.1 / ‖μ‖ * q.1) +
      ⟪p.2, q.2⟫))).trans_le ?_
    · simp
      ring
    · rw [norm_mul, norm_inv, Real.norm_of_nonneg h4.le, inv_mul_le_iff₀ h4]
      exact (abs_add_le _ _).trans (by linarith)
  · rw [fieldSize, hμr, hc3, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hμ0.le
    have h1 : 0 ≤ |c p.1 / ‖μ‖| * ‖p.2‖ := by positivity
    have h2 : 0 ≤ |c p.1 / ‖μ‖| * r := by positivity
    have h3 : 0 ≤ ‖p.2‖ * r := by positivity
    have h4 := sq_abs (c p.1 / ‖μ‖)
    simp only [hb]
    linarith
  · have h1 : r ≤ √(b p) := Real.le_sqrt_of_sq_le (by
      linarith [sq_nonneg (c p.1 / ‖μ‖), sq_nonneg ‖p.2‖])
    rw [fieldSize, hμr, hc3, ← mul_add, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hc1 p, hc2 p]) hμ0.le

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

section CutOff

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {η : Y → ℝ} {H : ℝ × ℂ → ℝ}
  (hf : IsFlatRegion e v m D f) (hi : InjOn f D) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η)
  (hηD : tsupport η ⊆ f '' D) (hH : ContDiff ℝ ∞ H)

include he hf hi hηD

include hη hH in
/-- The product of a cut-off function and a function of the coordinates is smooth. -/
private theorem contMDiff_mul_invFunOn :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => η y * H (invFunOn f D y) := by
  refine contMDiff_of_tsupport fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := hηD (tsupport_mul_subset_left hy)
  exact (hη _).mul (ContDiffAt.comp_contMDiffAt hH.contDiffAt (hf.contMDiffAt_invFunOn he hi hp))

/-- The support of such a product. -/
private theorem mem_tsupport_mul_invFunOn {y : Y}
    (h : y ∈ tsupport fun y => η y * H (invFunOn f D y)) :
    y ∈ tsupport η ∧ invFunOn f D y ∈ tsupport H := by
  refine closure_minimal (t := tsupport η ∩ invFunOn f D ⁻¹' tsupport H)
    (fun y hy => ⟨subset_tsupport _ (left_ne_zero_of_mul hy),
      subset_tsupport H (right_ne_zero_of_mul hy)⟩) (ContinuousOn.preimage_isClosed_of_isClosed
        (fun y hy => ?_) (isClosed_tsupport η) (isClosed_tsupport H)) h
  obtain ⟨p, hp, rfl⟩ := hηD hy
  exact (hf.contMDiffAt_invFunOn he hi hp).continuousAt.continuousWithinAt

include hη hH in
/-- The derivative of such a product. -/
private theorem abs_frameDeriv_mul_invFunOn_le {a b : ℝ} (hη1 : ∀ y k, |η y| ≤ 1 ∧
    |frameDeriv e k η y| ≤ a) (hH1 : ∀ p, |H p| ≤ 1 ∧ ‖fderiv ℝ H p‖ ≤ b) (y : Y) (k : Fin 3) :
    |frameDeriv e k (fun y => η y * H (invFunOn f D y)) y| ≤ a + b := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hη1 y k).2
  have hb : 0 ≤ b := (norm_nonneg _).trans (hH1 0).2
  by_cases hy : y ∈ tsupport η
  · obtain ⟨p, hp, rfl⟩ := hηD hy
    have h1 := contMDiff_mul_invFunOn he hf hi hη hηD hH
    have h2 := (hη1 (f p) k).2
    have h3 : (fun p => η (f p) * H (invFunOn f D (f p))) =ᶠ[𝓝 p] fun p => η (f p) * H p := by
      filter_upwards [hf.isOpen.mem_nhds hp] with q hq
      rw [hi.leftInvOn_invFunOn hq]
    have h4 : DifferentiableAt ℝ (fun p => η (f p)) p :=
      (((hη (f p)).comp p (hf.contMDiffAt hp)).mdifferentiableAt (by simp)).differentiableAt
    have h5 : HasFDerivAt (fun p => η (f p) * H p) _ p :=
      h4.hasFDerivAt.mul (hH.differentiable (by simp) p).hasFDerivAt
    rw [hf.frameDeriv_apply hp ((hη (f p)).mdifferentiableAt (by simp))] at h2
    rw [hf.frameDeriv_apply hp ((h1 (f p)).mdifferentiableAt (by simp)), h3.fderiv_eq, h5.fderiv]
    set w : ℝ × ℂ := (v k, ⟨m k, (v ⨯₃ m) k⟩) with hw
    have h6 : ‖w‖ ≤ 1 := by
      have h7 := hf.sum_mul_eq k k
      rw [if_pos rfl] at h7
      refine max_le (abs_le_one_iff_mul_self_le_one.2 ?_) (abs_le_of_sq_le_sq' ?_ zero_le_one).2
      · nlinarith
      · rw [Complex.sq_norm, Complex.normSq_mk]
        nlinarith
    have h7 := ((fderiv ℝ H p).le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) h6)
    change |η (f p) * fderiv ℝ H p w + H p * fderiv ℝ (fun p => η (f p)) p w| ≤ a + b
    rw [add_comm a]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hη1 _ k).1).trans (h7.trans (hH1 p).2)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hH1 p).1).trans h2
  · have h1 : (fun y => η y * H (invFunOn f D y)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    rw [frameDeriv, h1.mfderiv_eq, mfderiv_const]
    exact abs_zero.trans_le (add_nonneg ha hb)

variable {μ : ℂ} {c : ℝ → ℝ} {K K' M l : ℝ} {Λ : ℝ → Y → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] he hf hi hηD in
/-- Pieces with a larger constant. -/
theorem IsZeroPiece.mono {ξ : ℝ → Y → ℝ} (h : IsZeroPiece e D f μ c K l ξ Λ) (hμ : μ ≠ 0)
    (hl : 0 < l) (hK : K ≤ K') : IsZeroPiece e D f μ c K' l ξ Λ := by
  obtain ⟨s, hs⟩ := h.exists_near
  refine ⟨h.contMDiff, fun t y j => ⟨(h.abs_le t y j).1, (h.abs_le t y j).2.trans hK⟩, h.subset,
    s, fun t p hp hp' => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs t p hp hp'
  have h6 : 0 < √(fieldSize (c p.1) μ p.2) := by
    have := norm_pos_iff.2 hμ
    unfold fieldSize
    positivity
  have h7 : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) hl
  have h8 : 0 < Λ t (f p) := pos_of_mul_pos_right (h6.trans_le h5) h7
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr), h4.trans (by gcongr),
    h5.trans (by gcongr)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] he hf hi hηD in
/-- The support of a function that does not depend on the time. -/
theorem tsupport_comp_snd :
    tsupport (fun q : ℝ × Y => η q.2) = Prod.snd ⁻¹' tsupport η :=
  (isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd (support η)).symm

omit hηD in
/-- A smaller piece. -/
private theorem IsZeroPiece.mul_invFunOn (h : IsZeroPiece e D f μ c K 1 (fun _ => η) Λ)
    (hμ : μ ≠ 0) (hH : ContDiff ℝ ∞ H) (hl : 0 < l) (hl1 : l ≤ 1)
    (hH1 : ∀ p, |H p| ≤ 1 ∧ l * ‖fderiv ℝ H p‖ ≤ M) {s : ℝ}
    (hs : ∀ p ∈ tsupport H, |p.1 - s| ≤ K' * l ∧ fieldSize (c p.1) μ p.2 ≤ K' * (‖μ‖ * l))
    (hK : 0 ≤ K) (hKM : K + M ≤ K') :
    IsZeroPiece e D f μ c K' l (fun _ y => η y * H (invFunOn f D y)) Λ := by
  have hμ0 := norm_pos_iff.2 hμ
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η :=
    h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id (f := fun _ : Y => (0 : ℝ)))
  have hηD : tsupport η ⊆ f '' D := fun y hy =>
    h.subset (tsupport_comp_snd.symm.subset (show (0, y) ∈ Prod.snd ⁻¹' tsupport η from hy))
  have hM : 0 ≤ M := (mul_nonneg hl.le (norm_nonneg _)).trans (hH1 0).2
  refine ⟨(contMDiff_mul_invFunOn he hf hi hη hηD hH).comp contMDiff_snd, fun t y j => ⟨?_, ?_⟩,
    fun q hq => hηD (mem_tsupport_mul_invFunOn he hf hi hηD (tsupport_comp_snd.subset hq)).1, s,
      fun t p hp hp' => ?_⟩
  · rw [abs_mul]
    exact mul_le_one₀ (h.abs_le t y 0).1 (abs_nonneg _) (hH1 _).1
  · refine Fin.cases ?_ (fun k => ?_) j
    · rw [pathDeriv_unit_zero, deriv_const, abs_zero, mul_zero]
      exact (add_nonneg hK hM).trans hKM
    · rw [pathDeriv_unit_succ, ← le_div_iff₀' hl]
      refine (abs_frameDeriv_mul_invFunOn_le he hf hi hη hηD hH (a := K) (b := M / l)
        (fun y k => ⟨(h.abs_le t y 0).1, ?_⟩)
        (fun p => ⟨(hH1 p).1, (le_div_iff₀' hl).2 (hH1 p).2⟩) y k).trans ?_
      · have h1 := (h.abs_le t y k.succ).2
        rwa [pathDeriv_unit_succ, one_mul] at h1
      · rw [le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
        exact (add_le_add_left (mul_le_of_le_one_right hK hl1) _).trans hKM
  · obtain ⟨s', hs'⟩ := h.exists_near
    obtain ⟨h1, h2⟩ := mem_tsupport_mul_invFunOn he hf hi hηD (tsupport_comp_snd.subset hp')
    rw [hi.leftInvOn_invFunOn hp] at h2
    obtain ⟨-, -, -, h3, h4⟩ := hs' t p hp (tsupport_comp_snd.symm.subset h1)
    obtain ⟨h5, h6⟩ := hs p h2
    have h7 : 0 < ‖μ‖ ^ (2 / 3 : ℝ) := by positivity
    have h8 : 0 < √(fieldSize (c p.1) μ p.2) := by
      unfold fieldSize
      positivity
    have h9 : 0 < Λ t (f p) := pos_of_mul_pos_right (h8.trans_le h4) hK
    have h10 : K ≤ K' := (le_add_of_nonneg_right hM).trans hKM
    refine ⟨h5, ?_, ?_, h3.trans (by gcongr), h4.trans (by gcongr)⟩
    · refine le_of_mul_le_mul_left ?_ hμ0
      rw [fieldSize] at h6
      linarith [abs_nonneg (c p.1)]
    · rw [fieldSize] at h6
      linarith [mul_nonneg hμ0.le (norm_nonneg p.2)]

end CutOff

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

include he in
/-- **Pieces near a zero.** Each of them is near the ray of vortices, where `c` is positive and at
least a multiple of the size of the piece, or it is off this ray. -/
theorem exists_zeroPieces {K : ℝ} (hK : 1 ≤ K) (N : ℕ) : ∃ K' : ℝ, 18 * K ^ 2 ≤ K' ∧
    ∀ {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {η : Y → ℝ}
      {Λ : ℝ → Y → ℝ}, IsFlatRegion e v m D f → InjOn f D → ContDiff ℝ ∞ c →
      (∀ t, |deriv c t| ≤ ‖μ‖) → 1 ≤ K * ‖μ‖ → IsZeroPiece e D f μ c K 1 (fun _ => η) Λ →
      (∀ p ∈ D, f p ∈ tsupport η → ‖μ‖ * |p.1| ^ N ≤ K * |c p.1|) →
      ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → Y → ℝ) (l : ι → ℝ),
        (∀ y, ∑ i, ξ i y ^ 2 = η y ^ 2) ∧ ∑ i, l i ≤ K' ∧
        (∀ y, {i | y ∈ tsupport (ξ i)}.ncard ≤ 18) ∧ ∀ i, 0 < l i ∧ l i ≤ 1 ∧
          IsZeroPiece e D f μ c K' (l i) (fun _ => ξ i) Λ ∧ tsupport (ξ i) ⊆ tsupport η ∧
          (∀ p ∈ D, f p ∈ tsupport (ξ i) → ‖μ‖ * l i ≤ fieldSize (c p.1) μ p.2 ∧
            fieldSize (c p.1) μ p.2 ≤ K' * (‖μ‖ * l i)) ∧
          ((∀ p ∈ D, f p ∈ tsupport (ξ i) → ‖μ‖ * l i ≤ 3 * c p.1) ∨
            ∀ p ∈ D, f p ∈ tsupport (ξ i) → c p.1 ≤ ‖μ‖ * ‖p.2‖ + ‖μ‖ ^ (2 / 3 : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_scaleCutoff (E := ℝ × ℂ) (N := max N 1) (by omega) (18 * K ^ 3)
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  refine ⟨18 * K ^ 2 + |M|, le_add_of_nonneg_right (abs_nonneg M),
    fun {v m D f μ c η Λ} hf hi hc hcμ hμK hη hN => ?_⟩
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hμ0 : 0 < ‖μ‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hμK) hK0.le
  obtain ⟨a, ha, haμ⟩ := exists_contDiff_fieldSize (norm_pos_iff.1 hμ0) hc hcμ
  obtain ⟨s, hs⟩ := hη.exists_near
  have hηD : tsupport η ⊆ f '' D := fun y hy =>
    hη.subset (tsupport_comp_snd.symm.subset (show (0, y) ∈ Prod.snd ⁻¹' tsupport η from hy))
  have h1 (p : ℝ × ℂ) : ‖fderiv ℝ (fun p => (6 * K)⁻¹ * a p) p‖ ≤ 1 ∧
      ‖fderiv ℝ (Prod.fst : ℝ × ℂ → ℝ) p‖ ≤ 1 ∧
        ‖fderiv ℝ (fun p : ℝ × ℂ => (6 * K * ‖μ‖)⁻¹ * c p.1) p‖ ≤ 1 := by
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => c p.1) (deriv c p.1 • .fst ℝ ℝ ℂ) p :=
      (hc.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
    have h3 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℂ
    refine ⟨?_, by rwa [fderiv_fst], ?_⟩
    · rw [((ha.differentiable (by simp) p).hasFDerivAt.const_mul _).fderiv, norm_smul, norm_inv,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith [(haμ p).2.1]
    · rw [(h2.const_mul _).fderiv, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity), norm_smul]
      refine (mul_le_mul (hcμ p.1) h3 (norm_nonneg _) hμ0.le).trans ?_
      nlinarith
  have h2 (p : ℝ × ℂ) (hp : p ∈ {p | p ∈ D ∧ f p ∈ tsupport η}) :
      ‖μ‖ ^ (2 / 3 : ℝ) / (18 * K * ‖μ‖) ≤ (6 * K)⁻¹ * a p ∧ 2 * ((6 * K)⁻¹ * a p) ≤ 1 ∧
        |p.1 - if N = 0 then s else 0| ^ (max N 1) ≤ 18 * K ^ 3 * ((6 * K)⁻¹ * a p) := by
    obtain ⟨h3, h4, h5, -⟩ := hs 0 p hp.1 (tsupport_comp_snd.symm.subset hp.2)
    obtain ⟨h6, -, h7, h8⟩ := haμ p
    have h9 := hN p hp.1 hp.2
    have h10 : 0 < ‖μ‖ ^ (2 / 3 : ℝ) := by positivity
    have h11 : ‖μ‖ ^ (2 / 3 : ℝ) ≤ K * ‖μ‖ := by
      refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ0.le]
      norm_num
      refine (le_mul_of_one_le_right (sq_nonneg ‖μ‖) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hK (n := 2)) hμK)).trans_eq (by ring)
    rw [fieldSize] at h7 h8
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      refine le_trans ?_ (h8.trans_eq (by field_simp; norm_num))
      exact le_add_of_nonneg_left (by positivity)
    · rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ hμ0
      linarith [mul_le_mul_of_nonneg_left h4 hμ0.le]
    · have h12 : 18 * K ^ 3 * ((6 * K)⁻¹ * a p) = K * (3 * K * a p) := by
        field_simp
        norm_num
      have h13 : K * |c p.1| ≤ ‖μ‖ * (3 * K * a p) := by
        refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans
          ((le_add_of_nonneg_right h10.le).trans h8)) hK0.le).trans_eq (by ring)
      have h14 := le_of_mul_le_mul_left (h9.trans h13) hμ0
      have h15 : 0 ≤ 3 * K * a p := by positivity
      rw [h12]
      rcases N.eq_zero_or_pos with rfl | hN0
      · rw [if_pos rfl, max_eq_right zero_le_one, pow_one]
        exact h3.trans (mul_le_mul_of_nonneg_left ((pow_zero _).symm.trans_le h14) hK0.le)
      · rw [if_neg hN0.ne', max_eq_left hN0, sub_zero]
        exact h14.trans (le_mul_of_one_le_left h15 hK)
  obtain ⟨ι, hι, h, l, h3, h4, h5, h6⟩ := hM (k := fun p => (6 * K * ‖μ‖)⁻¹ * c p.1)
    (contDiff_const.mul ha) contDiff_fst (contDiff_const.mul (hc.comp contDiff_fst)) h1
      (by positivity) h2
  refine ⟨ι, hι, fun i y => η y * h i (invFunOn f D y), l, fun y => ?_, h4.trans ?_, fun y => ?_,
    fun i => ?_⟩
  · by_cases hy : y ∈ tsupport η
    · obtain ⟨p, hp, rfl⟩ := hηD hy
      simp only [mul_pow, ← Finset.mul_sum, hi.leftInvOn_invFunOn hp, h3 p ⟨hp, hy⟩, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · linarith [le_abs_self M]
  · exact (ncard_le_ncard (t := {i | invFunOn f D y ∈ tsupport (h i)})
      fun i h => (mem_tsupport_mul_invFunOn he hf hi hηD h).2).trans (h5 _)
  · obtain ⟨h7, h8, h9, h10, ⟨s₀, h11⟩, h12⟩ := h6 i
    have hsupp {p : ℝ × ℂ} (hp : p ∈ D)
        (hp' : f p ∈ tsupport fun y => η y * h i (invFunOn f D y)) : p ∈ tsupport (h i) := by
      have h13 := (mem_tsupport_mul_invFunOn he hf hi hηD hp').2
      rwa [hi.leftInvOn_invFunOn hp] at h13
    have h13 (p : ℝ × ℂ) (hp : p ∈ tsupport (h i)) : ‖μ‖ * l i ≤ fieldSize (c p.1) μ p.2 ∧
        fieldSize (c p.1) μ p.2 ≤ (18 * K ^ 2 + |M|) * (‖μ‖ * l i) := by
      obtain ⟨h13, h14, -⟩ := h11 p hp
      rw [inv_mul_le_iff₀ (by positivity)] at h14
      rw [mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h13
      constructor
      · refine (mul_le_mul_of_nonneg_left ?_ hμ0.le).trans (haμ p).2.2.1
        linarith [mul_le_mul_of_nonneg_left hK h7.le]
      · have h15 := mul_le_mul_of_nonneg_left h14 hμ0.le
        have h16 := mul_le_mul_of_nonneg_right hK2 (mul_pos hμ0 h7).le
        have h17 := mul_nonneg (abs_nonneg M) (mul_pos hμ0 h7).le
        refine (haμ p).2.2.2.trans ?_
        linarith
    refine ⟨h7, h8, hη.mul_invFunOn he hf hi (norm_pos_iff.1 hμ0) h9 h7 h8 h10 (s := s₀)
      (fun p hp => ⟨?_, (h13 p hp).2⟩) hK0.le (by linarith [le_abs_self M]), fun y hy =>
        (mem_tsupport_mul_invFunOn he hf hi hηD hy).1, fun p hp hp' => h13 p (hsupp hp hp'), ?_⟩
    · refine (h11 p hp).2.2.trans (le_mul_of_one_le_left h7.le ?_)
      linarith [abs_nonneg M]
    · refine h12.imp (fun h13 p hp hp' => ?_) fun h13 p hp hp' => ?_
      · have h14 := h13 p (hsupp hp hp')
        rw [mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h14
        have h15 := mul_le_mul_of_nonneg_left hK (mul_pos hμ0 h7).le
        linarith [mul_pos hμ0 h7]
      · have h14 := h13 p (hsupp hp hp')
        obtain ⟨h15, -⟩ := h11 p (hsupp hp hp')
        rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)] at h14
        rw [mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h15
        have h16 := mul_le_mul_of_nonneg_left h15 hμ0.le
        have h17 := (haμ p).2.2.1
        rw [fieldSize] at h17
        have h18 : 0 ≤ ‖μ‖ * ‖p.2‖ + ‖μ‖ ^ (2 / 3 : ℝ) := by positivity
        rcases abs_cases (c p.1) with h19 | h19 <;> linarith

variable {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Fields at a larger distance from the solutions on the planes. -/
theorem IsNearSlices.mono {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}
    {κ ε ε' : ℝ} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsNearSlices he u v m n w D f κ ε μ c g A φ) (hε : ε ≤ ε') :
    IsNearSlices he u v m n w D f κ ε' μ c g A φ :=
  ⟨h.isFlatRegion, h.injOn, h.isFlatFrame, h.direction_eq, h.rate_ne_zero, h.contDiff,
    fun t => (h.abs_deriv_le t).trans (by gcongr), h.isPotential, fun t p hp =>
      (h.exists_pair t p hp).imp fun x => Exists.imp fun y => And.imp_right <| And.imp
        (fun h => h.trans (by gcongr)) fun h => h.trans (by gcongr)⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Square means on sets that do not meet often. -/
private theorem sum_meanOn_sq_le {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [Fintype ι] {T : ι → Set (ℝ × Y)} {l : ι → ℝ} {V : ℝ → Y → E} {W : ℝ → Y → F} {n : ℕ}
    (hT : ∀ i, MeasurableSet (T i)) (hl : ∀ i, 0 < l i)
    (hW : Integrable (fun q : ℝ × Y => ‖W q.1 q.2‖ ^ 2) (volume.prod (frameVolume e)))
    (hVW : ∀ i, ∀ q ∈ T i, ‖V q.1 q.2‖ ≤ l i * ‖W q.1 q.2‖)
    (hn : ∀ q, {i | q ∈ T i}.ncard ≤ n) :
    ∑ i, (meanOn e (T i) V / l i) ^ 2 ≤ n * pathMean e W ^ 2 := by
  classical
  have h1 (i : ι) : (meanOn e (T i) V / l i) ^ 2 ≤
      ∫ q, (T i).indicator (fun q => ‖W q.1 q.2‖ ^ 2) q ∂(volume.prod (frameVolume e)) := by
    rw [div_pow, div_le_iff₀ (by have := hl i; positivity), meanOn,
      Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _), integral_indicator (hT i), mul_comm,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun q => sq_nonneg _) (hW.integrableOn.const_mul _)
      ((ae_restrict_iff' (hT i)).2 (.of_forall fun q hq => ?_))
    exact (pow_le_pow_left₀ (norm_nonneg _) (hVW i q hq) 2).trans_eq (mul_pow _ _ 2)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← integral_finsetSum _ fun i _ => hW.indicator (hT i), pathMean,
    Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun q => Finset.sum_nonneg fun i _ =>
    indicator_nonneg (fun _ _ => sq_nonneg _) _) (hW.const_mul _) (.of_forall fun q => ?_)
  simp only [indicator_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (sq_nonneg _)
  rw [← ncard_coe_finset]
  simpa using hn q

/-- The square means on all pieces together are bounded by the linearised equations. -/
theorem exists_sum_meanOn_sq_le [T2Space Y] [CompactSpace Y] {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y},
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → (∀ x, u x ≠ 0) →
    ∀ {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ}
      {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {η : Y → ℝ} {Λ : ℝ → Y → ℝ} {K K' : ℝ},
      IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      1 ≤ K → IsZeroPiece e D f μ c K 1 (fun _ => η) Λ →
      ∀ {ι : Type} [Fintype ι] {T : ι → Set Y} {l : ι → ℝ}, (∀ i, 0 < l i ∧ IsClosed (T i) ∧
        T i ⊆ f '' D ∧ ∀ p ∈ D, f p ∈ T i →
          η (f p) = 1 ∧ fieldSize (c p.1) μ p.2 ≤ K' * (‖μ‖ * l i)) →
      (∀ y, {i | y ∈ T i}.ncard ≤ 18) → ∀ V : ℝ → Y → SpinorPair, IsTestField univ V →
        ∑ i, (meanOn e (Prod.snd ⁻¹' T i) V / l i) ^ 2 ≤ C * (K' * K) ^ 2 *
          (pathMean e V ^ 2 + pathMean e (pathHessian he u 1 A φ V) ^ 2) := by
  obtain ⟨ε, C₃, hε, hC₃, h3⟩ := IsNearSlices.exists_pathMean_le (Y := Y) hκ
  obtain ⟨C₄, hC₄, h4⟩ := exists_norm_le_fieldSize_mul hκ
  refine ⟨min ε 1, 18 * (3 * C₄ * C₃) ^ 2 * 32, by positivity, by positivity,
    fun {e he u} hu hu0 {v m n w D f μ c g A φ η Λ K K'} hN hA hφ hK hη {ι} _ {T l} hT hn V hV =>
      ?_⟩
  have hμ := hN.rate_ne_zero
  have hμ0 := norm_pos_iff.2 hμ
  have hf := hN.isFlatRegion
  obtain ⟨a, ha, haμ⟩ := exists_contDiff_fieldSize hμ hN.contDiff fun t =>
    (hN.abs_deriv_le t).trans (mul_le_of_le_one_left hμ0.le (min_le_right _ _))
  have hηs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η :=
    hη.contMDiff.comp (contMDiff_const.prodMk contMDiff_id (f := fun _ : Y => (0 : ℝ)))
  have hηD : tsupport η ⊆ f '' D := fun y hy =>
    hη.subset (tsupport_comp_snd.symm.subset (show (0, y) ∈ Prod.snd ⁻¹' tsupport η from hy))
  set H : ℝ × ℂ → ℝ := fun p => (3 * C₄ * a p)⁻¹ with hH
  have hHs : ContDiff ℝ ∞ H := (contDiff_const.mul ha).inv fun p => by
    have := (haμ p).1
    positivity
  set B : Y → ℝ := fun y => η y * H (invFunOn f D y) with hB
  have hBs := contMDiff_mul_invFunOn he hf hN.injOn hηs hηD hHs
  have hηV : IsTestField {q : ℝ × Y | q.2 ∈ f '' D} fun t y => η y • V t y :=
    ⟨hη.contMDiff.smul hV.1, hV.2.1.smul_left (f := fun q : ℝ × Y => η q.2),
      (tsupport_smul_subset_left (fun q : ℝ × Y => η q.2) fun q => V q.1 q.2).trans hη.subset⟩
  have h5 := h3 (hN.mono (min_le_left _ _)) (contMDiff_direction he u hu hu0) hA hφ B
    hBs.continuous (fun p hp => ?_) 1 (.inl rfl) _ hηV
  · have h6 := pathMean_pathHessian_smul_le hu hu0 (e := e) (he := he) (s := 1) (b := K)
      (f := fun _ => η) (.inl rfl) (by linarith) hA hφ hη.contMDiff hV fun t y _ =>
        ⟨(hη.abs_le t y 0).1.trans hK, fun j => by simpa using (hη.abs_le t y j).2⟩
    set P := pathMean e V
    set Q := pathMean e (pathHessian he u 1 A φ V)
    have h7 := hηV.isCompactPath
    have h8 : IsCompactPath fun t y => B y • η y • V t y :=
      h7.of_eq_zero ((hBs.continuous.comp continuous_snd).smul h7.1)
        fun t y h => by rw [h, smul_zero]
    have h8' : IsCompactPath fun t y => (3 * C₄ * |K'|) • B y • η y • V t y :=
      h8.of_eq_zero (h8.1.const_smul (3 * C₄ * |K'|)) fun t y h => by rw [h, smul_zero]
    have h9 := sum_meanOn_sq_le (e := e) (T := fun i => Prod.snd ⁻¹' T i) (l := l) (V := V)
      (W := fun t y => (3 * C₄ * |K'|) • B y • η y • V t y) (n := 18)
      (fun i => ((hT i).2.1.preimage continuous_snd).measurableSet) (fun i => (hT i).1) ?_ ?_
        fun q => hn q.2
    · have h10 : pathMean e (fun t y => (3 * C₄ * |K'|) • B y • η y • V t y) ≤
          3 * C₄ * |K'| * (C₃ * (K * Q + 4 * K * P)) :=
        (h8.pathMean_le_mul he (by positivity) fun t y => by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]).trans
            (mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h6 hC₃.le))
              (by positivity))
      have h11 := pow_le_pow_left₀ (pathMean_nonneg _) h10 2
      have h12 : (Q + 4 * P) ^ 2 ≤ 32 * (P ^ 2 + Q ^ 2) := by
        linarith [add_sq_le (a := Q) (b := 4 * P), sq_nonneg Q]
      refine h9.trans ((mul_le_mul_of_nonneg_left h11 (by positivity)).trans ?_)
      calc ((18 : ℕ) : ℝ) * (3 * C₄ * |K'| * (C₃ * (K * Q + 4 * K * P))) ^ 2
          = 18 * (3 * C₄ * C₃) ^ 2 * (|K'| ^ 2 * K ^ 2) * (Q + 4 * P) ^ 2 := by
            push_cast
            ring
        _ ≤ 18 * (3 * C₄ * C₃) ^ 2 * (|K'| ^ 2 * K ^ 2) * (32 * (P ^ 2 + Q ^ 2)) := by gcongr
        _ = _ := by
            rw [sq_abs]
            ring
    · exact (h8'.memLp he 2).integrable_norm_pow two_ne_zero
    · rintro i ⟨t, _⟩ hy
      obtain ⟨p, hp, rfl⟩ := (hT i).2.2.1 hy
      obtain ⟨h10, h11⟩ := (hT i).2.2.2 p hp hy
      obtain ⟨h12, -, h13, -⟩ := haμ p
      have h14 : a p ≤ l i * |K'| := by
        refine le_of_mul_le_mul_left (h13.trans (h11.trans ?_)) hμ0
        have := mul_le_mul_of_nonneg_right (le_abs_self K') (mul_pos hμ0 (hT i).1).le
        linarith
      have h15 : B (f p) = (3 * C₄ * a p)⁻¹ := by
        rw [hB]
        simp only [h10, one_mul, hN.injOn.leftInvOn_invFunOn hp, hH]
      simp only [h15, h10, one_smul, smul_smul]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [← mul_assoc, ← div_eq_mul_inv, one_le_div (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h14 hC₄.le]
  · obtain ⟨h6, -, -, h7⟩ := haμ p
    have h8 := h4 hμ (hN.isPotential p.1) p.2
    have h9 : B (f p) = η (f p) * (3 * C₄ * a p)⁻¹ := by
      rw [hB]
      simp only [hN.injOn.leftInvOn_invFunOn hp, hH]
    rw [h9, abs_mul, abs_of_pos (show 0 < (3 * C₄ * a p)⁻¹ by positivity)]
    refine (mul_le_of_le_one_left (by positivity) (hη.abs_le 0 (f p) 0).1).trans ?_
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    refine le_of_mul_le_mul_left ?_ hμ0
    rw [mul_one]
    refine h8.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hC₄.le)
      (norm_nonneg _)).trans_eq (by ring))

end SeibergWitten.ZeroLine
