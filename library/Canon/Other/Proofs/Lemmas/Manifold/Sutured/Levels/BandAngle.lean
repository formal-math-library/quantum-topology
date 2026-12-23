import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.EdgeTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.BandComponents
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The angle of a sheet on a band

Where a sheet is a monotone function of the suture function on a band about a filled suture, its
angle is smooth and rises strictly where the sheet is one; and it extends to all values, the
sheet being one only well inside the band.

## Main definitions

* `Canon.Sutured.bandClamp`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_bandAngle`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The identity on `[-a, a]`, with values in `[-b, b]`, constant beyond. -/
def bandClamp (a b s : ℝ) : ℝ :=
  s * Real.smoothTransition ((b ^ 2 - s ^ 2) / (b ^ 2 - a ^ 2)) +
    a * (2 * Real.smoothTransition (s / (2 * a) + 1 / 2) - 1) *
      (1 - Real.smoothTransition ((b ^ 2 - s ^ 2) / (b ^ 2 - a ^ 2)))

theorem contDiff_bandClamp (a b : ℝ) : ContDiff ℝ ∞ (bandClamp a b) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition ((b ^ 2 - s ^ 2) / (b ^ 2 - a ^ 2)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  exact (contDiff_id.mul h).add ((contDiff_const.mul ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).add contDiff_const))).sub
      contDiff_const)).mul (contDiff_const.sub h))

variable {a b s : ℝ}

theorem bandClamp_of_le (ha : 0 < a) (hab : a < b) (hs : |s| ≤ a) : bandClamp a b s = s := by
  rw [bandClamp, Real.smoothTransition.one_of_one_le (x := (b ^ 2 - s ^ 2) / (b ^ 2 - a ^ 2))]
  · ring
  · rw [le_div_iff₀ (by nlinarith)]
    nlinarith [sq_abs s, abs_nonneg s]

theorem bandClamp_mem_of_ge (ha : 0 < a) (hab : a < b) (hs : a ≤ s) :
    bandClamp a b s ∈ Icc a b := by
  rw [bandClamp, Real.smoothTransition.one_of_one_le (x := s / (2 * a) + 1 / 2) (by
    have : 1 / 2 ≤ s / (2 * a) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith)]
  set c := Real.smoothTransition ((b ^ 2 - s ^ 2) / (b ^ 2 - a ^ 2))
  have hc0 : 0 ≤ c := Real.smoothTransition.nonneg _
  have hc1 : c ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt b s with hbs | hbs
  · rw [show c = 0 from Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith))]
    constructor <;> linarith
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_right hs hc0,
      mul_le_mul_of_nonneg_right hbs.le hc0, mul_nonneg hc0 (sub_nonneg.2 hs)]

theorem bandClamp_mem_of_le (ha : 0 < a) (hab : a < b) (hs : s ≤ -a) :
    bandClamp a b s ∈ Icc (-b) (-a) := by
  rw [bandClamp, Real.smoothTransition.zero_of_nonpos (x := s / (2 * a) + 1 / 2) (by
    have : s / (2 * a) ≤ -(1 / 2) := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith)]
  set c := Real.smoothTransition ((b ^ 2 - s ^ 2) / (b ^ 2 - a ^ 2))
  have hc0 : 0 ≤ c := Real.smoothTransition.nonneg _
  have hc1 : c ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt s (-b) with hbs | hbs
  · rw [show c = 0 from Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith))]
    constructor <;> linarith
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_right hs hc0,
      mul_le_mul_of_nonneg_right hbs.le hc0]

/-- The clamp does not bring a value of modulus at least `c ≤ a` nearer to zero than `c`. -/
theorem abs_bandClamp (ha : 0 < a) (hab : a < b) {c : ℝ} (hca : c ≤ a) (hs : c ≤ |s|) :
    c ≤ |bandClamp a b s| ∧ |bandClamp a b s| ≤ b ∧
      (0 ≤ bandClamp a b s * s) := by
  rcases le_or_gt |s| a with h | h
  · rw [bandClamp_of_le ha hab h]
    exact ⟨hs, h.trans hab.le, mul_self_nonneg s⟩
  rcases lt_abs.1 h with h' | h'
  · obtain ⟨h1, h2⟩ := bandClamp_mem_of_ge ha hab h'.le
    rw [abs_of_nonneg (ha.le.trans h1)]
    exact ⟨hca.trans h1, h2, mul_nonneg (ha.le.trans h1) (by linarith)⟩
  · obtain ⟨h1, h2⟩ := bandClamp_mem_of_le ha hab (by linarith : s ≤ -a)
    rw [abs_of_nonpos (by linarith)]
    exact ⟨by linarith, by linarith, mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩

theorem bandClamp_mem (ha : 0 < a) (hab : a < b) : bandClamp a b s ∈ Icc (-b) b :=
  abs_le.1 (abs_bandClamp ha hab ha.le (abs_nonneg s) (c := 0)).2.1

namespace Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- The angle of a sheet on the band of width `δ` about a suture is smooth inside, and rises
strictly where the sheet is one. -/
theorem IsSheet.exists_bandAngle (hφ : P.IsSheet φ) {x₀ : N} {δ : ℝ} (hx₀ : x₀ ∈ P.sutures)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {θ : ℝ → ℝ} (hmono : MonotoneOn θ (Icc (-δ) δ))
    (hcont : ContinuousOn θ (Icc (-δ) δ))
    (heq : ∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x₀,
      φ y = Circle.exp (θ (P.sign y))) :
    ContDiffOn ℝ ∞ θ (Ioo (-δ) δ) ∧
      ∀ c ∈ Ioo (-δ) δ, Circle.exp (θ c) = 1 → 0 < deriv θ c := by
  obtain ⟨Φ, V, h0, hadd, hsm, -, hBV, hlin⟩ := P.exists_bandFlow
  set γ : ℝ → N := fun c => Φ c x₀
  have hγs : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ := hsm.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ : ∀ c ∈ Icc (-δ) δ, P.height (γ c) = 0 ∧ P.sign (γ c) = c := fun c hc => by
    have h := hlin x₀ (-δ) δ ⟨by linarith, hδ.le⟩ (fun t ht ⟨h1, h2⟩ => hBV
      ⟨h1.trans hx₀.1, by
        rw [h2, show P.sign x₀ = 0 from hx₀.2, zero_add]
        exact (abs_le.2 ht).trans hδ1⟩) c hc
    exact ⟨h.1.trans hx₀.1, by rw [h.2, show P.sign x₀ = 0 from hx₀.2, zero_add]⟩
  have hB : γ '' Icc (-δ) δ ⊆ {z ∈ P.edge | |P.sign z| ≤ δ} := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨(hγ c hc).1, by rw [(hγ c hc).2]; exact abs_le.2 hc⟩
  set C := connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x₀
  have hC : γ '' Icc (-δ) δ ⊆ C :=
    (isPreconnected_Icc.image _ hγs.continuous.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨by linarith, hδ.le⟩, h0 x₀⟩ hB
  have hval : ∀ c ∈ Icc (-δ) δ, φ (γ c) = Circle.exp (θ c) := fun c hc => by
    rw [heq _ (hC (mem_image_of_mem γ hc)), (hγ c hc).2]
  have hθs : ∀ c ∈ Ioo (-δ) δ, ContDiffAt ℝ ∞ θ c := fun c hc => by
    have hnhds : Icc (-δ) δ ∈ 𝓝 c := Icc_mem_nhds hc.1 hc.2
    set g : ℝ → ℂ := fun t => φ (γ t) * (starRingEnd ℂ) (φ (γ c))
    have hg : ContDiffAt ℝ ∞ g c :=
      (((hφ.contMDiff.comp hγs).contDiff).mul contDiff_const).contDiffAt
    have hgv : ∀ t ∈ Icc (-δ) δ, g t = Complex.exp ((θ t - θ c : ℝ) * Complex.I) := fun t ht => by
      simp only [g, hval t ht, hval c (Ioo_subset_Icc_self hc), Circle.coe_exp,
        ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp
      ring
    have hslit : g c ∈ Complex.slitPlane := by
      rw [hgv c (Ioo_subset_Icc_self hc)]
      simp
    have hlog : ContDiffAt ℝ ∞ (fun t => (Complex.log (g t)).im + θ c) c :=
      (Complex.imCLM.contDiff.contDiffAt.comp c
        (((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp c hg)).add contDiffAt_const
    refine hlog.congr_of_eventuallyEq ?_
    have hclose : ∀ᶠ t in 𝓝 c, |θ t - θ c| < Real.pi :=
      (((hcont.continuousAt hnhds).sub continuousAt_const).abs).eventually
        (gt_mem_nhds (by simpa using Real.pi_pos))
    filter_upwards [hnhds, hclose] with t ht htc
    obtain ⟨h1, h2⟩ := abs_lt.1 htc
    rw [hgv t ht, Complex.log_exp (by simpa using h1) (by simpa using h2.le)]
    simp
  refine ⟨fun c hc => (hθs c hc).contDiffWithinAt, fun c hc h1 => ?_⟩
  set y := γ c
  have hy : y ∈ P.edge := (hγ c (Ioo_subset_Icc_self hc)).1
  have hys : P.sign y = c := (hγ c (Ioo_subset_Icc_self hc)).2
  have hy1 : φ y = 1 := by rw [hval c (Ioo_subset_Icc_self hc), h1, Circle.coe_one]
  -- a global function that is the sine of the angle near the point of the edge
  obtain ⟨a, ha0, hca, haδ⟩ : ∃ a, 0 < a ∧ |c| < a ∧ a < δ := by
    obtain ⟨a, h1, h2⟩ := exists_between (max_lt hδ (abs_lt.2 hc))
    exact ⟨a, (le_max_left 0 |c|).trans_lt h1, (le_max_right 0 |c|).trans_lt h1, h2⟩
  set b := (a + δ) / 2
  have hab : a < b := by simp only [b]; linarith
  have hbδ : b < δ := by simp only [b]; linarith
  set θ' : ℝ → ℝ := fun t => θ (bandClamp a b t)
  have hθ' : ContDiff ℝ ∞ θ' := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨h1, h2⟩ := bandClamp_mem (s := t) ha0 hab
    exact (hθs _ ⟨by linarith, by linarith⟩).comp t (contDiff_bandClamp a b).contDiffAt
  have hev : ∀ᶠ z in 𝓝 y, P.height z = 0 → (φ z).im - Real.sin (θ' (P.sign z)) = 0 := by
    obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 (isOpen_band_diff_ends (P := P) x₀ δ)
    have hyO : y ∈ O := (Set.ext_iff.1 hOC ⟨y, hy⟩).2
      ⟨hC (mem_image_of_mem γ (Ioo_subset_Icc_self hc)), by
        show |P.sign y| < δ
        rw [hys]; exact hca.trans haδ⟩
    have hsa : ∀ᶠ z in 𝓝 y, |P.sign z| < a :=
      P.continuous_sign.abs.continuousAt.eventually (gt_mem_nhds (show |P.sign y| < a by
        rwa [hys]))
    filter_upwards [hO.mem_nhds hyO, hsa] with z hzO hza hz
    have hzC := ((Set.ext_iff.1 hOC ⟨z, hz⟩).1 hzO).1
    simp [heq z hzC, θ', bandClamp_of_le ha0 hab hza.le, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
  obtain ⟨v, hv⟩ := hφ.transverse y hy hy1 ((0 : ℝ), (1 : ℝ))
  have hφi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y :=
    ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) y).mdifferentiableAt (by simp)
  have hhd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height y :=
    (P.isCompactSide.contMDiff y).mdifferentiableAt (by simp)
  have hv' := (mfderiv_pair_apply hhd hφi v).symm.trans hv
  have hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => Real.sin (θ' (P.sign z)) :=
    (Real.contDiff_sin.comp hθ').contMDiff.comp P.contMDiff_sign
  have hz := mfderiv_eq_zero_of_zeros (g := fun z => (φ z).im - Real.sin (θ' (P.sign z)))
    P.isCompactSide.contMDiff ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff).sub hS) hev hy
    (P.isCompactSide.regular y hy) (congrArg Prod.fst hv')
  obtain ⟨γ', hγ'0, -, hγ'⟩ := exists_curve_hasDerivAt y v
  have hd1 : HasDerivAt (fun t => (φ (γ' t)).im - Real.sin (θ' (P.sign (γ' t)))) 0 0 := by
    have h := hγ' _ ((((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff).sub hS) y)
      |>.mdifferentiableAt (by simp))
    exact h.congr_deriv hz
  have hd2 : HasDerivAt (fun t => (φ (γ' t)).im) 1 0 :=
    (hγ' _ hφi).congr_deriv (congrArg Prod.snd hv')
  have hd3 : HasDerivAt (fun t => Real.sin (θ' (P.sign (γ' t))))
      (Real.cos (θ' (P.sign (γ' 0))) * (deriv θ' (P.sign (γ' 0)) *
        mvfderiv (𝓡 3) P.sign y v)) 0 :=
    (((hθ'.differentiable (by simp)) _).hasDerivAt.comp 0
      (hγ' _ ((P.contMDiff_sign y).mdifferentiableAt (by simp)))).sin
  have key := hd1.unique (hd2.sub hd3)
  rw [hγ'0, hys] at key
  have hloc : θ' =ᶠ[𝓝 c] θ := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hca)] with t ht
    simp [θ', bandClamp_of_le ha0 hab ht.le]
  rw [hloc.deriv_eq] at key
  have hne : deriv θ c ≠ 0 := fun h => by rw [h] at key; simp at key
  have hnn : 0 ≤ deriv θ c := by
    have hd : HasDerivAt θ (deriv θ c) c := ((hθs c hc).differentiableAt (by simp)).hasDerivAt
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith) c
      (Ioo_subset_Icc_self hc)) ▸ hmono.derivWithin_nonneg
  exact lt_of_le_of_ne hnn (Ne.symm hne)

end Piece

end Canon.Sutured

end
