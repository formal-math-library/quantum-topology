import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CrossingBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Pieces

/-!
# Sheets in general position

A sheet turned by a small constant is a copy of the sheet, and for almost every constant it
crosses a given sheet transversally.

## Main results

* `Canon.Sutured.IsCircleSheet.exists_crosses`
-/

noncomputable section

open Set Filter Function Topology Real MeasureTheory
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

theorem contMDiff_turn {φ : N → ℂ} {u : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (turn φ u) := by
  have he : ContDiff ℝ ∞ fun t : ℝ => (Circle.exp (2 * π * t) : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp
  exact (contDiff_fst.mul contDiff_snd).contMDiff.comp (hφ.prodMk_space (he.contMDiff.comp hu))

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem norm_turn {φ : N → ℂ} (hφ : ∀ x, ‖φ x‖ = 1) (u : N → ℝ) (x : N) : ‖turn φ u x‖ = 1 := by
  rw [turn, norm_mul, hφ, Circle.norm_coe, one_mul]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Near the first sheet the turned map is the exponential of the sum of the turns. -/
theorem turn_eq_exp {φ : N → ℂ} (hφ : ∀ x, ‖φ x‖ = 1) {u : N → ℝ} {x : N}
    (hx : 1 / 4 ≤ (φ x).re) :
    turn φ u x = (Circle.exp (2 * π * (nearTurn (φ x) + u x)) : ℂ) := by
  rw [mul_add, Circle.exp_add, Circle.coe_mul, nearTurn_eq hx,
    exp_signedTurn (hφ x) (by linarith)]
  rfl

/-- The derivative of the imaginary part of a map with a smooth angle, where it is one. -/
theorem mfderiv_im_of_angle {f : N → ℂ} {θ : N → ℝ} {p : N}
    (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ p)
    (h : ∀ᶠ y in 𝓝 p, f y = (Circle.exp (2 * π * θ y) : ℂ)) {n : ℤ} (hn : θ p = n)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) p v) =
      2 * π * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ p v) := by
  have h1 := ((hasDerivAt_id (θ p)).const_mul (2 * π)).sin.hasFDerivAt.hasMFDerivAt.comp p
    hθ.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) p _ :=
    h1.congr_of_eventuallyEq (h.mono fun y hy => by
      show (f y).im = sin (2 * π * θ y)
      rw [hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_im])
  rw [h2.mfderiv]
  show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ p v) * (cos (2 * π * θ p) * (2 * π * 1)) = _
  rw [hn, show 2 * π * (n : ℝ) = 0 + n * (2 * π) by ring, cos_add_int_mul_two_pi, cos_zero]
  ring

theorem signedTurn_exp {s : ℝ} (hs : |s| < 1 / 4) :
    signedTurn (Circle.exp (2 * π * s) : ℂ) = s := by
  have hs' := abs_lt.1 hs
  have hre : 0 < (Circle.exp (2 * π * s) : ℂ).re := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  obtain ⟨n, hn⟩ := exp_two_pi_eq_iff.1
    (Subtype.ext (exp_signedTurn (Circle.norm_coe _) hre) :
      Circle.exp (2 * π * signedTurn (Circle.exp (2 * π * s) : ℂ)) = Circle.exp (2 * π * s))
  have h := signedTurn_mem_Ioo (Circle.exp (2 * π * s) : ℂ)
  have hb : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  have hn0 : n = 0 := by
    have : (-1 : ℤ) < n := by exact_mod_cast hb.1
    have : n < (1 : ℤ) := by exact_mod_cast hb.2
    omega
  rw [hn, hn0, Int.cast_zero, add_zero]

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
theorem contMDiff_nearTurn {φ : N → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => nearTurn (φ x) :=
  contDiff_nearTurn.contMDiff.comp hφ

omit [IsManifold (𝓡 3) ∞ N] in
/-- The sheet is the zero set of the signed turn where the real part is positive, regular there. -/
theorem IsCircleSheet.nearTurn_level {φ : N → ℂ} (hφ : IsCircleSheet φ) :
    {x | x ∈ {x | 3 / 4 < (φ x).re} ∧ nearTurn (φ x) = 0} = {x | φ x = 1} ∧
      ∀ x, φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x ≠ 0 := by
  have hlev : {x | x ∈ {x | 3 / 4 < (φ x).re} ∧ nearTurn (φ x) = 0} = {x | φ x = 1} := by
    ext x
    refine ⟨fun ⟨(hx : 3 / 4 < (φ x).re), h0⟩ => ?_, fun (hx : φ x = 1) => ?_⟩
    · rw [nearTurn_eq (by linarith)] at h0
      simpa [h0] using (exp_signedTurn (hφ.norm_eq_one x) (by linarith)).symm
    · refine ⟨by simp only [mem_ofPred_eq, hx, Complex.one_re]; norm_num, ?_⟩
      rw [hx, nearTurn_eq (by norm_num), signedTurn_one]
  refine ⟨hlev, fun x hx h0 => hφ.regular x hx (ContinuousLinearMap.ext
    fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)⟩
  have h := mfderiv_im_of_angle (f := φ) (n := 0)
    (((contMDiff_nearTurn hφ.contMDiff) x).mdifferentiableAt (by simp)) (eventually_of_mem
      ((isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
        (show 3 / 4 < (φ x).re by rw [hx]; norm_num)) fun y (hy : 3 / 4 < (φ y).re) => ?_)
    (by rw [hx, nearTurn_eq (by norm_num), signedTurn_one, Int.cast_zero]) v
  · rw [h0] at h
    exact h.trans (mul_zero _)
  · rw [nearTurn_eq (by linarith), exp_signedTurn (hφ.norm_eq_one y) (by linarith)]

variable [T2Space N] [CompactSpace N]

omit [T2Space N] [CompactSpace N] in
/-- The derivative along the field of a function that is constant along an orbit. -/
theorem mfderiv_field_eq_zero {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsFlowOf Φ X) {w : N → ℝ} {p : N} (hw : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) w p)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), w (Φ t p) = w p) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w p (X p) = (0 : ℝ) := by
  rw [← hΦ.map_zero p] at hw
  have h1 := hw.hasMFDerivAt.comp (0 : ℝ) (hΦ.isIntegralCurve p 0)
  let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w (Φ 0 p)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ 0 p)))
  have h4 : HasFDerivAt (fun t => w (Φ t p)) L 0 := h1.hasFDerivAt
  have h5 := (h4.hasDerivAt.congr_of_eventuallyEq (hc.mono fun t ht => ht.symm)).unique
    (hasDerivAt_const (0 : ℝ) (w p))
  have h6 : L 1 = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w p (X p) :=
    (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w (Φ 0 p)) (one_smul ℝ (X (Φ 0 p)))).trans
      (congrArg (fun y => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w y (X y)) (hΦ.map_zero p))
  exact h6.symm.trans h5

/-- Almost every value of a function is regular on a sheet: for some small shift the function
takes no integer value on the sheet where its differential is dependent on that of the turn. -/
theorem IsCircleSheet.exists_regular_shift {φ : N → ℂ} (hφ : IsCircleSheet φ) {u : N → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s, |s| < ρ ∧ ∀ p, φ p = 1 → ∀ n : ℤ, u p = s + n →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (nearTurn (φ y), u y)) p) := by
  set G : N → ℝ := fun x => nearTurn (φ x)
  set U : Set N := {x | 3 / 4 < (φ x).re}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  have hG := contMDiff_nearTurn hφ.contMDiff
  obtain ⟨hlev, hreg⟩ := hφ.nearTurn_level
  have hR : IsCompact {x | x ∈ U ∧ G x = 0} :=
    hlev ▸ (isClosed_eq hφ.contMDiff.continuous continuous_const).isCompact
  obtain ⟨b⟩ := nonempty_crossingBand (Θ := fun _ => 1 / 2) hU hG contMDiff_const hR
    (fun x hx h0 => hreg x (hlev.subset ⟨hx, h0⟩)) fun x _ _ n hn => by
      have hn' : (((2 * n : ℤ) : ℝ)) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_inj.1 hn'
      omega
  set w : N → ℝ := fun z => u (b.foot z)
  have hfoot : ContMDiff (𝓡 3) (𝓡 3) ∞ b.foot :=
    b.isFlowOf.contMDiff.comp ((contDiff_neg.contMDiff.comp hG).prodMk contMDiff_id)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w := hu.comp hfoot
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  set Z := w '' {x ∈ b.band | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w x = 0}
  have hZ : volume (⋃ n : ℤ, (fun s : ℝ => s + (n : ℝ)) ⁻¹' Z) = 0 :=
    measure_iUnion_null fun n => by
    rw [measure_preimage_add_right]
    exact volume_image_critical_manifold_eq_zero b.isOpen_band hw.contMDiffOn
  obtain ⟨s, hs, hsZ⟩ := not_subset.1 fun hsub : Ioo (-ρ) ρ ⊆ _ => by
    have := measure_mono_null hsub hZ
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨s, abs_lt.2 hs, fun p hp n hn => ?_⟩
  obtain ⟨hpU, hp0⟩ := hlev.symm.subset hp
  obtain ⟨hpb, hpf⟩ := b.mem_band_zero hpU hp0
  have hwd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w p ≠ 0 := fun h0 => hsZ (mem_iUnion.2
    ⟨n, p, ⟨hpb, h0⟩, show u (b.foot p) = s + n by rw [hpf, hn]⟩)
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G p
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u p
  let W : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w p
  let X : EuclideanSpace ℝ (Fin 3) := b.field p
  have hAX : A X = 1 := b.field_fst p hpb
  have hWX : W X = 0 := mfderiv_field_eq_zero b.isFlowOf (hw.mdifferentiableAt hd0)
    (eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) b.radius_pos) fun t ht => by
      have ht' : |t| < b.radius := by simpa [Real.dist_eq] using ht
      show u (b.foot (b.flow t p)) = u (b.foot p)
      rw [b.foot_flow hpU hp0 ht', hpf])
  have hker : ∀ v, A v = 0 → W v = B v := by
    intro v hv
    have hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (uncurry b.flow)
        ((-G p, p) : ℝ × N) := b.isFlowOf.contMDiff.mdifferentiableAt hd0
    have hpair := ((hG p).mdifferentiableAt hd0).hasMFDerivAt.neg.prodMk (hasMFDerivAt_id p)
    have hι := (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (-G p : ℝ) p).prodMk
      (hasMFDerivAt_id (I := 𝓡 3) p)
    have h1 := HasMFDerivAt.comp (f := fun y => (-G y, y)) p hF.hasMFDerivAt hpair
    have h2 := HasMFDerivAt.comp (f := fun y => (-G p, y)) p hF.hasMFDerivAt hι
    have h3 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun z => b.flow (-G p) z) p _ := h2
    rw [show (fun z => b.flow (-G p) z) = id from funext fun z => by
      rw [show G p = 0 from hp0, neg_zero, b.isFlowOf.map_zero]; rfl] at h3
    have h4 := h3.mfderiv.symm.trans mfderiv_id
    have hfd : HasMFDerivAt (𝓡 3) (𝓡 3) b.foot p _ := h1
    have h5 := ((hu (b.foot p)).mdifferentiableAt hd0).hasMFDerivAt.comp p hfd
    have h6 : W v = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (b.foot p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (uncurry b.flow) (-G p, p) (-(A v), v)) := by
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ b.foot) p v = _
      rw [h5.mfderiv]
      rfl
    rw [hv, neg_zero] at h6
    have h7 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (uncurry b.flow) (-G p, p) ((0 : ℝ), v) = v :=
      DFunLike.congr_fun h4 v
    rw [h6]
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (b.foot p) _ = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u p v
    rw [h7]
    exact congrArg (fun q => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u q v) hpf
  obtain ⟨v₁, hv₁⟩ : ∃ v, W v ≠ 0 := by
    by_contra! hall
    exact hwd (ContinuousLinearMap.ext hall)
  set k := v₁ - A v₁ • X
  have hAk : A k = 0 := by
    rw [map_sub, map_smul, hAX, smul_eq_mul, mul_one, sub_self]
  have hBk : B k ≠ 0 := by
    rw [← hker k hAk, map_sub, map_smul, hWX, smul_zero, sub_zero]
    exact hv₁
  intro z
  set a := (show ℝ × ℝ from z).1
  set c := (show ℝ × ℝ from z).2
  refine ⟨(a • X + ((c - a * B X) / B k) • k : EuclideanSpace ℝ (Fin 3)),
    (mfderiv_pair_apply ((hG p).mdifferentiableAt hd0) ((hu p).mdifferentiableAt hd0) _).trans
      (Prod.ext ?_ ?_)⟩
  · show A (_ • X + _ • k) = a
    rw [map_add, map_smul, map_smul, hAX, hAk, smul_zero, add_zero, smul_eq_mul, mul_one]
  · show B (_ • X + _ • k) = c
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hBk]
    ring

/-- A copy of a turned sheet crosses the sheet. -/
theorem IsCircleSheet.exists_crosses {φ : N → ℂ} (hφ : IsCircleSheet φ) {u : N → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hf : IsCircleSheet (turn φ u)) :
    ∃ u' : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u' ∧ IsCircleSheet (turn φ u') ∧
      Crosses φ (turn φ u') ∧
        Nonempty (↥{x | turn φ u' x = 1} ≃ₜ ↥{x | turn φ u x = 1}) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set f := turn φ u
  set G : N → ℝ := fun x => nearTurn (f x)
  set U : Set N := {x | 3 / 4 < (f x).re}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hf.contMDiff.continuous)
  have hG := contMDiff_nearTurn hf.contMDiff
  obtain ⟨hlev, hreg⟩ := hf.nearTurn_level
  obtain ⟨b⟩ := nonempty_crossingBand (Θ := fun _ => 1 / 2) hU hG contMDiff_const
    (hlev ▸ (isClosed_eq hf.contMDiff.continuous continuous_const).isCompact)
    (fun x hx h0 => hreg x (hlev.subset ⟨hx, h0⟩)) fun x _ _ n hn => by
      have hn' : (((2 * n : ℤ) : ℝ)) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_inj.1 hn'
      omega
  obtain ⟨δ, hδ, hwidth⟩ := hf.exists_width b.isOpen_band fun x hx =>
    (b.mem_band_zero (hlev.symm.subset hx).1 (hlev.symm.subset hx).2).1
  obtain ⟨r, hr, hsmall⟩ : ∃ r > 0, ∀ s : ℝ, |s| < r → turnWidth s ≤ δ := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1
      (tendsto_turnWidth.eventually (eventually_lt_nhds hδ))
    exact ⟨r, hr, fun s hs => (h (by simpa [Real.dist_eq] using hs)).le⟩
  obtain ⟨s, hs, hcross⟩ := hφ.exists_regular_shift hu
    (lt_min (lt_min hr b.radius_pos) (by norm_num : (0 : ℝ) < 1 / 4))
  simp only [lt_min_iff] at hs
  obtain ⟨⟨hsr, hsb⟩, hs4⟩ := hs
  set u' : N → ℝ := fun x => u x - s
  have hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u' := hu.sub contMDiff_const
  have hmul : ∀ x, turn φ u' x * (Circle.exp (2 * π * s) : ℂ) = f x := fun x => by
    show φ x * _ * _ = φ x * _
    rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    congr 4
    ring
  have hval : ∀ x, turn φ u' x = 1 ↔ f x = (Circle.exp (2 * π * s) : ℂ) := fun x => by
    rw [← hmul x]
    exact ⟨fun h => by rw [h, one_mul],
      fun h => mul_right_cancel₀ (Circle.coe_ne_zero _) (h.trans (one_mul _).symm)⟩
  have hband : {x | turn φ u' x = 1} =
      {z | z ∈ b.band ∧ b.foot z ∈ {x | f x = 1} ∧ G z = s} := by
    ext z
    constructor
    · intro (hz : turn φ u' z = 1)
      rw [hval] at hz
      have hn : Complex.normSq (f z - 1) = turnWidth s := by
        rw [hz, normSq_sub_one (Circle.norm_coe _), Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, turnWidth]
      have hzb := hwidth z (hn ▸ hsmall s hsr)
      have hzU : 3 / 4 < (f z).re := b.band_subset hzb
      refine ⟨hzb, hlev.subset (b.foot_mem z hzb), ?_⟩
      show nearTurn (f z) = s
      rw [nearTurn_eq (by linarith), hz, signedTurn_exp hs4]
    · rintro ⟨hzb, -, hz : nearTurn (f z) = s⟩
      have hzU : 3 / 4 < (f z).re := b.band_subset hzb
      show turn φ u' z = 1
      rw [nearTurn_eq (by linarith)] at hz
      rw [hval, ← hz, exp_signedTurn (hf.norm_eq_one z) (by linarith)]
  have hangle : ∀ z ∈ U, turn φ u' z = (Circle.exp (2 * π * (G z - s)) : ℂ) :=
    fun z (hz : 3 / 4 < (f z).re) => mul_right_cancel₀ (Circle.coe_ne_zero _) ((hmul z).trans (by
      show f z = _
      rw [← Circle.coe_mul, ← Circle.exp_add,
        show 2 * π * (G z - s) + 2 * π * s = 2 * π * nearTurn (f z) by ring,
        nearTurn_eq (by linarith), exp_signedTurn (hf.norm_eq_one z) (by linarith)]))
  refine ⟨u', hu',
    ⟨contMDiff_turn hφ.contMDiff hu', norm_turn hφ.norm_eq_one u', fun z hz h0 => ?_⟩,
    fun p hp hp' => ?_, ?_⟩
  · obtain ⟨hzb, -, hGz⟩ := hband.subset hz
    have h := mfderiv_im_of_angle (f := turn φ u') (θ := fun y => G y - s) (n := 0)
      (((hG.sub contMDiff_const) z).mdifferentiableAt hd0)
      (eventually_of_mem (hU.mem_nhds (b.band_subset hzb)) hangle)
      (by rw [hGz, sub_self, Int.cast_zero]) (b.field z)
    have hdd := (((hG z).mdifferentiableAt hd0).hasMFDerivAt.sub
      (hasMFDerivAt_const s z)).mfderiv
    rw [h0, show (fun y => G y - s) = G - fun _ => s from rfl, hdd] at h
    have h1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G z (b.field z)) = 1 := b.field_fst z hzb
    change (0 : ℝ) = 2 * π * ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G z (b.field z)) - 0) at h
    rw [h1] at h
    linarith [pi_pos]
  · obtain ⟨m, hm⟩ := (turn_eq_one_iff hp).1 hp'
    have hup : u p = s + m := by linarith [show u p - s = m from hm]
    intro q
    set a := (show ℝ × ℝ from q).1
    set c := (show ℝ × ℝ from q).2
    obtain ⟨v, hv⟩ := hcross p hp m hup ((a / (2 * π), (c - a) / (2 * π)) : ℝ × ℝ)
    have hG0 := contMDiff_nearTurn hφ.contMDiff
    have h1 := (mfderiv_pair_apply ((hG0 p).mdifferentiableAt hd0)
      ((hu p).mdifferentiableAt hd0) v).symm.trans hv
    have hnear : ∀ᶠ y in 𝓝 p, 1 / 4 ≤ (φ y).re := eventually_of_mem
      ((isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
        (show 1 / 4 < (φ p).re by rw [hp]; norm_num)) fun y hy => le_of_lt hy
    have e1 := mfderiv_im_of_angle (f := φ) (θ := fun y => nearTurn (φ y)) (n := 0)
      ((hG0 p).mdifferentiableAt hd0) (hnear.mono fun y hy => by
        rw [nearTurn_eq hy, exp_signedTurn (hφ.norm_eq_one y) (by linarith)])
      (by rw [hp, nearTurn_eq (by norm_num), signedTurn_one, Int.cast_zero]) v
    have e2 := mfderiv_im_of_angle (f := turn φ u') (θ := fun y => nearTurn (φ y) + u' y) (n := m)
      (((hG0.add hu') p).mdifferentiableAt hd0) (hnear.mono fun y hy =>
        turn_eq_exp hφ.norm_eq_one hy)
      (by rw [hp, nearTurn_eq (by norm_num), signedTurn_one, zero_add]; exact hm) v
    have d1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) p :=
      (Complex.imCLM.contMDiff.comp hφ.contMDiff).mdifferentiableAt hd0
    have d2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turn φ u' y).im) p :=
      (Complex.imCLM.contMDiff.comp (contMDiff_turn hφ.contMDiff hu')).mdifferentiableAt hd0
    refine ⟨v, (mfderiv_pair_apply d1 d2 v).trans (Prod.ext ?_ ?_)⟩
    · show _ = a
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) p v) = _ from e1,
        show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) p v) = a / (2 * π)
          from congrArg Prod.fst h1]
      field_simp
    · show _ = c
      have hdd := (((hG0 p).mdifferentiableAt hd0).hasMFDerivAt.add
        (((hu p).mdifferentiableAt hd0).hasMFDerivAt.sub (hasMFDerivAt_const s p))).mfderiv
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turn φ u' y).im) p v) = _ from e2,
        show (fun y => nearTurn (φ y) + u' y) = (fun y => nearTurn (φ y)) + (u - fun _ => s)
          from rfl, hdd]
      change 2 * π * ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) p v) +
        ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u p v) - 0)) = c
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) p v) = a / (2 * π)
          from congrArg Prod.fst h1,
        show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u p v) = (c - a) / (2 * π)
          from congrArg Prod.snd h1]
      field_simp
      ring
  · rw [hband]
    exact b.nonempty_homeomorph_graph
      (isClosed_eq hf.contMDiff.continuous continuous_const).isCompact
      (fun p hp => hlev.symm.subset hp) continuousOn_const fun _ _ => hsb

end Canon.Sutured

end
