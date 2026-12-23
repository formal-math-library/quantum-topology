/-
The phase of the spinor of approximate solutions along surfaces, at late times.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Minimiser
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.EndField
import Canon.Lemmas.SeibergWitten.VortexEnd.FarTube
import Canon.Lemmas.SeibergWitten.VortexEnd.StillPieces

/-!
# The phase of the spinor at late times

Consider approximate solutions of the Seiberg-Witten equations along a surface. At late times the
zeros of a section along the surface hardly move. Where the section is not small, the spinor has its
phase, after a change of gauge. The gauge has to be changed only in the tubes with many sheets.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_norm_spinorSMul_sub_le`
-/

open Complex EmbeddedContact.Ends Filter Manifold Metric MonopoleFloer Polynomial
open FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- A continuous phase near one is near a constant multiple of `2 π`. -/
private theorem exists_int_abs_sub_le {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {ψ : X → ℝ} (hψ : Continuous ψ) {η : ℝ} (hη : η < 2) (h : ∀ x, ‖exp (ψ x * I) - 1‖ ≤ η) :
    ∃ n : ℤ, ∀ x, |ψ x - 2 * Real.pi * n| ≤ Real.pi / 2 * η := by
  obtain h0 | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty X
  · exact ⟨0, fun x => h0.elim x⟩
  have hπ := Real.pi_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = round (ψ x₀ / (2 * Real.pi)) := ⟨_, rfl⟩
  have h1 (x) : ‖exp (ψ x * I) - 1‖ = 2 * |Real.sin ((ψ x - 2 * Real.pi * n) / 2)| := by
    have h1 := norm_exp_I_mul_ofReal_sub_one (ψ x - 2 * Real.pi * n)
    have h2 : exp (I * (ψ x - 2 * Real.pi * n : ℝ)) = exp (ψ x * I) := by
      refine Eq.trans ?_ (exp_periodic.sub_int_mul_eq n)
      congr 1
      push_cast
      ring
    rw [h2] at h1
    rw [h1, norm_mul]
    simp
  have h2 : |ψ x₀ - 2 * Real.pi * n| ≤ Real.pi := by
    have h2 := abs_sub_round (ψ x₀ / (2 * Real.pi))
    rw [← hn] at h2
    have h3 : ψ x₀ - 2 * Real.pi * n = 2 * Real.pi * (ψ x₀ / (2 * Real.pi) - n) := by field_simp
    rw [h3, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have h3 (x) : |ψ x - 2 * Real.pi * n| < Real.pi := by
    by_contra! h3
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge
      (f := fun x => |ψ x - 2 * Real.pi * n|) (by fun_prop) ⟨x₀, h2⟩ ⟨x, h3⟩
    have h4 := h1 y
    have h5 : |Real.sin ((ψ y - 2 * Real.pi * n) / 2)| = 1 := by
      obtain h5 | h5 := abs_eq_abs.1 (hy.trans (abs_of_pos hπ).symm) <;> rw [h5]
      · simp
      · simp [neg_div]
    rw [h5] at h4
    linarith [h y]
  refine ⟨n, fun x => ?_⟩
  have h4 := Real.mul_abs_le_abs_sin (x := (ψ x - 2 * Real.pi * n) / 2) (by
    rw [abs_div, abs_two]
    linarith [h3 x])
  have h5 := (h1 x).symm.le.trans (h x)
  rw [abs_div, abs_two] at h4
  have h6 : |ψ x - 2 * Real.pi * n| =
      Real.pi / 2 * (2 * (2 / Real.pi * (|ψ x - 2 * Real.pi * n| / 2))) := by field_simp
  rw [h6]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The distance by which a complex number moves a spinor. -/
private theorem norm_spinorSMul_sub_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (z : ℂ) (ψ : ℍ[ℝ]) :
    ‖spinorSMul n z ψ - ψ‖ = ‖z - 1‖ * ‖ψ‖ := by
  have h1 : spinorSMul n 1 ψ = ψ := by simp [spinorSMul]
  rw [← Cylinder.norm_spinorSMul_eq (sum_sq_eq_one hn), Cylinder.spinorSMul_sub_left, h1]

/-- The distance of the directions of two vectors. -/
private theorem norm_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E)
    {z : E} (hz : z ≠ 0) : ‖‖w‖⁻¹ • w - ‖z‖⁻¹ • z‖ ≤ 2 * ‖w - z‖ / ‖z‖ := by
  have hz0 := norm_pos_iff.2 hz
  have h1 : ‖w‖⁻¹ • w - ‖z‖⁻¹ • z = ‖z‖⁻¹ • ((w - z) - (1 - ‖z‖ * ‖w‖⁻¹) • w) := by
    rw [smul_sub, smul_smul, mul_sub, inv_mul_cancel_left₀ hz0.ne', smul_sub]
    module
  have h2 : ‖(1 - ‖z‖ * ‖w‖⁻¹) • w‖ ≤ ‖w - z‖ := by
    obtain rfl | hw := eq_or_ne w 0
    · simp
    have hw0 := norm_pos_iff.2 hw
    have h3 : (1 - ‖z‖ * ‖w‖⁻¹) * ‖w‖ = ‖w‖ - ‖z‖ := by field_simp
    rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos hw0, ← abs_mul, abs_of_pos hw0, h3]
    exact abs_norm_sub_norm_le w z
  rw [h1, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  gcongr
  exact (norm_sub_le _ _).trans (by linarith)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- If a phase is near one on the sphere about an orbit, up to a factor that turns with the orbit,
then there is no such factor, and the phase is near a constant near the sphere. -/
private theorem exists_int_of_sphere {T : LinearTube e} {θ : Y → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {K : ℝ} (hK : ∀ y, |θ y| ≤ K ∧ ∀ j, |frameDeriv e j θ y| ≤ K)
    {R c η : ℝ} (hR : 0 < R) (hRT : R < T.radius) (hη : η < 2)
    (h : ∀ p : ℝ × ℂ, ‖p.2‖ = R → ‖exp ((θ (T p) + c * p.1 : ℝ) * I) - 1‖ ≤ η) :
    c = 0 ∧ ∃ n : ℤ, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ R →
      |θ (T p) - 2 * Real.pi * n| ≤ Real.pi / 2 * η + 2 * K * (R - ‖p.2‖) := by
  have hn (r α : ℝ) : ‖(r * exp (α * I) : ℂ)‖ = |r| := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
  have hT {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) : ContinuousAt (fun p => θ (T p)) p :=
    ContinuousAt.comp hθ.continuous.continuousAt (LinearTube.contMDiffAt hp).continuousAt
  have hF : Continuous fun x : ℝ × ℝ => θ (T (x.1, R * exp (x.2 * I))) + c * x.1 := by
    refine Continuous.add (continuous_iff_continuousAt.2 fun x => ?_) (by fun_prop)
    exact ContinuousAt.comp (g := fun p => θ (T p)) (f := fun x : ℝ × ℝ => (x.1, R * exp (x.2 * I)))
      (hT (by rwa [hn, abs_of_pos hR])) (by fun_prop)
  obtain ⟨n, h1⟩ := exists_int_abs_sub_le hF hη fun x => h _ ((hn R x.2).trans (abs_of_pos hR))
  obtain rfl : c = 0 := by
    by_contra hc
    have h2 (x : ℝ) : |c * x| ≤ Real.pi / 2 * η + |2 * Real.pi * n| + K := by
      have h2 := h1 (x, 0)
      have h3 := (hK (T (x, R * exp ((0 : ℝ) * I)))).1
      have h4 : c * x = (θ (T (x, R * exp ((0 : ℝ) * I))) + c * x - 2 * Real.pi * n) +
        2 * Real.pi * n - θ (T (x, R * exp ((0 : ℝ) * I))) := by ring
      rw [h4]
      exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_left h2 _)) h3)
    have h3 := h2 ((Real.pi / 2 * η + |2 * Real.pi * n| + K + 1) / c)
    rw [mul_div_cancel₀ _ hc] at h3
    linarith [le_abs_self (Real.pi / 2 * η + |2 * Real.pi * n| + K + 1)]
  refine ⟨rfl, n, fun p hp => ?_⟩
  obtain ⟨t, z⟩ := p
  replace hp : ‖z‖ ≤ R := hp
  set u := exp (arg z * I) with hu
  have hu1 : |u.re| ≤ 1 ∧ |u.im| ≤ 1 := by
    have h2 : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
    exact ⟨h2 ▸ abs_re_le_norm u, h2 ▸ abs_im_le_norm u⟩
  have h2 (r : ℝ) (hr : r ∈ Icc ‖z‖ R) : HasDerivAt (fun r : ℝ => θ (T (t, r * u)))
      (u.re * frameDeriv e 1 θ (T (t, r * u)) + u.im * frameDeriv e 2 θ (T (t, r * u))) r := by
    have h2 : ‖((t, r * u) : ℝ × ℂ).2‖ < T.radius := by
      rw [hn, abs_of_nonneg ((norm_nonneg z).trans hr.1)]
      exact hr.2.trans_lt hRT
    have h3 : DifferentiableAt ℝ (fun p => θ (T p)) (t, r * u) :=
      (contMDiffAt_iff_contDiffAt.1
        (hθ.contMDiffAt.comp _ (LinearTube.contMDiffAt h2))).differentiableAt (by simp)
    have h4 := h3.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r t).prodMk ((hasDerivAt_id r).ofReal_comp.mul_const u))
    have h5 : ((0 : ℝ), (1 : ℝ) * u) = u.re • ((0 : ℝ), (1 : ℂ)) + u.im • ((0 : ℝ), I) :=
      Prod.ext (by simp) (Complex.ext (by simp) (by simp))
    rw [LinearTube.frameDeriv_apply (hθ.mdifferentiable (by simp) _) h2,
      LinearTube.frameDeriv_apply (hθ.mdifferentiable (by simp) _) h2]
    refine h4.congr_deriv ?_
    rw [h5, map_add, map_smul, map_smul]
    rfl
  have h3 := (convex_Icc ‖z‖ R).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * K)
    (fun r hr => (h2 r hr).hasDerivWithinAt) (fun r hr => ?_) (right_mem_Icc.2 hp)
    (left_mem_Icc.2 hp)
  · have h4 := h1 (t, arg z)
    simp only [zero_mul, add_zero, ← hu] at h4
    rw [norm_mul_exp_arg_mul_I, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm ‖z‖,
      abs_of_nonneg (sub_nonneg.2 hp)] at h3
    have h5 := abs_add_le (θ (T (t, z)) - θ (T (t, R * u))) (θ (T (t, R * u)) - 2 * Real.pi * n)
    rw [sub_add_sub_cancel] at h5
    exact h5.trans (by linarith)
  · have h4 := hK (T (t, r * u))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h5 := mul_le_mul hu1.1 (h4.2 1) (abs_nonneg _) zero_le_one
    have h6 := mul_le_mul hu1.2 (h4.2 2) (abs_nonneg _) zero_le_one
    linarith

/-- **A change of gauge from phases in tubes**: a spinor that is near `w` off the tubes, and near it
up to slowly varying phases in the tubes, is near `w` everywhere after a change of gauge. -/
private theorem exists_gauge [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ι : Type*} [Finite ι]
    {T : ι → LinearTube e}
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {n : Y → Fin 3 → ℝ} (hn : ∀ y, n y ⬝ᵥ n y = 1) (K : ℝ) {W η : ℝ} (hW : 0 < W) (hη : 0 < η) :
    ∃ δ > 0, ∀ {D : Set Y} {φ w : Y → ℍ[ℝ]} {θ : ι → Y → ℝ} {c : ι → ℝ},
      (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ i) ∧
        ∀ y, |θ i y| ≤ K ∧ ∀ j, |frameDeriv e j (θ i) y| ≤ K) →
      (∀ y ∈ D, (∀ i, y ∉ (T i).image ((T i).radius / 2)) → ‖φ y - w y‖ ≤ δ) →
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ (T i).radius / 2 → T i p ∈ D → ‖w (T i p)‖ ≤ W ∧
        ‖φ (T i p) - spinorSMul (n (T i p)) (exp ((θ i (T i p) + c i * p.1 : ℝ) * I))
          (w (T i p))‖ ≤ δ) →
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ = (T i).radius / 2 → T i p ∈ D ∧ ‖w (T i p)‖ = W) →
      ∃ q ∈ gaugeGroup Y, (∀ y, (∀ i, y ∉ (T i).image (T i).radius) → q y = 1) ∧
        ∀ y ∈ D, ‖spinorSMul (n y) (q y) (φ y) - w y‖ ≤ η := by
  have hr (i) := (T i).radius_pos
  obtain ⟨r, h8⟩ : ∃ r, r = η / (6 * W * (|K| + 1)) := ⟨_, rfl⟩
  have hr0 : 0 < r := h8 ▸ by positivity
  refine ⟨min (W / 2) (η / 12), by positivity, fun {D φ w θ c} hθ hout hin hsph => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (W / 2) (η / 12) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  obtain ⟨hδW, hδη⟩ := le_min_iff.1 hδ.le
  rw [← hδ] at hout hin
  have hne (i j : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ = (T i).radius / 2) :
      T i p ∉ (T j).image ((T j).radius / 2) := by
    rintro ⟨p', hp', h⟩
    have h1 : ‖p'.2‖ < (T j).radius := lt_trans hp' (half_lt_self (hr j))
    have h2 : ‖p.2‖ < (T i).radius := hp.trans_lt (half_lt_self (hr i))
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (hd hij) ⟨p', h1, h⟩ ⟨p, h2, rfl⟩
    have h3 := (((T j).eq_iff _ _ h1 h2).1 h).1
    exact (h3 ▸ hp).not_lt hp'
  have key (i) := exists_int_of_sphere (hθ i).1 (hθ i).2 (half_pos (hr i)) (half_lt_self (hr i))
    (c := c i) (η := 2 * δ / W) (by rw [div_lt_iff₀ hW]; linarith) fun p hp => by
      obtain ⟨h1, h2⟩ := hsph i p hp
      have h3 := (norm_sub_le_norm_sub_add_norm_sub _ (φ (T i p)) _).trans (add_le_add
        ((norm_sub_rev _ _).trans_le (hin i p hp.le h1).2) (hout _ h1 fun j => hne i j p hp))
      rw [norm_spinorSMul_sub_self (hn _), h2] at h3
      rw [le_div_iff₀ hW]
      linarith
  choose hc m hm using key
  have hcut (i) : ∃ χ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ y ∉ (T i).image ((T i).radius / 2), χ y = 0) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ (T i).radius / 2 - r → χ (T i p) = 1) ∧ ∀ y, χ y ∈ Icc 0 1 := by
    obtain ⟨χ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
      ((T i).isOpen_image he (half_le_self (hr i).le)).isClosed_compl
      (LinearTube.isClosed_image_le (T := T i) (d := (T i).radius / 2 - r)
        (by linarith [hr i, (hr0 : (0 : ℝ) < r)])) (disjoint_left.2 fun y hy ⟨p, hp, hpy⟩ =>
          hy ⟨p, lt_of_le_of_lt hp (sub_lt_self _ hr0), hpy⟩)
    exact ⟨χ, χ.contMDiff, fun y hy => h0 hy, fun p hp => h1 ⟨p, hp, rfl⟩, h2⟩
  choose χ hχ hχ0 hχ1 hχ01 using hcut
  cases nonempty_fintype ι
  let ψ (y : Y) : ℝ := ∑ i, χ i y * (θ i y - 2 * Real.pi * m i)
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ :=
    contMDiff_finsetSum fun i _ => (hχ i).smul ((hθ i).1.sub contMDiff_const)
  have hE : ContDiff ℝ ∞ fun x : ℝ => exp ((-x : ℝ) * I) :=
    ((ofRealCLM.contDiff.comp contDiff_neg).mul contDiff_const).cexp
  refine ⟨fun y => exp ((-ψ y : ℝ) * I), ⟨hE.contMDiff.comp hψ, fun y => norm_exp_ofReal_mul_I _⟩,
    fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : ψ y = 0 := Finset.sum_eq_zero fun i _ => by
      rw [hχ0 i y fun ⟨p, hp, h⟩ => hy i ⟨p, lt_trans hp (half_lt_self (hr i)), h⟩, zero_mul]
    simp [h1]
  by_cases h : ∃ i, y ∈ (T i).image ((T i).radius / 2)
  · obtain ⟨i, p, hp, rfl⟩ := h
    replace hp : ‖p.2‖ < (T i).radius / 2 := hp
    have h1 : ψ (T i p) = χ i (T i p) * (θ i (T i p) - 2 * Real.pi * m i) := by
      refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
      rw [hχ0 j _ fun ⟨p', hp', h⟩ => disjoint_left.1 (hd hj)
        ⟨p', lt_trans hp' (half_lt_self (hr j)), h⟩ ⟨p, hp.trans (half_lt_self (hr i)), rfl⟩,
        zero_mul]
    obtain ⟨h2, h3⟩ := hin i p hp.le hy
    have h4 : ‖exp ((-ψ (T i p) : ℝ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
    -- the remaining phase
    let x : ℝ := (1 - χ i (T i p)) * (θ i (T i p) - 2 * Real.pi * m i)
    have h5 : exp ((θ i (T i p) + c i * p.1 : ℝ) * I) * exp ((-ψ (T i p) : ℝ) * I) =
        exp (I * x) := by
      rw [← exp_add, h1, hc, ← exp_periodic.int_mul (m i) (I * x)]
      congr 1
      simp only [x]
      push_cast
      ring
    have h6 : |x| ≤ Real.pi / 2 * (2 * δ / W) + 2 * |K| * r := by
      obtain h6 | h6 := le_or_gt ‖p.2‖ ((T i).radius / 2 - r)
      · have h7 : x = 0 := by simp only [x, hχ1 i p h6, sub_self, zero_mul]
        rw [h7, abs_zero]
        positivity
      · have h7 := hχ01 i (T i p)
        refine (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ?_).trans
          ((hm i p hp.le).trans (add_le_add_right ?_ _)))
        · exact abs_le.2 ⟨by linarith [h7.2], by linarith [h7.1]⟩
        · exact mul_le_mul (by linarith [le_abs_self K]) (by linarith) (by linarith) (by positivity)
    have h7 := norm_sub_le_norm_sub_add_norm_sub
      (spinorSMul (n (T i p)) (exp ((-ψ (T i p) : ℝ) * I)) (φ (T i p)))
      (spinorSMul (n (T i p)) (exp ((-ψ (T i p) : ℝ) * I)) (spinorSMul (n (T i p))
        (exp ((θ i (T i p) + c i * p.1 : ℝ) * I)) (w (T i p)))) (w (T i p))
    rw [norm_spinorSMul_sub (hn _) h4, spinorSMul_spinorSMul (sum_sq_eq_one (hn _)), h5,
      norm_spinorSMul_sub_self (hn _)] at h7
    refine h7.trans ((add_le_add h3 (mul_le_mul (Real.norm_exp_I_mul_ofReal_sub_one_le.trans h6) h2
      (norm_nonneg _) (by positivity))).trans ?_)
    have h9 : (Real.pi / 2 * (2 * δ / W) + 2 * |K| * r) * W = Real.pi * δ + 2 * |K| * r * W := by
      field_simp
    have h10 : 2 * |K| * r * W ≤ η / 3 := by
      rw [eq_div_iff (by positivity)] at h8
      nlinarith [abs_nonneg K, mul_pos hr0 hW]
    rw [h9]
    nlinarith [Real.pi_le_four]
  · push Not at h
    have h1 : ψ y = 0 := Finset.sum_eq_zero fun i _ => by rw [hχ0 i y (h i), zero_mul]
    have h2 := hout y hy h
    have h3 : spinorSMul (n y) (exp ((-ψ y : ℝ) * I)) (φ y) = φ y := by simp [h1, spinorSMul]
    rw [h3]
    linarith

/-- The polynomials at an end are powers at late times, and the sheets are near the core. -/
private theorem HasSheets.eventually_le {T : LinearTube e} {ν ς S : ℝ} {m : ℕ}
    {c : Fin m → ℝ × ℝ → ℂ} {a : Fin m → ℂ → ℂ} (ha : HasSheets T ν ς S c a)
    (hc : ∀ j, ∃ δ > 0, HasDecay δ (c j)) {η : ℝ} (hη : 0 < η) : ∀ᶠ s in atTop,
      ∀ t : ℝ, (∀ i, ‖a i ⟨s, ς * t⟩‖ ≤ η) ∧ ∀ z : ℂ, ‖z‖ ≤ T.radius →
        ‖∑ j, c j (s, t) * z ^ (j : ℕ)‖ ≤ η := by
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 T.radius ^ m := ⟨_, rfl⟩
  have hM0 : 0 < M := hM ▸ by positivity
  have h1 : ∀ᶠ s in atTop, ∀ i, ∀ b : ℂ, b.re = s → ‖a i b‖ ≤ η := eventually_all.2 fun i =>
    eventually_comap.1 (((ha.isSheets.tendsto i).eventually (closedBall_mem_nhds 0 hη)).mono
      fun b hb => mem_closedBall_zero_iff.1 hb)
  have h2 : ∀ᶠ s in atTop, ∀ j, ∀ q : ℝ × ℝ, q.1 = s → ‖c j q‖ ≤ η / ((m + 1) * M) :=
    eventually_all.2 fun j => by
      obtain ⟨δ, hδ, h2⟩ := hc j
      exact eventually_comap.1 (((h2.tendsto hδ).eventually (closedBall_mem_nhds 0
        (by positivity : 0 < η / ((m + 1) * M)))).mono fun b hb => mem_closedBall_zero_iff.1 hb)
  filter_upwards [h1, h2] with s h1 h2 t
  refine ⟨fun i => h1 i _ rfl, fun z hz => (norm_sum_le _ _).trans ?_⟩
  have h3 (j : Fin m) : ‖c j (s, t) * z ^ (j : ℕ)‖ ≤ η / (m + 1) := by
    rw [norm_mul, norm_pow]
    have h3 : ‖z‖ ^ (j : ℕ) ≤ M := by
      rw [hM]
      exact (pow_le_pow_left₀ (norm_nonneg z) (hz.trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) j.2.le)
    refine (mul_le_mul (h2 j _ rfl) h3 (by positivity) (by positivity)).trans_eq ?_
    field_simp
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => h3 j).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith

private theorem norm_orbitSpinor_sub (z w : ℂ) : ‖orbitSpinor z - orbitSpinor w‖ = ‖z - w‖ := by
  rw [← norm_orbitSpinor]
  congr 1
  ext <;> simp [orbitSpinor_components]
  ring

/-- The spinor of the polynomials at an end has their phase. -/
private theorem HasSheets.exists_norm_tubeSpinor_sub_le {T : LinearTube e} {ν ς S κ : ℝ} {m : ℕ}
    {c : Fin m → ℝ × ℝ → ℂ} {a : Fin m → ℂ → ℂ} (ha : HasSheets T ν ς S c a)
    (hc : ∀ j, ∃ δ > 0, HasDecay δ (c j)) (hκ : 0 < κ) (hς : ς = 1 ∨ ς = -1) {β η : ℝ} (hβ : 0 < β)
    (hη : 0 < η) : ∃ S₁ ρ₀ : ℝ, ∀ (ρ k : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ →
      IsNearPotential κ ρ T.period (ς * ν * T.period) S 1 (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ (s : ℝ) (p : ℝ × ℂ), S₁ ≤ ς * s →
      ‖p.2‖ ≤ T.radius → β ≤ ‖endPolynomial T c (ς * s) p‖ →
      ‖tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p -
        (ρ * √(2 * κ) / ‖endPolynomial T c (ς * s) p‖) •
          orbitSpinor (exp ((k - m * ν : ℝ) * p.1 * I) * endPolynomial T c (ς * s) p)‖ ≤ η * ρ := by
  obtain ⟨d, hd⟩ : ∃ d, d = min 1 (β / 2) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (β / 2) (η * β / (4 * (√(2 * κ) + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  obtain ⟨hδβ, hδη⟩ := le_min_iff.1 hδ.le
  obtain ⟨C, ρ₀, h0, h⟩ := ha.isSheets.exists_norm_field_sub_le T.period_pos hκ hς (J := ∅)
    (by simp) hd0 ν 0
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 ((ha.eventually_le hc hd0).and ((ha.eventually_le hc
    hδ0).and (eventually_gt_atTop (S + d))))
  refine ⟨S₁, max ρ₀ (2 * |C| / η), fun ρ k g hρ hg hgv s p hs hp hE => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le (h0.trans hρ1)
  obtain ⟨h1, h2, h3⟩ := hS₁ _ hs
  obtain ⟨E, hEe⟩ : ∃ E, E = endPolynomial T c (ς * s) p := ⟨_, rfl⟩
  rw [← hEe] at hE ⊢
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = p.2 ^ m + ∑ j, c j (ς * s, p.1) * p.2 ^ (j : ℕ) := ⟨_, rfl⟩
  have h4 := (h2 p.1).2 p.2 hp
  have hχ0 : 0 ≤ T.cutoff (2 * p.2) := Real.smoothTransition.nonneg _
  have hχ1 : T.cutoff (2 * p.2) ≤ 1 := Real.smoothTransition.le_one _
  have hQE : ‖Q - E‖ ≤ δ := by
    have h5 : Q - E = (1 - T.cutoff (2 * p.2)) • ∑ j, c j (ς * s, p.1) * p.2 ^ (j : ℕ) := by
      rw [hQ, hEe, endPolynomial]
      module
    rw [h5, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hχ1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hχ0)).trans h4
  have hEm : ‖E‖ ≤ ‖p.2‖ ^ m + δ := by
    rw [hEe, endPolynomial]
    refine (norm_add_le _ _).trans (add_le_add (norm_pow _ _).le ?_)
    rw [norm_smul, Real.norm_of_nonneg hχ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans h4
  have hsheet (i : Fin m) : d ≤ ‖exp (-(ν * p.1 * I)) * p.2 - a i ⟨ς * s, ς * p.1⟩‖ := by
    have h5 : 2 * d ≤ ‖p.2‖ := by
      by_contra! h5
      rw [hd, mul_div_cancel₀ _ two_ne_zero, lt_min_iff] at h5
      have h6 := pow_le_of_le_one (norm_nonneg p.2) h5.1.le i.pos.ne'
      linarith
    have h6 := norm_sub_norm_le (exp (-(ν * p.1 * I)) * p.2) (a i ⟨ς * s, ς * p.1⟩)
    rw [norm_mul, show -(ν * p.1 * I) = ((-(ν * p.1) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul] at h6
    rw [show -(ν * p.1 * I) = ((-(ν * p.1) : ℝ) : ℂ) * I by push_cast; ring]
    linarith [(h1 p.1).1 i]
  obtain ⟨-, -, h5⟩ := h ρ g hρ1 hg hgv s p h3 fun i _ => hsheet i
  simp only [Finset.card_empty, pow_zero, potential_one hκ, Real.exp_zero, ofReal_one, mul_one,
    ofReal_zero, zero_mul, exp_zero, one_mul] at h5
  obtain ⟨z, hz⟩ : ∃ z, z = ∏ i ∈ (∅ : Finset (Fin m))ᶜ, ((flatPoint ν ρ s p).2 -
    ρ * a i (ς * (flatPoint ν ρ s p).1)) := ⟨_, rfl⟩
  rw [← hz] at h5
  -- the polynomial in the flat coordinates
  let ζ : ℂ := exp ((-(m * ν * p.1) : ℝ) * I)
  have hζ : ‖ζ‖ = 1 := norm_exp_ofReal_mul_I _
  have hzQ : z = ((ρ ^ m : ℝ) : ℂ) * (ζ * Q) := by
    have h6 : z = (sheetPolynomial ρ a (ς * (flatPoint ν ρ s p).1)).eval (flatPoint ν ρ s p).2 := by
      simp [hz, sheetPolynomial, eval_prod]
    have h7 : ς * (flatPoint ν ρ s p).1 = ⟨ς * s, ς * p.1⟩ := by
      refine Complex.ext ?_ ?_ <;> simp [flatPoint]
    have h8 : (flatPoint ν ρ s p).2 = ρ * (exp (-(ν * p.1 * I)) * p.2) := mul_assoc _ _ _
    have h9 : exp (-(m * ν * p.1 * I)) = ζ := by
      simp only [ζ]
      push_cast
      congr 1
      ring
    rw [h6, h7, h8, eval_sheetPolynomial_mul, ha.eval_eq _ _ _ (by linarith), ← hQ, h9, ofReal_pow]
  have h6 : (ρ * √(2 * κ) / ‖z‖) • orbitSpinor z =
      (ρ * √(2 * κ)) • orbitSpinor (ζ * (‖Q‖⁻¹ • Q)) := by
    rw [hzQ, norm_mul, norm_mul, hζ, one_mul, norm_real, Real.norm_of_nonneg (by positivity),
      orbitSpinor_ofReal_mul, smul_smul, mul_smul_comm, real_smul, orbitSpinor_ofReal_mul,
      smul_smul]
    congr 1
    field_simp
  have h7 : tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p =
      spinorSMul ![-1, 0, 0] (exp ((k * p.1 : ℝ) * I)) (tubeSpinor κ ν 0 ρ
        (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p) := by
    simp only [tubeSpinor, smul_orbitSpinor, spinorSMul_orbitSpinor]
    congr 1
    push_cast
    rw [zero_mul, zero_mul, exp_zero]
    ring
  have h8 : (ρ * √(2 * κ) / ‖E‖) • orbitSpinor (exp ((k - m * ν : ℝ) * p.1 * I) * E) =
      spinorSMul ![-1, 0, 0] (exp ((k * p.1 : ℝ) * I))
        ((ρ * √(2 * κ)) • orbitSpinor (ζ * (‖E‖⁻¹ • E))) := by
    simp only [smul_orbitSpinor, spinorSMul_orbitSpinor, ζ, real_smul]
    have h9 : exp ((k - m * ν : ℝ) * p.1 * I) =
        exp ((k * p.1 : ℝ) * I) * exp ((-(m * ν * p.1) : ℝ) * I) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rw [h9]
    congr 1
    push_cast
    ring
  rw [h7, h8, norm_spinorSMul_sub (by simp) (norm_exp_ofReal_mul_I _)]
  rw [h6] at h5
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add_left h5 _).trans ?_)
  rw [← smul_sub, norm_smul, norm_orbitSpinor_sub, ← mul_sub,
    Real.norm_of_nonneg (by positivity : 0 ≤ ρ * √(2 * κ)), norm_mul, hζ, one_mul]
  have hE0 : E ≠ 0 := norm_pos_iff.1 (hβ.trans_le hE)
  have h9 : ‖‖Q‖⁻¹ • Q - ‖E‖⁻¹ • E‖ ≤ 2 * δ / β := (norm_inv_smul_sub_le Q hE0).trans (by gcongr)
  have h10 : √(2 * κ) * (2 * δ / β) ≤ η / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδη
    rw [← mul_div_assoc, div_le_iff₀ hβ]
    linarith
  have h11 : C / ρ ≤ η / 2 * ρ := by
    rw [div_le_iff₀ hη] at hρ2
    refine (div_le_div_of_nonneg_right (le_abs_self C) hρ0.le).trans
      ((div_le_self (abs_nonneg C) (h0.trans hρ1)).trans (by linarith))
  calc _ ≤ η / 2 * ρ + ρ * √(2 * κ) * (2 * δ / β) := by gcongr
    _ = η / 2 * ρ + ρ * (√(2 * κ) * (2 * δ / β)) := by ring
    _ ≤ η / 2 * ρ + ρ * (η / 2) := by gcongr
    _ = η * ρ := by ring

/-- The section at an end in the closed tube. -/
private theorem eq_orbitSpinor_of_norm_le {T : LinearTube e} {σ : Y → ℍ[ℝ]} (hσ : Continuous σ)
    {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ} {s : ℝ} {x : ℝ → ℂ}
    (h : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius / 2 → σ (T p) = orbitSpinor (x p.1 * endPolynomial T c s p))
    {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ T.radius / 2) :
    σ (T p) = orbitSpinor (x p.1 * endPolynomial T c s p) := by
  have hr := T.radius_pos
  have h1 : EqOn (fun z => σ (T (p.1, z))) (fun z => orbitSpinor (x p.1 *
      endPolynomial T c s (p.1, z))) (closedBall 0 (T.radius / 2)) := by
    refine EqOn.of_subset_closure (s := ball 0 (T.radius / 2))
      (fun z hz => h (p.1, z) (mem_ball_zero_iff.1 hz)) (fun z hz => ?_) ?_ ball_subset_closedBall
      (closure_ball 0 (half_pos hr).ne').symm.subset
    · exact (ContinuousAt.comp hσ.continuousAt (ContinuousAt.comp (g := T) (f := fun z => (p.1, z))
        (LinearTube.contMDiffAt ((mem_closedBall_zero_iff.1 hz).trans_lt
          (half_lt_self hr))).continuousAt (by fun_prop))).continuousWithinAt
    · have h1 := (T.contDiff_cutoff).continuous
      refine Continuous.continuousOn (contDiff_orbitSpinor.continuous.comp ?_)
      simp only [endPolynomial]
      fun_prop
  exact h1 (mem_closedBall_zero_iff.2 hp)

variable [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hn hn1

/-- The phase of the spinor where the zeros are simple. -/
private theorem exists_norm_sub_smul_le {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f)
    {Ω : Set (ℝ × Y)} {σ₀ σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B) {ε : ℝ}
    (hε : 0 < ε) (hp : IsPositiveMultiple Ω ε σ₀ σ) (M : ℝ) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ t y, (t, y) ∈ Ω → ε ≤ ‖σ₀ t y‖ → ∀ (μ : ℝ) (φ : ℍ[ℝ]), 0 ≤ μ →
      μ ≤ M → ‖φ - √μ • vortexSpinor κ f ρ σ B t y‖ ≤ 1 →
        ‖φ - (ρ * √(2 * κ * μ) / ‖σ₀ t y‖) • σ₀ t y‖ ≤ C := by
  obtain ⟨C₀, d, hd, hp⟩ := hp
  obtain ⟨C, ρ₀, h⟩ := hσ.exists_norm_sub_vacuumForm_le hn hn1 hv hv1 hκ hf (mul_pos hd hε)
  refine ⟨1 + √M * |C|, max ρ₀ 1, fun ρ hρ t y hy hεy μ φ hμ0 hμ hφ => ?_⟩
  obtain ⟨hρ₀, hρ1⟩ := max_le_iff.1 hρ
  obtain ⟨a, hda, -, -, -, ha⟩ := hp (t, y) hy
  have h1 : σ t y = a • σ₀ t y := ha hεy
  have ha0 : 0 < a := hd.trans_le hda
  have h2 := (h ρ hρ₀ t y (by
    rw [h1, norm_smul, Real.norm_of_nonneg ha0.le]
    exact mul_le_mul hda hεy hε.le ha0.le)).2
  have h3 : (ρ * √(2 * κ * μ) / ‖σ₀ t y‖) • σ₀ t y =
      √μ • (ρ * √(2 * κ) / ‖σ t y‖) • σ t y := by
    rw [h1, norm_smul, Real.norm_of_nonneg ha0.le, Real.sqrt_mul (by positivity), smul_smul,
      smul_smul]
    congr 1
    field_simp
  rw [h3]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hφ ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt hμ) (h2.trans ((div_le_div_of_nonneg_right (le_abs_self C)
    (by linarith)).trans (div_le_self (abs_nonneg C) hρ1))) (norm_nonneg _) (Real.sqrt_nonneg _)


variable [T2Space Y] {J : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y}
  {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  {σ₀ : ℝ → Y → ℍ[ℝ]} (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) {κ : ℝ} (hκ : 0 < κ)
  {f : ℂ → ℝ} (hf : IsProfile κ f)

include h hκ hf

/-- The phase of the spinor at one end. -/
private theorem StillSet.HasSurface.exists_gauge {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {M : ι → ℕ}
    {α : (i : ι) → Fin (M i) → ℂ → ℂ} (hα : IsSheetedEnd T ν ς α σ₀) {s : Y → ℍ[ℝ]}
    (hs : TendstoUniformly (fun t y => σ₀ (ς * t) y) s atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ S₀ : ℝ, ∀ {S S' K : ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}, S₀ ≤ S →
      (∀ t, S' ≤ t → ∀ y ∉ interior N.carrier,
        (∀ i, 1 < M i → y ∉ (T i).image ((T i).radius / 2)) → (ς * t, y) ∈ Ω) →
      IsNormalSection he u v Ω σ P B → IsPositiveMultiple Ω ε σ₀ σ →
      ∃ S₁ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ {A φ : ℝ → Y → ℍ[ℝ]},
        (∀ i, 1 < M i → ∃ (g : ℂ → ℂ → ℝ) (R : Set (ℝ × ℝ × ℂ)),
          IsNearPotential κ ρ (T i).period (ς * ν i * (T i).period) S 1
            (sheetPolynomial ρ (α i)) g ∧ IsEndVortex κ ρ S (sheetPolynomial ρ (α i)) g ∧
          IsNearTubeField he u (T i) κ (ν i) ρ 1 K R (fun b => sheetPolynomial ρ (α i) (ς * b))
            (fun b => g (ς * b)) A φ ∧
          ∀ t p, S < ς * t → ‖p.2‖ < 2 / 3 * (T i).radius → (t, p) ∈ R) →
        (∀ p ∈ Ω, ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ 1) →
        ∀ t, S₁ ≤ t → ∃ q ∈ gaugeGroup Y, (∀ y, (∀ i, y ∉ (T i).image (T i).radius) → q y = 1) ∧
          ∀ y ∉ interior N.carrier, δ ≤ ‖s y‖ →
            ‖spinorSMul (direction he u y) (q y) (φ (ς * t) y) -
              (ρ * √(2 * κ * μ (ς * t) y) / ‖s y‖) • s y‖ ≤ δ * ρ := by
  have hςς (x : ℝ) : ς * (ς * x) = x := by obtain rfl | rfl := hς <;> ring
  have hςa (x : ℝ) : |ς * x| = |x| := by obtain rfl | rfl := hς <;> simp
  choose c₁ S₁ hc₁ h1 using fun i =>
    h.exists_le_norm i ((T i).radius / 2) (half_lt_self (T i).radius_pos)
  obtain ⟨c₂, hc₂⟩ := Finite.exists_ge fun i => (⟨c₁ i, hc₁ i⟩ : {x : ℝ // 0 < x})
  obtain ⟨S₂, hS₂⟩ := Finite.exists_le S₁
  obtain ⟨c, d, S₀, hα⟩ := hα
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min (c₂ : ℝ) (δ / 2)) 1 := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (lt_min c₂.2 (half_pos hδ)) one_pos
  obtain ⟨hε1, hε3⟩ := le_min_iff.1 hε.le
  obtain ⟨hε1, hε2⟩ := le_min_iff.1 hε1
  obtain ⟨L, hL⟩ := h.isSteady_length.exists_norm_le []
  obtain ⟨m₀, hm₀, hμ⟩ := h.exists_pos
  have hμL (t y) : μ t y ≤ L := (le_abs_self _).trans (hL t y)
  refine ⟨ε, hε0, hε3, S₀, fun {S S' K Ω σ P B} hS hΩ hσ hp => ?_⟩
  obtain ⟨C, ρ₁, hout⟩ := exists_norm_sub_smul_le hn hn1 h.isSteady_field.contMDiff
    h.dotProduct_self hκ hf hσ hε0 hp L
  obtain ⟨W, hW⟩ : ∃ W, W = √(2 * κ) := ⟨_, rfl⟩
  have hW0 : 0 < W := hW ▸ by positivity
  obtain ⟨δ', hδ', hg⟩ := VortexEnd.exists_gauge he (T := fun i : {i // 1 < M i} => T i)
    (h.disjoint_tube.comp_of_injective Subtype.val_injective) hn1 K hW0 (half_pos hδ)
  have htube (i : {i // 1 < M i}) := HasSheets.exists_norm_tubeSpinor_sub_le (S := S)
    (ha := ⟨((hα i).2.1 i.2).isSheets.mono hS,
      fun s t z hs => ((hα i).2.1 i.2).eval_eq s t z (hS.trans_lt hs)⟩)
    (hα i).1 hκ hς hε0 (half_pos hδ')
  choose S₃ ρ₃ htube using htube
  obtain ⟨S₄, hS₄⟩ := Finite.exists_le S₃
  obtain ⟨ρ₄, hρ₄⟩ := Finite.exists_le ρ₃
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min (δ / 2) (δ ^ 2 / (4 * (√(2 * κ * L) + 1))) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := hζ ▸ by positivity
  obtain ⟨hζ1, hζ2⟩ := le_min_iff.1 hζ.le
  obtain ⟨S₅, hS₅⟩ := eventually_atTop.1 (tendstoUniformly_iff.1 hs ζ hζ0)
  refine ⟨max S' (max S₄ (max S₅ (max (S₂ + 1) (S + 1)))),
    max ρ₁ (max ρ₄ (max 1 ((|C| + 2) / δ'))), fun ρ hρ A φ htub hsim t ht => ?_⟩
  simp only [max_le_iff] at hρ ht
  obtain ⟨hρ₁, hρ₄', hρ1, hρC⟩ := hρ
  obtain ⟨ht', ht₄, ht₅, ht₂, htS⟩ := ht
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  rw [div_le_iff₀ hδ'] at hρC
  have hst (y) : ‖σ₀ (ς * t) y - s y‖ < ζ := by
    rw [← dist_eq_norm, dist_comm]
    exact hS₅ t ht₅ y
  choose g R hgp hgv hA hR using fun i : {i // 1 < M i} => htub i i.2
  choose k₁ θ hk₁ hk₁' hθ hθK hA using hA
  have hTN {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) : T i p ∉ interior N.carrier := fun h' =>
    disjoint_left.1 (h.disjoint_domain i) (.inr (N.carrier_subset_domain (interior_subset h')))
      ⟨p, hp, rfl⟩
  -- the section in the tubes
  have hE (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ (T i).radius / 2) : σ₀ (ς * t) (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) *
        endPolynomial (T i) (c i) t p) :=
    eq_orbitSpinor_of_norm_le (x := fun x => exp (2 * Real.pi * I * d i * x / (T i).period))
      (h.isSteady.contMDiff.continuous.comp (by fun_prop : Continuous fun y => (ς * t, y)))
      (fun p hp => (hα i).2.2 t p (by linarith) hp) hp
  have hdiv (x y : ℍ[ℝ]) : ‖ρ⁻¹ • x - y‖ = ρ⁻¹ * ‖x - ρ • y‖ := by
    rw [← Real.norm_of_nonneg (inv_pos.2 hρ0).le, ← norm_smul, smul_sub, inv_smul_smul₀ hρ0.ne',
      Real.norm_of_nonneg (inv_pos.2 hρ0).le]
  have hw {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) (h0 : ε ≤ ‖σ₀ (ς * t) (T i p)‖) :
      ‖(√(2 * κ * μ (ς * t) (T i p)) / ‖σ₀ (ς * t) (T i p)‖) • σ₀ (ς * t) (T i p)‖ = W := by
    rw [h.length_eq_one i _ p hp, mul_one, ← hW, norm_smul, norm_div, norm_norm,
      div_mul_cancel₀ _ (hε0.trans_le h0).ne', Real.norm_of_nonneg hW0.le]
  refine (hg (D := {y | y ∉ interior N.carrier ∧ ε ≤ ‖σ₀ (ς * t) y‖})
    (φ := fun y => ρ⁻¹ • φ (ς * t) y)
    (w := fun y => (√(2 * κ * μ (ς * t) y) / ‖σ₀ (ς * t) y‖) • σ₀ (ς * t) y)
    (θ := fun i => θ i (ς * t))
    (c := fun i => k₁ i - M i * ν i - 2 * Real.pi * d i / (T i).period) (fun i => ⟨?_, fun y => ?_⟩)
    (fun y hy hyT => ?_) (fun i p hp hpD => ?_) fun i p hp => ?_).imp fun q ⟨hq, hq1, hqD⟩ =>
      ⟨hq, fun y hy => hq1 y fun i => hy i, fun y hy hsy => ?_⟩
  · exact (hθ i).comp (contMDiff_const.prodMk contMDiff_id)
  · exact ⟨hθK i [] (by simp) _ y, fun j => by
      simpa [pathDerivs, pathDeriv_unit_succ] using hθK i [j.succ] (by simp) (ς * t) y⟩
  · have h2 := hΩ t ht' y hy.1 fun i hi => hyT ⟨i, hi⟩
    have h3 := hout ρ hρ₁ _ _ h2 hy.2 (μ (ς * t) y) (φ (ς * t) y) (hm₀.le.trans (hμ _ _)) (hμL _ _)
      (hsim _ h2)
    rw [hdiv, inv_mul_le_iff₀ hρ0, smul_smul, ← mul_div_assoc]
    linarith [le_abs_self C]
  · have hpT := hp.trans_lt (half_lt_self (T i).radius_pos)
    refine ⟨(hw hpT hpD.2).le, ?_⟩
    have h2 := (hA i (ς * t) p (hR i _ p (by rw [hςς]; linarith)
      (hp.trans_lt (by linarith [(T i).radius_pos])))).2
    have h3 := htube i ρ (k₁ i) (g i) ((hρ₄ i).trans hρ₄') (hgp i) (hgv i) (ς * t) p
      (by rw [hςς]; exact (hS₄ i).trans ht₄) hpT.le
    obtain ⟨x, hx⟩ : ∃ x, x = ‖σ₀ (ς * t) (T i p)‖ := ⟨_, rfl⟩
    have h4 : x = ‖endPolynomial (T i) (c i) t p‖ := by
      have h4 : exp (2 * Real.pi * I * d i * p.1 / (T i).period) =
          exp ((2 * Real.pi * d i * p.1 / (T i).period : ℝ) * I) := by
        push_cast
        ring_nf
      rw [hx, hE i p hp, norm_orbitSpinor, norm_mul, h4, norm_exp_ofReal_mul_I, one_mul]
    rw [hςς, ← h4] at h3
    have h5 : ρ • spinorSMul (direction he u (T i p)) (exp ((θ i (ς * t) (T i p) +
        (k₁ i - M i * ν i - 2 * Real.pi * d i / (T i).period) * p.1 : ℝ) * I))
          ((√(2 * κ * μ (ς * t) (T i p)) / x) • σ₀ (ς * t) (T i p)) =
        spinorSMul (direction he u (T i p)) (exp (θ i (ς * t) (T i p) * I))
          ((ρ * √(2 * κ) / x) • orbitSpinor (exp ((k₁ i - M i * ν i : ℝ) * p.1 * I) *
            endPolynomial (T i) (c i) t p)) := by
      rw [hE i p hp, h.length_eq_one i _ p hpT, mul_one, (h.isAdapted i 0).direction_eq p hpT,
        spinorSMul_smul, spinorSMul_smul, spinorSMul_orbitSpinor, spinorSMul_orbitSpinor, smul_smul,
        ← mul_div_assoc, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
      congr 4
      push_cast
      ring
    rw [hdiv, inv_mul_le_iff₀ hρ0, ← hx, h5]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h2
      ((norm_spinorSMul_sub (hn1 _) (norm_exp_ofReal_mul_I _) _ _).trans_le (h3 ?_))).trans ?_)
    · exact hpD.2.trans_eq hx.symm
    · linarith [abs_nonneg C]
  · have hpT := hp.trans_lt (half_lt_self (T i).radius_pos)
    have h2 := hε1.trans ((Subtype.coe_le_coe.2 (hc₂ i)).trans (h1 i (ς * t) p ?_ hp.ge hp.le))
    · exact ⟨⟨hTN hpT, h2⟩, hw hpT h2⟩
    · rw [hςa]
      linarith [le_abs_self t, hS₂ i]
  · have h2 : ε ≤ ‖σ₀ (ς * t) y‖ := by
      have h2 := norm_sub_norm_le (s y) (σ₀ (ς * t) y)
      rw [norm_sub_rev] at h2
      linarith [hst y]
    have h3 := hqD y ⟨hy, h2⟩
    rw [spinorSMul_smul, hdiv, inv_mul_le_iff₀ hρ0] at h3
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add_left h3 _).trans ?_)
    have h4 : ρ • (√(2 * κ * μ (ς * t) y) / ‖σ₀ (ς * t) y‖) • σ₀ (ς * t) y -
        (ρ * √(2 * κ * μ (ς * t) y) / ‖s y‖) • s y = (ρ * √(2 * κ * μ (ς * t) y)) •
          (‖σ₀ (ς * t) y‖⁻¹ • σ₀ (ς * t) y - ‖s y‖⁻¹ • s y) := by
      simp only [smul_sub, smul_smul, div_eq_mul_inv, mul_assoc]
    have h5 := (norm_inv_smul_sub_le (σ₀ (ς * t) y) (norm_pos_iff.1 (hδ.trans_le hsy))).trans
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hst y).le zero_le_two) hδ hsy)
    have h6 : √(2 * κ * μ (ς * t) y) * (2 * ζ / δ) ≤ δ / 2 := by
      have h6 : √(2 * κ * μ (ς * t) y) ≤ √(2 * κ * L) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hμL _ _) (by positivity))
      rw [le_div_iff₀ (by positivity)] at hζ2
      rw [← mul_div_assoc, div_le_iff₀ hδ]
      nlinarith
    rw [h4, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ρ * (δ / 2) + ρ * √(2 * κ * μ (ς * t) y) * (2 * ζ / δ) := by gcongr
      _ = ρ * (δ / 2) + ρ * (√(2 * κ * μ (ς * t) y) * (2 * ζ / δ)) := by ring
      _ ≤ ρ * (δ / 2) + ρ * (δ / 2) := by gcongr
      _ = δ * ρ := by ring

/-- **The phase of the spinor** of approximate solutions along a surface is that of the section at
late times, where it is not small, up to gauge. -/
theorem StillSet.HasSurface.exists_norm_spinorSMul_sub_le {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {s : Y → ℍ[ℝ]} (hs : TendstoUniformly (fun t y => σ₀ (ς * t) y) s atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∃ S₀ : ℝ, ∀ {S l r ε₀ K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]},
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      S₀ ≤ S → 0 < l → (∀ i, 2 * r ≤ (T i).radius) → IsNormalSection he u v Ω σ P B →
      IsPositiveMultiple Ω ε σ₀ σ → ∃ S₁ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ A φ : ℝ → Y → ℍ[ℝ],
        IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε₀ ε K f σ P B a a' A φ → ∀ t, S₁ ≤ t →
          ∃ q ∈ gaugeGroup Y, (∀ y, (∀ i, y ∉ (T i).image (T i).radius) → q y = 1) ∧
            ∀ y ∉ interior N.carrier, δ ≤ ‖s y‖ →
              ‖spinorSMul (direction he u y) (q y) (φ (ς * t) y) -
                (ρ * √(2 * κ * μ (ς * t) y) / ‖s y‖) • s y‖ ≤ δ * ρ := by
  obtain ⟨_, hk⟩ := h.exists_isSheets fun i => (h.disjoint_domain i).mono_left subset_union_left
  have himage {r : ℝ} {i : ι} (hr : 2 * r ≤ (T i).radius) {y : Y}
      (hy : y ∉ (T i).image ((T i).radius / 2)) : y ∉ (T i).image r := fun ⟨p, hp, hpy⟩ =>
    hy ⟨p, lt_of_lt_of_le hp (by linarith : r ≤ (T i).radius / 2), hpy⟩
  obtain rfl | rfl := hς
  · obtain ⟨ε, hε, hε1, S₀, h1⟩ :=
      h.exists_gauge hn hn1 hκ hf (.inl rfl) h.isSheetedEnd_right hs hδ
    refine ⟨ε, hε, S₀, fun {S l r ε₀ K σ P B} => ?_⟩
    intro Ω hS hl hr hσ hp
    obtain ⟨S₁, ρ₀, h1⟩ := h1 (S' := |S + l|) (K := K) (Ω := Ω) hS (fun t ht y hy hyT => ⟨fun i =>
      ⟨fun hi => himage (hr i) (hyT i ((hk i).2.2 hi).2.1), fun _ (ht' : 1 * t < -(S + l)) =>
        (by linarith [neg_le_abs (S + l)] : False).elim,
        fun hi _ => himage (r := 1 / 2 * (T i).radius) (by linarith) (hyT i hi)⟩, hy⟩) hσ hp
    refine ⟨S₁, ρ₀, fun ρ hρ A φ hst => h1 ρ hρ (A := A) (fun i hi => ?_) fun p hp =>
      (hst.norm_sub_le p hp.1 hp.2).2⟩
    obtain ⟨g, hg, hgv, hA⟩ := hst.exists_right i hi
    exact ⟨g, {q | S < q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius}, by simpa using hg.mono hε1, hgv,
      by simpa using hA, fun t p ht hp => ⟨by simpa using ht, hp⟩⟩
  · obtain ⟨ε, hε, hε1, S₀, h1⟩ :=
      h.exists_gauge hn hn1 hκ hf (.inr rfl) h.isSheetedEnd_left hs hδ
    refine ⟨ε, hε, S₀, fun {S l r ε₀ K σ P B} => ?_⟩
    intro Ω hS hl hr hσ hp
    obtain ⟨S₁, ρ₀, h1⟩ := h1 (S' := |S + l|) (K := K) (Ω := Ω) hS (fun t ht y hy hyT => ⟨fun i =>
      ⟨fun hi => himage (hr i) (hyT i ((hk i).2.2 hi).1),
        fun hi _ => himage (r := 1 / 2 * (T i).radius) (by linarith) (hyT i hi),
        fun _ (ht' : S + l < -1 * t) => (by linarith [neg_abs_le (S + l)] : False).elim⟩, hy⟩) hσ hp
    refine ⟨S₁, ρ₀, fun ρ hρ A φ hst => h1 ρ hρ (A := A) (fun i hi => ?_) fun p hp =>
      (hst.norm_sub_le p hp.1 hp.2).2⟩
    obtain ⟨g, hg, hgv, hA⟩ := hst.exists_left i hi
    exact ⟨g, {q | q.1 < -S ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius}, by simpa using hg.mono hε1, hgv,
      by simpa using hA, fun t p ht hp => ⟨show t < -S by linarith, hp⟩⟩

end SeibergWitten.VortexEnd
