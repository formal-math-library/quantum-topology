import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.PlanarAlgebra.Sphere.Move
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.AllTangles

/-!
# Images of networks under diffeomorphisms of the sphere
-/

open Set Metric Filter Topology FurtherNotions.PlanarIsotopy ShadedPlanar
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {S : Set ℂ} {z : ℂ} {s t r : ℝ} {A B : Set ℝ}
  {w : List (Slice ι)}

/-- A bounded set of strings with discs about its vertices is carried onto a drawing by a
diffeomorphism of the plane that fixes all points far away. -/
theorem exists_image_isDrawing [Finite ι] {ρ : ι → ℝ} (hS : IsCompact S)
    (h : HasRoundDiscs X v ρ S) (hc : ∀ z ∈ S, (∃ i, v i = z) ∨ IsCurveAt S z) :
    ∃ (f : ℂ ≃ₜ ℂ) (R : ℝ) (w : List (Slice ι)) (v' : ι → ℂ) (ρ' : ι → ℝ),
      PlaneDiffeo.IsOrientedDiffeo f ∧ (∀ z, R ≤ ‖z‖ → f z = z) ∧
      (∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → f (v i + ρ i * z) = v' i + ρ' i * z) ∧
      HasRoundDiscs X v' ρ' (f '' S) ∧ IsDrawing X v' (-1 / 2) (1 / 2) (1 / 2) ∅ w ∅ (f '' S) ∧
      (discs w).Nodup ∧ ∀ i, i ∈ discs w := by
  obtain ⟨M, hM1, hM⟩ := hS.isBounded.subset_closedBall_lt 1 0
  have hM0 : 0 < M := one_pos.trans hM1
  obtain ⟨l, hl0, hl⟩ : ∃ l : ℝ, 0 < l ∧ l * M < 1 / 2 :=
    ⟨1 / (4 * M), by positivity, by field_simp; norm_num⟩
  have hl1 : l < 1 := by nlinarith
  obtain ⟨θ, hθ, hθ1, hθ2⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation (0 : ℂ) hl0 hM0
    (lt_add_one M) (show l * M < M + 1 by linarith)
  have hθ' : ∀ z : ℂ, ‖z‖ ≤ M → θ z = l * z := fun z hz => by
    rw [hθ1 z (by rwa [dist_zero_right]), sub_zero, zero_add, Complex.real_smul]
  have hlc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl0.ne'
  -- the discs are scaled
  have hmem : ∀ i, ∀ z ∈ closedBall (l * v i) (2 * (l * ρ i)),
      ∃ y ∈ closedBall (v i) (2 * ρ i), θ y = z ∧ l * y = z := fun i z hz => by
    have h1 : z / l ∈ closedBall (v i) (2 * ρ i) := by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      rw [show z / l - v i = (z - l * v i) / l by field_simp, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hl0.le, div_le_iff₀ hl0]
      linarith
    have h2 : l * (z / l) = z := mul_div_cancel₀ z hlc
    refine ⟨_, h1, ?_, h2⟩
    rw [hθ' _ ((mem_ball_zero_iff.1 (h.subset_ball i h1)).le.trans hM1.le), h2]
  have hsmall : ∀ z ∈ θ '' S, ‖z‖ < 1 / 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 (hM hz)
    rw [hθ' z h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]
    exact (mul_le_mul_of_nonneg_left h1 hl0.le).trans_lt hl
  have hD : HasRoundDiscs X (fun i => l * v i) (fun i => l * ρ i) (θ '' S) := by
    refine ⟨fun i => mul_pos hl0 (h.pos i), fun i z hz => ?_, fun i z hz => ?_, fun i j hij => ?_⟩
    · obtain ⟨y, hy, rfl, hy'⟩ := hmem i z hz
      rw [θ.injective.mem_set_image, h.mem_iff i y hy, ← hy', ← mul_sub, mul_mem_cone_iff hl0]
    · obtain ⟨y, hy, -, rfl⟩ := hmem i z hz
      have h1 := mem_ball_zero_iff.1 (h.subset_ball i hy)
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]
      nlinarith [norm_nonneg y]
    · refine disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨y, hy, -, rfl⟩ := hmem i z hz
      obtain ⟨y', hy', -, h1⟩ := hmem j _ hz'
      exact disjoint_left.1 (h.disjoint hij) hy (mul_left_cancel₀ hlc h1 ▸ hy')
  have hK : IsSketch X (fun i => l * v i) 0 (θ '' S) := by
    have himp : ∀ z : ℂ, 1 / 2 ≤ |z.im| → z ∉ θ '' S := fun z hz hz' =>
      (hz.trans (Complex.abs_im_le_norm z)).not_gt (hsmall z hz')
    refine ⟨(hS.image θ.continuous).isClosed, fun z hz => (Complex.abs_re_le_norm z).trans_lt
      (hsmall z hz), fun z hz => himp z (le_abs.2 (Or.inr (by linarith))), fun z hz =>
      iff_of_false (himp z (le_abs.2 (Or.inl hz))) (fun ⟨j, hj, _⟩ => (Nat.not_lt_zero j hj)),
      fun i j hij => ?_, fun i => ?_, ?_⟩
    · by_contra hne
      refine disjoint_left.1 (h.disjoint hne) (mem_closedBall_self (by linarith [h.pos i])) ?_
      rw [mul_left_cancel₀ hlc hij]
      exact mem_closedBall_self (by linarith [h.pos j])
    · filter_upwards [closedBall_mem_nhds (l * v i) (show 0 < 2 * (l * ρ i) by
        linarith [hD.pos i])] with z hz
      exact hD.mem_iff i z hz
    · rintro _ ⟨z, hz, rfl⟩
      refine (hc z hz).imp (fun ⟨i, hi⟩ => ⟨i, ?_⟩) fun h => h.image (isOrientedDiffeo_iff.2 hθ)
      rw [← hi, hθ']
      exact (mem_ball_zero_iff.1 (h.subset_ball i
        (mem_closedBall_self (by linarith [h.pos i])))).le.trans hM1.le
  obtain ⟨w, v', S', hC, hw, hd, hi⟩ := hK.exists_isDrawing
  obtain ⟨ρ', hS'⟩ := hD.exists_of_isCarried hC
  obtain ⟨ψ, hψ, hψ1, rfl, hψd⟩ := hD.exists_image_eq hS'
    (hC.mono (by norm_num) (by norm_num) (by norm_num) le_rfl)
  have himg : θ.trans ψ '' S = ψ '' (θ '' S) := image_comp ψ θ S
  have hw' : ends 0 = ∅ := eq_empty_of_forall_notMem fun x ⟨j, hj, _⟩ => Nat.not_lt_zero j hj
  rw [hw'] at hw
  refine ⟨θ.trans ψ, M + 1, w, v', ρ', hθ.trans (isOrientedDiffeo_iff.1 hψ), fun z hz => ?_,
    fun i z hz => ?_, himg ▸ hS', himg ▸ hw, hd, hi⟩
  · rw [Homeomorph.trans_apply, hθ2 z (by rwa [dist_zero_right]), hψ1 z (by linarith)]
  · have h1 : v i + ρ i * z ∈ closedBall (v i) (2 * ρ i) := by
      rw [mem_closedBall, IsSameDisc.dist_eq (h.pos i), mul_comm]
      exact mul_le_mul_of_nonneg_right (hz.trans one_le_two) (h.pos i).le
    rw [Homeomorph.trans_apply, hθ' _ ((mem_ball_zero_iff.1 (h.subset_ball i h1)).le.trans hM1.le),
      ← (hψd i).2 z hz]
    push_cast
    exact congrArg ψ (by ring)

end FurtherNotions.PlanarIsotopy

namespace PlanarAlgebra

/-- The image of a set of the plane under a map of the sphere, seen in the plane. -/
def planeImage (g : TwoSphere → TwoSphere) (S : Set ℂ) : Set ℂ :=
  toSphere ⁻¹' (g '' (toSphere '' S))

variable {S : Set ℂ} {z w : ℂ} (φ : TwoSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ TwoSphere)

/-- A diffeomorphism of the sphere is smooth in the plane, where its values are not at infinity. -/
theorem contDiffAt_read (hz : φ (toSphere z) ≠ infinity) :
    ContDiffAt ℝ ∞ (fun z => ofSphere (φ (toSphere z))) z :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiffOn_ofSphere.contMDiffAt
    (isOpen_compl_singleton.mem_nhds hz)).comp z ((φ.contMDiff.comp contMDiff_toSphere) z))

/-- **A diffeomorphism of the sphere carries smooth curves onto smooth curves.** -/
theorem isCurveAt_planeImage (h : IsCurveAt S z) (hw : φ (toSphere z) = toSphere w) :
    IsCurveAt (planeImage φ S) w := by
  obtain ⟨c, u, hc, hd, rfl, hm⟩ := h
  have h1 : ∀ᶠ t in 𝓝 u, φ (toSphere (c t)) ≠ infinity :=
    (φ.continuous.comp
      (contMDiff_toSphere.continuous.comp hc.continuous)).continuousAt.eventually_ne
        (by simp [hw, toSphere_ne_infinity])
  obtain ⟨k, hk, hk'⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := fun t => ofSphere (φ (toSphere (c t)))) (h1.mono fun t ht =>
      (contDiffAt_read φ ht).comp t hc.contDiffAt)
  have hu : k u = w := hk'.self_of_nhds.trans ((congrArg ofSphere hw).trans (ofSphere_toSphere w))
  refine ⟨k, u, hk, fun h0 => hd ?_, hu, ?_⟩
  · have h2 : (fun t => ofSphere (φ.symm (toSphere (k t)))) =ᶠ[𝓝 u] c := by
      filter_upwards [h1, hk'] with t h2 h3
      rw [h3, toSphere_ofSphere h2, φ.symm_apply_apply, ofSphere_toSphere]
    have h3 : φ.symm (toSphere (k u)) ≠ infinity := by
      rw [hu, ← hw, φ.symm_apply_apply]
      exact toSphere_ne_infinity _
    have h4 := ((contDiffAt_read φ.symm h3).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt u (hk.differentiable (by simp) u).hasDerivAt
    rw [h0, map_zero] at h4
    exact (h4.congr_of_eventuallyEq h2.symm).deriv
  · refine Filter.map_injective toSphere_injective ?_
    rw [planeImage, isOpenEmbedding_toSphere.map_nhdsWithin_preimage_eq, Filter.map_map, ← hw]
    have h2 : IsEmbedding φ := φ.toHomeomorph.isEmbedding
    rw [← h2.map_nhdsWithin_eq, ← isOpenEmbedding_toSphere.isEmbedding.map_nhdsWithin_eq, ← hm,
      Filter.map_map, Filter.map_map]
    refine Filter.map_congr ?_
    filter_upwards [h1, hk'] with t h3 h4
    rw [Function.comp_apply, h4, toSphere_ofSphere h3]
    rfl

section GeneralPosition

variable {ι : Type} {X : ι → ShadedPlanar.Colour} {s : Bool} {T : Picture X (s, 0)} {v : ι → ℂ}
  {ρ : ι → ℝ} {S : Set ℂ} {p : ℂ}

/-- **General position on the sphere.** A closed picture is drawn in the plane, and `p` is a point
of the plane off the drawing. A smooth isotopy of the sphere carries `p` to the point at infinity
and the drawing onto a drawing of a list of slices. -/
theorem exists_isIsotopyEnd_isDrawing [Finite ι] (h : IsRoundDrawing T v (fun i => 2 * ρ i) S)
    (hpS : p ∉ S) (hp : ∀ i, p ∉ closedBall (v i) (2 * ρ i)) :
    ∃ (g : TwoSphere → TwoSphere) (w' : List (Slice ι)) (v' : ι → ℂ) (ρ' : ι → ℝ) (S' : Set ℂ),
      IsIsotopyEnd g ∧ g (toSphere p) = infinity ∧ g '' (toSphere '' S) = toSphere '' S' ∧
      (∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → g (toSphere (v i + ρ i * z)) = toSphere (v' i + ρ' i * z)) ∧
      HasRoundDiscs X v' ρ' S' ∧ IsDrawing X v' (-1 / 2) (1 / 2) (1 / 2) ∅ w' ∅ S' ∧
      (discs w').Nodup ∧ ∀ i, i ∈ discs w' := by
  have hS : IsCompact S := by
    have h0 : IsCompact (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Icc (-1 / 2 : ℝ) (1 / 2)) :=
      isCompact_Icc.reProdIm isCompact_Icc
    refine h0.of_isClosed_subset h.isDrawing.isClosed fun z hz => ⟨?_, ?_⟩
    · have h1 := abs_lt.1 (h.isDrawing.abs_re_lt z hz)
      exact ⟨by linarith, h1.2.le⟩
    · refine ⟨le_of_lt (not_le.1 fun h1 => (h.isDrawing.below z h1).1 hz),
        le_of_lt (not_le.1 fun h1 => ?_)⟩
      obtain ⟨j, hj, -⟩ := (h.isDrawing.above z h1).1 hz
      exact Nat.not_lt_zero j hj
  obtain ⟨g, hg, hgp, hgd⟩ := exists_isIsotopyEnd_infinity h hp
  obtain ⟨φ, rfl⟩ := hg.exists_diffeomorph
  have hφ : Function.Injective φ := φ.injective
  have hinf : ∀ z ∈ S, φ (toSphere z) ≠ infinity := fun z hz h1 =>
    hpS (toSphere_injective (hφ (hgp.trans h1.symm)) ▸ hz)
  have himg : toSphere '' planeImage φ S = φ '' (toSphere '' S) := by
    rw [planeImage, image_preimage_eq_of_subset]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact range_toSphere ▸ hinf z hz
  have hdisc : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), z ∈ planeImage φ S ↔ z ∈ S :=
    fun i z hz => by
      rw [planeImage, mem_preimage, ← hgd i z hz, hφ.mem_set_image,
        toSphere_injective.mem_set_image]
  have hS1 : IsCompact (planeImage φ S) := by
    rw [isOpenEmbedding_toSphere.isEmbedding.isCompact_iff, himg]
    exact (hS.image contMDiff_toSphere.continuous).image φ.continuous
  have hpos : ∀ i, 0 < ρ i := fun i => pos_of_mul_pos_right (h.pos i) zero_le_two
  have hsub : ∀ i, closedBall (v i) (2 * ρ i) ⊆ closedBall (v i) (2 * (2 * ρ i)) := fun i =>
    closedBall_subset_closedBall (by linarith [hpos i])
  have hD : HasRoundDiscs X v ρ (planeImage φ S) :=
    ⟨hpos, fun i z hz => (hdisc i z hz).trans (h.mem_iff i z (hsub i hz)),
      fun i => (hsub i).trans (h.subset_ball i), fun i j hij =>
        (h.disjoint hij).mono (hsub i) (hsub j)⟩
  obtain ⟨f, R, w, v', ρ', hf, hfR, hfd, h1, h2, h3⟩ := exists_image_isDrawing hS1 hD (by
    rintro w ⟨_, ⟨z, hz, rfl⟩, hzw⟩
    by_cases hv : ∃ i, v i = z
    · obtain ⟨i, rfl⟩ := hv
      rw [hgd i _ (mem_closedBall_self (by linarith [hpos i]))] at hzw
      exact Or.inl ⟨i, toSphere_injective hzw⟩
    · exact Or.inr (isCurveAt_planeImage φ (h.isDrawing.isCurveAt hz fun i hi => hv ⟨i, hi⟩) hzw))
  obtain ⟨k, hk, hkf, hk0⟩ := exists_isIsotopyEnd_of_plane hf hfR
  refine ⟨k ∘ φ, w, v', ρ', f '' planeImage φ S, hk.comp hg, ?_, ?_, fun i z hz => ?_, h1, h2, h3⟩
  · rw [Function.comp_apply, hgp, hk0]
  · rw [image_comp, ← himg, image_image, image_image]
    exact image_congr fun z _ => hkf z
  · have h4 : v i + ρ i * z ∈ closedBall (v i) (2 * ρ i) := by
      rw [mem_closedBall, IsSameDisc.dist_eq (hpos i), mul_comm]
      exact mul_le_mul_of_nonneg_right (hz.trans one_le_two) (hpos i).le
    rw [Function.comp_apply, hgd i _ h4, hkf, hfd i z hz]

end GeneralPosition

end PlanarAlgebra
