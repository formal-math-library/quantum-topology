/-
Changes of coordinates between tube charts after the square.
-/
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.ConeAngle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Transitions of branched tube charts

Two tube charts differ in the normal coordinate by a smooth family of isometries of the plane,
each a unit complex number times the identity or times the conjugation.  A unit number has a
smooth square root nearby, so the change of coordinates lifts over the square, and the lift
commutes with the sign.

## Main results

* `Manifold.ConeTube.TubeChart.exists_branched_transition`: the lifted change of coordinates.
-/

open Metric Filter Set Function
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace Manifold.ConeTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {p p' : E} {k : ℕ}

/-- Near each point of the image a chart has an inverse, smooth on an open set. -/
theorem TubeChart.exists_inverse_on (c : TubeChart k S p) {q : EuclideanSpace ℝ (Fin k) × ℂ}
    (hq : q ∈ ball 0 c.radius) :
    ∃ (O : Set E) (G : E → EuclideanSpace ℝ (Fin k) × ℂ), IsOpen O ∧ c.map q ∈ O ∧ G (c.map q) = q ∧
      ContDiffOn ℝ ∞ G O ∧ ∀ y ∈ O, G y ∈ ball 0 c.radius ∧ c.map (G y) = y := by
  obtain ⟨G, hG0, -, hev⟩ := c.exists_inverse hq
  obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1 hev
  refine ⟨O, G, hOo, hqO, hG0, fun y hy => ?_, hO⟩
  obtain ⟨G₁, hG₁0, hG₁, hev₁⟩ := c.exists_inverse (hO y hy).1
  rw [(hO y hy).2] at hG₁ hev₁
  refine (hG₁.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hev₁, hOo.mem_nhds hy] with z h1 h2
  exact c.injOn (hO z h2).1 h1.1 ((hO z h2).2.trans h1.2.symm)

/-- Two charts through the same point of the set are joined by a smooth change of the parameter
of the set and a smooth family of isometries of the plane between the frames. -/
theorem TubeChart.exists_frame_change (c : TubeChart k S p) (c' : TubeChart k S p')
    (hc : IsClosed S) {u₀ u₀' : EuclideanSpace ℝ (Fin k)} (hu : u₀ ∈ ball 0 c.radius)
    (hu' : u₀' ∈ ball 0 c'.radius) (he : c.base u₀ = c'.base u₀') :
    ∃ (U : Set (EuclideanSpace ℝ (Fin k))) (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (T : EuclideanSpace ℝ (Fin k) → ℂ →L[ℝ] ℂ),
      IsOpen U ∧ u₀ ∈ U ∧ g u₀ = u₀' ∧ ContDiffOn ℝ ∞ g U ∧ ContDiffOn ℝ ∞ T U ∧
      ∀ u ∈ U, u ∈ ball 0 c.radius ∧ g u ∈ ball 0 c'.radius ∧ c'.base (g u) = c.base u ∧
        (∀ z, c'.frame (g u) (T u z) = c.frame u z) ∧
        ∀ z z', ⟪T u z, T u z'⟫_ℝ = ⟪z, z'⟫_ℝ := by
  have hq : ((u₀', 0) : EuclideanSpace ℝ (Fin k) × ℂ) ∈ ball 0 c'.radius := by
    simpa [mem_ball_zero_iff, Prod.norm_def] using hu'
  obtain ⟨O, G, hO, hqO, hG0, hG, hGspec⟩ := c'.exists_inverse_on hq
  rw [show c'.map (u₀', 0) = c'.base u₀' by simp [TubeChart.map]] at hqO hG0
  set U := ball 0 c.radius ∩ c.base ⁻¹' O with hU
  have hUo : IsOpen U := c.contDiffOn_base.continuousOn.isOpen_inter_preimage isOpen_ball hO
  let g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun u => (G (c.base u)).1
  have hg : ContDiffOn ℝ ∞ g U :=
    contDiff_fst.comp_contDiffOn (hG.comp (c.contDiffOn_base.mono inter_subset_left) fun u hu =>
      hu.2)
  have hg' : ∀ u ∈ U, g u ∈ ball 0 c'.radius ∧ c'.base (g u) = c.base u := fun u hu => by
    obtain ⟨h1, h2⟩ := hGspec _ hu.2
    have hz : (G (c.base u)).2 = 0 :=
      (c'.map_mem_iff hc h1).1 (h2.symm ▸ c.base_mem u hu.1)
    refine ⟨c'.fst_mem h1, ?_⟩
    conv_rhs => rw [← h2]
    simp [g, TubeChart.map, hz]
  have hM : ∀ z, ContDiffOn ℝ ∞ (fun u => c'.frame (g u) z) U := fun z =>
    (c'.contDiffOn_frame.comp hg fun u hu => (hg' u hu).1).clm_apply contDiffOn_const
  let T : EuclideanSpace ℝ (Fin k) → ℂ →L[ℝ] ℂ := fun u =>
    ((innerSL ℝ (c'.frame (g u) 1)).smulRight (1 : ℂ) +
      (innerSL ℝ (c'.frame (g u) Complex.I)).smulRight Complex.I).comp (c.frame u)
  have hT : ContDiffOn ℝ ∞ T U :=
    ((((innerSL ℝ).contDiff.comp_contDiffOn (hM 1)).smulRight contDiffOn_const).add
      (((innerSL ℝ).contDiff.comp_contDiffOn (hM Complex.I)).smulRight contDiffOn_const)).clm_comp
        (c.contDiffOn_frame.mono inter_subset_left)
  have key : ∀ u ∈ U, ∀ z, c'.frame (g u) (T u z) = c.frame u z := fun u hu z => by
    obtain ⟨h1, h2⟩ := hg' u hu
    have h3 := c.normalProj_map hu.1 0 z
    rw [← h2, c'.normalProj_eq h1, map_zero, zero_add] at h3
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at h3
    show c'.frame (g u) (⟪c'.frame (g u) 1, c.frame u z⟫_ℝ • (1 : ℂ) +
      ⟪c'.frame (g u) Complex.I, c.frame u z⟫_ℝ • Complex.I) = c.frame u z
    rw [map_add, map_smul, map_smul]
    exact h3
  refine ⟨U, g, T, hUo, ⟨hu, by rw [mem_preimage, he]; exact hqO⟩, ?_, hg, hT, fun u hu =>
    ⟨hu.1, (hg' u hu).1, (hg' u hu).2, key u hu, fun z z' => ?_⟩⟩
  · simp [g, he, hG0]
  · rw [← c'.inner_frame _ (hg' u hu).1, key u hu, key u hu, c.inner_frame _ hu.1]

/-- The identity for `s = 1` and the conjugation for `s = -1`. -/
def orientedConj (s : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 : ℂ) + s • Complex.imCLM.smulRight Complex.I

/-- The squares are kept. -/
theorem orientedConj_sq {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℂ) :
    orientedConj s (z ^ 2) = orientedConj s z ^ 2 := by
  rcases hs with rfl | rfl <;>
    refine Complex.ext (by simp [orientedConj, pow_two]) ?_ <;> simp [orientedConj, pow_two]
  ring

/-- A linear isometry of the plane is a unit number times the identity or the conjugation. -/
theorem eq_mul_orientedConj {T : ℂ →L[ℝ] ℂ} (hT : ∀ z z', ⟪T z, T z'⟫_ℝ = ⟪z, z'⟫_ℝ) :
    ‖T 1‖ = 1 ∧ (⟪Complex.I * T 1, T Complex.I⟫_ℝ = 1 ∨ ⟪Complex.I * T 1, T Complex.I⟫_ℝ = -1) ∧
      ∀ z, T z = T 1 * orientedConj ⟪Complex.I * T 1, T Complex.I⟫_ℝ z := by
  have h11 := hT 1 1
  have h1I := hT 1 Complex.I
  have hII := hT Complex.I Complex.I
  set a := T 1 with ha
  set b := T Complex.I with hb
  simp only [Complex.inner] at h11 h1I hII ⊢
  simp at h11 h1I hII ⊢
  have hn : ‖a‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, pow_two, pow_two, h11, Real.sqrt_one]
  set s := b.re * -a.im + b.im * a.re with hs
  have hre : b.re = -s * a.im := by
    rw [hs]
    linear_combination -b.re * h11 + a.re * h1I
  have him : b.im = s * a.re := by
    rw [hs]
    linear_combination -b.im * h11 + a.im * h1I
  clear_value s
  refine ⟨hn, ?_, fun z => ?_⟩
  · have h2 : s ^ 2 = 1 := by
      rw [hre, him] at hII
      linear_combination hII - s ^ 2 * h11
    rw [sq_eq_one_iff] at h2
    rcases h2 with h2 | h2
    · exact Or.inl (by linarith [hs])
    · exact Or.inr (by linarith [hs])
  · have hz : T z = z.re • a + z.im • b := by
      conv_lhs => rw [← Complex.re_add_im z, show (z.re : ℂ) = z.re • (1 : ℂ) by simp,
        show (z.im : ℂ) * Complex.I = z.im • Complex.I by simp, map_add, map_smul, map_smul]
    rw [hz]
    apply Complex.ext <;> simp [orientedConj, hre, him]
    · linear_combination z.im * s * a.im * h11
    · linear_combination -z.im * s * a.re * h11

/-- A non-zero number has a smooth square root near itself, with a given value. -/
theorem exists_sqrt_near {a₀ b₀ : ℂ} (h : b₀ ^ 2 = a₀) (ha : a₀ ≠ 0) :
    ∃ (O : Set ℂ) (r : ℂ → ℂ), IsOpen O ∧ a₀ ∈ O ∧ r a₀ = b₀ ∧ ContDiffOn ℝ ∞ r O ∧
      ∀ a ∈ O, r a ^ 2 = a := by
  refine ⟨(· / a₀) ⁻¹' Complex.slitPlane, fun a => b₀ * Complex.exp (Complex.log (a / a₀) / 2),
    Complex.isOpen_slitPlane.preimage (by fun_prop), by simp [ha, Complex.one_mem_slitPlane],
    by simp [ha], fun a ha' => ?_, fun a ha' => ?_⟩
  · have hd : ContDiffAt ℂ ∞ (fun a => b₀ * Complex.exp (Complex.log (a / a₀) / 2)) a :=
      contDiffAt_const.mul ((((Complex.contDiffAt_log ha').comp a
        (contDiffAt_id.div_const a₀))).div_const 2).cexp
    exact (hd.restrict_scalars ℝ).contDiffWithinAt
  · rw [mul_pow, h, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (a / a₀) / 2) =
      Complex.log (a / a₀) by push_cast; ring, Complex.exp_log (Complex.slitPlane_ne_zero ha'),
      mul_div_cancel₀ _ ha]

/-- **The change of coordinates between two charts lifts over the square.** -/
theorem TubeChart.exists_branched_transition (c : TubeChart k S p) (c' : TubeChart k S p')
    (hc : IsClosed S) {r r' : EuclideanSpace ℝ (Fin k) × ℂ}
    (hr : branchedSquare k r ∈ ball 0 c.radius) (hr' : branchedSquare k r' ∈ ball 0 c'.radius)
    (he : c.map (branchedSquare k r) = c'.map (branchedSquare k r')) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin k) × ℂ))
      (φ : EuclideanSpace ℝ (Fin k) × ℂ → EuclideanSpace ℝ (Fin k) × ℂ),
      IsOpen U ∧ r ∈ U ∧ φ r = r' ∧ ContDiffOn ℝ ∞ φ U ∧
      ∀ q ∈ U, branchedSquare k q ∈ ball 0 c.radius ∧ branchedSquare k (φ q) ∈ ball 0 c'.radius ∧
        c'.map (branchedSquare k (φ q)) = c.map (branchedSquare k q) ∧
        φ (q.1, -q.2) = ((φ q).1, -(φ q).2) := by
  have hu := c.fst_mem hr
  have hu' := c'.fst_mem hr'
  obtain ⟨hd, hn⟩ := c.nearest_map hc hr
  obtain ⟨hd', hn'⟩ := c'.nearest_map hc hr'
  rw [he] at hd hn
  obtain ⟨W, g, T, hW, hr1, hg0, hg, hT, hspec⟩ :=
    c.exists_frame_change c' hc (u₀ := r.1) (u₀' := r'.1) hu hu' (hn.symm.trans hn')
  obtain ⟨-, -, hbase, hfr, hiso⟩ := hspec _ hr1
  obtain ⟨ha1, hs, hTz⟩ := eq_mul_orientedConj hiso
  let a : EuclideanSpace ℝ (Fin k) → ℂ := fun u => T u 1
  let σ : EuclideanSpace ℝ (Fin k) → ℝ := fun u => ⟪Complex.I * T u 1, T u Complex.I⟫_ℝ
  set s := σ r.1 with hsdef
  have hσ : ContDiffOn ℝ ∞ σ W :=
    (contDiffOn_const.mul (hT.clm_apply contDiffOn_const)).inner ℝ (hT.clm_apply contDiffOn_const)
  -- the square of the second coordinate on the other side
  have hsq : r'.2 ^ 2 = a r.1 * orientedConj s r.2 ^ 2 := by
    rw [← orientedConj_sq hs, ← hTz]
    have hmem : (r'.1, T r.1 (r.2 ^ 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin k) × ℂ) c'.radius := by
      have hnorm : ‖T r.1 (r.2 ^ 2)‖ = ‖r'.2 ^ 2‖ := by
        rw [norm_eq_sqrt_real_inner, hiso, ← norm_eq_sqrt_real_inner]
        exact hd.symm.trans hd'
      simpa [mem_ball_zero_iff, Prod.norm_def, hnorm, branchedSquare] using hr'
    have heq : c'.map (r'.1, T r.1 (r.2 ^ 2)) = c'.map (branchedSquare k r') := by
      rw [← he]
      rw [← hg0]
      simp [TubeChart.map, branchedSquare, hbase, hfr]
    exact (congrArg Prod.snd (c'.injOn hmem hr' heq)).symm
  have ha0 : a r.1 ≠ 0 := fun h0 => by simp [a] at h0; simp [h0] at ha1
  obtain ⟨b₀, hb₀, hb₀'⟩ : ∃ b₀, b₀ ^ 2 = a r.1 ∧ b₀ * orientedConj s r.2 = r'.2 := by
    rcases eq_or_ne (orientedConj s r.2) 0 with h0 | h0
    · refine ⟨Complex.exp (Complex.log (a r.1) / 2), ?_, ?_⟩
      · rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (a r.1) / 2) =
          Complex.log (a r.1) by push_cast; ring, Complex.exp_log ha0]
      · rw [h0, zero_pow two_ne_zero, mul_zero, pow_eq_zero_iff two_ne_zero] at hsq
        rw [h0, mul_zero, hsq]
    · exact ⟨r'.2 / orientedConj s r.2, by rw [div_pow, hsq]; field_simp, div_mul_cancel₀ _ h0⟩
  obtain ⟨O, root, hO, hrO, hroot0, hroot, hroot2⟩ := exists_sqrt_near hb₀ ha0
  -- the open set where all the choices are valid
  set W₁ := W ∩ a ⁻¹' O with hW₁
  have hW₁o : IsOpen W₁ :=
    (hT.clm_apply contDiffOn_const).continuousOn.isOpen_inter_preimage hW hO
  set W₂ := W₁ ∩ σ ⁻¹' ball s 1 with hW₂
  have hW₂o : IsOpen W₂ :=
    (hσ.mono inter_subset_left).continuousOn.isOpen_inter_preimage hW₁o isOpen_ball
  let φ : EuclideanSpace ℝ (Fin k) × ℂ → EuclideanSpace ℝ (Fin k) × ℂ := fun q =>
    (g q.1, root (a q.1) * orientedConj s q.2)
  have hsub : ∀ q ∈ W₂ ×ˢ (univ : Set ℂ), q.1 ∈ W := fun q hq => hq.1.1.1
  have hφ : ContDiffOn ℝ ∞ φ (W₂ ×ˢ univ) :=
    (hg.comp contDiff_fst.contDiffOn hsub).prodMk
      ((hroot.comp ((hT.clm_apply contDiffOn_const).comp contDiff_fst.contDiffOn hsub)
        fun q hq => hq.1.1.2).mul ((orientedConj s).contDiff.comp contDiff_snd).contDiffOn)
  have hd₂ : IsOpen (W₂ ×ˢ (univ : Set ℂ)) := hW₂o.prod isOpen_univ
  set U := (W₂ ×ˢ univ ∩ branchedSquare k ⁻¹' ball 0 c.radius) ∩
    (W₂ ×ˢ univ ∩ (fun q => branchedSquare k (φ q)) ⁻¹' ball 0 c'.radius) with hUdef
  have hφr : φ r = r' := by simp [φ, hg0, hroot0, hb₀']
  refine ⟨U, φ, (hd₂.inter (isOpen_ball.preimage contDiff_branchedSquare.continuous)).inter
    ((contDiff_branchedSquare.comp_contDiffOn hφ).continuousOn.isOpen_inter_preimage hd₂
      isOpen_ball), ?_, hφr, hφ.mono fun q hq => hq.1.1, fun q hq => ⟨hq.1.2, hq.2.2, ?_, ?_⟩⟩
  · have h2 : r ∈ W₂ ×ˢ (univ : Set ℂ) := ⟨⟨⟨hr1, hrO⟩, mem_ball_self one_pos⟩, mem_univ _⟩
    exact ⟨⟨h2, hr⟩, h2, by rw [mem_preimage, hφr]; exact hr'⟩
  · obtain ⟨⟨⟨hqW, hqO⟩, hqs⟩, -⟩ := hq.1.1
    obtain ⟨-, -, hb, hf, hi⟩ := hspec _ hqW
    obtain ⟨-, hsu, hTu⟩ := eq_mul_orientedConj hi
    have hss : σ q.1 = s := by
      rw [mem_preimage, mem_ball, Real.dist_eq, abs_lt] at hqs
      change σ q.1 = 1 ∨ σ q.1 = -1 at hsu
      rcases hsu with h | h <;> rcases hs with h' | h' <;> linarith
    show c'.base (g q.1) + c'.frame (g q.1) ((root (a q.1) * orientedConj s q.2) ^ 2) =
      c.base q.1 + c.frame q.1 (q.2 ^ 2)
    have e : a q.1 * orientedConj s (q.2 ^ 2) = T q.1 (q.2 ^ 2) := by
      rw [← hss]
      exact (hTu _).symm
    rw [mul_pow, hroot2 _ hqO, ← orientedConj_sq (s := s) hs, e, hf, hb]
  · simp [φ]

end Manifold.ConeTube
