import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Regluing.BoundaryTube
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Regluing.Model
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistWords.Words
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Regluing a splitting that runs along a thick surface

A surgery on the boundary of a thick surface, read on the tube about it, makes from a splitting
along the surface a splitting of the result: each handlebody is carried over with its own angle in
its half of the tube. On the surface the two angles differ by a full turn inside the circle of
radius two and by none outside, so the two handlebodies are glued back by a twist.

## Main results

* `Canon.CassonHeegaard.exists_reglued`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

open BorromeanTubes (squeeze)

/-- Squeezing multiplies by a positive number. -/
theorem exists_squeeze_eq_mul {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    ∃ c : ℝ, 0 < c ∧ squeeze δ w = (c : ℂ) * w := by
  refine ⟨δ * (√(1 + ‖w‖ ^ 2))⁻¹, by positivity, ?_⟩
  simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, mul_assoc]

/-- A point of the tube at a real parameter is on the surface, at a radius near two. -/
theorem tubePoint_exp_neg (θ r : ℝ) :
    tubePoint (Circle.exp (-θ)) (r : ℂ) = ringPoint (2 + r, θ) := by
  simp [tubePoint, ringPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, -Circle.exp_neg, -Complex.ofReal_neg]

/-- The weight of the angle: zero on the core and one outside the unit disc. -/
private def sideWeight (w : ℂ) : ℝ := min 1 (4 * ‖squeeze (1 / 2) w‖)

/-- The half plane centred at the angle `-a`. -/
private def sideHalf (a : ℝ) : Set ℂ := {w | 0 ≤ ((Circle.exp a : ℂ) * w).re}

/-- The angle on the half plane centred at `-a`, pulled in to that value at the origin. -/
private def sideAngle (a : ℝ) (w : ℂ) : ℝ :=
  sideWeight w * ((Circle.exp a : ℂ) * w).arg - a

private theorem continuous_sideWeight : Continuous sideWeight := by
  unfold sideWeight
  exact continuous_const.min (continuous_const.mul
    (BorromeanTubes.isLocalDiffeomorph_squeeze (δ := 1 / 2)
      (by norm_num)).contMDiff.continuous.norm)

private theorem continuousOn_sideAngle (a : ℝ) : ContinuousOn (sideAngle a) (sideHalf a) := by
  intro w hw
  refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
  by_cases h0 : w = 0
  · subst h0
    refine ContinuousAt.continuousWithinAt ?_
    have hz : sideWeight 0 = 0 := by simp [sideWeight, BorromeanTubes.squeeze_zero]
    have h1 : Tendsto (fun w => π * sideWeight w) (𝓝 0) (𝓝 0) :=
      ((continuous_const (y := π)).mul continuous_sideWeight).tendsto' 0 0 (by simp [hz])
    show Tendsto _ _ (𝓝 (sideWeight 0 * ((Circle.exp a : ℂ) * 0).arg))
    rw [hz, zero_mul]
    refine squeeze_zero_norm (fun v => ?_) h1
    have hv : 0 ≤ sideWeight v := le_min zero_le_one (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv, mul_comm π]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) hv
  · refine (continuous_sideWeight.continuousWithinAt.mul
      (((Complex.continuousAt_arg ?_).comp_continuousWithinAt
        (continuous_const.mul continuous_id).continuousWithinAt)))
    rcases (show 0 ≤ ((Circle.exp a : ℂ) * w).re from hw).lt_or_eq with h | h
    · exact Complex.mem_slitPlane_iff.2 (.inl h)
    · refine Complex.mem_slitPlane_iff.2 (.inr fun hi => h0 ?_)
      have : (Circle.exp a : ℂ) * w = 0 := Complex.ext h.symm hi
      simpa using this

private theorem exp_sideAngle {a : ℝ} {w : ℂ} (hw : 1 ≤ ‖w‖) :
    Circle.exp (sideAngle a w) = Circle.exp w.arg := by
  have hne : (‖w‖ : ℂ) ≠ 0 := by
    simpa using ne_of_gt (lt_of_lt_of_le one_pos hw)
  have hm : sideWeight w = 1 := by
    refine min_eq_left ?_
    obtain ⟨c, hc, hcw⟩ := exists_squeeze_eq_mul (δ := 1 / 2) (by norm_num) w
    have h4 : ‖squeeze (1 / 2) w‖ = 1 / 2 * (‖w‖ / √(1 + ‖w‖ ^ 2)) := by
      simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply,
        abs_of_pos (show (0 : ℝ) < √(1 + ‖w‖ ^ 2) by positivity), div_eq_inv_mul]
    have h5 : √(1 + ‖w‖ ^ 2) ≤ 2 * ‖w‖ :=
      sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    rw [h4, ← mul_assoc, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  rw [sideAngle, hm, one_mul, Circle.exp_sub, div_eq_iff_eq_mul, ← Circle.coe_inj]
  refine mul_left_cancel₀ hne ?_
  have h1 := Complex.norm_mul_exp_arg_mul_I ((Circle.exp a : ℂ) * w)
  rw [norm_mul, Circle.norm_coe, one_mul] at h1
  rw [Circle.coe_mul, ← mul_assoc, Circle.coe_exp, h1, Circle.coe_exp w.arg,
    Complex.norm_mul_exp_arg_mul_I, mul_comm]

private theorem mem_sideHalf_pi_div_two {w : ℂ} : w ∈ sideHalf (π / 2) ↔ w.im ≤ 0 := by
  simp [sideHalf, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

private theorem mem_sideHalf_neg_pi_div_two {w : ℂ} : w ∈ sideHalf (-(π / 2)) ↔ 0 ≤ w.im := by
  simp [sideHalf, Circle.coe_exp, neg_div', Complex.exp_neg_pi_div_two_mul_I, neg_mul]

/-- The profile of the twist. -/
private def profile (R : ℝ) : ℝ := max 0 (min 1 (9 / 2 - 2 * R))

private theorem sideAngle_sub {w : ℂ} (hw : w.im = 0) :
    sideAngle (-(π / 2)) w - sideAngle (π / 2) w =
      2 * π * profile (2 + (squeeze (1 / 2) w).re) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = w := ⟨w.re, Complex.ext rfl hw.symm⟩
  obtain ⟨c, hc, hcw⟩ := exists_squeeze_eq_mul (δ := 1 / 2) (by norm_num) (r : ℂ)
  have hp : (Circle.exp (π / 2) : ℂ) = Complex.I := by
    simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  have hn : (Circle.exp (-(π / 2)) : ℂ) = -Complex.I := by
    rw [Circle.exp_neg, Circle.coe_inv, hp, Complex.inv_I]
  simp only [sideAngle, sideWeight, profile, hcw, hp, hn, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.ofReal_re]
  rw [mul_comm Complex.I, mul_comm (-Complex.I)]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [show (r : ℂ) * Complex.I = ((-r : ℝ) : ℂ) * -Complex.I by push_cast; ring,
      show (r : ℂ) * -Complex.I = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (neg_pos.2 hr), Complex.arg_real_mul _ (neg_pos.2 hr),
      Complex.arg_neg_I, Complex.arg_I, abs_of_neg (mul_neg_of_pos_of_neg hc hr)]
    rcases le_total (4 * (c * r)) (-1) with h | h
    · rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right zero_le_one]; ring
    · rw [min_eq_right (by linarith)]
      rw [min_eq_right (show (9 / 2 : ℝ) - 2 * (2 + c * r) ≤ 1 by linarith),
        max_eq_right (by nlinarith [mul_neg_of_pos_of_neg hc hr])]
      ring
  · norm_num
    ring
  · rw [Complex.arg_real_mul _ hr, Complex.arg_real_mul _ hr, Complex.arg_neg_I, Complex.arg_I,
      abs_of_pos (mul_pos hc hr)]
    rcases le_total 1 (4 * (c * r)) with h | h
    · rw [min_eq_left h, min_eq_right (show (9 / 2 : ℝ) - 2 * (2 + c * r) ≤ 1 by linarith),
        max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_right (show (9 / 2 : ℝ) - 2 * (2 + c * r) ≤ 1 by
          nlinarith [mul_pos hc hr]), max_eq_right (by linarith)]
      ring

/-- The boundary of a side goes over with the side. -/
theorem image_manifoldBoundary_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U V : Set X} {U' V' : Set Y} (j : ↥U ≃ₜ ↥U') (hj : ∀ x, (j x : Y) ∈ V' ↔ (x : X) ∈ V)
    (h : Subtype.val '' manifoldBoundary 3 U = U ∩ V) :
    Subtype.val '' manifoldBoundary 3 U' = U' ∩ V' := by
  have hx : ∀ x : ↥U, x ∈ manifoldBoundary 3 U ↔ (x : X) ∈ V := fun x =>
    ⟨fun hm => (h.subset ⟨x, hm, rfl⟩).2, fun hm => by
      obtain ⟨x', hx', e⟩ := h.symm.subset ⟨x.2, hm⟩
      rwa [← Subtype.ext e]⟩
  rw [← image_manifoldBoundary j]
  ext y
  constructor
  · rintro ⟨_, ⟨x, hm, rfl⟩, rfl⟩
    exact ⟨(j x).2, (hj x).2 ((hx x).1 hm)⟩
  · rintro ⟨hy, hy'⟩
    obtain ⟨x, hxy⟩ := j.surjective ⟨y, hy⟩
    exact ⟨_, ⟨x, (hx x).2 ((hj x).1 (by rwa [hxy])), rfl⟩, congrArg Subtype.val hxy⟩

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {K : Set M} {e : (Circle × Circle) × ℝ → M} {g : ℕ} {U V : Set M} {k : ℤ}
  {S : Circle × ℂ → N} {ψ : M → N}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A splitting along a thick surface cuts the tube about its boundary in the two half planes. -/
theorem SplitsAlong.boundaryTube_mem (hs : SplitsAlong U V e) (q : Circle × ℂ) :
    (boundaryTube e q ∈ U ↔ q.2.im ≤ 0) ∧ (boundaryTube e q ∈ V ↔ 0 ≤ q.2.im) := by
  obtain ⟨c, hc, hcw⟩ := exists_squeeze_eq_mul (δ := 1 / 2) (by norm_num) q.2
  have hm := tubePoint_mem (z := q.1)
    (abs_re_lt_one (BorromeanTubes.norm_squeeze_lt (δ := 1 / 2) (by norm_num) q.2))
  have him : (squeeze (1 / 2) q.2).im = c * q.2.im := by rw [hcw]; simp
  refine ⟨(hs.mem_left _ hm).trans ?_, (hs.mem_right _ hm).trans ?_⟩ <;> simp only [tubePoint, him]
  · exact mul_nonpos_iff_pos_imp_nonpos.trans ⟨fun h => h.1 hc, fun h => ⟨fun _ => h,
      fun _ => hc.le⟩⟩
  · exact mul_nonneg_iff_of_pos_left hc

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- At a real parameter the tube is on the surface. -/
theorem boundaryTube_eq_ringPoint {q : Circle × ℂ} (hq : q.2.im = 0) (θ : ℝ)
    (hθ : q.1 = Circle.exp (-θ)) :
    boundaryTube e q = e (ringPoint (2 + (squeeze (1 / 2) q.2).re, θ)) := by
  obtain ⟨c, -, hcw⟩ := exists_squeeze_eq_mul (δ := 1 / 2) (by norm_num) q.2
  rw [boundaryTube, hθ, show squeeze (1 / 2) q.2 = ((squeeze (1 / 2) q.2).re : ℂ) from
    Complex.ext rfl (by rw [hcw]; simp [hq]), tubePoint_exp_neg, Complex.ofReal_re]

/-- **A splitting along a thick surface, reglued on the tube about its boundary.** -/
theorem exists_reglued [T2Space M] [CompactSpace M] [T2Space N] (he : IsThickSurface o K e)
    (hs : SplitsAlong U V e) (hsp : IsHeegaardSplitting g U V)
    (h : IsReciprocalGluing o o' K k (boundaryTube e) S ψ) :
    ∃ (U' V' : Set N) (jU : ↥U ≃ₜ ↥U') (jV : ↥V ≃ₜ ↥V') (φ : ℝ → ℝ),
      IsHeegaardSplitting g U' V' ∧
      (∀ x, (jU x : N) ∈ V' ↔ (x : M) ∈ V) ∧ (∀ x, (jV x : N) ∈ U' ↔ (x : M) ∈ U) ∧
      IsTwistPair e φ k (fun x : ↥(U ∩ V) => (jU ⟨x, x.2.1⟩ : N))
        (fun x => (jV ⟨x, x.2.2⟩ : N)) ∧
      (∀ x : ↥U, (x : M) ∉ boundaryTube e '' (univ ×ˢ Metric.closedBall 0 1) →
        (jU x : N) = ψ x) ∧
      (∀ x : ↥V, (x : M) ∉ boundaryTube e '' (univ ×ˢ Metric.closedBall 0 1) →
        (jV x : N) = ψ x) ∧
      (∀ x ∉ K, ψ x ∈ U' ↔ x ∈ U) ∧ ∀ x ∉ K, ψ x ∈ V' ↔ x ∈ V := by
  obtain ⟨hτ, -⟩ := id h.tube
  have hU : ∀ q, boundaryTube e q ∈ U ↔ q.2 ∈ sideHalf (π / 2) := fun q =>
    (hs.boundaryTube_mem q).1.trans mem_sideHalf_pi_div_two.symm
  have hV : ∀ q, boundaryTube e q ∈ V ↔ q.2 ∈ sideHalf (-(π / 2)) := fun q =>
    (hs.boundaryTube_mem q).2.trans mem_sideHalf_neg_pi_div_two.symm
  obtain ⟨jU, hjU, hjU'⟩ := h.exists_sideHomeomorph hsp.isClosed_left hU (by simp [sideHalf])
    (continuousOn_sideAngle _) fun w _ hw => exp_sideAngle hw
  obtain ⟨jV, hjV, hjV'⟩ := h.exists_sideHomeomorph hsp.isClosed_right hV (by simp [sideHalf])
    (continuousOn_sideAngle _) fun w _ hw => exp_sideAngle hw
  -- membership in the new sides
  have hmem : ∀ {W : Set M}, ∀ x ∉ K, ψ x ∈ ψ '' (W \ K) ∪ coreCircle S ↔ x ∈ W :=
    fun {W} x hx => ⟨fun h' => h'.elim (fun ⟨y, hy, e⟩ => h.injOn hy.2 hx e ▸ hy.1)
      (fun hc => absurd hc (h.map_notMem_core hx)), fun hxW => .inl ⟨x, ⟨hxW, hx⟩, rfl⟩⟩
  have hcross : ∀ {W W' : Set M} {H H' : Set ℂ}, (0 : ℂ) ∈ H' →
      (∀ q, boundaryTube e q ∈ W ↔ q.2 ∈ H) → (∀ q, boundaryTube e q ∈ W' ↔ q.2 ∈ H') →
      ∀ (θ : ℂ → ℝ) (j : ↥W → N),
      (∀ (x : ↥W) q, (x : M) = boundaryTube e q →
        j x = S (q.1 * Circle.exp (θ q.2) ^ (-k), q.2)) →
      (∀ x : ↥W, (x : M) ∉ boundaryTube e '' (univ ×ˢ Metric.closedBall 0 1) → j x = ψ x) →
      ∀ x, j x ∈ ψ '' (W' \ K) ∪ coreCircle S ↔ (x : M) ∈ W' := by
    intro W W' H H' h0 hW hW' θ j hj hj' x
    by_cases hx : (x : M) ∈ range (boundaryTube e)
    · obtain ⟨⟨z, w⟩, hq⟩ := hx
      rw [hj x _ hq.symm, ← hq, hW']
      rcases eq_or_ne w 0 with rfl | hw
      · exact iff_of_true (.inr ⟨_, rfl⟩) h0
      · rw [h.newTube_eq (q := (_, w)) hw, hmem _ (hτ.notMem
          (p := reciprocalTwist (-k) (z * Circle.exp (θ w) ^ (-k), w)) hw),
          hW']
        rfl
    · rw [hj' x fun ⟨q, _, e⟩ => hx ⟨q, e⟩]
      exact hmem _ (h.notMem_of_notMem_range hx).1
  have hinU : ∀ x, (jU x : N) ∈ ψ '' (V \ K) ∪ coreCircle S ↔ (x : M) ∈ V :=
    hcross (by simp [sideHalf]) hU hV _ (fun x => (jU x : N)) hjU hjU'
  have hinV : ∀ x, (jV x : N) ∈ ψ '' (U \ K) ∪ coreCircle S ↔ (x : M) ∈ U :=
    hcross (by simp [sideHalf]) hV hU _ (fun x => (jV x : N)) hjV hjV'
  have : CompactSpace ↥U := isCompact_iff_compactSpace.1 hsp.isClosed_left.isCompact
  have : CompactSpace ↥V := isCompact_iff_compactSpace.1 hsp.isClosed_right.isCompact
  have hnew : IsHeegaardSplitting g (ψ '' (U \ K) ∪ coreCircle S)
      (ψ '' (V \ K) ∪ coreCircle S) :=
    { isClosed_left :=
        (isCompact_iff_compactSpace.2 jU.compactSpace).isClosed
      isClosed_right :=
        (isCompact_iff_compactSpace.2 jV.compactSpace).isClosed
      union_eq_univ := eq_univ_of_forall fun y => by
        by_cases hy : y ∈ coreCircle S
        · exact .inl (.inr hy)
        · obtain ⟨x, hx, rfl⟩ := h.image_compl.symm.subset hy
          rcases (hsp.union_eq_univ.symm.subset (mem_univ x)) with hxU | hxV
          exacts [.inl ((hmem x hx).2 hxU), .inr ((hmem x hx).2 hxV)]
      isHandlebody_left := hsp.isHandlebody_left.map jU.symm.trans
      isHandlebody_right := hsp.isHandlebody_right.map jV.symm.trans
      inter_eq_boundary_left := image_manifoldBoundary_eq jU hinU hsp.inter_eq_boundary_left
      inter_eq_boundary_right := by
        rw [inter_comm]
        exact image_manifoldBoundary_eq jV hinV (inter_comm U V ▸ hsp.inter_eq_boundary_right) }
  refine ⟨_, _, jU, jV, profile, hnew, hinU, hinV, ?_, hjU', hjV', fun x hx => hmem x hx,
    fun x hx => hmem x hx⟩
  have hper : ∀ R θ : ℝ, (R ≤ 3 / 2 ∨ 5 / 2 ≤ R) →
      ringPoint (R, θ - k * (2 * π) * profile R) = ringPoint (R, θ) := by
    rintro R θ (hR | hR)
    · rw [show profile R = 1 by
        rw [profile, min_eq_left (by linarith), max_eq_right zero_le_one],
        show θ - k * (2 * π) * 1 = θ + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        ringPoint_add_int_mul]
    · rw [show profile R = 0 by
        rw [profile, min_eq_right (by linarith), max_eq_left (by linarith)]]
      simp
  -- the two maps off the band and in it
  have hoff : ∀ x : ↥(U ∩ V),
      (x : M) ∉ e '' (ringPoint '' (Ioo (3 / 2) (5 / 2) ×ˢ univ)) →
        (jU ⟨x, x.2.1⟩ : N) = jV ⟨x, x.2.2⟩ := by
    intro x hx
    have hxT : (x : M) ∉ range (boundaryTube e) := by
      rintro ⟨q, hq⟩
      have hq0 : q.2.im = 0 := le_antisymm
        ((hs.boundaryTube_mem q).1.1 (hq ▸ x.2.1)) ((hs.boundaryTube_mem q).2.1 (hq ▸ x.2.2))
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective q.1⁻¹
      have hn := abs_le.1 ((Complex.abs_re_le_norm (squeeze (1 / 2) q.2)).trans
        (BorromeanTubes.norm_squeeze_lt (δ := 1 / 2) (by norm_num) q.2).le)
      have hlt := (Complex.abs_re_le_norm (squeeze (1 / 2) q.2)).trans_lt
        (BorromeanTubes.norm_squeeze_lt (δ := 1 / 2) (by norm_num) q.2)
      rw [abs_lt] at hlt
      refine hx ⟨_, ⟨(2 + (squeeze (1 / 2) q.2).re, θ), ⟨⟨by linarith, by linarith⟩, mem_univ _⟩,
        rfl⟩, ?_⟩
      rw [← hq, boundaryTube_eq_ringPoint hq0 θ (by rw [Circle.exp_neg, hθ, inv_inv])]
    rw [hjU' _ fun ⟨q, _, e⟩ => hxT ⟨q, e⟩, hjV' _ fun ⟨q, _, e⟩ => hxT ⟨q, e⟩]
  refine ⟨by unfold profile; fun_prop, fun R hR => ?_, fun R hR => ?_, hoff,
    fun x x' R hR θ hx hx' => ?_⟩
  · rw [profile, min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [profile, min_eq_left (by linarith), max_eq_right zero_le_one]
  by_cases hR' : R ∈ Ioo (3 / 2 : ℝ) (5 / 2)
  · obtain ⟨w, hw⟩ : ∃ w : ℂ, squeeze (1 / 2) w = ((R - 2 : ℝ) : ℂ) := by
      refine ⟨OpenPartialHomeomorph.univUnitBall.symm (2 * ((R - 2 : ℝ) : ℂ)), ?_⟩
      rw [squeeze, OpenPartialHomeomorph.right_inv, Complex.real_smul]
      · push_cast; ring
      · rw [OpenPartialHomeomorph.univUnitBall, mem_ball_zero_iff, norm_mul, Complex.norm_two,
          Complex.norm_real, Real.norm_eq_abs]
        have := abs_lt.2 ⟨(by linarith [hR'.1] : -(1 / 2 : ℝ) < R - 2),
          (by linarith [hR'.2] : R - 2 < 1 / 2)⟩
        linarith
    obtain ⟨c, hc, hcw⟩ := exists_squeeze_eq_mul (δ := 1 / 2) (by norm_num) w
    have hw0 : w.im = 0 := by
      have := congrArg Complex.im (hcw.symm.trans hw)
      simpa [hc.ne'] using this
    have hpt : ∀ t : ℝ, boundaryTube e (Circle.exp (-t), w) = e (ringPoint (R, t)) := fun t => by
      rw [boundaryTube_eq_ringPoint hw0 t rfl, hw, Complex.ofReal_re, add_sub_cancel]
    show (jU _ : N) = jV _
    rw [hjU _ _ (hx.trans (hpt θ).symm), hjV _ _ (hx'.trans (hpt _).symm)]
    refine congrArg (fun z => S (z, w)) ?_
    dsimp only
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add, ← Circle.exp_add]
    refine congrArg _ ?_
    have := sideAngle_sub hw0
    rw [hw, Complex.ofReal_re, add_sub_cancel] at this
    push_cast
    linear_combination (k : ℝ) * this
  · have hR'' : R ≤ 3 / 2 ∨ 5 / 2 ≤ R := by
      rcases not_and_or.1 hR' with h' | h'
      exacts [.inl (le_of_not_gt h'), .inr (le_of_not_gt h')]
    rw [hper R θ hR''] at hx'
    rw [← Subtype.ext (hx.trans hx'.symm)]
    refine hoff x ?_
    rintro ⟨_, ⟨⟨R₁, θ₁⟩, ⟨hR₁, -⟩, rfl⟩, h₁⟩
    have hb := fun (R : ℝ) (hR : R ≤ 5 / 2) θ => band_le_squareRadius hR θ
    have hRR := he.injOn (mem_thickDomain_ringPoint (by linarith [hR₁.1]) (hb _ hR₁.2.le _))
      (mem_thickDomain_ringPoint (by linarith [hR.1]) (hb _ hR.2 _)) (h₁.trans hx)
    have := radius_eq_of_ringPoint_eq (by linarith [hR₁.1]) (hb _ hR₁.2.le _)
      (by linarith [hR.1]) (by linarith [hR.2, pi_gt_three]) hRR
    exact hR' (this ▸ hR₁)

end Canon.CassonHeegaard

end
