import Canon.Lemmas.Links3.CombinatorialMap.CyclicAngle
import Canon.Other.Proofs.Lemmas.Manifold.FanMap
import Canon.Other.Proofs.Lemmas.Manifold.Plane.OrientationCompare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarHalfTurn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Rays in counterclockwise order

Directions in the plane are in counterclockwise order when their angles can be chosen increasing
within one turn. The rays below the origin through the points `x - i`, with `x` increasing, are in
this order. An orientation-preserving embedding that carries such rays to straight segments keeps
the order, and rays in any directions in counterclockwise order arise in this way.

## Main results

* `Published3.Links.RayOrder.exists_lift`: angles increasing within one turn.
* `Published3.Links.RayOrder.exists_lift_of_rays`: an embedding keeps the order of the rays.
* `Published3.Links.RayOrder.exists_chart`: an embedding for given directions.
-/

open Set Filter Topology Metric
open scoped Real

namespace Published3.Links.RayOrder

/-- Angles in positive cyclic order have representatives increasing within one turn. -/
theorem exists_lift {n : ℕ} {θ : Fin n → Real.Angle} (hθ : Function.Injective θ)
    (h : ∀ i j k, i < j → j < k → sbtw (θ i) (θ j) (θ k)) :
    ∃ α : Fin n → ℝ, StrictMono α ∧ (∀ i j, α i < α j + 2 * π) ∧
      ∀ i, (α i : Real.Angle) = θ i := by
  obtain _ | n := n
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have : Fact ((0 : ℝ) < 2 * π) := ⟨Real.two_pi_pos⟩
  set a := (θ 0).toReal with ha
  let α : Fin (n + 1) → ℝ := fun i => toIcoMod Real.two_pi_pos a (θ i).toReal
  have hα : ∀ i, (α i : Real.Angle) = θ i := fun i =>
    (Real.Angle.coe_toIcoMod _ _).trans (Real.Angle.coe_toReal _)
  have hmem : ∀ i, α i ∈ Ico a (a + 2 * π) := fun i => toIcoMod_mem_Ico _ _ _
  have hα0 : α 0 = a := toIcoMod_apply_left _ _
  have hinj : Function.Injective α := fun i j e => hθ (by rw [← hα i, ← hα j, e])
  refine ⟨α, fun i j hij => lt_of_le_of_ne ?_ (hinj.ne hij.ne),
    fun i j => by linarith [(hmem i).2, (hmem j).1], hα⟩
  rcases eq_or_ne i 0 with rfl | hi
  · exact hα0 ▸ (hmem j).1
  · have h1 := (h 0 i j (Fin.pos_of_ne_zero hi) hij).btw
    rw [← Real.Angle.coe_toReal (θ 0), ← Real.Angle.coe_toReal (θ i),
      ← Real.Angle.coe_toReal (θ j)] at h1
    have h2 := QuotientAddGroup.btw_coe_iff.1 h1
    rwa [← (AddCommGroup.not_modEq_iff_toIcoMod_eq_toIocMod _).1 fun e =>
      ((Fin.pos_of_ne_zero hi).trans hij).ne'
        (hinj (((AddCommGroup.modEq_iff_toIcoMod_eq_left _).1 e).trans hα0.symm))] at h2

/-- A continuous function on the line that grows by `2π` with each turn, and meets the values that
differ from the one at `a` by whole turns only after whole turns, grows by less than a turn within
the turn that begins at `a`. -/
theorem lt_and_lt_of_turn {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (h1 : f (a + 2 * π) = f a + 2 * π)
    (h : ∀ b, a < b → b < a + 2 * π → f b ≠ f a ∧ f b ≠ f a + 2 * π) {b : ℝ} (hab : a < b)
    (hb : b < a + 2 * π) : f a < f b ∧ f b < f a + 2 * π := by
  refine ⟨lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (h b hab hb).1.symm,
    lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (h b hab hb).2⟩
  · obtain ⟨c, hc, e⟩ := intermediate_value_Ioo hb.le hf.continuousOn
      (show f a ∈ Ioo (f b) (f (a + 2 * π)) from ⟨hlt, by linarith [Real.pi_pos]⟩)
    exact (h c (hab.trans hc.1) hc.2).1 e
  · obtain ⟨c, hc, e⟩ := intermediate_value_Ioo hab.le hf.continuousOn
      (show f a + 2 * π ∈ Ioo (f a) (f b) from ⟨by linarith [Real.pi_pos], hlt⟩)
    exact (h c hc.1 (hc.2.trans hb)).2 e

/-- The angle of the ray through `x - i`. -/
noncomputable def rayAngle (x : ℝ) : ℝ :=
  Real.arctan x - π / 2

/-- The rays through the points `x - i` follow each other counterclockwise. -/
theorem strictMono_rayAngle : StrictMono rayAngle := fun _ _ h =>
  sub_lt_sub_right (Real.arctan_strictMono h) _

/-- They lie within one turn. -/
theorem rayAngle_lt (x y : ℝ) : rayAngle x < rayAngle y + 2 * π := by
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan y
  simp only [rayAngle]
  linarith [Real.pi_pos]

/-- The point `x - i` in polar coordinates. -/
theorem mk_neg_one_eq (x : ℝ) :
    (⟨x, -1⟩ : ℂ) = √(1 + x ^ 2) * Complex.exp (rayAngle x * Complex.I) := by
  have h : (0 : ℝ) < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : Real.cos (rayAngle x) = x / √(1 + x ^ 2) := by
    rw [rayAngle, Real.cos_sub_pi_div_two, Real.sin_arctan]
  have h2 : Real.sin (rayAngle x) = -(1 / √(1 + x ^ 2)) := by
    rw [rayAngle, Real.sin_sub_pi_div_two, Real.cos_arctan]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h2]
  refine Complex.ext ?_ ?_
  · simp [mul_div_cancel₀ _ h.ne']
  · simp [mul_inv_cancel₀ h.ne']

variable {n : ℕ} {x : Fin n → ℝ} {u : Fin n → ℂ}

/-- **An embedding keeps the order of rays.** If an orientation-preserving embedding `h` carries the
rays through the points `x i - i`, with `x` increasing, to straight segments with the directions
`u i`, these directions are in counterclockwise order. -/
theorem exists_lift_of_rays (hx : StrictMono x) {h : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn h (ball 0 δ)) (hi : InjOn h (ball 0 δ))
    (ho : Canon.IsPlaneOrientationPreservingAt h 0) (hu : ∀ i, u i ≠ 0)
    (hseg : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 ε) ∧
      ContinuousOn φ (Icc 0 ε) ∧ ∀ s ∈ Icc (0 : ℝ) ε, h (s * ⟨x i, -1⟩) = h 0 + φ s * u i) :
    ∃ α : Fin n → ℝ, StrictMono α ∧ (∀ i j, α i < α j + 2 * π) ∧
      ∀ i, (α i : Real.Angle) = (u i).arg := by
  choose ε hε φ hφ0 hφm hφc hφ using hseg
  let N : Fin n → ℝ := fun i => √(1 + x i ^ 2)
  have hN : ∀ i, 1 ≤ N i := fun i => Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (x i)])
  -- initial pieces of the rays that stay in the disc
  let η : Fin n → ℝ := fun i => min (ε i) (δ / (2 * N i))
  have hη : ∀ i, 0 < η i := fun i => lt_min (hε i) (by have := hN i; positivity)
  have hηε : ∀ i, η i ≤ ε i := fun i => min_le_left _ _
  have hηδ : ∀ i, η i * N i < δ := fun i => by
    have h0 : 0 < N i := one_pos.trans_le (hN i)
    calc η i * N i ≤ δ / (2 * N i) * N i := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hφpos : ∀ i, ∀ s ∈ Ioc 0 (η i), 0 < φ i s := fun i s hs => by
    have := hφm i ⟨le_rfl, (hε i).le⟩ ⟨hs.1.le, hs.2.trans (hηε i)⟩ hs.1
    rwa [hφ0] at this
  -- a smaller disc whose image is covered by them in their directions
  obtain ⟨R, hR, hRδ, hRη, hRu⟩ : ∃ R > 0, R < δ ∧ (∀ i, R ≤ η i) ∧
      ∀ z ∈ closedBall (0 : ℂ) R, ∀ i, ‖h z - h 0‖ < φ i (η i) * ‖u i‖ := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, ‖h z - h 0‖ < φ i (η i) * ‖u i‖ :=
      eventually_all.2 fun i => ((hc.continuousAt (ball_mem_nhds 0 hδ)).sub
        continuousAt_const).norm.eventually_lt_const (by
          change ‖h 0 - h 0‖ < _
          rw [sub_self, norm_zero]
          exact mul_pos (hφpos i _ ⟨hη i, le_rfl⟩) (norm_pos_iff.2 (hu i)))
    obtain ⟨R₁, hR₁, h2⟩ := nhds_basis_closedBall.mem_iff.1 h1
    have h3 : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R ∧ R < δ ∧ (∀ i, R ≤ η i) ∧ R ≤ R₁ := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ,
        eventually_all.2 fun i => Ioc_mem_nhdsGT (hη i), Ioc_mem_nhdsGT hR₁] with R h4 h5 h6 h7
      exact ⟨h4, h5.2, fun i => (h6 i).2, h7.2⟩
    obtain ⟨R, h4, h5, h6, h7⟩ := h3.exists
    exact ⟨R, h4, h5, h6, fun z hz => h2 (closedBall_subset_closedBall h7 hz)⟩
  -- a continuous angle of the image of a small circle
  obtain ⟨r, hr, hrR, L, hL, hL', hhalf⟩ := Canon.StringNet.PlanarWords.exists_secantLog hR
    (hc.mono (closedBall_subset_ball hRδ)) (hi.mono (closedBall_subset_ball hRδ)) ho
  have hdom : ∀ θ : ℝ, (r, θ, (0 : ℂ)) ∈ Canon.StringNet.PlanarWords.secantDomain r := fun θ =>
    ⟨⟨hr, by linarith⟩, trivial, mem_ball_self (by linarith)⟩
  let f : ℝ → ℝ := fun θ => (L (r, θ, 0)).im
  have hf : Continuous f := Complex.continuous_im.comp (hL.comp_continuous (by fun_prop) hdom)
  have hexp : ∀ θ : ℝ, Complex.exp (L (r, θ, 0)) =
      h (r * Complex.exp (θ * Complex.I)) - h 0 := fun θ => by
    rw [hL' _ (hdom θ)]
    simp [Canon.StringNet.PlanarWords.secant, Canon.StringNet.PlanarWords.polarPoint]
  have hturn : ∀ θ, f (θ + 2 * π) = f θ + 2 * π := fun θ => by
    have e1 := hhalf θ 0 (mem_ball_self (by linarith))
    have e2 := hhalf (θ + π) (Canon.StringNet.PlanarWords.polarPoint (r, θ, 0)) (by
      rw [mem_ball_zero_iff]
      refine (Canon.StringNet.PlanarWords.norm_polarPoint_le _).trans_lt ?_
      simp only [norm_zero, abs_of_pos hr]
      linarith)
    rw [Canon.StringNet.PlanarWords.polarPoint_add_pi, e1] at e2
    have e3 := congrArg Complex.im e2
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re] at e3
    simp only [f]
    rw [show θ + 2 * π = θ + π + π by ring, e3]
    ring
  -- the image of a small ray
  have hray : ∀ i, ∃ c : ℝ, 0 < c ∧
      Complex.exp (L (r, rayAngle (x i), 0)) = c * u i := fun i => by
    have h0 : 0 < N i := one_pos.trans_le (hN i)
    have h1 : r / N i ∈ Ioc 0 (η i) := ⟨by positivity,
      ((div_le_self hr.le (hN i)).trans (by linarith)).trans (hRη i)⟩
    refine ⟨φ i (r / N i), hφpos i _ h1, ?_⟩
    have h2 := hφ i (r / N i) ⟨h1.1.le, h1.2.trans (hηε i)⟩
    rw [mk_neg_one_eq, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0.ne'] at h2
    rw [hexp, h2, add_sub_cancel_left]
  -- it is met only by the ray
  have hmeet : ∀ i b, rayAngle (x i) < b → b < rayAngle (x i) + 2 * π → ∀ k : ℤ,
      f b ≠ f (rayAngle (x i)) + k * (2 * π) := by
    intro i b hb hb' k hk
    obtain ⟨c, hc0, e⟩ := hray i
    have h0 : 0 < N i := one_pos.trans_le (hN i)
    -- the image point lies on the segment
    obtain ⟨τ, hτ, hτe⟩ : ∃ τ : ℝ, 0 < τ ∧ Complex.exp (L (r, b, 0)) = τ * u i := by
      refine ⟨Real.exp ((L (r, b, 0)).re - (L (r, rayAngle (x i), 0)).re) * c, by positivity, ?_⟩
      have h1 : L (r, b, 0) = ((L (r, b, 0)).re - (L (r, rayAngle (x i), 0)).re : ℝ) +
          L (r, rayAngle (x i), 0) + k * (2 * π * Complex.I) := by
        refine Complex.ext ?_ ?_
        · simp
        · simpa [f] using hk
      rw [congrArg Complex.exp h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_add, e]
      push_cast
      ring
    have hmem : (r * Complex.exp (b * Complex.I) : ℂ) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
      linarith
    have hτlt : τ < φ i (η i) := by
      have h1 := hRu _ hmem i
      rw [← hexp, hτe, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] at h1
      exact lt_of_mul_lt_mul_right h1 (norm_nonneg _)
    obtain ⟨s, hs, hsτ⟩ := intermediate_value_Icc (hη i).le
      ((hφc i).mono (Icc_subset_Icc_right (hηε i)))
      (show τ ∈ Icc (φ i 0) (φ i (η i)) by rw [hφ0]; exact ⟨hτ.le, hτlt.le⟩)
    -- so it comes from a point of the ray
    have heq : (r * Complex.exp (b * Complex.I) : ℂ) = s * ⟨x i, -1⟩ := by
      refine hi (closedBall_subset_ball hRδ hmem) ?_ ?_
      · rw [mem_ball_zero_iff, mk_neg_one_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hs.1, abs_of_pos h0, mul_one]
        exact (mul_le_mul_of_nonneg_right hs.2 h0.le).trans_lt (hηδ i)
      · rw [hφ i s ⟨hs.1, hs.2.trans (hηε i)⟩, hsτ, ← hτe, hexp, add_sub_cancel]
    rw [mk_neg_one_eq, ← mul_assoc, ← Complex.ofReal_mul] at heq
    have hr' : r = s * N i := by
      have h1 := congrArg norm heq
      rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr,
        abs_of_nonneg (mul_nonneg hs.1 h0.le), mul_one, mul_one] at h1
    rw [← hr'] at heq
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') heq)
    have hm' : b = rayAngle (x i) + m * (2 * π) := by simpa using congrArg Complex.im hm
    have h1 : (0 : ℝ) < m := by
      by_contra h1
      nlinarith [Real.pi_pos, not_lt.1 h1]
    have h2 : (m : ℝ) < 1 := by
      by_contra h2
      nlinarith [Real.pi_pos, not_lt.1 h2]
    have h3 : 0 < m := by exact_mod_cast h1
    have h4 : m < 1 := by exact_mod_cast h2
    omega
  have hlt : ∀ i b, rayAngle (x i) < b → b < rayAngle (x i) + 2 * π →
      f (rayAngle (x i)) < f b ∧ f b < f (rayAngle (x i)) + 2 * π := fun i b hb hb' =>
    lt_and_lt_of_turn hf (hturn _) (fun b hb hb' => ⟨by simpa using hmeet i b hb hb' 0,
      by simpa using hmeet i b hb hb' 1⟩) hb hb'
  refine ⟨fun i => f (rayAngle (x i)), fun i j hij => ?_, fun i j => ?_, fun i => ?_⟩
  · exact (hlt i _ (strictMono_rayAngle (hx hij)) (rayAngle_lt _ _)).1
  · rcases lt_trichotomy i j with hij | rfl | hij
    · linarith [(hlt i _ (strictMono_rayAngle (hx hij)) (rayAngle_lt _ _)).1, Real.pi_pos]
    · linarith [Real.pi_pos]
    · exact (hlt j _ (strictMono_rayAngle (hx hij)) (rayAngle_lt _ _)).2
  · obtain ⟨c, hc0, e⟩ := hray i
    rw [← Complex.arg_real_mul (u i) hc0, ← e, Complex.arg_exp, Real.Angle.coe_toIocMod]

/-- **Rays in given directions.** For directions `u i` in counterclockwise order, and increasing
`x i`, an orientation-preserving embedding of the plane carries the rays through the points
`x i - i` to rays from `v` in these directions. -/
theorem exists_chart (hx : StrictMono x) (hu : ∀ i, u i ≠ 0) {α : Fin n → ℝ} (hα : StrictMono α)
    (hα' : ∀ i j, α i < α j + 2 * π) (hαu : ∀ i, (α i : Real.Angle) = (u i).arg) (v : ℂ) :
    ∃ h : ℂ → ℂ, Continuous h ∧ Function.Injective h ∧
      (∀ z, Canon.IsPlaneOrientationPreservingAt h z) ∧ h 0 = v ∧
      ∀ i, ∀ s : ℝ, 0 ≤ s →
        h (s * ⟨x i, -1⟩) = v + (s * (√(1 + x i ^ 2) / ‖u i‖) : ℝ) * u i := by
  obtain ⟨f, hf0, -, hf, ho⟩ := Canon.exists_fanMap (fun i => rayAngle (x i)) α
    (strictMono_rayAngle.comp hx) (fun _ _ => rayAngle_lt _ _) hα hα'
  refine ⟨fun z => v + f z, by fun_prop, fun z w e => f.injective (add_left_cancel e), fun z => ?_,
    by simp [hf0], fun i s hs => ?_⟩
  · refine (ho z).of_zero_notMem_segment (.of_forall fun _ => by fun_prop)
      (.of_forall fun _ => f.continuous.continuousAt) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [add_sub_add_left_eq_sub, segment_same, mem_singleton_iff, eq_comm, sub_eq_zero]
    exact f.injective.ne hw
  · have h1 : Complex.exp (α i * Complex.I) = u i / ‖u i‖ := by
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (hαu i)
      have h3 : (α i * Complex.I : ℂ) = (u i).arg * Complex.I + k * (2 * π * Complex.I) := by
        rw [sub_eq_iff_eq_add.1 hk]
        push_cast
        ring
      rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        eq_div_iff (by simpa using hu i), mul_comm, Complex.norm_mul_exp_arg_mul_I]
    have h2 := hf i (s * √(1 + x i ^ 2)) (by positivity)
    change v + f _ = _
    rw [mk_neg_one_eq, ← mul_assoc, ← Complex.ofReal_mul, h2, h1]
    push_cast
    ring

end Published3.Links.RayOrder
