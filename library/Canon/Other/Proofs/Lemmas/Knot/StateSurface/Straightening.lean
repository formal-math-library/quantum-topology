import Canon.Other.Proofs.Lemmas.Knot.StateSurface.RadialTwist
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Knot.Tube.Sign
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Straightening a solid torus by a radial twist

A solid torus is squeezed into a thin one, turned some number of times about its core, and each
sphere of a gauge is then turned by its own angle. The result is an open embedding that keeps the
core and preserves orientation, however rough the angles are near the core.

## Main results

* `Canon.StateSurface.Gauge.isOpenEmbedding_straightening`
* `Canon.StateSurface.Gauge.isOrientationPreservingAt_straightening`
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon.StateSurface.Gauge

variable {A : Type*} (N : Gauge)

/-- Turning by nothing changes nothing. -/
lemma twistFun_one (p : A × ℂ) : N.twistFun (fun _ => 1) p = p := by
  by_cases h : p.2 = 0
  · simp [twistFun, h, Prod.ext_iff]
  · simp [twistFun, h, N.point_direction h]

/-- Turning fixes the origins. -/
lemma twistFun_zero (e : A × ℝ → Circle) (a : A) : N.twistFun e (a, 0) = (a, 0) := by
  simp [twistFun]

/-- The direction of a positive multiple of a unit number is that number. -/
lemma direction_ofReal_mul {r : ℝ} (hr : 0 < r) (u : Circle) : direction ((r : ℂ) * u) = u := by
  refine Circle.ext ?_
  rw [coe_direction (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u))]
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- The squeeze of the plane into a disc, written out. -/
lemma univBall_apply {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) δ w = ((δ * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * w := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hδ]
  show δ • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) +ᵥ (0 : ℂ) = _
  rw [vadd_eq_add, add_zero, smul_smul, Complex.real_smul]

/-- The squeeze into the disc of radius `δ`, followed by `a` turns about the core and the turn of
each sphere of the gauge by its angle. -/
def straightening (e : Circle × ℝ → Circle) (δ : ℝ) (a : ℤ) (p : Circle × ℂ) : Circle × ℂ :=
  N.twistFun e (p.1, ((p.1 ^ a : Circle) : ℂ) * OpenPartialHomeomorph.univBall (0 : ℂ) δ p.2)

/-- The straightening keeps the parameter along the core. -/
lemma straightening_fst (e : Circle × ℝ → Circle) (δ : ℝ) (a : ℤ) (p : Circle × ℂ) :
    (N.straightening e δ a p).1 = p.1 := rfl

/-- The straightening fixes the core. -/
lemma straightening_zero (e : Circle × ℝ → Circle) (δ : ℝ) (a : ℤ) (z : Circle) :
    N.straightening e δ a (z, 0) = (z, 0) := by
  simp [straightening, OpenPartialHomeomorph.univBall_apply_zero, N.twistFun_zero]

variable {e : Circle × ℝ → Circle} {δ : ℝ}

/-- The straightening is an open embedding. -/
theorem isOpenEmbedding_straightening (he : ∀ q : Circle × ℝ, 0 < q.2 → ContinuousAt e q)
    (a : ℤ) : IsOpenEmbedding (N.straightening e δ a) := by
  let turn : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := fun p => (p.1, ((p.1 ^ a : Circle) : ℂ) * p.2)
      invFun := fun p => (p.1, ((p.1 ^ (-a) : Circle) : ℂ) * p.2)
      left_inv := fun p => Prod.ext rfl (by
        simp only [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Circle.coe_one, one_mul])
      right_inv := fun p => Prod.ext rfl (by
        simp only [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Circle.coe_one, one_mul])
      continuous_toFun := continuous_fst.prodMk
        ((continuous_subtype_val.comp ((continuous_zpow a : Continuous fun z : Circle => z ^ a).comp
          continuous_fst)).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        ((continuous_subtype_val.comp ((continuous_zpow (-a) :
          Continuous fun z : Circle => z ^ (-a)).comp continuous_fst)).mul
          continuous_snd) }
  exact (N.twist e he).isOpenEmbedding.comp (turn.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap ((OpenPartialHomeomorph.univBall (0 : ℂ) δ).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _))))

/-- The straightening of a thin enough squeeze stays near the core. -/
theorem eventually_norm_straightening_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ (e : Circle × ℝ → Circle) (a : ℤ) (p : Circle × ℂ), ‖(N.straightening e δ a p).2‖ < ε := by
  obtain ⟨m, hm, hle⟩ := N.exists_mul_norm_le
  obtain ⟨η, hη, hN⟩ := Metric.continuousAt_iff.1
    (N.continuous.continuousAt (x := (0 : ℂ))) (m * ε) (mul_pos hm hε)
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ e a p
  set y : ℂ := ((p.1 ^ a : Circle) : ℂ) * OpenPartialHomeomorph.univBall (0 : ℂ) δ p.2 with hy
  have hmem : OpenPartialHomeomorph.univBall (0 : ℂ) δ p.2 ∈ ball (0 : ℂ) δ := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hδ.1]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have hNy : N y < m * ε := by
    have := hN (x := y) (by
      rw [dist_zero_right, hy, norm_mul, Circle.norm_coe, one_mul]
      exact (mem_ball_zero_iff.1 hmem).trans hδ.2)
    rw [Real.dist_eq, N.map_zero, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have h := (hle (N.straightening e δ a p).2).trans_eq (N.map_twistFun e (p.1, y))
  nlinarith [norm_nonneg (N.straightening e δ a p).2]

/-- Off the core the straightening takes the directions that have turned `-a` times to the angles
of the spheres. -/
theorem direction_straightening_eq_iff (hδ : 0 < δ) (a : ℤ) (z : Circle) {w : ℂ} (hw : w ≠ 0) :
    (N.straightening e δ a (z, w)).2 ≠ 0 ∧
      (direction (N.straightening e δ a (z, w)).2 = e (z, N (N.straightening e δ a (z, w)).2) ↔
        direction w = z ^ (-a)) := by
  set y : ℂ := ((z ^ a : Circle) : ℂ) * OpenPartialHomeomorph.univBall (0 : ℂ) δ w with hy
  have hy' : y = ((δ * (√(1 + ‖w‖ ^ 2))⁻¹ * ‖w‖ : ℝ) : ℂ) *
      ((z ^ a * direction w : Circle) : ℂ) := by
    rw [hy, univBall_apply hδ, Circle.coe_mul, coe_direction hw]
    have : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    push_cast
    field_simp
  have hr : 0 < δ * (√(1 + ‖w‖ ^ 2))⁻¹ * ‖w‖ := by positivity
  have hy0 : y ≠ 0 := hy' ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
  have hN : 0 < N y := N.pos _ hy0
  have hx : (N.straightening e δ a (z, w)).2 = N.point (N y) (e (z, N y) * direction y) := by
    show (if y = 0 then (0 : ℂ) else _) = _
    rw [if_neg hy0]
  refine ⟨fun h => hN.ne' ?_, ?_⟩
  · rw [← N.map_point hN.le (e (z, N y) * direction y), ← hx, h, N.map_zero]
  rw [hx, N.direction_point hN, N.map_point hN.le, mul_eq_left, hy', direction_ofReal_mul hr,
    zpow_neg, mul_eq_one_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]

/-- The straightening read in the coordinates `(exp (i t), x + i y)`. -/
def straighteningLift (e : Circle × ℝ → Circle) (δ : ℝ) (a : ℤ)
    (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 0, (N.straightening e δ a (circlePlane u)).2.re,
    (N.straightening e δ a (circlePlane u)).2.im]

/-- The lift lies over the straightening. -/
lemma circlePlane_straighteningLift (e : Circle × ℝ → Circle) (δ : ℝ) (a : ℤ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    circlePlane (N.straighteningLift e δ a u) = N.straightening e δ a (circlePlane u) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [straighteningLift, circlePlane, straightening_fst]

/-- The lift of the straightening preserves orientation. -/
theorem isOrientationPreservingAt_straightening
    (he : ∀ q : Circle × ℝ, 0 < q.2 → ContinuousAt e q) (hδ : 0 < δ) (a : ℤ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreservingAt (N.straighteningLift e δ a) v := by
  obtain ⟨α, hα⟩ := Circle.exp_surjective (e (1, 1))
  -- the angles are let go along the core first and then along the radius
  let e' : (unitInterval × ℝ) × ℝ → Circle := fun q =>
    e (Circle.exp ((1 - (q.1.1 : ℝ)) * q.1.2), (1 - (q.1.1 : ℝ)) * q.2 + q.1.1) *
      (Circle.exp ((q.1.1 : ℝ) * α))⁻¹
  have he' : ∀ q : (unitInterval × ℝ) × ℝ, 0 < q.2 → ContinuousAt e' q := fun q hq => by
    have hpos : 0 < (1 - (q.1.1 : ℝ)) * q.2 + q.1.1 := by
      rcases q.1.1.2.1.lt_or_eq with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 q.1.1.2.2) hq.le]
      · rw [← h]; linarith
    refine ContinuousAt.mul ?_ (by fun_prop)
    exact ContinuousAt.comp' (f := fun q : (unitInterval × ℝ) × ℝ =>
      (Circle.exp ((1 - (q.1.1 : ℝ)) * q.1.2), (1 - (q.1.1 : ℝ)) * q.2 + (q.1.1 : ℝ)))
      (he _ hpos) (by fun_prop)
  -- the squeeze is let go and the turns about the core are undone
  let k : unitInterval → ℂ → ℝ := fun s w =>
    ((1 - (s : ℝ)) * δ + s) * (√(1 + (1 - (s : ℝ)) ^ 2 * ‖w‖ ^ 2))⁻¹
  let c : unitInterval → ℝ → Circle := fun s θ => Circle.exp ((1 - (s : ℝ)) * a * θ)
  let Y : unitInterval → EuclideanSpace ℝ (Fin 3) → ℂ := fun s u =>
    ((c s (u 0) : Circle) : ℂ) * ((k s ⟨u 1, u 2⟩ : ℂ) * ⟨u 1, u 2⟩)
  let Ψ : unitInterval → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s u =>
    !₂[u 0, (N.twistFun e' ((s, u 0), Y s u)).2.re, (N.twistFun e' ((s, u 0), Y s u)).2.im]
  have hΨc : Continuous fun x : unitInterval × EuclideanSpace ℝ (Fin 3) => Ψ x.1 x.2 := by
    have hw : Continuous fun x : unitInterval × EuclideanSpace ℝ (Fin 3) =>
        (⟨x.2 1, x.2 2⟩ : ℂ) := circlePlane.continuous.snd.comp continuous_snd
    have hk : Continuous fun x : unitInterval × EuclideanSpace ℝ (Fin 3) =>
        k x.1 ⟨x.2 1, x.2 2⟩ := (by fun_prop : Continuous fun x :
          unitInterval × EuclideanSpace ℝ (Fin 3) => (1 - (x.1 : ℝ)) * δ + x.1).mul
        ((Real.continuous_sqrt.comp (continuous_const.add
          ((by fun_prop : Continuous fun x : unitInterval × EuclideanSpace ℝ (Fin 3) =>
            (1 - (x.1 : ℝ)) ^ 2).mul (hw.norm.pow 2)))).inv₀ fun x => (Real.sqrt_pos.2
          (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).ne')
    have hT := (N.continuous_twistFun he').comp ((continuous_fst.prodMk
      ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).prodMk
        (((by fun_prop : Continuous fun x : unitInterval × EuclideanSpace ℝ (Fin 3) =>
          ((c x.1 (x.2 0) : Circle) : ℂ))).mul ((Complex.continuous_ofReal.comp hk).mul hw)))
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    · exact Complex.continuous_re.comp hT.snd
    · exact Complex.continuous_im.comp hT.snd
  have hΨi : ∀ s, Function.Injective (Ψ s) := fun s u u' h => by
    have h0 : u 0 = u' 0 := by simpa [Ψ] using congrArg (· 0) h
    have h1 : N.twistFun e' ((s, u 0), Y s u) = N.twistFun e' ((s, u' 0), Y s u') :=
      Prod.ext (by simp [twistFun, h0]) (Complex.ext (by simpa [Ψ] using congrArg (· 1) h)
        (by simpa [Ψ] using congrArg (· 2) h))
    have h2 := congrArg (N.twistFun fun q => (e' q)⁻¹) h1
    rw [N.twistFun_twistFun (fun _ _ => inv_mul_cancel _),
      N.twistFun_twistFun fun _ _ => inv_mul_cancel _] at h2
    have h3 := congrArg Prod.snd h2
    simp only [Y, h0, mul_right_inj' (Circle.coe_ne_zero _)] at h3
    set w : ℂ := ⟨u 1, u 2⟩
    set w' : ℂ := ⟨u' 1, u' 2⟩
    have hC : 0 < (1 - (s : ℝ)) * δ + s := by
      rcases s.2.1.lt_or_eq with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 s.2.2) hδ.le]
      · rw [← h]; linarith
    have hk : ∀ x : ℂ, 0 < k s x := fun x => mul_pos hC (by positivity)
    have hn : ‖w‖ = ‖w'‖ := by
      have h4 := congrArg norm h3
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk _).le, k, mul_assoc,
        mul_right_inj' hC.ne', inv_mul_eq_div] at h4
      rw [div_eq_div_iff (by positivity) (by positivity)] at h4
      have h5 := congrArg (· ^ 2) h4
      simp only [mul_pow] at h5
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h5
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
    have hw : w = w' := by
      simp only [k, hn] at h3
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hk w').ne') h3
    ext i
    fin_cases i
    · exact h0
    · exact congrArg Complex.re hw
    · exact congrArg Complex.im hw
  have hzero : Ψ 0 = N.straighteningLift e δ a := funext fun u => by
    have key : (N.twistFun e' (((0 : unitInterval), u 0), Y 0 u)).2 =
        (N.straightening e δ a (circlePlane u)).2 := by
      have hy : Y 0 u = ((Circle.exp (u 0) ^ a : Circle) : ℂ) *
          OpenPartialHomeomorph.univBall (0 : ℂ) δ ⟨u 1, u 2⟩ := by
        have hc : c 0 (u 0) = Circle.exp (u 0) ^ a := by
          rw [← Circle.exp_zsmul, zsmul_eq_mul]
          simp [c]
        simp [Y, k, hc, univBall_apply hδ]
      simp [straightening, twistFun, circlePlane, e', hy]
    simp only [Ψ, straighteningLift, key]
  have hone : Ψ 1 = id := funext fun u => by
    have key : (N.twistFun e' (((1 : unitInterval), u 0), Y 1 u)).2 = ⟨u 1, u 2⟩ := by
      have hy : Y 1 u = ⟨u 1, u 2⟩ := by simp [Y, k, c]
      have he1 : ∀ r : ℝ, e' (((1 : unitInterval), u 0), r) = 1 := fun r => by simp [e', hα]
      rw [hy]
      by_cases hw : (⟨u 1, u 2⟩ : ℂ) = 0
      · simp [twistFun, hw]
      · simp [twistFun, hw, he1, N.point_direction hw]
    ext i
    fin_cases i <;> simp [Ψ, key]
  have hmap : ∀ s, ∃ F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}),
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (F x : EuclideanSpace ℝ (Fin 3)) =
        Ψ s (v + (1 : ℝ) • (x : EuclideanSpace ℝ (Fin 3))) - Ψ s v := fun s =>
    exists_sphereMap (f := Ψ s) (hΨc.comp (by fun_prop : Continuous fun u => (s, u))).continuousOn
      (hΨi s).injOn ⟨one_pos, le_rfl⟩
  choose F hF using hmap
  have hclass : ∀ s, HasLocalClass (Ψ s) v (F s) := fun s => hasLocalClass_of_injOn one_pos
    (hΨc.comp (by fun_prop : Continuous fun u => (s, u))).continuousOn (hΨi s).injOn (hF s)
  have hhom : (F 1).Homotopic (F 0) := by
    let σ : ℝ → unitInterval := fun t => Set.projIcc 0 1 zero_le_one (1 - t)
    refine homotopic_of_family (fun t x => Ψ (σ t) (v + (1 : ℝ) • x) - Ψ (σ t) v) ?_
      (fun t x h => ?_) (fun x => ?_) fun x => ?_
    · have hσ : Continuous σ := continuous_projIcc.comp (by fun_prop)
      exact (hΨc.comp ((hσ.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (by fun_prop))).sub (hΨc.comp ((hσ.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_const))
    · exact add_smul_ne x one_pos v (hΨi _ (sub_eq_zero.1 h))
    · simp [σ, hF]
    · simp [σ, hF]
  rw [isOrientationPreservingAt_iff]
  have h1 : (F 1).Homotopic (sphereToPunctured 3) :=
    (hone ▸ hclass 1).homotopic (hasLocalClass_id v)
  exact hzero ▸ (hclass 0).of_homotopic (hhom.symm.trans h1)

end Canon.StateSurface.Gauge
