/-
The diameters `{z = ε(w) z̄}` of the solid torus and the boundary of their neighbourhood.
-/
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.Manifold3.TubularBoundaryModels
import Canon.Lemmas.TopManifold.Boundary

/-!
# A family of twisted diameters in the solid torus

For a map `ε` of the circle into itself the surface `{z = ε(w) z̄}` of the closed solid torus is
made of one diameter over each `w`: the annulus `{re z = 0}` for `ε = -1`, the compact Möbius band
for `ε = id`.  Write `z = P + Q` with `P` along the diameter and `Q` normal to it.

## Main results

* `Manifold3.TwistedDiameter.isTubularBoundary`: `{‖Q‖ = 1/4}` bounds a tubular neighbourhood.
* `Manifold3.TwistedDiameter.exists_compressing_disc`: it has a boundary compressing disc.
* `Manifold3.TwistedDiameter.isProperSubmanifold_double_neg_one`,
  `Manifold3.TwistedDiameter.isProperSubmanifold_double_id`: it is properly embedded in the two
  cases above.
-/

open Set Metric Topology Manifold3.BoundaryArcs ComplexConjugate

namespace Manifold3.TwistedDiameter

/-- The closed solid torus. -/
abbrev Torus : Type := closedBall (0 : ℂ) 1 × Circle

variable (ε : C(Circle, Circle))

/-- The component of `z` along the diameter over `w`. -/
noncomputable def along (p : Torus) : ℂ := ((p.1 : ℂ) + (ε p.2 : ℂ) * conj (p.1 : ℂ)) / 2

/-- The component of `z` normal to the diameter over `w`. -/
noncomputable def normal (p : Torus) : ℂ := ((p.1 : ℂ) - (ε p.2 : ℂ) * conj (p.1 : ℂ)) / 2

/-- The points at distance `1/4` from the diameters. -/
noncomputable def double : Set Torus := {p | ‖normal ε p‖ = 1 / 4}

theorem along_add_normal (p : Torus) : along ε p + normal ε p = (p.1 : ℂ) := by
  simp only [along, normal]; ring

theorem mul_conj_along (p : Torus) : (ε p.2 : ℂ) * conj (along ε p) = along ε p := by
  have h : (ε p.2 : ℂ) * conj (ε p.2 : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  simp only [along, map_div₀, map_add, map_mul, Complex.conj_conj, map_ofNat]
  linear_combination ((p.1 : ℂ) / 2) * h

theorem mul_conj_normal (p : Torus) : (ε p.2 : ℂ) * conj (normal ε p) = -normal ε p := by
  have h : (ε p.2 : ℂ) * conj (ε p.2 : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  simp only [normal, map_div₀, map_sub, map_mul, Complex.conj_conj, map_ofNat]
  linear_combination (-(p.1 : ℂ) / 2) * h

theorem continuous_along : Continuous (along ε) := by
  unfold along; fun_prop

theorem continuous_normal : Continuous (normal ε) := by
  unfold normal; fun_prop

/-- A splitting into the two directions is the only one. -/
theorem parts_eq {p : Torus} {a b : ℂ} (h : (p.1 : ℂ) = a + b) (ha : (ε p.2 : ℂ) * conj a = a)
    (hb : (ε p.2 : ℂ) * conj b = -b) : along ε p = a ∧ normal ε p = b := by
  simp only [along, normal, h, map_add, mul_add, ha, hb]
  constructor <;> ring

/-- The two directions are orthogonal. -/
theorem normSq_add {e : Circle} {a b : ℂ} (ha : (e : ℂ) * conj a = a)
    (hb : (e : ℂ) * conj b = -b) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h : (e : ℂ) * conj (e : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hm : conj (a * conj b) = -(a * conj b) := by
    calc conj (a * conj b) = (e : ℂ) * conj (e : ℂ) * (conj a * b) := by
          rw [h, one_mul, map_mul, Complex.conj_conj]
      _ = conj (e : ℂ) * ((e : ℂ) * conj a) * b := by ring
      _ = conj (e : ℂ) * a * -((e : ℂ) * conj b) := by rw [ha, hb, neg_neg]
      _ = -((e : ℂ) * conj (e : ℂ) * (a * conj b)) := by ring
      _ = -(a * conj b) := by rw [h, one_mul]
  have hre : (a * conj b).re = 0 := by
    have := congrArg Complex.re hm
    rw [Complex.conj_re, Complex.neg_re] at this
    linarith
  simp only [Complex.sq_norm, Complex.normSq_add, hre, mul_zero, add_zero]

theorem sq_norm_eq (p : Torus) : ‖(p.1 : ℂ)‖ ^ 2 = ‖along ε p‖ ^ 2 + ‖normal ε p‖ ^ 2 := by
  rw [← normSq_add (mul_conj_along ε p) (mul_conj_normal ε p), along_add_normal]

/-- A point of the circle has a unit vector normal to the diameter over it. -/
theorem exists_unit (w : Circle) : ∃ u : ℂ, ‖u‖ = 1 ∧ (ε w : ℂ) * conj u = -u := by
  obtain ⟨r, hr⟩ := exists_circle_sq_eq (ε w)
  have h : (r : ℂ) * conj (r : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  refine ⟨Complex.I * r, by simp [Circle.norm_coe], ?_⟩
  rw [← hr, Circle.coe_pow, map_mul, Complex.conj_I]
  linear_combination (-Complex.I * (r : ℂ)) * h

theorem isCompact_double : IsCompact (double ε) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact (isClosed_eq (continuous_normal ε).norm continuous_const).isCompact

theorem sq_norm_along_le {p : Torus} (hp : p ∈ double ε) : ‖along ε p‖ ^ 2 ≤ 15 / 16 := by
  have h := sq_norm_eq ε p
  have h1 : ‖normal ε p‖ = 1 / 4 := hp
  have h2 := mem_closedBall_zero_iff.1 p.1.2
  rw [h1] at h
  nlinarith [norm_nonneg (p.1 : ℂ)]

/-- The point of the segment through `p` at time `t`. -/
noncomputable def point (p : Torus) (t : ℝ) : Torus :=
  (discProj (((Real.sqrt ((16 - t ^ 2) / 15) : ℝ) : ℂ) * along ε p + (t : ℂ) * normal ε p), p.2)

theorem continuous_point : Continuous fun q : Torus × ℝ => point ε q.1 q.2 := by
  have := continuous_along ε
  have := continuous_normal ε
  exact (continuous_discProj.comp (by fun_prop)).prodMk (continuous_snd.comp continuous_fst)

theorem parts_point {p : Torus} (hp : p ∈ double ε) {t : ℝ} (ht : |t| ≤ 2) :
    along ε (point ε p t) = ((Real.sqrt ((16 - t ^ 2) / 15) : ℝ) : ℂ) * along ε p ∧
      normal ε (point ε p t) = (t : ℂ) * normal ε p := by
  have ha : (ε p.2 : ℂ) * conj (((Real.sqrt ((16 - t ^ 2) / 15) : ℝ) : ℂ) * along ε p) =
      ((Real.sqrt ((16 - t ^ 2) / 15) : ℝ) : ℂ) * along ε p := by
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, mul_conj_along]
  have hb : (ε p.2 : ℂ) * conj ((t : ℂ) * normal ε p) = -((t : ℂ) * normal ε p) := by
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, mul_conj_normal, mul_neg]
  have ht2 : t ^ 2 ≤ 4 := by nlinarith [sq_abs t, abs_nonneg t]
  refine parts_eq ε (discProj_of_norm_le ?_) ha hb
  rw [← sq_le_one_iff₀ (norm_nonneg _), normSq_add ha hb, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (by linarith), show ‖normal ε p‖ = 1 / 4 from hp]
  nlinarith [sq_norm_along_le ε hp]

theorem point_one {p : Torus} (hp : p ∈ double ε) : point ε p 1 = p := by
  obtain ⟨h1, h2⟩ := parts_point ε hp (t := 1) (by norm_num)
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [← along_add_normal ε (point ε p 1), h1, h2, show ((16 : ℝ) - 1 ^ 2) / 15 = 1 by norm_num,
    Real.sqrt_one]
  simp [along_add_normal]

theorem point_neg_one_mem {p : Torus} (hp : p ∈ double ε) : point ε p (-1) ∈ double ε := by
  obtain ⟨-, h2⟩ := parts_point ε hp (t := -1) (by norm_num)
  show ‖_‖ = _
  rw [h2, norm_mul, Complex.norm_real, norm_neg, norm_one, one_mul]
  exact hp

/-- Every point near the diameters lies on a segment. -/
theorem exists_point {p : Torus} (hp : ‖normal ε p‖ < 1 / 2) :
    ∃ y ∈ double ε, point ε y (4 * ‖normal ε p‖) = p := by
  set t := 4 * ‖normal ε p‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t < 2 := by linarith
  set c := Real.sqrt ((16 - t ^ 2) / 15)
  have hc : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have hc2 : c ^ 2 = (16 - t ^ 2) / 15 := Real.sq_sqrt (by nlinarith)
  obtain ⟨u, hu, hue, hun⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (ε p.2 : ℂ) * conj u = -u ∧
      normal ε p = (‖normal ε p‖ : ℂ) * u := by
    rcases eq_or_ne (normal ε p) 0 with h | h
    · obtain ⟨u, hu, hue⟩ := exists_unit ε p.2
      exact ⟨u, hu, hue, by simp [h]⟩
    · have hn : (‖normal ε p‖ : ℂ) ≠ 0 := by simpa using h
      refine ⟨normal ε p / (‖normal ε p‖ : ℂ), by simp [h], ?_, (mul_div_cancel₀ _ hn).symm⟩
      rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, mul_conj_normal, neg_div]
  set a : ℂ := ((c⁻¹ : ℝ) : ℂ) * along ε p
  set b : ℂ := ((1 / 4 : ℝ) : ℂ) * u
  have ha : (ε p.2 : ℂ) * conj a = a := by
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, mul_conj_along]
  have hb : (ε p.2 : ℂ) * conj b = -b := by
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, hue, mul_neg]
  have hsum : ‖a + b‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), normSq_add ha hb]
    simp only [a, b, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hu, inv_pow,
      hc2]
    have h := sq_norm_eq ε p
    have h2 := mem_closedBall_zero_iff.1 p.1.2
    have : ‖along ε p‖ ^ 2 ≤ (16 - t ^ 2) / 16 := by
      rw [ht]; nlinarith [norm_nonneg (p.1 : ℂ)]
    have : ((16 - t ^ 2) / 15)⁻¹ * ‖along ε p‖ ^ 2 ≤ 15 / 16 := by
      rw [inv_mul_le_iff₀ (by nlinarith)]; linarith
    linarith
  obtain ⟨hya, hyb⟩ := parts_eq ε (p := (discProj (a + b), p.2)) (discProj_of_norm_le hsum) ha hb
  have hy : (discProj (a + b), p.2) ∈ double ε := by
    show ‖_‖ = _
    rw [hyb, norm_mul, Complex.norm_real, hu]
    norm_num
  refine ⟨_, hy, Prod.ext (Subtype.ext ?_) rfl⟩
  obtain ⟨h1, h2⟩ := parts_point ε hy (t := t) (abs_le.2 ⟨by linarith, ht2.le⟩)
  rw [← along_add_normal ε (point ε _ t), h1, h2, hya, hyb]
  show (c : ℂ) * a + (t : ℂ) * b = _
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul,
    ← along_add_normal ε p]
  conv_rhs => rw [hun]
  rw [ht, ← mul_assoc, ← Complex.ofReal_mul]
  congr 3
  ring

/-- The points at distance `1/4` from the diameters bound a tubular neighbourhood of them. -/
theorem isTubularBoundary : IsTubularBoundary {p | normal ε p = 0} (double ε) := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 2, |t| ≤ 2 := fun t ht => abs_le.2 ⟨by linarith [ht.1], ht.2⟩
  have hne : ∀ x : double ε, normal ε (x : Torus) ≠ 0 := fun x h => by
    have := x.2.symm.trans ((congrArg norm h).trans norm_zero)
    norm_num at this
  refine isTubularBoundary_of_flow (isCompact_double ε)
    (fun x => ⟨point ε x (-1), point_neg_one_mem ε x.2⟩) ?_ (fun x hx => hne x ?_)
    (fun q => point ε q.1 q.2) ?_ (fun x => point_one ε x.2) ?_ ?_ ?_
  · exact ((continuous_point ε).comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  · have h2 := (parts_point ε x.2 (t := -1) (by norm_num)).2
    rw [show point ε (x : Torus) (-1) = x from congrArg Subtype.val hx] at h2
    push_cast at h2
    linear_combination h2 / 2
  · exact ((continuous_point ε).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousOn
  · intro x y s hs t ht
    obtain ⟨hxa, hxb⟩ := parts_point ε x.2 (hpos s hs)
    obtain ⟨hya, hyb⟩ := parts_point ε y.2 (hpos t ht)
    constructor
    · intro (e : point ε (x : Torus) s = point ε (y : Torus) t)
      have hw : (x : Torus).2 = (y : Torus).2 := (congrArg Prod.snd e :)
      rw [e, hyb] at hxb
      rw [e, hya] at hxa
      have hn := congrArg norm hxb
      rw [norm_mul, norm_mul, show ‖normal ε (x : Torus)‖ = 1 / 4 from x.2,
        show ‖normal ε (y : Torus)‖ = 1 / 4 from y.2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1] at hn
      obtain rfl : s = t := by linarith
      have hc : ((Real.sqrt ((16 - s ^ 2) / 15) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])).ne'
      have hP := mul_left_cancel₀ hc hxa
      refine ⟨rfl, ?_⟩
      have hP' : normal ε (y : Torus) = normal ε (x : Torus) ∨
          s = 0 ∧ normal ε (y : Torus) = -normal ε (x : Torus) := by
        rcases eq_or_ne s 0 with rfl | h0
        · -- both are multiples of one unit normal, with the same norm
          have hr : (conj (normal ε (y : Torus) / normal ε (x : Torus))) =
              normal ε (y : Torus) / normal ε (x : Torus) := by
            have h1 := mul_conj_normal ε (y : Torus)
            have h2 := mul_conj_normal ε (x : Torus)
            rw [← hw] at h1
            rw [map_div₀, ← mul_div_mul_left (conj (normal ε (y : Torus))) _
              (Circle.coe_ne_zero (ε (x : Torus).2)), h1, h2, neg_div_neg_eq]
          obtain ⟨r, hr'⟩ := Complex.conj_eq_iff_real.1 hr
          rw [div_eq_iff (hne x)] at hr'
          have := congrArg norm hr'
          rw [norm_mul, show ‖normal ε (x : Torus)‖ = 1 / 4 from x.2,
            show ‖normal ε (y : Torus)‖ = 1 / 4 from y.2, Complex.norm_real,
            Real.norm_eq_abs] at this
          rcases (abs_eq zero_le_one).1 (show |r| = 1 by linarith) with rfl | rfl
          · exact Or.inl (by simpa using hr')
          · exact Or.inr ⟨rfl, by simpa using hr'⟩
        · exact Or.inl (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) hxb)
      rcases hP' with h | ⟨h0, h⟩
      · refine Or.inl (Subtype.ext (Prod.ext (Subtype.ext ?_) hw))
        rw [← along_add_normal ε (x : Torus), ← along_add_normal ε (y : Torus), hP, h]
      · refine Or.inr ⟨h0, Subtype.ext (Prod.ext (Subtype.ext ?_) hw.symm)⟩
        obtain ⟨h1, h2⟩ := parts_point ε x.2 (t := -1) (by norm_num)
        rw [← along_add_normal ε (y : Torus), ← along_add_normal ε (point ε x (-1)), h1, h2, hP, h,
          show ((16 : ℝ) - (-1) ^ 2) / 15 = 1 by norm_num, Real.sqrt_one]
        simp
    · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · rfl
      · obtain ⟨h1, -⟩ := parts_point ε x.2 (t := -1) (by norm_num)
        refine Prod.ext (Subtype.ext ?_) rfl
        rw [← along_add_normal ε (point ε x 0), ← along_add_normal ε (point ε _ 0), hxa, hxb, hya,
          hyb, h1, show ((16 : ℝ) - (-1) ^ 2) / 15 = 1 by norm_num, Real.sqrt_one]
        simp
  · ext p
    constructor
    · rintro ⟨x, rfl⟩
      show normal ε (point ε x 0) = 0
      rw [(parts_point ε x.2 (t := 0) (by norm_num)).2]
      simp
    · intro (hp : normal ε p = 0)
      obtain ⟨y, hy, h⟩ := exists_point ε (p := p) (by rw [hp]; norm_num)
      rw [hp, norm_zero, mul_zero] at h
      exact ⟨⟨y, hy⟩, h⟩
  · rw [show (fun q : double ε × ℝ => point ε q.1 q.2) '' univ ×ˢ Ico 0 2 =
      {p : Torus | ‖normal ε p‖ < 1 / 2} from ?_]
    · exact isOpen_lt (continuous_normal ε).norm continuous_const
    ext p
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, ht0, ht2⟩, rfl⟩
      show ‖normal ε (point ε x t)‖ < 1 / 2
      rw [(parts_point ε x.2 (hpos t ⟨ht0, ht2.le⟩)).2, norm_mul,
        show ‖normal ε (x : Torus)‖ = 1 / 4 from x.2, Complex.norm_real, Real.norm_of_nonneg ht0]
      linarith
    · intro (hp : ‖normal ε p‖ < 1 / 2)
      obtain ⟨y, hy, h⟩ := exists_point ε hp
      exact ⟨(⟨y, hy⟩, _), ⟨mem_univ _, by positivity, by linarith⟩, h⟩

/-- For `ε = -1` the normal component is the real part. -/
theorem normal_neg_one (p : Torus) :
    normal (ContinuousMap.const _ (-1)) p = ((p.1 : ℂ).re : ℂ) := by
  rw [normal, Complex.re_eq_add_conj]
  simp

/-- For `ε = id` the normal component is, up to a rotation, the real part after untwisting. -/
theorem norm_normal_id (s : Circle) (p : Torus) :
    ‖normal (ContinuousMap.id _) p‖ = |((moebiusUntwist s p).1 : ℂ).re| := by
  set r : ℂ := (moebiusRoot s p.2 : ℂ)
  have hr : r * conj r = 1 := by
    simp only [r, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hw : (p.2 : ℂ) = r ^ 2 := by
    simp only [r, ← Circle.coe_pow, moebiusRoot_sq]
  have hne : r ≠ 0 := Circle.coe_ne_zero _
  have h : normal (ContinuousMap.id _) p = r * (Complex.I * (((p.1 : ℂ) / r).im : ℂ)) := by
    rw [Complex.im_eq_sub_conj, map_div₀]
    simp only [normal, ContinuousMap.id_apply, hw]
    have hc : conj r = r⁻¹ := eq_inv_of_mul_eq_one_right hr
    rw [hc]
    field_simp
  rw [h, norm_mul, norm_mul, show ‖r‖ = 1 from Circle.norm_coe _, Complex.norm_I, one_mul, one_mul,
    Complex.norm_real, Real.norm_eq_abs, moebiusUntwist_apply_fst, mul_div_assoc, Complex.I_mul_re,
    abs_neg]

/-- Moving the line `re z = c` of the disc to the diameter. -/
noncomputable def shearFun (c : ℝ) (p : Torus) : Torus :=
  (discProj ⟨(p.1 : ℂ).re - c, (p.1 : ℂ).im *
    (Real.sqrt (1 - ((p.1 : ℂ).re - c) ^ 2) / Real.sqrt (1 - (p.1 : ℂ).re ^ 2))⟩, p.2)

theorem coe_shearFun {c : ℝ} {p : Torus} (h : |(p.1 : ℂ).re| < 1) (h' : |(p.1 : ℂ).re - c| < 1) :
    ((shearFun c p).1 : ℂ) = ⟨(p.1 : ℂ).re - c, (p.1 : ℂ).im *
      (Real.sqrt (1 - ((p.1 : ℂ).re - c) ^ 2) / Real.sqrt (1 - (p.1 : ℂ).re ^ 2))⟩ := by
  have hx : 0 < 1 - (p.1 : ℂ).re ^ 2 := by nlinarith [sq_abs (p.1 : ℂ).re, abs_nonneg (p.1 : ℂ).re]
  have hx' : 0 < 1 - ((p.1 : ℂ).re - c) ^ 2 := by
    nlinarith [sq_abs ((p.1 : ℂ).re - c), abs_nonneg ((p.1 : ℂ).re - c)]
  refine discProj_of_norm_le (norm_le_one_of_sq_add_sq_le ?_)
  show ((p.1 : ℂ).re - c) ^ 2 + ((p.1 : ℂ).im * _) ^ 2 ≤ 1
  rw [mul_pow, div_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hx'.le]
  have := re_sq_add_im_sq_le_one p.1
  have : (p.1 : ℂ).im ^ 2 * ((1 - ((p.1 : ℂ).re - c) ^ 2) / (1 - (p.1 : ℂ).re ^ 2)) ≤
      1 - ((p.1 : ℂ).re - c) ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hx]
    nlinarith
  linarith

theorem shearFun_shearFun {c : ℝ} {p : Torus} (h : |(p.1 : ℂ).re| < 1)
    (h' : |(p.1 : ℂ).re - c| < 1) : shearFun (-c) (shearFun c p) = p := by
  have hc := coe_shearFun h h'
  have hre : ((shearFun c p).1 : ℂ).re = (p.1 : ℂ).re - c := by rw [hc]
  have him : ((shearFun c p).1 : ℂ).im = (p.1 : ℂ).im *
      (Real.sqrt (1 - ((p.1 : ℂ).re - c) ^ 2) / Real.sqrt (1 - (p.1 : ℂ).re ^ 2)) := by rw [hc]
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [coe_shearFun (by rwa [hre]) (by rwa [hre, sub_neg_eq_add, sub_add_cancel]), hre, him,
    sub_neg_eq_add, sub_add_cancel]
  have h1 : Real.sqrt (1 - (p.1 : ℂ).re ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [sq_abs (p.1 : ℂ).re, abs_nonneg (p.1 : ℂ).re])).ne'
  have h2 : Real.sqrt (1 - ((p.1 : ℂ).re - c) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2
      (by nlinarith [sq_abs ((p.1 : ℂ).re - c), abs_nonneg ((p.1 : ℂ).re - c)])).ne'
  refine Complex.ext rfl ?_
  show (p.1 : ℂ).im * _ * _ = _
  field_simp

theorem continuousOn_shearFun (c : ℝ) :
    ContinuousOn (shearFun c) {p | |(p.1 : ℂ).re| < 1} := by
  refine (continuous_discProj.comp_continuousOn ?_).prodMk continuous_snd.continuousOn
  have h : ContinuousOn (fun p : Torus => (((p.1 : ℂ).re - c : ℝ) : ℂ) + (((p.1 : ℂ).im *
      (Real.sqrt (1 - ((p.1 : ℂ).re - c) ^ 2) / Real.sqrt (1 - (p.1 : ℂ).re ^ 2)) : ℝ) : ℂ) *
        Complex.I) {p | |(p.1 : ℂ).re| < 1} := by
    have hd : ContinuousOn (fun p : Torus =>
        Real.sqrt (1 - ((p.1 : ℂ).re - c) ^ 2) / Real.sqrt (1 - (p.1 : ℂ).re ^ 2))
        {p | |(p.1 : ℂ).re| < 1} :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun p (hp : |(p.1 : ℂ).re| < 1) =>
        (Real.sqrt_pos.2 (by nlinarith [sq_abs (p.1 : ℂ).re, abs_nonneg (p.1 : ℂ).re])).ne'
    fun_prop
  exact h.congr fun p _ => (Complex.mk_eq_add_mul_I _ _)

/-- The partial homeomorphism that moves the line `re z = c` to the diameter. -/
noncomputable def shear (c : ℝ) (hc : |c| ≤ 1 / 4) : OpenPartialHomeomorph Torus Torus where
  toFun := shearFun c
  invFun := shearFun (-c)
  source := {p | |(p.1 : ℂ).re - c| < 1 / 4}
  target := {p | |(p.1 : ℂ).re| < 1 / 4}
  map_source' p hp := by
    have hp' := abs_lt.1 (show |(p.1 : ℂ).re - c| < 1 / 4 from hp)
    have := abs_le.1 hc
    show |((shearFun c p).1 : ℂ).re| < 1 / 4
    rw [coe_shearFun (abs_lt.2 ⟨by linarith, by linarith⟩) (lt_trans hp (by norm_num))]
    exact hp
  map_target' p hp := by
    have hp' := abs_lt.1 (show |(p.1 : ℂ).re| < 1 / 4 from hp)
    have := abs_le.1 hc
    show |((shearFun (-c) p).1 : ℂ).re - c| < 1 / 4
    rw [coe_shearFun (lt_trans hp (by norm_num)) (abs_lt.2 ⟨by linarith, by linarith⟩)]
    simpa using hp
  left_inv' p hp := by
    have hp' := abs_lt.1 (show |(p.1 : ℂ).re - c| < 1 / 4 from hp)
    have := abs_le.1 hc
    exact shearFun_shearFun (abs_lt.2 ⟨by linarith, by linarith⟩) (lt_trans hp (by norm_num))
  right_inv' p hp := by
    have hp' := abs_lt.1 (show |(p.1 : ℂ).re| < 1 / 4 from hp)
    have := abs_le.1 hc
    have := shearFun_shearFun (c := -c) (p := p) (lt_trans hp (by norm_num))
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    rwa [neg_neg] at this
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := (continuousOn_shearFun c).mono fun p (hp : |(p.1 : ℂ).re - c| < 1 / 4) => by
    have := abs_lt.1 hp
    have := abs_le.1 hc
    show |(p.1 : ℂ).re| < 1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  continuousOn_invFun := (continuousOn_shearFun (-c)).mono fun p hp =>
    show |(p.1 : ℂ).re| < 1 from lt_trans hp (by norm_num)

/-- The two annuli `{|re z| = 1/4}` are properly embedded. -/
theorem isProperSubmanifold_double_neg_one :
    TopManifold.IsProperSubmanifold 3 2 (double (ContinuousMap.const _ (-1))) := by
  refine ⟨by norm_num, (isCompact_double _).isClosed, fun p hp => ?_⟩
  have hiff : ∀ y : Torus, y ∈ double (ContinuousMap.const _ (-1)) ↔ |(y.1 : ℂ).re| = 1 / 4 :=
    fun y => by rw [double, mem_ofPred_eq, normal_neg_one, Complex.norm_real, Real.norm_eq_abs]
  set c := (p.1 : ℂ).re with hcdef
  have hc : |c| = 1 / 4 := (hiff p).1 hp
  have hsrc : p ∈ (shear c hc.le).source := by
    show |(p.1 : ℂ).re - c| < 1 / 4
    rw [← hcdef, sub_self, abs_zero]; norm_num
  have h : ∀ y ∈ (shear c hc.le).source,
      y ∈ double (ContinuousMap.const _ (-1)) ↔ shear c hc.le y ∈ diameterAnnulus := by
    intro y hy
    have hy' := abs_lt.1 (show |(y.1 : ℂ).re - c| < 1 / 4 from hy)
    have := abs_le.1 hc.le
    show _ ↔ ((shearFun c y).1 : ℂ).re = 0
    rw [hiff, coe_shearFun (abs_lt.2 ⟨by linarith, by linarith⟩) (lt_trans hy (by norm_num)),
      sub_eq_zero]
    refine ⟨fun e => ?_, fun e => e ▸ hc⟩
    rcases abs_eq_abs.1 (e.trans hc.symm) with e | e
    · exact e
    · rcases (abs_eq (by norm_num)).1 hc with hc | hc <;> rw [e, hc] at hy' <;> linarith
  rcases isProperSubmanifold_diameterAnnulus.2.2 _ ((h p hsrc).1 hp) with hch | hch
  · exact Or.inl (hch.of_openPartialHomeomorph _ hsrc h)
  · exact Or.inr (hch.of_openPartialHomeomorph _ hsrc h)

/-- The double of the compact Möbius band is properly embedded. -/
theorem isProperSubmanifold_double_id :
    TopManifold.IsProperSubmanifold 3 2 (double (ContinuousMap.id _)) := by
  refine ⟨by norm_num, (isCompact_double _).isClosed, fun p hp => ?_⟩
  obtain ⟨s, hs⟩ := exists_circle_sq_eq p.2
  have hsrc : p ∈ (moebiusUntwist s).source := div_sq_ne_neg_one_of_sq_eq hs
  have h : ∀ y ∈ (moebiusUntwist s).source, y ∈ double (ContinuousMap.id _) ↔
      moebiusUntwist s y ∈ double (ContinuousMap.const _ (-1)) := fun y _ => by
    simp only [double, mem_ofPred_eq, norm_normal_id s, normal_neg_one, Complex.norm_real,
      Real.norm_eq_abs]
  rcases isProperSubmanifold_double_neg_one.2.2 _ ((h p hsrc).1 hp) with hch | hch
  · exact Or.inl (hch.of_openPartialHomeomorph _ hsrc h)
  · exact Or.inr (hch.of_openPartialHomeomorph _ hsrc h)

/-- The diameters are the annulus `{re z = 0}` for `ε = -1`. -/
theorem setOf_normal_eq_zero_neg_one :
    {p : Torus | normal (ContinuousMap.const _ (-1)) p = 0} = diameterAnnulus := by
  ext p
  simp [normal_neg_one, diameterAnnulus]

/-- The diameters are the compact Möbius band for `ε = id`. -/
theorem setOf_normal_eq_zero_id :
    {p : Torus | normal (ContinuousMap.id _) p = 0} = moebiusBandIn (closedBall (0 : ℂ) 1) := by
  ext p
  rw [mem_ofPred_eq, ← norm_eq_zero, norm_normal_id 1, abs_eq_zero,
    mem_moebiusBandIn_iff_moebiusUntwist 1]
  rfl

/-- An arc across a component of `double ε` is pushed into the boundary torus by a disc, and with
no arc of the boundary torus does it bound a disc in `double ε`. -/
theorem exists_compressing_disc :
    ∃ e : closedBall (0 : ℂ) 1 → Torus, IsEmbedding e ∧
      e ⁻¹' double ε = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} ∧
      e ⁻¹' TopManifold.boundary 3 Torus =
        {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ∧
      ¬ ∃ d : closedBall (0 : ℂ) 1 → Torus, IsEmbedding d ∧ range d ⊆ double ε ∧
        d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} =
          e '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} ∧
        d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆
          TopManifold.boundary 3 Torus := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  rw [TopManifold.boundary_solidTorus]
  obtain ⟨u, hu, hue⟩ := exists_unit ε 1
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  -- the disc onto the part `re ≥ 1/4` of the disc
  let a : closedBall (0 : ℂ) 1 → ℝ := fun z =>
    (Real.sqrt (1 - (z : ℂ).re ^ 2) - (z : ℂ).im) / 2
  let x : closedBall (0 : ℂ) 1 → ℝ := fun z => Real.sqrt ((1 + 15 * a z ^ 2) / 16)
  let y : closedBall (0 : ℂ) 1 → ℝ := fun z => Real.sqrt 15 / 4 * (z : ℂ).re
  have hA : ∀ z : closedBall (0 : ℂ) 1, ∃ R, R = Real.sqrt (1 - (z : ℂ).re ^ 2) ∧
      R ^ 2 = 1 - (z : ℂ).re ^ 2 ∧ |(z : ℂ).im| ≤ R := fun z => by
    have := re_sq_add_im_sq_le_one z
    exact ⟨_, rfl, Real.sq_sqrt (by nlinarith), Real.abs_le_sqrt (by linarith)⟩
  have ha0 : ∀ z, 0 ≤ a z := fun z => by
    obtain ⟨R, rfl, -, hi⟩ := hA z
    simp only [a]
    linarith [(abs_le.1 hi).2]
  have hup : ∀ z : closedBall (0 : ℂ) 1, a z = 0 ↔ ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im := fun z => by
    obtain ⟨R, rfl, hR, hi⟩ := hA z
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [a]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
    · rw [show (z : ℂ).im = Real.sqrt (1 - (z : ℂ).re ^ 2) by linarith, ← sq, ← sq, hR]; ring
    · linarith [Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)]
    · nlinarith [Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)]
  have hxy : ∀ z, x z ^ 2 + y z ^ 2 = 1 - 15 / 16 * (1 - a z ^ 2 - (z : ℂ).re ^ 2) := fun z => by
    simp only [x, y, mul_pow, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hab : ∀ z : closedBall (0 : ℂ) 1, a z ^ 2 + (z : ℂ).re ^ 2 ≤ 1 ∧
      (a z ^ 2 + (z : ℂ).re ^ 2 = 1 ↔ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0) := fun z => by
    obtain ⟨R, rfl, hR, hi⟩ := hA z
    have hi' := abs_le.1 hi
    have hR0 := Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [a]
    refine ⟨by nlinarith, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have : (z : ℂ).im = -Real.sqrt (1 - (z : ℂ).re ^ 2) := by nlinarith
      exact ⟨by rw [this, ← sq, ← sq, neg_sq, hR]; ring, by linarith⟩
    · have : (z : ℂ).im = -Real.sqrt (1 - (z : ℂ).re ^ 2) := by nlinarith
      rw [this]; nlinarith
  have hnorm : ∀ z, ‖u * ((x z : ℂ) + (y z : ℂ) * Complex.I)‖ ^ 2 = x z ^ 2 + y z ^ 2 := fun z => by
    rw [norm_mul, hu, one_mul, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hle : ∀ z, ‖u * ((x z : ℂ) + (y z : ℂ) * Complex.I)‖ ≤ 1 := fun z => by
    rw [← sq_le_one_iff₀ (norm_nonneg _), hnorm, hxy]
    nlinarith [(hab z).1]
  let e : closedBall (0 : ℂ) 1 → Torus := fun z =>
    (discProj (u * ((x z : ℂ) + (y z : ℂ) * Complex.I)), 1)
  have hval : ∀ z, ((e z).1 : ℂ) = u * ((x z : ℂ) + (y z : ℂ) * Complex.I) := fun z =>
    discProj_of_norm_le (hle z)
  have hparts : ∀ z, normal ε (e z) = (x z : ℂ) * u := fun z => by
    refine (parts_eq ε (a := u * ((y z : ℂ) * Complex.I)) ?_ ?_ ?_).2
    · rw [hval]; ring
    · show (ε 1 : ℂ) * _ = _
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (-(y z : ℂ) * Complex.I) * hue
    · show (ε 1 : ℂ) * _ = _
      rw [map_mul, Complex.conj_ofReal]
      linear_combination (x z : ℂ) * hue
  have hx : ∀ z, x z = 1 / 4 ↔ a z = 0 := fun z => by
    simp only [x]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    constructor <;> intro h <;> nlinarith
  have he : IsEmbedding e := by
    have hc : Continuous e := by
      refine (continuous_discProj.comp ?_).prodMk continuous_const
      simp only [x, y, a]
      fun_prop
    refine (hc.isClosedEmbedding fun z w h => Subtype.ext ?_).isEmbedding
    have h1 := congrArg (fun p : Torus => (p.1 : ℂ)) h
    simp only [hval] at h1
    have h2 := mul_left_cancel₀ hu0 h1
    have hre : (z : ℂ).re = (w : ℂ).re := by
      have h3 := congrArg Complex.im h2
      simp [y] at h3
      exact h3
    have hxx : x z = x w := by simpa using congrArg Complex.re h2
    simp only [x] at hxx
    rw [Real.sqrt_inj (by positivity) (by positivity)] at hxx
    have haa : a z = a w := (pow_left_inj₀ (ha0 z) (ha0 w) two_ne_zero).1 (by linarith)
    simp only [a, hre] at haa
    exact Complex.ext hre (by linarith)
  refine ⟨e, he, ?_, ?_, ?_⟩
  · ext z
    rw [mem_preimage, double, mem_ofPred_eq, hparts, norm_mul, hu, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), hx, hup]
    rfl
  · ext z
    rw [mem_preimage, mem_ofPred_eq, hval, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      hnorm, hxy, one_pow]
    refine Iff.trans ?_ (hab z).2
    constructor <;> intro h <;> linarith
  rintro ⟨d, hd, hdD, hdu, hdl⟩
  -- `im (z² / ε)` does not vanish where `double ε` meets the boundary torus
  let J : Torus → ℝ := fun p => ((p.1 : ℂ) ^ 2 * conj (ε p.2 : ℂ)).im
  have hJne : ∀ p ∈ double ε, ‖(p.1 : ℂ)‖ = 1 → J p ≠ 0 := by
    intro p hp hn hJ
    have hP := mul_conj_along ε p
    have hQ := mul_conj_normal ε p
    set P := along ε p
    set Q := normal ε p
    have h : (ε p.2 : ℂ) * conj (ε p.2 : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    have key : (p.1 : ℂ) ^ 2 * conj (ε p.2 : ℂ) =
        P * conj P - Q * conj Q + 2 * (conj P * Q) := by
      rw [← along_add_normal ε p]
      linear_combination
        (-(P * conj (ε p.2 : ℂ)) - 2 * Q * conj (ε p.2 : ℂ)) * hP +
          Q * conj (ε p.2 : ℂ) * hQ + (P * conj P - Q * conj Q + 2 * Q * conj P) * h
    have him : (conj P * Q).im = 0 := by
      simp only [J, key, Complex.mul_conj] at hJ
      simpa [Complex.sub_im, Complex.add_im] using hJ
    have hre : (conj P * Q).re = 0 := by
      have h1 := sq_norm_eq ε p
      rw [← along_add_normal ε p, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_add] at h1
      have : (P * conj Q).re = 0 := by linarith
      simp [Complex.mul_re] at this ⊢
      linarith
    have h0 : conj P * Q = 0 := Complex.ext hre him
    have hQn : ‖Q‖ = 1 / 4 := hp
    rcases mul_eq_zero.1 h0 with h0 | h0
    · have h1 := sq_norm_eq ε p
      rw [hn, show ‖along ε p‖ = 0 by simpa [P] using h0, show ‖normal ε p‖ = 1 / 4 from hQn] at h1
      norm_num at h1
    · rw [h0, norm_zero] at hQn; norm_num at hQn
  have hJc : Continuous J := by fun_prop
  -- the lower arc of `d` joins the two ends of `e`
  let L : Icc (-Real.pi) 0 → closedBall (0 : ℂ) 1 := fun t =>
    ⟨Circle.exp t, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
  have hL : ∀ t, ‖(L t : ℂ)‖ = 1 ∧ (L t : ℂ).im ≤ 0 := fun t => ⟨Circle.norm_coe _, by
    show (Circle.exp (t : ℝ) : ℂ).im ≤ 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le t.2.2 t.2.1⟩
  let t₁ : Icc (-Real.pi) 0 := ⟨0, by simp [Real.pi_pos.le]⟩
  let t₂ : Icc (-Real.pi) 0 := ⟨-Real.pi, by simp [Real.pi_pos.le]⟩
  have h12 : (L t₁ : ℂ) = 1 ∧ (L t₂ : ℂ) = -1 :=
    ⟨by simp [L, t₁], by simp [L, t₂]⟩
  have hend : ∀ t, (t = t₁ ∨ t = t₂) → d (L t) = e (L t₁) ∨ d (L t) = e (L t₂) := by
    intro t ht
    obtain ⟨v, hv, hve⟩ := hdu.le (mem_image_of_mem d (show L t ∈
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} from ⟨(hL t).1, by
        rcases ht with rfl | rfl <;> simp [h12.1, h12.2]⟩))
    have hb : ‖((d (L t)).1 : ℂ)‖ = 1 := hdl (mem_image_of_mem d (hL t))
    rw [← hve, hval, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, hnorm, hxy,
      one_pow] at hb
    have h0 := (hup v).2 hv
    rw [h0] at hb
    have hre : |(v : ℂ).re| = 1 := by
      rw [← pow_left_inj₀ (abs_nonneg _) zero_le_one two_ne_zero, sq_abs]; linarith
    have him : (v : ℂ).im = 0 := by
      have := re_sq_add_im_sq_le_one v
      nlinarith [sq_abs (v : ℂ).re]
    rcases (abs_eq zero_le_one).1 hre with h | h
    · exact Or.inl (hve.symm.trans (congrArg e (Subtype.ext
        (Complex.ext (by simp [h12.1, h]) (by simp [h12.1, him])))))
    · exact Or.inr (hve.symm.trans (congrArg e (Subtype.ext
        (Complex.ext (by simp [h12.2, h]) (by simp [h12.2, him])))))
  have hJe : ∀ z, a z = 0 → J (e z) = -(2 * x z * y z) := fun z _ => by
    show (((e z).1 : ℂ) ^ 2 * conj (ε 1 : ℂ)).im = _
    have hu2 : u ^ 2 * conj (ε 1 : ℂ) = -1 := by
      have h : (ε 1 : ℂ) * conj (ε 1 : ℂ) = 1 := by
        rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
      have hun : u * conj u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
      linear_combination
        (u * conj (ε 1 : ℂ)) * hue - h - ((ε 1 : ℂ) * conj (ε 1 : ℂ)) * hun
    rw [hval, mul_pow, mul_right_comm, hu2]
    simp [sq]
    ring
  have hsgn : J (e (L t₁)) < 0 ∧ 0 < J (e (L t₂)) := by
    have ha : a (L t₁) = 0 ∧ a (L t₂) = 0 := by simp [a, h12.1, h12.2]
    rw [hJe _ ha.1, hJe _ ha.2]
    have hx' := (hx (L t₁)).2 ha.1
    have hx'' := (hx (L t₂)).2 ha.2
    have : 0 < Real.sqrt 15 := by positivity
    simp only [hx', hx'', y, h12.1, h12.2, Complex.one_re, Complex.neg_re]
    constructor <;> linarith
  have hJd : Continuous fun t => J (d (L t)) :=
    hJc.comp (hd.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
  have hnz : ∀ t, J (d (L t)) ≠ 0 := fun t =>
    hJne _ (hdD (mem_range_self _)) (hdl (mem_image_of_mem d (hL t)))
  have hinj : d (L t₁) ≠ d (L t₂) := fun h => by
    have := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) (hd.injective h)
    simp only [h12.1, h12.2] at this
    norm_num at this
  have : PreconnectedSpace (Icc (-Real.pi) 0) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hcross : ∀ s t, J (d (L s)) < 0 → 0 < J (d (L t)) → False := fun s t hs ht => by
    obtain ⟨q, hq⟩ := intermediate_value_univ s t hJd ⟨hs.le, ht.le⟩
    exact hnz q hq
  rcases hend t₁ (Or.inl rfl) with h1 | h1 <;> rcases hend t₂ (Or.inr rfl) with h2 | h2
  · exact hinj (h1.trans h2.symm)
  · exact hcross t₁ t₂ (by rw [h1]; exact hsgn.1) (by rw [h2]; exact hsgn.2)
  · exact hcross t₂ t₁ (by rw [h2]; exact hsgn.1) (by rw [h1]; exact hsgn.2)
  · exact hinj (h1.trans h2.symm)

end Manifold3.TwistedDiameter
