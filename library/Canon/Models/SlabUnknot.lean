import Canon.Topology.Knot.LinkingNumber
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

noncomputable section

open Set Function

namespace SlabUnknotModel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e₁" => (!₂[1, 0, 0] : ℝ³)
local notation "e₂" => (!₂[0, 1, 0] : ℝ³)
local notation "e₃" => (!₂[0, 0, 1] : ℝ³)
local notation "c₀" => (!₂[0, 0, 1 / 2] : ℝ³)

/-- The library's `+1`-framed unknot translated by `½` upward.
See more: Lyubashenko, Invariants of 3-manifolds and projective representations of mapping class
groups via quantum groups at roots of unity, §7.1, prose (pdf p. 52).
-/
def liftedUnknot : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun k := ⟨fun x => FramedLink.positiveUnknot.toFun k x + (0, 0, 1 / 2), by fun_prop⟩
  injective p q h := FramedLink.positiveUnknot.injective (add_right_cancel h)

/-- The offset `(2u - 1)/16` of the level `u` of the band from its core.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
-/
def offset (u : ℝ) : ℝ := (2 * u - 1) / 16

/-- The framing ribbon of the lifted unknot as a band `S¹ × ℝ → ℝ³`:
`(z, u) ↦ ((1 + c Re z) Re z, (1 + c Re z) Im z, ½ - c Im z)`, `c = (2u - 1)/16`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
-/
def bandMap (p : Circle × ℝ) : ℝ³ :=
  ((1 + offset p.2 * (p.1 : ℂ).re) * (p.1 : ℂ).re) • e₁ +
    ((1 + offset p.2 * (p.1 : ℂ).re) * (p.1 : ℂ).im) • e₂ +
      (1 / 2 - (p.1 : ℂ).im * offset p.2) • e₃

/-- The three coordinates of the band map.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
-/
theorem bandMap_coords (p : Circle × ℝ) :
    (bandMap p 0, bandMap p 1, bandMap p 2) =
      ((1 + offset p.2 * (p.1 : ℂ).re) * (p.1 : ℂ).re,
        (1 + offset p.2 * (p.1 : ℂ).re) * (p.1 : ℂ).im, 1 / 2 - (p.1 : ℂ).im * offset p.2) := by
  simp [bandMap]

/-- The band map read in the angle.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
-/
theorem bandMap_exp (t u : ℝ) : bandMap (Circle.exp t, u) =
    ((1 + offset u * Real.cos t) * Real.cos t) • e₁ +
      ((1 + offset u * Real.cos t) * Real.sin t) • e₂ + (1 / 2 - Real.sin t * offset u) • e₃ := by
  simp only [bandMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- On the band `S¹ × [0, 1]` the band map is the lifted unknot at the thickening coordinates
`((1 + 2u)/4, ½)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
-/
theorem bandMap_eq_toFun (z : Circle) (u : unitInterval) :
    (bandMap (z, u) 0, bandMap (z, u) 1, bandMap (z, u) 2) =
      liftedUnknot.toFun () (z, FramedLink.band u, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rw [bandMap_coords]
  simp only [liftedUnknot, FramedLink.positiveUnknot, FramedLink.band, offset,
    ContinuousMap.coe_mk, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The band map is injective on the band `S¹ × [0, 1]`: it is the lifted unknot there.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
-/
theorem bandMap_injOn : InjOn bandMap (univ ×ˢ Icc 0 1) := by
  rintro ⟨z, u⟩ ⟨-, hu⟩ ⟨z', u'⟩ ⟨-, hu'⟩ h
  have h1 := bandMap_eq_toFun z ⟨u, hu⟩
  have h2 := bandMap_eq_toFun z' ⟨u', hu'⟩
  have h' := congrArg (fun v => (v 0, v 1, v 2)) h
  simp only at h'
  rw [h1, h2] at h'
  have hi := @liftedUnknot.injective ((), z, _, _) ((), z', _, _) h'
  have hz : z = z' := congrArg (fun q => q.2.1) hi
  have hb := congrArg (fun q => ((q.2.2.1 : unitInterval) : ℝ)) hi
  simp only [FramedLink.band] at hb
  have : u = u' := by linarith
  rw [hz, this]

/-- The two derivatives of the band map are linearly independent at every point of the band.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
-/
theorem bandMap_linearIndependent (t u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (fun t => bandMap (Circle.exp t, u)) t,
      deriv (fun u => bandMap (Circle.exp t, u)) u] := by
  have hft : (fun t => bandMap (Circle.exp t, u)) = fun t =>
      ((1 + offset u * Real.cos t) * Real.cos t) • e₁ +
        ((1 + offset u * Real.cos t) * Real.sin t) • e₂ + (1 / 2 - Real.sin t * offset u) • e₃ :=
    funext fun t => bandMap_exp t u
  have hfu : (fun u => bandMap (Circle.exp t, u)) = fun u =>
      ((1 + (2 * u - 1) / 16 * Real.cos t) * Real.cos t) • e₁ +
        ((1 + (2 * u - 1) / 16 * Real.cos t) * Real.sin t) • e₂ +
          (1 / 2 - Real.sin t * ((2 * u - 1) / 16)) • e₃ :=
    funext fun u => bandMap_exp t u
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have a1 := ((hc.const_mul (offset u)).const_add 1).mul hc
  have a2 := ((hc.const_mul (offset u)).const_add 1).mul hs
  have a3 := (hs.mul_const (offset u)).const_sub (1 / 2)
  have hdt := ((a1.smul_const e₁).add (a2.smul_const e₂)).add (a3.smul_const e₃)
  have ho : HasDerivAt (fun u : ℝ => (2 * u - 1) / 16) (1 / 8) u :=
    ((((hasDerivAt_id' u).const_mul 2).sub_const 1).div_const 16).congr_deriv (by norm_num)
  have b1 := ((ho.mul_const (Real.cos t)).const_add 1).mul_const (Real.cos t)
  have b2 := ((ho.mul_const (Real.cos t)).const_add 1).mul_const (Real.sin t)
  have b3 := (ho.const_mul (Real.sin t)).const_sub (1 / 2)
  have hdu := ((b1.smul_const e₁).add (b2.smul_const e₂)).add (b3.smul_const e₃)
  have hdt2 : HasDerivAt (fun t => ((1 + offset u * Real.cos t) * Real.cos t) • e₁ +
      ((1 + offset u * Real.cos t) * Real.sin t) • e₂ + (1 / 2 - Real.sin t * offset u) • e₃)
      _ t := hdt
  have hdu2 : HasDerivAt (fun u => ((1 + (2 * u - 1) / 16 * Real.cos t) * Real.cos t) • e₁ +
      ((1 + (2 * u - 1) / 16 * Real.cos t) * Real.sin t) • e₂ +
        (1 / 2 - Real.sin t * ((2 * u - 1) / 16)) • e₃) _ u := hdu
  rw [hft, hfu, hdt2.deriv, hdu2.deriv, LinearIndependent.pair_iff]
  intro a b hab
  have E0 := congrArg (· 0) hab; have E1 := congrArg (· 1) hab; have E2 := congrArg (· 2) hab
  simp at E0 E1 E2
  have hsc := Real.sin_sq_add_cos_sq t
  have hr0 : 0 < 1 + offset u * Real.cos t := by
    have hc1 := Real.neg_one_le_cos t
    have hc2 := Real.cos_le_one t
    have ho1 : -(1 / 16) ≤ offset u := by unfold offset; linarith [hu.1]
    have ho2 : offset u ≤ 1 / 16 := by unfold offset; linarith [hu.2]
    nlinarith [mul_nonneg (sub_nonneg.2 hc2) (sub_nonneg.2 ho2),
      mul_nonneg (neg_le_iff_add_nonneg.1 hc1) (neg_le_iff_add_nonneg.1 ho1)]
  have ha : a * (1 + offset u * Real.cos t) = 0 := by
    linear_combination -Real.sin t * E0 + Real.cos t * E1 - a * (1 + offset u * Real.cos t) * hsc
  have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right hr0.ne'
  subst ha0
  have hb : b = 0 := by
    linear_combination 8 * E0 - 8 * Real.sin t * E2 - b * hsc
  exact ⟨rfl, hb⟩

/-- The framing ribbon of the lifted unknot as a knotted band: its core is the unit circle at
height `½`, its push-off the curve of offset `1/16`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.8.1
(unnumbered; printed p. 32; no pdf page is given).
-/
def slabBand : KnottedBand where
  toFun := bandMap
  contDiff' := by
    have : (fun p : ℝ × ℝ => bandMap (Circle.exp p.1, p.2)) = fun p =>
        ((1 + (2 * p.2 - 1) / 16 * Real.cos p.1) * Real.cos p.1) • e₁ +
          ((1 + (2 * p.2 - 1) / 16 * Real.cos p.1) * Real.sin p.1) • e₂ +
            (1 / 2 - Real.sin p.1 * ((2 * p.2 - 1) / 16)) • e₃ :=
      funext fun p => bandMap_exp p.1 p.2
    rw [this]
    fun_prop
  injOn' := bandMap_injOn
  linearIndependent' := bandMap_linearIndependent

/-- `Re² + Im² = 1` on the unit circle.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  nlinarith [h]

/-- The linear part `w ↦ (Re w, Im w, 0)` of the flat disk spanning the core.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
def diskMap : ℂ →L[ℝ] ℝ³ := Complex.reCLM.smulRight e₁ + Complex.imCLM.smulRight e₂

/-- The coordinates of the flat disk.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem disk_coords (w : ℂ) :
    ((c₀ + diskMap w) 0, (c₀ + diskMap w) 1, (c₀ + diskMap w) 2) = (w.re, w.im, 1 / 2) := by
  simp [diskMap]

/-- The flat disk `w ↦ (Re w, Im w, ½)` spanning the core of the band.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
def coreDisk : slabBand.core.SpanningDisk where
  toFun w := c₀ + diskMap w
  contDiff' := contDiff_const.add diskMap.contDiff
  injective_fderiv' w _ := by
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
    intro a b hab
    have h := congrArg (fun v => (v 0, v 1)) (congrArg (c₀ + ·) hab)
    have ha := disk_coords a; have hb := disk_coords b
    simp only [Prod.mk.injEq] at h ha hb
    exact Complex.ext (by linarith [h.1, ha.1, hb.1]) (by linarith [h.2, ha.2.1, hb.2.1])
  boundary' z := by
    show c₀ + diskMap z = bandMap (z, 1 / 2)
    have h1 := disk_coords z
    have h2 := bandMap_coords (z, 1 / 2)
    simp only [offset] at h2
    ext i
    fin_cases i
    · have := congrArg Prod.fst h1; have := congrArg Prod.fst h2
      simp only at *
      simp only [Fin.zero_eta, Fin.isValue]
      linarith
    · have := congrArg (fun q => q.2.1) h1; have := congrArg (fun q => q.2.1) h2
      simp only at *
      simp only [Fin.mk_one, Fin.isValue]
      linarith
    · have := congrArg (fun q => q.2.2) h1; have := congrArg (fun q => q.2.2) h2
      simp only at *
      simp only [Fin.reduceFinMk, Fin.isValue]
      linarith

/-- The push-off at the angle `π` is the point `(-15/16, 0, ½)` of the flat disk.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem disk_eq_pushoff_pi :
    coreDisk.toFun (-15 / 16 : ℂ) = slabBand.pushoff (Circle.exp Real.pi) := by
  show c₀ + diskMap (-15 / 16 : ℂ) = bandMap (Circle.exp Real.pi, 1)
  rw [bandMap_exp]
  ext i
  fin_cases i <;> norm_num [diskMap, offset]

/-- The velocity of the push-off at the angle `t`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem velocity_eq (t : ℝ) : slabBand.pushoff.velocity t =
    (offset 1 * -Real.sin t * Real.cos t + (1 + offset 1 * Real.cos t) * -Real.sin t) • e₁ +
      (offset 1 * -Real.sin t * Real.sin t + (1 + offset 1 * Real.cos t) * Real.cos t) • e₂ +
        -(Real.cos t * offset 1) • e₃ := by
  have hft : (fun t => slabBand.pushoff (Circle.exp t)) = fun t =>
      ((1 + offset 1 * Real.cos t) * Real.cos t) • e₁ +
        ((1 + offset 1 * Real.cos t) * Real.sin t) • e₂ + (1 / 2 - Real.sin t * offset 1) • e₃ :=
    funext fun t => bandMap_exp t 1
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have a1 := ((hc.const_mul (offset 1)).const_add 1).mul hc
  have a2 := ((hc.const_mul (offset 1)).const_add 1).mul hs
  have a3 := (hs.mul_const (offset 1)).const_sub (1 / 2)
  have hdt := ((a1.smul_const e₁).add (a2.smul_const e₂)).add (a3.smul_const e₃)
  have hdt2 : HasDerivAt (fun t => ((1 + offset 1 * Real.cos t) * Real.cos t) • e₁ +
      ((1 + offset 1 * Real.cos t) * Real.sin t) • e₂ + (1 / 2 - Real.sin t * offset 1) • e₃)
      _ t := hdt
  rw [ParametrizedKnot.velocity, hft, hdt2.deriv]

/-- The derivative of the flat disk is its linear part.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem fderiv_coreDisk (w : ℂ) : fderiv ℝ coreDisk.toFun w = diskMap := by
  show fderiv ℝ (fun w => c₀ + diskMap w) w = diskMap
  rw [fderiv_const_add, ContinuousLinearMap.fderiv]

/-- `det(∂ₓD, ∂ᵧD, B'(t)) = -cos t / 16`: the height component of the push-off's velocity.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem frameDet_eq (w : ℂ) (t : ℝ) :
    coreDisk.frameDet slabBand.pushoff w t = -(Real.cos t * offset 1) := by
  rw [ParametrizedKnot.SpanningDisk.frameDet, fderiv_coreDisk, velocity_eq]
  simp [Matrix.det_fin_three, diskMap]

/-- A point of the closed unit disk has `Re² + Im² ≤ 1`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem disk_re_sq_add_im_sq {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    w.re ^ 2 + w.im ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have h := Complex.normSq_eq_norm_sq w
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg w]

/-- Where the flat disk meets the push-off at the angle `t`: the height gives `sin t = 0`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem meet_coords {w : ℂ} {z : Circle} (h : slabBand.pushoff z = coreDisk.toFun w) :
    (1 + (z : ℂ).re / 16) * (z : ℂ).re = w.re ∧ (z : ℂ).im = 0 ∧ w.im = 0 := by
  have hz' : bandMap (z, 1) = c₀ + diskMap w := h
  have h' := congrArg (fun v => (v 0, v 1, v 2)) hz'
  simp only [bandMap_coords] at h'
  rw [disk_coords] at h'
  simp only [Prod.mk.injEq, offset] at h'
  obtain ⟨h0, h1, h2⟩ := h'
  have him : (z : ℂ).im = 0 := by linarith
  refine ⟨by linarith, him, ?_⟩
  rw [← h1, him, mul_zero]

/-- The flat disk meets the push-off exactly at the disk parameter `-15/16`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem coreDisk_intersections :
    coreDisk.intersections slabBand.pushoff = {(-15 / 16 : ℂ)} := by
  ext w
  constructor
  · rintro ⟨hw, z, hz⟩
    obtain ⟨h0, him, hwim⟩ := meet_coords hz
    have hre : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by
      nlinarith [circle_re_sq_add_im_sq z]
    have hd := disk_re_sq_add_im_sq hw
    rcases mul_eq_zero.1 hre with h | h
    · exfalso
      have : (z : ℂ).re = 1 := by linarith
      rw [this] at h0
      nlinarith [sq_nonneg w.im]
    · have : (z : ℂ).re = -1 := by linarith
      rw [this] at h0
      exact Complex.ext (by simp; linarith) (by simp [hwim])
  · rintro rfl
    refine ⟨?_, Circle.exp Real.pi, disk_eq_pushoff_pi.symm⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    norm_num

/-- The push-off crosses the flat disk positively at the angle `π`: the sign there is `+1`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2
(unnumbered; printed pp. 42-43; no pdf page is given).
-/
theorem localSign_eq : coreDisk.localSign slabBand.pushoff (-15 / 16 : ℂ) = 1 := by
  rw [ParametrizedKnot.SpanningDisk.localSign, if_pos]
  refine ⟨Real.pi, disk_eq_pushoff_pi, ?_⟩
  rw [frameDet_eq, Real.cos_pi, offset]
  norm_num

/-- The band of the lifted unknot has self-linking number `1`: its core and push-off are
disjoint, and the flat disk spanning the core meets the push-off once, transversally and
positively.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.2.3
(Definition; printed p. 44; no pdf page is given).
-/
theorem isSelfLinkingNumber_slabBand : slabBand.IsSelfLinkingNumber 1 := by
  refine ⟨Set.disjoint_left.2 ?_, coreDisk, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    have hz'' : bandMap (z', 1) = bandMap (z, 1 / 2) := hz'
    have := bandMap_injOn ⟨mem_univ z', ⟨zero_le_one, le_rfl⟩⟩
      ⟨mem_univ z, ⟨by norm_num, by norm_num⟩⟩ hz''
    simp only [Prod.mk.injEq] at this
    norm_num at this
  · rw [coreDisk_intersections]; exact finite_singleton _
  · intro w hw t ht
    obtain ⟨-, him, -⟩ := meet_coords ht.symm
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
    have hc : Real.cos t ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq t
      rw [him, hc] at this
      norm_num at this
    rw [frameDet_eq, offset]
    intro h
    apply hc
    linarith
  · rw [ParametrizedKnot.SpanningDisk.intersectionNumber, coreDisk_intersections,
      finsum_mem_singleton, localSign_eq]

end SlabUnknotModel
