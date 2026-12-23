import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanAnnulus
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The torus about a round circle of space, less its outer circle

The torus of points at distance `ε` from the circle of radius `ρ` in the horizontal plane, less
its circle farthest from the axis, is an open plane annulus; the missing circle is the inner
circle of that annulus. So an embedded circle of it which is essential there bounds, with the
missing circle, an annulus of the torus.

## Main results

* `Canon.DehnLemma.not_nullhomotopic_longitude`: the circle nearest to the axis is essential;
* `Canon.DehnLemma.exists_annulus_on_torus`: the annulus between an essential embedded circle and
  the outer circle.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon.DehnLemma

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S1 : Set E2 := sphere 0 1

/-- The distance from the vertical axis. -/
def axisDist (p : E3) : ℝ := √(p 0 ^ 2 + p 1 ^ 2)

/-- The equation of the torus at distance `ε` from the circle of radius `ρ`. -/
def torusEq (ρ ε : ℝ) (p : E3) : ℝ := (axisDist p - ρ) ^ 2 + p 2 ^ 2 - ε ^ 2

/-- The torus less its outer circle. -/
def openAnnulus (ρ ε : ℝ) : Set E3 := {p | torusEq ρ ε p = 0 ∧ ¬ (p 2 = 0 ∧ ρ < axisDist p)}

/-- A point of the circle of radius `r` at height `z`, over a point of the unit circle. -/
def roundPoint (r z : ℝ) (u : E2) : E3 := !₂[r * u 0, r * u 1, z]

/-- The plane point of the annulus over a point of the torus. -/
def torusInv (ρ : ℝ) (p : E3) : ℂ :=
  ((2 + Complex.arg ⟨-(axisDist p - ρ), -p 2⟩ / Real.pi : ℝ) : ℂ) *
    (⟨p 0 / axisDist p, p 1 / axisDist p⟩ : ℂ)

/-- The torus point over a plane point of the annulus. -/
def torusMap (ρ ε : ℝ) (ζ : ℂ) : E3 :=
  roundPoint (ρ - ε * Real.cos ((‖ζ‖ - 2) * Real.pi)) (-(ε * Real.sin ((‖ζ‖ - 2) * Real.pi)))
    !₂[ζ.re / ‖ζ‖, ζ.im / ‖ζ‖]

theorem sq_add_sq_eq_one (u : S1) : (u : E2) 0 ^ 2 + (u : E2) 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (u : E2)
  rw [mem_sphere_zero_iff_norm.1 u.2, Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

theorem axisDist_roundPoint {r : ℝ} (hr : 0 ≤ r) (z : ℝ) (u : S1) :
    axisDist (roundPoint r z u) = r := by
  have h := sq_add_sq_eq_one u
  simp [axisDist, roundPoint, mul_pow, ← mul_add, h, Real.sqrt_sq hr]

theorem re_div_sq_add_im_div_sq {ζ : ℂ} (h : ζ ≠ 0) :
    (ζ.re / ‖ζ‖) ^ 2 + (ζ.im / ‖ζ‖) ^ 2 = 1 := by
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 h
  field_simp
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

variable {ρ ε : ℝ}

theorem axisDist_torusMap (hε : 0 < ε) (hερ : ε < ρ) {ζ : ℂ} (h : ζ ≠ 0) :
    axisDist (torusMap ρ ε ζ) = ρ - ε * Real.cos ((‖ζ‖ - 2) * Real.pi) := by
  have hc := Real.cos_le_one ((‖ζ‖ - 2) * Real.pi)
  have h0 : 0 ≤ ρ - ε * Real.cos ((‖ζ‖ - 2) * Real.pi) := by nlinarith
  rw [torusMap, axisDist, roundPoint]
  simp [mul_pow, ← mul_add, re_div_sq_add_im_div_sq h, Real.sqrt_sq h0]

theorem torusEq_torusMap (hε : 0 < ε) (hερ : ε < ρ) {ζ : ℂ} (h : ζ ≠ 0) :
    torusEq ρ ε (torusMap ρ ε ζ) = 0 := by
  rw [torusEq, axisDist_torusMap hε hερ h]
  have h2 : torusMap ρ ε ζ 2 = -(ε * Real.sin ((‖ζ‖ - 2) * Real.pi)) := by
    simp [torusMap, roundPoint]
  rw [h2]
  linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq ((‖ζ‖ - 2) * Real.pi)

theorem continuousOn_torusMap (ρ ε : ℝ) : ContinuousOn (torusMap ρ ε) {0}ᶜ := by
  have hn : ∀ ζ ∈ ({0}ᶜ : Set ℂ), ‖ζ‖ ≠ 0 := fun ζ h ↦ norm_ne_zero_iff.2 h
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i ↦ ?_)
  fin_cases i <;> simp <;>
    fun_prop (disch := exact hn)

theorem torusMap_injOn (hε : 0 < ε) (hερ : ε < ρ) :
    InjOn (torusMap ρ ε) {ζ | 1 ≤ ‖ζ‖ ∧ ‖ζ‖ < 3} := by
  intro a ha b hb h
  have ha0 : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le ha.1)
  have hb0 : b ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hb.1)
  have hs := congrArg axisDist h
  rw [axisDist_torusMap hε hερ ha0, axisDist_torusMap hε hερ hb0] at hs
  have hz := congrArg (fun p : E3 ↦ p 2) h
  simp [torusMap, roundPoint, hε.ne'] at hz
  have hc : Real.cos ((‖a‖ - 2) * Real.pi) = Real.cos ((‖b‖ - 2) * Real.pi) :=
    mul_left_cancel₀ hε.ne' (by linarith)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hc hz)
  have hπ := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by nlinarith [ha.2, hb.1]
    have h2 : (-1 : ℝ) < k := by nlinarith [ha.1, hb.2]
    have : k < 1 := by exact_mod_cast h1
    have : -1 < k := by exact_mod_cast h2
    omega
  have hn : ‖a‖ = ‖b‖ := by
    simp only [hk0, Int.cast_zero, mul_zero] at hk
    nlinarith
  have hpos : 0 < ρ - ε * Real.cos ((‖b‖ - 2) * Real.pi) := by
    nlinarith [Real.cos_le_one ((‖b‖ - 2) * Real.pi)]
  have h0 := congrArg (fun p : E3 ↦ p 0) h
  have h1 := congrArg (fun p : E3 ↦ p 1) h
  simp [torusMap, roundPoint, hn, hpos.ne', norm_ne_zero_iff.2 hb0] at h0 h1
  exact Complex.ext h0 h1

theorem axisDist_pos {p : E3} (hε : 0 < ε) (hερ : ε < ρ) (hp : torusEq ρ ε p = 0) :
    0 < axisDist p := by
  have h0 := Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)
  unfold torusEq at hp
  by_contra! h
  rw [show axisDist p = 0 from le_antisymm h h0] at hp
  nlinarith [sq_nonneg (p 2)]

theorem mem_slitPlane_of_mem_openAnnulus {p : E3} (hε : 0 < ε) (hp : p ∈ openAnnulus ρ ε) :
    (⟨-(axisDist p - ρ), -p 2⟩ : ℂ) ∈ Complex.slitPlane := by
  obtain ⟨hq, hout⟩ := hp
  by_cases hz : p 2 = 0
  · refine .inl ?_
    have hle := not_lt.1 fun h ↦ hout ⟨hz, h⟩
    rcases hle.eq_or_lt with h | h
    · simp [torusEq, h, hz, hε.ne'] at hq
    · simpa using h
  · exact .inr (by simpa using hz)

theorem continuousOn_torusInv (hε : 0 < ε) (hερ : ε < ρ) :
    ContinuousOn (torusInv ρ) (openAnnulus ρ ε) := by
  have hd : Continuous axisDist := by unfold axisDist; fun_prop
  have hw : Continuous fun p : E3 ↦ (⟨-(axisDist p - ρ), -p 2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : E3 ↦ (-(axisDist p - ρ), -p 2))
      (by fun_prop)
  have ha : ContinuousOn (fun p : E3 ↦ Complex.arg ⟨-(axisDist p - ρ), -p 2⟩)
      (openAnnulus ρ ε) := fun p hp ↦
    (ContinuousAt.comp (g := Complex.arg) (f := fun p : E3 ↦ (⟨-(axisDist p - ρ), -p 2⟩ : ℂ))
      (Complex.continuousAt_arg (mem_slitPlane_of_mem_openAnnulus hε hp))
      hw.continuousAt).continuousWithinAt
  have hne : ∀ p ∈ openAnnulus ρ ε, axisDist p ≠ 0 := fun p hp ↦ (axisDist_pos hε hερ hp.1).ne'
  refine (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.add (ha.div_const _))).mul ?_
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    (f := fun p : E3 ↦ (p 0 / axisDist p, p 1 / axisDist p))
    ((((PiLp.continuous_apply 2 _ 0).continuousOn).div hd.continuousOn hne).prodMk
      (((PiLp.continuous_apply 2 _ 1).continuousOn).div hd.continuousOn hne))

theorem torusInv_spec (hε : 0 < ε) (hερ : ε < ρ) {p : E3} (hp : p ∈ openAnnulus ρ ε) :
    1 < ‖torusInv ρ p‖ ∧ ‖torusInv ρ p‖ < 3 ∧ torusMap ρ ε (torusInv ρ p) = p := by
  have hπ := Real.pi_pos
  have hs := axisDist_pos hε hερ hp.1
  set w : ℂ := ⟨-(axisDist p - ρ), -p 2⟩ with hw
  have hsp := mem_slitPlane_of_mem_openAnnulus hε hp
  have hlo := Complex.neg_pi_lt_arg w
  have hhi : w.arg < Real.pi := (Complex.arg_le_pi w).lt_of_ne (Complex.slitPlane_arg_ne_pi hsp)
  set t : ℝ := 2 + w.arg / Real.pi with ht
  have ht1 : 1 < t := by rw [ht]; linarith [(lt_div_iff₀ hπ).2 (by linarith : -1 * Real.pi < w.arg)]
  have ht3 : t < 3 := by rw [ht]; linarith [(div_lt_one hπ).2 hhi]
  set v : ℂ := ⟨p 0 / axisDist p, p 1 / axisDist p⟩ with hv
  have hsq : axisDist p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hvn : ‖v‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    field_simp
    simp [← hsq, hs.ne']
  have hn : ‖torusInv ρ p‖ = t := by
    show ‖(t : ℂ) * v‖ = t
    rw [norm_mul, hvn, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_one]
  refine ⟨hn ▸ ht1, hn ▸ ht3, ?_⟩
  have hwn : ‖w‖ = ε := by
    rw [Complex.norm_def, Complex.normSq_mk, ← Real.sqrt_sq hε.le]
    congr 1
    have := hp.1
    unfold torusEq at this
    linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hwn ▸ hε)
  have hang : (t - 2) * Real.pi = w.arg := by rw [ht]; field_simp; ring
  have hcos : ε * Real.cos w.arg = -(axisDist p - ρ) := by
    rw [Complex.cos_arg hw0, hwn, mul_div_cancel₀ _ hε.ne']
  have hsin : ε * Real.sin w.arg = -p 2 := by
    rw [Complex.sin_arg, hwn, mul_div_cancel₀ _ hε.ne']
  have hre : (torusInv ρ p).re = t * (p 0 / axisDist p) := by
    show ((t : ℂ) * v).re = _
    simp [hv]
  have him : (torusInv ρ p).im = t * (p 1 / axisDist p) := by
    show ((t : ℂ) * v).im = _
    simp [hv]
  ext i
  fin_cases i <;> simp [torusMap, roundPoint, hn, hre, him, hang, hcos, hsin] <;> field_simp

/-- The plane as complex numbers, on the unit circle. -/
def circleEquiv : S1 ≃ₜ Circle where
  toFun u := ⟨⟨(u : E2) 0, (u : E2) 1⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, sq_add_sq_eq_one, Real.sqrt_one])⟩
  invFun z := ⟨!₂[(z : ℂ).re, (z : ℂ).im], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h := Circle.norm_coe z
    rw [Complex.norm_def, Complex.normSq_apply] at h
    simpa [sq] using h⟩
  left_inv u := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by ext; rfl
  continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun u : S1 ↦ ((u : E2) 0, (u : E2) 1)) (by fun_prop)).subtype_mk _
  continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> simp <;> fun_prop)) fun z ↦ by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h := Circle.norm_coe z
    rw [Complex.norm_def, Complex.normSq_apply] at h
    simpa [sq] using h

theorem circleEquiv_coe (u : S1) : (circleEquiv u : ℂ) = ⟨(u : E2) 0, (u : E2) 1⟩ := rfl

theorem roundPoint_inner_mem (hε : 0 < ε) (hερ : ε < ρ) (u : S1) :
    roundPoint (ρ - ε) 0 u ∈ openAnnulus ρ ε := by
  have h := axisDist_roundPoint (r := ρ - ε) (by linarith) 0 u
  refine ⟨?_, fun ⟨_, h'⟩ ↦ by linarith [h ▸ h']⟩
  simp [torusEq, h]
  simp [roundPoint]

/-- The circle nearest to the axis. -/
def longitude (hε : 0 < ε) (hερ : ε < ρ) : C(S1, openAnnulus ρ ε) :=
  ⟨fun u ↦ ⟨roundPoint (ρ - ε) 0 u, roundPoint_inner_mem hε hερ u⟩,
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by fin_cases i <;> simp <;> fun_prop)) _⟩

theorem not_nullhomotopic_longitude (hε : 0 < ε) (hερ : ε < ρ) :
    ¬ (longitude hε hερ).Nullhomotopic := by
  intro h
  -- the horizontal direction
  have hs : ∀ p : openAnnulus ρ ε, axisDist p.1 ≠ 0 := fun p ↦ (axisDist_pos hε hερ p.2.1).ne'
  let dir : C(openAnnulus ρ ε, S1) := ⟨fun p ↦ ⟨!₂[p.1 0 / axisDist p.1, p.1 1 / axisDist p.1], by
      have hsq : axisDist p.1 ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 := Real.sq_sqrt (by positivity)
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
      simp [div_pow, ← add_div, ← hsq, hs p]⟩,
    by
      have hd : Continuous fun p : openAnnulus ρ ε ↦ axisDist p.1 := by unfold axisDist; fun_prop
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
      fin_cases i <;> simp
      · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).div hd hs
      · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).div hd hs⟩
  have hd : dir.comp (longitude hε hερ) = ContinuousMap.id S1 := by
    ext u i
    have h := axisDist_roundPoint (r := ρ - ε) (by linarith) 0 u
    fin_cases i <;> simp [dir, longitude, roundPoint] <;>
      simp only [roundPoint] at h <;> rw [h] <;> field_simp [(sub_pos.2 hερ).ne']
  exact not_nullhomotopic_id_sphere (E := E2) (hd ▸ h.comp_right dir)

/-- An embedded circle of the torus less its outer circle that is essential there bounds, with the
outer circle, an annulus of the torus. -/
theorem exists_annulus_on_torus (hε : 0 < ε) (hερ : ε < ρ) (δ : C(S1, openAnnulus ρ ε))
    (hδi : Function.Injective δ) (hδ : ¬ δ.Nullhomotopic) :
    ∃ B : S1 × I → E3, Continuous B ∧ Function.Injective B ∧
      (∀ u : S1, B (u, 0) = roundPoint (ρ + ε) 0 u) ∧
      B '' {x | x.2 = 1} = range (fun u ↦ (δ u : E3)) ∧
      ∀ x, torusEq ρ ε (B x) = 0 ∧ (B x 2 = 0 ∧ ρ < axisDist (B x) → x.2 = 0) := by
  have hspec := fun u ↦ torusInv_spec hε hερ (δ u).2
  let γ : Circle → ℂ := fun u ↦ torusInv ρ (δ (circleEquiv.symm u))
  have hγ : Continuous γ := (continuousOn_torusInv hε hερ).comp_continuous
    (continuous_subtype_val.comp (δ.continuous.comp circleEquiv.symm.continuous)) fun u ↦ (δ _).2
  have hTγ : ∀ u, torusMap ρ ε (γ u) = δ (circleEquiv.symm u) := fun u ↦ (hspec _).2.2
  have hγi : Function.Injective γ := fun u v h ↦ circleEquiv.symm.injective
    (hδi (Subtype.ext ((hTγ u).symm.trans ((congrArg _ h).trans (hTγ v)))))
  have hπ := Real.pi_pos
  have hne : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → ζ ∈ ({0}ᶜ : Set ℂ) :=
    fun ζ h ↦ norm_pos_iff.1 (zero_lt_one.trans_le h)
  have houter : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → ‖ζ‖ < 3 →
      torusMap ρ ε ζ 2 = 0 ∧ ρ < axisDist (torusMap ρ ε ζ) → ‖ζ‖ = 1 := by
    rintro ζ h1 h3 ⟨hz, hs⟩
    rw [axisDist_torusMap hε hερ (hne ζ h1)] at hs
    simp [torusMap, roundPoint, hε.ne'] at hz
    have hcos : Real.cos ((‖ζ‖ - 2) * Real.pi) < 0 := by nlinarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hz
    have h2 : (-1 : ℝ) ≤ k ∧ (k : ℝ) < 1 := ⟨by nlinarith, by nlinarith⟩
    have hk' : k = -1 ∨ k = 0 := by
      have : -1 ≤ k := by exact_mod_cast h2.1
      have : k < 1 := by exact_mod_cast h2.2
      omega
    rcases hk' with rfl | rfl
    · push_cast at hk
      nlinarith
    · rw [← hk] at hcos
      norm_num at hcos
  rcases exists_jordan_disc_or_annulus hγ hγi (R := 3) fun u ↦ ⟨(hspec _).1, (hspec _).2.1⟩ with
    ⟨F, hFc, hFi, hFS, hF⟩ | ⟨A, hAc, hAi, hA0, hA1, hA⟩
  · -- a disc in the annulus makes the circle null-homotopic
    refine absurd ?_ hδ
    have hK : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    let P : C(closedBall (0 : ℂ) 1, openAnnulus ρ ε) :=
      ⟨fun x ↦ ⟨torusMap ρ ε (F x), torusEq_torusMap hε hερ (hne _ (hF x x.2).1.le),
        fun h ↦ (hF x x.2).1.ne' (houter _ (hF x x.2).1.le (hF x x.2).2 h)⟩,
        ((continuousOn_torusMap ρ ε).comp_continuous hFc.domRestrict
          fun x ↦ hne _ (hF x x.2).1.le).subtype_mk _⟩
    have hturn : ∀ u : S1, ∃ x : closedBall (0 : ℂ) 1, F x = γ (circleEquiv u) := fun u ↦ by
      obtain ⟨x, hx, h⟩ := hFS.superset (mem_range_self (circleEquiv u))
      exact ⟨⟨x, sphere_subset_closedBall hx⟩, h⟩
    choose turn hturn using hturn
    have hturnc : Continuous turn := by
      refine ((hFc.domRestrict.isClosedEmbedding fun a b h ↦
        Subtype.ext (hFi a.2 b.2 h)).isEmbedding.continuous_iff).2 ?_
      simpa only [Function.comp_def, domRestrict_apply, hturn] using
        hγ.comp circleEquiv.continuous
    have hδturn : δ = P.comp ⟨turn, hturnc⟩ := ContinuousMap.ext fun u ↦ Subtype.ext (by
      show (δ u : E3) = torusMap ρ ε (F (turn u))
      rw [hturn, hTγ, circleEquiv.symm_apply_apply])
    have hX : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    rw [hδturn, ← ContinuousMap.comp_id P]
    exact (((id_nullhomotopic _).comp_right P).comp_left _)
  · refine ⟨fun x ↦ torusMap ρ ε (A (circleEquiv x.1, x.2)), ?_, ?_, fun u ↦ ?_, ?_, fun x ↦ ?_⟩
    · exact (continuousOn_torusMap ρ ε).comp_continuous
        (hAc.comp ((circleEquiv.continuous.comp continuous_fst).prodMk continuous_snd))
        fun x ↦ hne _ (hA _).1
    · intro x y h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hAi (torusMap_injOn hε hερ (hA _) (hA _) h))
      exact Prod.ext (circleEquiv.injective h1) h2
    · show torusMap ρ ε (A (circleEquiv u, 0)) = _
      rw [hA0]
      have h : ‖(circleEquiv u : ℂ)‖ = 1 := Circle.norm_coe _
      ext i
      rw [circleEquiv_coe] at h ⊢
      fin_cases i <;> simp [torusMap, roundPoint, h, show (1 : ℝ) - 2 = -1 by norm_num]
    · ext p
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨u, t⟩, (rfl : t = 1), rfl⟩
        obtain ⟨v, hv⟩ := hA1.subset (mem_range_self (circleEquiv u))
        exact ⟨circleEquiv.symm v, by simp only [← hTγ, hv]⟩
      · rintro ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := hA1.superset (mem_range_self (circleEquiv u))
        exact ⟨(circleEquiv.symm v, 1), rfl, by
          simp only [circleEquiv.apply_symm_apply, hv, hTγ, circleEquiv.symm_apply_apply]⟩
    · refine ⟨torusEq_torusMap hε hερ (hne _ (hA _).1), fun h ↦ ?_⟩
      have h1 := houter _ (hA _).1 (hA _).2 h
      obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = A (circleEquiv x.1, x.2) :=
        ⟨⟨_, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
      exact (congrArg Prod.snd (hAi ((hA0 v).trans hv))).symm

end Canon.DehnLemma
