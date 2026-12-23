/-
The bigon between a meridian of the torus of two angles and a sine wave over it.
-/
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.TorusSlopes

/-!
# The bigon between a meridian and a sine wave

On the torus of two angles the meridian `u ↦ (u, 1)` and the sine wave `u ↦ (u, exp (i c Im u))`,
with `0 < c < π`, meet in the two points `(1, 1)` and `(-1, 1)`, as the two circles of the genus
one diagram of `S² × S¹` do after an isotopy of one of them.  Over the angles `[0, π]` they bound
a bigon.

## Main results

* `FloerAnalysis.SineBigon.bigon`: a Whitney disk that sweeps the bigon.
* `FloerAnalysis.SineBigon.hasMaslovIndex_bigon`: it has Maslov index one.
* `FloerAnalysis.SineBigon.hasMultiplicity_bigon`: it does not meet the points with second angle
  outside `[0, c]`, so its multiplicity there is zero.
-/

noncomputable section

namespace FloerAnalysis

namespace SineBigon

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open scoped Manifold ContDiff Real

/-- The sine wave `u ↦ (u, exp (i c Im u))`, as a family of one curve. -/
def wave (c : ℝ) : Fin 1 → Circle → AngleTorus := fun _ u =>
  AngleTorus.mk u (Circle.exp (c * (u : ℂ).im))

/-- The point of the wave at the angle `θ` is the projection of `θ + i c sin θ`. -/
theorem wave_exp (c : ℝ) (k : Fin 1) (θ : ℝ) :
    wave c k (Circle.exp θ) = AngleTorus.proj ((θ : ℂ) + ((c * Real.sin θ : ℝ) : ℂ) * I) := by
  rw [AngleTorus.proj_ofReal_add, wave, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The plane curve `θ ↦ x + θ + i c sin (x + θ)` has velocity `1 + i c cos x` at `0`. -/
theorem hasDerivAt_wave (c x : ℝ) :
    HasDerivAt (fun θ : ℝ => ((x + θ : ℝ) : ℂ) + ((c * Real.sin (x + θ) : ℝ) : ℂ) * I)
      (1 + ((c * Real.cos x : ℝ) : ℂ) * I) 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => x + θ) 1 0 := (hasDerivAt_id 0).const_add x
  have h2 : HasDerivAt (fun θ : ℝ => c * Real.sin (x + θ)) (c * Real.cos x) 0 := by
    simpa using h1.sin.const_mul c
  have h3 := h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
  simpa [Pi.add_def] using h3

/-- The wave is one smooth curve. -/
theorem contMDiff_wave (c : ℝ) (k : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ => wave c k (Circle.exp θ) := by
  refine (AngleTorus.contMDiff_of_eq_proj (c := wave c k)
    (φ := fun θ : ℝ => (θ : ℂ) + ((c * Real.sin θ : ℝ) : ℂ) * I) (fun θ => wave_exp c k θ) ?_).of_le
    (WithTop.coe_le_coe.2 le_top)
  have h1 : ContDiff ℝ ∞ fun θ : ℝ => (θ : ℂ) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun θ : ℝ => ((c * Real.sin θ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_sin)
  exact h1.add (h2.mul contDiff_const)

/-- The velocity of the wave at the angle `x`. -/
theorem velocity_wave (c : ℝ) (k : Fin 1) (x : ℝ) :
    velocity (wave c k) (Circle.exp x) = 1 + ((c * Real.cos x : ℝ) : ℂ) * I := by
  have h := AngleTorus.deriv_chartAt_of_eq_proj (c := wave c k) (s := Circle.exp x)
    (φ := fun θ : ℝ => ((x + θ : ℝ) : ℂ) + ((c * Real.sin (x + θ) : ℝ) : ℂ) * I)
    (fun θ => by rw [← Circle.exp_add]; exact wave_exp c k (x + θ)) (hasDerivAt_wave c x)
  unfold velocity
  simpa using h

/-- The angle of the first coordinate on the bigon: from `0` at `-i` to `π` at `i`. -/
def angle (z : ℂ) : ℝ := π / 2 * (1 + z.im)

/-- The height of the bigon map: zero on the arc of non-negative real part, and the sine of the
angle on the other arc. -/
def height (z : ℂ) : ℝ :=
  Real.cos (π / 2 * z.im) / 2 * (1 - max (-1) (min 1 (z.re / Real.sqrt (1 - z.im ^ 2))))

theorem sin_angle (z : ℂ) : Real.sin (angle z) = Real.cos (π / 2 * z.im) := by
  rw [angle, mul_add, mul_one, ← Real.sin_pi_div_two_sub, ← Real.sin_pi_sub]
  congr 1
  ring

theorem im_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : -1 ≤ z.im ∧ z.im ≤ 1 :=
  abs_le.1 ((abs_im_le_norm z).trans hz)

theorem cos_nonneg_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ Real.cos (π / 2 * z.im) := by
  obtain ⟨h1, h2⟩ := im_mem hz
  have := Real.pi_pos
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩

theorem height_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ height z ∧ height z ≤ Real.sin (angle z) := by
  have h0 := cos_nonneg_of_norm_le hz
  rw [height, sin_angle]
  have hm1 : max (-1) (min 1 (z.re / Real.sqrt (1 - z.im ^ 2))) ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  have hm2 : -1 ≤ max (-1) (min 1 (z.re / Real.sqrt (1 - z.im ^ 2))) := le_max_left _ _
  constructor <;> nlinarith

theorem height_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → height z = 0) ∧ (z.re ≤ 0 → height z = Real.sin (angle z)) := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have hr : Real.sqrt (1 - z.im ^ 2) = |z.re| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  rw [sin_angle]
  by_cases h0 : z.re = 0
  · have him : z.im ^ 2 = 1 := by rw [h0] at hsq; linarith
    have hc : Real.cos (π / 2 * z.im) = 0 := by
      rcases sq_eq_one_iff.1 him with h | h <;> simp [h]
    simp [height, hc]
  constructor <;> intro h
  · rw [height, hr, abs_of_nonneg h, div_self h0]
    simp
  · rw [height, hr, abs_of_nonpos h, div_neg, div_self h0]
    norm_num

theorem continuous_height : ContinuousOn height (closedBall 0 1) := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  by_cases h : Real.cos (π / 2 * z.im) = 0
  · have hh : height z = 0 := by simp [height, h]
    rw [ContinuousWithinAt, hh]
    refine squeeze_zero' (g := fun w : ℂ => Real.sin (angle w)) ?_ ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun w hw =>
        (height_mem (mem_closedBall_zero_iff.1 hw)).1
    · exact eventually_nhdsWithin_of_forall fun w hw =>
        (height_mem (mem_closedBall_zero_iff.1 hw)).2
    · have hc : Continuous fun w : ℂ => Real.sin (angle w) := by unfold angle; fun_prop
      have hv : Real.sin (angle z) = 0 := by rw [sin_angle, h]
      simpa [hv] using (hc.continuousWithinAt (s := closedBall 0 1) (x := z)).tendsto
  · have hlt : 0 < 1 - z.im ^ 2 := by
      obtain ⟨h1, h2⟩ := im_mem hz'
      rcases lt_or_eq_of_le h1 with h1 | h1
      · rcases lt_or_eq_of_le h2 with h2 | h2
        · nlinarith
        · exact absurd (by rw [h2]; simp) h
      · exact absurd (by rw [← h1]; simp) h
    refine ContinuousAt.continuousWithinAt ?_
    have hs : Real.sqrt (1 - z.im ^ 2) ≠ 0 := (Real.sqrt_pos.2 hlt).ne'
    unfold height
    fun_prop (disch := assumption)

/-- The map of the disk onto the bigon over the angles `[0, π]`. -/
def bigon (c : ℝ) : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus) :=
  ⟨fun z _ => AngleTorus.proj ((angle (z : ℂ) : ℂ) + ((c * height (z : ℂ) : ℝ) : ℂ) * I), by
    have h1 : Continuous fun z : closedBall (0 : ℂ) 1 => height (z : ℂ) :=
      continuous_height.domRestrict
    refine continuous_pi fun _ => AngleTorus.continuous_proj.comp ?_
    unfold angle
    fun_prop⟩

/-- The generator at the angle `0`. -/
def start : Fin 1 → AngleTorus := fun _ => AngleTorus.mk 1 1

/-- The generator at the angle `π`. -/
def finish : Fin 1 → AngleTorus := fun _ => AngleTorus.mk (Circle.exp π) 1

theorem bigon_apply (c : ℝ) (z : closedBall (0 : ℂ) 1) :
    bigon c z = fun _ => AngleTorus.proj
      ((angle (z : ℂ) : ℂ) + ((c * height (z : ℂ) : ℝ) : ℂ) * I) := rfl

theorem isWhitneyDisk_bigon (c : ℝ) :
    IsWhitneyDisk (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (TorusSlopes.flat k))
      (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (wave c k)) start finish
      (bigon c) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · funext k
    rw [bigon_apply, AngleTorus.proj_ofReal_add, hz]
    simp [start, angle, height]
  · funext k
    rw [bigon_apply, AngleTorus.proj_ofReal_add, hz]
    norm_num [finish, angle, height]
  · refine ⟨bigon c z, fun k => ⟨Circle.exp (angle (z : ℂ)), ?_⟩, rfl⟩
    rw [bigon_apply, (height_of_norm_eq_one h1).1 h2, AngleTorus.proj_ofReal_add]
    simp [TorusSlopes.flat]
  · refine ⟨bigon c z, fun k => ⟨Circle.exp (angle (z : ℂ)), ?_⟩, rfl⟩
    rw [bigon_apply, (height_of_norm_eq_one h1).2 h2, wave_exp]

/-- The argument of `1 + r i` is `arctan r`. -/
theorem arg_one_add_mul_I (r : ℝ) : ((1 : ℂ) + (r : ℂ) * I).arg = Real.arctan r := by
  rw [Complex.arg_of_re_nonneg (by simp), Real.arctan_eq_arcsin]
  congr 1
  simp [Complex.norm_def, Complex.normSq_apply, sq]

/-- `1 + r i` in polar form, with the angle `arctan r`. -/
theorem one_add_mul_I (r : ℝ) :
    (1 + (r : ℂ) * I) = (‖(1 : ℂ) + (r : ℂ) * I‖ : ℂ) * Complex.exp ((Real.arctan r : ℂ) * I) := by
  have harg : ((1 : ℂ) + (r : ℂ) * I).arg = Real.arctan r := by
    exact arg_one_add_mul_I r
  have h := Complex.norm_mul_exp_arg_mul_I ((1 : ℂ) + (r : ℂ) * I)
  rw [harg] at h
  exact h.symm

/-- The bigon has Maslov index one. -/
theorem hasMaslovIndex_bigon {c : ℝ} (hc : 0 < c) :
    HasMaslovIndex (fun p : Fin 1 → AngleTorus => p) (fun k => range (TorusSlopes.flat k))
      (fun k => range (wave c k)) start finish (bigon c) 1 := by
  set v : ℝ → ℂ := fun x => 1 + ((c * Real.cos x : ℝ) : ℂ) * I with hv
  have hv0 : ∀ x, v x ≠ 0 := fun x h => by simpa [hv] using congrArg Complex.re h
  have htan : ∀ (k : Fin 1) (x : ℝ),
      IsTangentVector (range (wave c k)) (wave c k (Circle.exp x)) (v x) := fun k x => by
    have := CurveFamily.isTangentVector_range_real_mul (contMDiff_wave c k) (Circle.exp x) 1
    simpa [velocity_wave, hv] using this
  have htan₀ : ∀ (k : Fin 1) (s : Circle),
      IsTangentVector (range (TorusSlopes.flat k)) (TorusSlopes.flat k s) 1 := fun k s => by
    have := CurveFamily.isTangentVector_range_real_mul
      ((TorusSlopes.flat_eq ▸ TorusSlopes.isCurveFamily_sloped 0 :
        CurveFamily.IsCurveFamily TorusSlopes.flat).contMDiff k) s 1
    simpa [TorusSlopes.velocity_flat] using this
  have hangle : ∀ r : ℝ, lineAngle 1 (1 + (r : ℂ) * I) =
      if 0 < r then Real.arctan r else ((-(1 + (r : ℂ) * I)).arg) := fun r => by
    simp only [lineAngle, div_one]
    have him : ((1 : ℂ) + (r : ℂ) * I).im = r := by simp
    rw [him]
    split_ifs with h
    · exact arg_one_add_mul_I r
    · rfl
  have hx : IsCornerAngle (fun p : Fin 1 → AngleTorus => p)
      (fun k => range (TorusSlopes.flat k)) (fun k => range (wave c k)) start (Real.arctan c) := by
    refine ⟨start, fun _ => 1, fun _ => v 0, rfl, fun k => ⟨⟨1, ?_⟩, ?_, one_ne_zero, ?_, hv0 0⟩, ?_⟩
    · simp [start, TorusSlopes.flat]
    · simpa [start, TorusSlopes.flat] using htan₀ k 1
    · refine MaslovUnique.isTangentVector_of_subset
        (Set.subset_iUnion (fun k => range (wave c k)) k) ?_
      simpa [start, wave] using htan k 0
    · have := hangle c
      simp only [hc, if_true] at this
      simp [hv, this]
  have hy : IsCornerAngle (fun p : Fin 1 → AngleTorus => p)
      (fun k => range (TorusSlopes.flat k)) (fun k => range (wave c k)) finish
      (π - Real.arctan c) := by
    refine ⟨finish, fun _ => 1, fun _ => v π, rfl,
      fun k => ⟨⟨Circle.exp π, ?_⟩, ?_, one_ne_zero, ?_, hv0 π⟩, ?_⟩
    · simp [finish, TorusSlopes.flat]
    · simpa [finish, TorusSlopes.flat] using htan₀ k (Circle.exp π)
    · refine MaslovUnique.isTangentVector_of_subset
        (Set.subset_iUnion (fun k => range (wave c k)) k) ?_
      simpa [finish, wave] using htan k π
    · have hnc : ¬ 0 < c * -1 := by linarith
      have h1 : (1 : ℂ) + ((c * -1 : ℝ) : ℂ) * I ≠ 0 := fun h => by
        simpa using congrArg Complex.re h
      have h2 : ((1 : ℂ) + ((c * -1 : ℝ) : ℂ) * I).arg = -Real.arctan c := by
        rw [arg_one_add_mul_I, mul_neg_one, Real.arctan_neg]
      have := hangle (c * -1)
      simp only [hnc, if_false, Complex.arg_neg_eq_arg_add_pi_of_im_neg
        (show ((1 : ℂ) + ((c * -1 : ℝ) : ℂ) * I).im < 0 by simpa using hc), h2] at this
      simp only [hv, Real.cos_pi, Finset.univ_unique, Finset.sum_singleton, this]
      ring
  have hdet : ∀ (t : ℝ) (τ : ℂ),
      (Matrix.of fun i k : Fin 1 => (ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ)
          (fun p : Fin 1 → AngleTorus => p) (bigon c (circlePt t))
          (Pi.single k τ)) i).det = τ := fun t τ =>
    (TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
      (Complex.exp (t * I)) (bigon c (circlePt t)) (fun _ => τ)).trans (by simp [scalar])
  have hext : ∀ t : ℝ, diskExtension (bigon c) (Complex.exp (t * I)) = bigon c (circlePt t) := by
    intro t
    have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  refine ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun _ => 0,
    fun t => 2 * Real.arctan (c * Real.cos (angle (Complex.exp (t * I)))),
    Real.arctan c, π - Real.arctan c,
    (TorusModel.isTrivialization_iff _ _).2 fun _ _ =>
      ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
    ⟨continuousOn_const, fun t => bigon c (circlePt t), fun _ _ => 1, fun _ => 1, fun t ht => ?_⟩,
    ⟨(by unfold angle; fun_prop), fun t => bigon c (circlePt t),
      fun t _ => v (angle (Complex.exp (t * I))), fun t => v (angle (Complex.exp (t * I))),
      fun t ht => ?_⟩, hx, hy, ?_⟩
  · refine ⟨(hext t).symm, fun k => ?_, (hdet t 1).symm, one_ne_zero, by simp⟩
    have h0 := (height_of_norm_eq_one (norm_circlePt t)).1
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
    have he : bigon c (circlePt t) k = TorusSlopes.flat k (Circle.exp (angle (circlePt t : ℂ))) := by
      rw [bigon_apply, h0, AngleTorus.proj_ofReal_add]
      simp [TorusSlopes.flat]
    simp only [he]
    exact ⟨mem_range_self _, htan₀ k _⟩
  · refine ⟨(hext t).symm, fun k => ?_, (hdet t _).symm, hv0 _, ?_⟩
    · have h0 := (height_of_norm_eq_one (norm_circlePt t)).2
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
      have he : bigon c (circlePt t) k = wave c k (Circle.exp (angle (circlePt t : ℂ))) := by
        rw [bigon_apply, h0, wave_exp]
      simp only [he, coe_circlePt]
      exact ⟨mem_range_self _, htan k _⟩
    · simp only [hv]
      conv_lhs => rw [one_add_mul_I]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
  · have e1 : angle (Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I)) = 0 := by
      rw [angle, Complex.exp_ofReal_mul_I_im, show 3 * π / 2 = -(π / 2) + 2 * π by ring,
        Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two]
      ring
    have e2 : angle (Complex.exp (((π / 2 : ℝ) : ℂ) * I)) = π := by
      rw [angle, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
      ring
    simp only [e1, e2, Real.cos_zero, Real.cos_pi, mul_one, mul_neg, Real.arctan_neg]
    push_cast
    ring

/-- The bigon misses every point whose second angle is outside `[0, c]` modulo `2π`, so its
multiplicity at such a point is zero. -/
theorem hasMultiplicity_bigon {c : ℝ} (hc : 0 < c) {w : AngleTorus}
    (hw : ∀ r ∈ Icc 0 c, w.2 ≠ Circle.exp r) :
    HasMultiplicity (fun p : Fin 1 → AngleTorus => p) w (bigon c) 0 := by
  refine ⟨∅, 0, fun z hz => iff_of_false ?_ (by simp), fun z h => absurd h (by simp), by simp⟩
  rintro ⟨p, hp, k, hk⟩
  have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have he : diskExtension (bigon c) z = bigon c ⟨z, hz⟩ := by
    unfold diskExtension
    rw [dif_pos hz]
  rw [he, bigon_apply] at hp
  obtain ⟨h0, h1⟩ := height_mem hz'
  refine hw (c * height z) ⟨mul_nonneg hc.le h0, ?_⟩ ?_
  · have := Real.sin_le_one (angle z)
    nlinarith
  · rw [← hk, show p = _ from hp, AngleTorus.proj_ofReal_add]
    rfl

/-- In the first symmetric product of the torus there are two different crossings of the meridian
and the wave and a class from the one to the other of Maslov index one and of multiplicity zero
at every point with second angle outside `[0, c]`. -/
theorem exists_class {c : ℝ} (hc : 0 < c) :
    ∃ x y : ↥(torus (fun k => range (TorusSlopes.flat k)) ∩ torus (fun k => range (wave c k))),
      x ≠ y ∧ ∃ φ : WhitneyClass (torus fun k => range (TorusSlopes.flat k))
        (torus fun k => range (wave c k)) (x : SymmetricProductSpace AngleTorus 1) y,
        HasClassMaslovIndex SymmetricProductSpace.mk (fun k => range (TorusSlopes.flat k))
            (fun k => range (wave c k)) φ 1 ∧
          ∀ w : AngleTorus, (∀ r ∈ Icc 0 c, w.2 ≠ Circle.exp r) →
            HasClassMultiplicity SymmetricProductSpace.mk (fun k => range (TorusSlopes.flat k))
              (fun k => range (wave c k)) w φ 0 := by
  have hmem : ∀ θ : ℝ, Real.sin θ = 0 →
      SymmetricProductSpace.mk (fun _ : Fin 1 => AngleTorus.mk (Circle.exp θ) 1) ∈
        torus (fun k => range (TorusSlopes.flat k)) ∩ torus (fun k => range (wave c k)) :=
    fun θ hθ => ⟨⟨_, fun k => ⟨Circle.exp θ, rfl⟩, rfl⟩,
      ⟨_, fun k => ⟨Circle.exp θ, by simp [wave, hθ]⟩, rfl⟩⟩
  refine ⟨⟨_, hmem 0 Real.sin_zero⟩, ⟨_, hmem π Real.sin_pi⟩, fun h => ?_, ?_⟩
  · have h1 := congrArg Prod.fst (congrFun (TorusModel.mk_injective (congrArg Subtype.val h)) 0)
    have h2 := congrArg (fun u : Circle => (u : ℂ).re) h1
    simp [AngleTorus.mk] at h2
    norm_num at h2
  set Φ : (Fin 1 → AngleTorus) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
      SymmetricProductSpace AngleTorus 1 :=
    ⟨TorusModel.symmDiffeomorph.toEquiv, TorusModel.symmDiffeomorph.contMDiff.of_le le_top,
      TorusModel.symmDiffeomorph.symm.contMDiff.of_le le_top⟩
  have hstart : start = fun _ => AngleTorus.mk (Circle.exp 0) 1 := by
    funext k
    simp [start]
  let ψ : WhitneyClass
      (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (TorusSlopes.flat k))
      (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (wave c k))
      (fun _ => AngleTorus.mk (Circle.exp 0) 1) finish :=
    Quot.mk _ ⟨bigon c, hstart ▸ isWhitneyDisk_bigon c⟩
  refine ⟨MaslovTransport.classEquiv (q := fun p : Fin 1 → AngleTorus => p)
    (q' := SymmetricProductSpace.mk) Φ.toHomeomorph (fun _ => rfl) _ _ _ _ ψ,
    (MaslovTransport.hasClassMaslovIndex_classEquiv_iff Φ (fun _ => rfl) _ _ ψ 1).2
      ⟨bigon c, hstart ▸ isWhitneyDisk_bigon c, rfl, hstart ▸ hasMaslovIndex_bigon hc⟩,
    fun w hw => (ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph
      (fun _ => rfl) _ _ w ψ 0).2
      ⟨bigon c, hstart ▸ isWhitneyDisk_bigon c, rfl, hasMultiplicity_bigon hc hw⟩⟩

end SineBigon

end FloerAnalysis
