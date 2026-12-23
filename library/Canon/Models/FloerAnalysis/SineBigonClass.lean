/-
The class of the disks between the two generators that avoid the basepoint of the lower bigon.
-/
import Canon.Models.FloerAnalysis.SineBigonDiagram
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.TorusDisk

/-!
# The disks of the free bigon lie in one class

A disk from the angle `0` to the angle `π` lifts to the plane, with one side on the axis and one
on the sine.  If it avoids the basepoint of the lower bigon, its logarithm about a lift of the
basepoint shows that the lift ends at `π` itself, and then it is homotopic to the bigon.

## Main definitions

* `FloerAnalysis.SineBigon.bigonDisk`, `FloerAnalysis.SineBigon.bigonClass`: the bigon in the
  first symmetric product, and its class.

## Main results

* `FloerAnalysis.SineBigon.eq_bigonClass_of_forall_ne`: a disk avoiding the basepoint has the
  class of the bigon.
-/

noncomputable section

namespace FloerAnalysis

namespace SineBigon

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel
open scoped Manifold ContDiff Real

/-- A nowhere zero function on the closed disc has a continuous logarithm. -/
theorem exists_log (g : C(closedBall (0 : ℂ) 1, ℂ)) (hg : ∀ z, g z ≠ 0) :
    ∃ L : C(closedBall (0 : ℂ) 1, ℂ), ∀ z, Complex.exp (L z) = g z := by
  obtain ⟨r, hr, hrc⟩ : ∃ r : ℂ → closedBall (0 : ℂ) 1, (∀ z : closedBall (0 : ℂ) 1, r z = z) ∧
      Continuous r := by
    have h1 : ∀ z : ℂ, (max 1 ‖z‖)⁻¹ • z ∈ closedBall (0 : ℂ) 1 := fun z => by
      have h0 : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
        inv_mul_le_iff₀ h0, mul_one]
      exact le_max_right _ _
    exact ⟨fun z => ⟨_, h1 z⟩,
      fun z => Subtype.ext (by simp [max_eq_left (mem_closedBall_zero_iff.1 z.2)]),
      ((Continuous.inv₀ (continuous_const.max continuous_norm) fun z =>
        (lt_max_of_lt_left one_pos).ne').smul continuous_id).subtype_mk h1⟩
  obtain ⟨L, hL, hLg⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℂ))
    (g := fun z => g (r z))
    (haveI := (convex_univ : Convex ℝ (univ : Set ℂ)).contractibleSpace univ_nonempty
     SimplyConnectedSpace.ofContractible _) isOpen_univ
    (g.continuous.comp hrc).continuousOn
    (by rintro ⟨z, -, h⟩; exact hg _ h)
  exact ⟨⟨fun z => L z, (continuousOn_univ.1 hL).comp continuous_subtype_val⟩,
    fun z => (hLg (mem_univ (z : ℂ))).trans (congrArg g (hr z))⟩

/-- A map of the closed disc into the circle has a continuous angle. -/
theorem exists_argument (g : C(closedBall (0 : ℂ) 1, Circle)) :
    ∃ θ : C(closedBall (0 : ℂ) 1, ℝ), ∀ z, Circle.exp (θ z) = g z := by
  obtain ⟨L, hL⟩ := exists_log ⟨fun z => (g z : ℂ), by fun_prop⟩ fun z => Circle.coe_ne_zero _
  refine ⟨⟨fun z => (L z).im, by fun_prop⟩, fun z => Subtype.ext ?_⟩
  have hre : (L z).re = 0 := Real.exp_injective (by
    rw [← Complex.norm_exp, hL, ContinuousMap.coe_mk, Circle.norm_coe, Real.exp_zero])
  refine (Circle.coe_exp _).trans (Eq.trans ?_ (hL z))
  show Complex.exp ((L z).im * I) = Complex.exp (L z)
  congr 1
  apply Complex.ext <;> simp [hre]

/-- A real function with values in the multiples of a turn on an interval is constant there. -/
theorem eq_zero_of_exp_eq_one {f : ℝ → ℝ} {a b c t : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Icc a b, Circle.exp (f t) = 1) (hc : c ∈ Icc a b) (h0 : f c = 0)
    (ht : t ∈ Icc a b) : f t = 0 :=
  (Circle.isCoveringMap_exp.constOn_of_comp isPreconnected_Icc hf
    (fun s hs s' hs' => (h s hs).trans (h s' hs').symm) ht hc).trans h0

/-- A point of the boundary with non-negative real part lies on the first arc. -/
theorem exists_circlePt_of_re_nonneg {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (hre : 0 ≤ (z : ℂ).re) : ∃ t ∈ Icc (-(π / 2)) (π / 2), circlePt t = z := by
  refine ⟨(z : ℂ).arg, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre), Subtype.ext ?_⟩
  rw [coe_circlePt]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (z : ℂ), hz, ofReal_one, one_mul]

/-- A point of the boundary with non-positive real part lies on the second arc. -/
theorem exists_circlePt_of_re_nonpos {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (hre : (z : ℂ).re ≤ 0) : ∃ t ∈ Icc (π / 2) (3 * π / 2), circlePt t = z := by
  have hre' : 0 ≤ (-(z : ℂ)).re := by simpa using hre
  obtain ⟨h1, h2⟩ := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre')
  refine ⟨(-(z : ℂ)).arg + π, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
  rw [coe_circlePt, ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have h := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
  rw [norm_neg, hz, ofReal_one, one_mul] at h
  rw [h]
  ring

/-- The first symmetric product determines the point. -/
theorem single_injective : Function.Injective single := fun _ _ h =>
  congrFun (TorusModel.mk_injective h) 0

/-- A point is in the torus of one curve when it is on the curve. -/
theorem single_mem_torus_iff {c : Fin 1 → Circle → AngleTorus} {q : AngleTorus} :
    single q ∈ torus (range ∘ c) ↔ q ∈ range (c 0) := by
  constructor
  · rintro ⟨p, hp, he⟩
    exact congrFun (TorusModel.mk_injective he) 0 ▸ hp 0
  · exact fun h => ⟨_, fun k => Subsingleton.elim 0 k ▸ h, rfl⟩

/-- A continuous map into the first symmetric product is given by one continuous point. -/
theorem exists_point (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)) :
    ∃ p : C(closedBall (0 : ℂ) 1, AngleTorus), ∀ z, v z = single (p z) := by
  set e := TorusModel.symmDiffeomorph.toHomeomorph
  refine ⟨⟨fun z => e.symm (v z) 0, by fun_prop⟩, fun z => ?_⟩
  refine (e.apply_symm_apply (v z)).symm.trans ?_
  exact congrArg SymmetricProductSpace.mk (funext fun k => by
    rw [Subsingleton.elim k 0]; rfl)

/-- A lift to the plane of a disk between the two generators. -/
theorem exists_planeLift {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hv : IsWhitneyDisk (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      startGenerator.1 finishGenerator.1 v) :
    ∃ X Y : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z, v z = single (AngleTorus.mk (Circle.exp (X z)) (Circle.exp (Y z)))) ∧
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → X z = 0) ∧
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I → Circle.exp (X z) = Circle.exp π) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → Y z = 0) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → Y z = Real.sin (X z) := by
  obtain ⟨p, hp⟩ := exists_point v
  set z₀ := circlePt (-(π / 2))
  have hz₀ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → z = z₀ := fun z hz =>
    Subtype.ext (hz.trans coe_circlePt_neg_pi_div_two.symm)
  have hp₀ : p z₀ = AngleTorus.mk (Circle.exp 0) 1 :=
    single_injective ((hp z₀).symm.trans (hv.1 z₀ coe_circlePt_neg_pi_div_two))
  obtain ⟨θ₁, h₁⟩ := exists_argument ⟨fun z => (p z).1,
    AngleTorus.continuous_fst.comp p.continuous⟩
  obtain ⟨θ₂, h₂⟩ := exists_argument ⟨fun z => (p z).2,
    AngleTorus.continuous_snd.comp p.continuous⟩
  set X : C(closedBall (0 : ℂ) 1, ℝ) := θ₁ - ContinuousMap.const _ (θ₁ z₀)
  set Y : C(closedBall (0 : ℂ) 1, ℝ) := θ₂ - ContinuousMap.const _ (θ₂ z₀)
  have hX : ∀ z, Circle.exp (X z) = (p z).1 := fun z => by
    simp [X, Circle.exp_sub, h₁, hp₀, AngleTorus.mk]
  have hY : ∀ z, Circle.exp (Y z) = (p z).2 := fun z => by
    simp [Y, Circle.exp_sub, h₂, hp₀, AngleTorus.mk]
  have hX₀ : X z₀ = 0 := by simp [X]
  have hY₀ : Y z₀ = 0 := by simp [Y]
  refine ⟨X, Y, fun z => (hp z).trans (congrArg single (Prod.ext (hX z).symm (hY z).symm)),
    fun z hz => hz₀ z hz ▸ hX₀, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
  · rw [hX]
    exact congrArg Prod.fst (single_injective ((hp z).symm.trans (hv.2.1 z hz)))
  · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonneg hz hre
    refine eq_zero_of_exp_eq_one (f := fun t => Y (circlePt t))
      (Y.continuous.comp continuous_circlePt).continuousOn (fun s hs => ?_)
      (left_mem_Icc.2 (by linarith [Real.pi_pos])) hY₀ ht
    have h := hv.2.2.1 (circlePt s) (norm_circlePt s)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem hs)
    rw [hp] at h
    rw [hY]
    exact mem_range_flat.1 (single_mem_torus_iff.1 h)
  · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonpos hz hre
    refine sub_eq_zero.1 (eq_zero_of_exp_eq_one
      (f := fun t => Y (circlePt t) - Real.sin (X (circlePt t)))
      ((Y.continuous.comp continuous_circlePt).sub
        (Real.continuous_sin.comp (X.continuous.comp continuous_circlePt))).continuousOn
      (fun s hs => ?_) (right_mem_Icc.2 (by linarith [Real.pi_pos])) ?_ ht)
    · have h := hv.2.2.2 (circlePt s) (norm_circlePt s)
        (by rw [re_circlePt]; exact cos_nonpos_of_mem hs)
      rw [hp] at h
      have h' := mem_range_wave.1 (single_mem_torus_iff.1 h)
      rw [Circle.exp_sub, hY, h', ← hX, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, div_self']
    · rw [show circlePt (3 * π / 2) = z₀ from hz₀ _ coe_circlePt_three_pi_div_two, hX₀, hY₀]
      simp

/-- A lift that misses the lifts of the basepoint ends at the angle `π`. -/
theorem end_eq_pi {X Y : C(closedBall (0 : ℂ) 1, ℝ)}
    (hne : ∀ z, AngleTorus.mk (Circle.exp (X z)) (Circle.exp (Y z)) ≠ lowerPoint)
    (hX₀ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → X z = 0)
    (hX₁ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I → Circle.exp (X z) = Circle.exp π)
    (hYr : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → Y z = 0)
    (hYl : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      Y z = Real.sin (X z)) :
    X (circlePt (π / 2)) = π := by
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hX₁ _ coe_circlePt_pi_div_two)
  by_contra hend
  have hm0 : m ≠ 0 := fun h => hend (by rw [hm, h]; simp)
  obtain ⟨a, ha, hsign⟩ : ∃ a : ℝ, Circle.exp a = lowerPoint.1 ∧
      (-a) * (X (circlePt (π / 2)) - a) < 0 := by
    rcases lt_or_gt_of_ne hm0 with h | h
    · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      refine ⟨-(π / 2), Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩, ?_⟩
      rw [hm]
      exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith [mul_le_mul_of_nonneg_right h' hπ.le])
    · have h' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      refine ⟨3 * π / 2, rfl, ?_⟩
      rw [hm]
      exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith [mul_le_mul_of_nonneg_right h' hπ.le])
  have hsin : Real.sin a = -1 := by
    have h := congrArg (fun u : Circle => (u : ℂ).im) ha
    simp only [im_lowerPoint_fst, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
    exact h
  obtain ⟨L, hL⟩ := exists_log
    ⟨fun z => ((X z - a : ℝ) : ℂ) + ((Y z + 1 / 2 : ℝ) : ℂ) * I, by fun_prop⟩ fun z h => by
      have h1 : X z - a = 0 := by simpa using congrArg Complex.re h
      have h2 : Y z + 1 / 2 = 0 := by simpa using congrArg Complex.im h
      refine hne z ?_
      rw [show X z = a by linarith, show Y z = -(1 / 2) by linarith, ha]
      rfl
  have hre : ∀ z, Real.exp (L z).re * Real.cos (L z).im = X z - a := fun z => by
    rw [← Complex.exp_re, hL]
    simp
  have him : ∀ z, Real.exp (L z).re * Real.sin (L z).im = Y z + 1 / 2 := fun z => by
    rw [← Complex.exp_im, hL]
    simp
  set θ : ℝ → ℝ := fun t => (L (circlePt t)).im
  have hθ : Continuous θ := Complex.continuous_im.comp (L.continuous.comp continuous_circlePt)
  have hA : Real.exp (L (circlePt (-(π / 2)))).re * Real.cos (θ (-(π / 2))) = -a := by
    rw [hre, hX₀ _ coe_circlePt_neg_pi_div_two, zero_sub]
  have hB : Real.exp (L (circlePt (π / 2))).re * Real.cos (θ (π / 2)) =
      X (circlePt (π / 2)) - a := hre _
  obtain ⟨M, hM, hcos⟩ : ∃ M ∈ uIcc (θ (-(π / 2))) (θ (π / 2)), Real.cos M = 0 := by
    refine intermediate_value_uIcc Real.continuous_cos.continuousOn ?_
    have hAB : Real.cos (θ (-(π / 2))) * Real.cos (θ (π / 2)) < 0 := by
      rw [← hA, ← hB] at hsign
      by_contra h
      have := mul_nonneg (mul_pos (Real.exp_pos (L (circlePt (-(π / 2)))).re)
        (Real.exp_pos (L (circlePt (π / 2))).re)).le (not_lt.1 h)
      linarith [this, hsign]
    rcases mul_neg_iff.1 hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩)
    · exact mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
  obtain ⟨t, ht, hθt⟩ := intermediate_value_uIcc hθ.continuousOn hM
  rw [uIcc_of_le (by linarith)] at ht
  have hpos : 0 < Real.sin M := by
    have h := him (circlePt t)
    rw [hYr _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)] at h
    rw [← hθt]
    have h3 := Real.exp_pos (L (circlePt t)).re
    by_contra hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h3.le (not_lt.1 hn)]
  have h3 : θ (3 * π / 2) = θ (-(π / 2)) := by
    simp only [θ]
    rw [show circlePt (3 * π / 2) = circlePt (-(π / 2)) from
      Subtype.ext (coe_circlePt_three_pi_div_two.trans coe_circlePt_neg_pi_div_two.symm)]
  obtain ⟨s, hs, hθs⟩ := intermediate_value_uIcc (a := π / 2) (b := 3 * π / 2) hθ.continuousOn
    (show M ∈ uIcc (θ (π / 2)) (θ (3 * π / 2)) by rw [h3, uIcc_comm]; exact hM)
  rw [uIcc_of_le (by linarith)] at hs
  have hXs : X (circlePt s) = a := by
    have h := hre (circlePt s)
    rw [show (L (circlePt s)).im = M from hθs, hcos, mul_zero] at h
    linarith
  have h := him (circlePt s)
  rw [show (L (circlePt s)).im = M from hθs,
    hYl _ (norm_circlePt s) (by rw [re_circlePt]; exact cos_nonpos_of_mem hs), hXs, hsin] at h
  linarith [mul_pos (Real.exp_pos (L (circlePt s)).re) hpos]

/-- The bigon as a disk in the first symmetric product. -/
def bigonDisk : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
  (TorusModel.symmDiffeomorph.toHomeomorph : C(_, _)).comp (bigon 1)

/-- The points of the bigon in the first symmetric product. -/
theorem bigonDisk_apply (z : closedBall (0 : ℂ) 1) : bigonDisk z =
    single (AngleTorus.mk (Circle.exp (angle (z : ℂ))) (Circle.exp (height (z : ℂ)))) := by
  show SymmetricProductSpace.mk (bigon 1 z) = _
  rw [bigon_apply, AngleTorus.proj_ofReal_add, one_mul]

/-- The bigon is a Whitney disk between the two generators. -/
theorem isWhitneyDisk_bigonDisk :
    IsWhitneyDisk (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      startGenerator.1 finishGenerator.1 bigonDisk := by
  refine MaslovTransport.isWhitneyDisk_comp _
    (MaslovTransport.mapsTo_torus TorusModel.symmDiffeomorph.toHomeomorph (fun _ => rfl) _)
    (MaslovTransport.mapsTo_torus TorusModel.symmDiffeomorph.toHomeomorph (fun _ => rfl) _)
    ?_ ?_ (isWhitneyDisk_bigon 1)
  · show SymmetricProductSpace.mk start = _
    simp only [startGenerator, Circle.exp_zero]
    rfl
  · rfl

/-- The class of the bigon. -/
def bigonClass : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
    startGenerator.1 finishGenerator.1 :=
  Quot.mk _ ⟨bigonDisk, isWhitneyDisk_bigonDisk⟩

/-- The share of the height in the height of the wave. -/
def share (z : ℂ) : ℝ := (1 - max (-1) (min 1 (z.re / Real.sqrt (1 - z.im ^ 2)))) / 2

/-- The share lies in `[0, 1]`. -/
theorem share_mem (z : ℂ) : share z ∈ Icc (0 : ℝ) 1 := by
  have h1 : max (-1) (min 1 (z.re / Real.sqrt (1 - z.im ^ 2))) ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  have h2 : -1 ≤ max (-1) (min 1 (z.re / Real.sqrt (1 - z.im ^ 2))) := le_max_left _ _
  constructor <;> simp only [share] <;> linarith

/-- A product with the share is continuous when the other factor vanishes at the corners. -/
theorem continuous_share_mul {D : unitInterval × closedBall (0 : ℂ) 1 → ℝ} (hD : Continuous D)
    (h0 : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ¬ 0 < 1 - (p.2 : ℂ).im ^ 2 → D p = 0) :
    Continuous fun p : unitInterval × closedBall (0 : ℂ) 1 => share (p.2 : ℂ) * D p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : 0 < 1 - (p.2 : ℂ).im ^ 2
  · have hs : Real.sqrt (1 - (p.2 : ℂ).im ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    refine ContinuousAt.mul ?_ hD.continuousAt
    simp only [share]
    fun_prop (disch := assumption)
  · have h := h0 p hp
    rw [ContinuousAt, h, mul_zero]
    refine squeeze_zero_norm (fun q => ?_) (by
      simpa [ContinuousAt, Function.comp_def, h] using (hD.continuousAt (x := p)).norm.tendsto)
    rw [norm_mul, Real.norm_of_nonneg (share_mem _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (share_mem _).2

/-- On the boundary the share is zero on the first arc and one on the second, off the corners. -/
theorem share_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (h0 : z.re ≠ 0) :
    share z = if 0 < z.re then 0 else 1 := by
  have hr : Real.sqrt (1 - z.im ^ 2) = |z.re| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  rw [share, hr]
  split_ifs with h
  · rw [abs_of_pos h, div_self h0]
    norm_num
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) h0), div_neg, div_self h0]
    norm_num

/-- A point of the closed disc with imaginary part of absolute value one is a corner. -/
theorem eq_corner {z : closedBall (0 : ℂ) 1} (h : ¬ 0 < 1 - (z : ℂ).im ^ 2) :
    (z : ℂ) = I ∨ (z : ℂ) = -I := by
  have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
    have h1 := mem_closedBall_zero_iff.1 z.2
    have h2 := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Complex.normSq_apply] at h2
    nlinarith [norm_nonneg (z : ℂ)]
  have hre : (z : ℂ).re = 0 := by nlinarith
  rcases eq_or_eq_neg_of_sq_eq_sq (z : ℂ).im 1 (by nlinarith) with h2 | h2
  · exact Or.inl (Complex.ext (by simp [hre]) (by simp [h2]))
  · exact Or.inr (Complex.ext (by simp [hre]) (by simp [h2]))

/-- **Disks that avoid the lower point have the class of the bigon.** -/
theorem eq_bigonClass_of_forall_ne
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hv : IsWhitneyDisk (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      startGenerator.1 finishGenerator.1 v)
    (hne : ∀ z, v z ≠ single lowerPoint) :
    (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      startGenerator.1 finishGenerator.1) = bigonClass := by
  obtain ⟨X, Y, hvz, hX₀, hX₁, hYr, hYl⟩ := exists_planeLift hv
  have hend := end_eq_pi (fun z h => hne z ((hvz z).trans (congrArg single h))) hX₀ hX₁ hYr hYl
  have hX₁' : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I → X z = π := fun z hz => by
    rw [show z = circlePt (π / 2) from Subtype.ext (hz.trans coe_circlePt_pi_div_two.symm), hend]
  set Xs : unitInterval × closedBall (0 : ℂ) 1 → ℝ :=
    fun p => (1 - (p.1 : ℝ)) * X p.2 + p.1 * angle (p.2 : ℂ) with hXs
  set D : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p => Real.sin (Xs p) -
    (1 - (p.1 : ℝ)) * Real.sin (X p.2) - p.1 * Real.sin (angle (p.2 : ℂ)) with hDdef
  set Ys : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p => (1 - (p.1 : ℝ)) * Y p.2 +
    p.1 * height (p.2 : ℂ) + share (p.2 : ℂ) * D p with hYs
  have hangle : Continuous angle := by unfold angle; fun_prop
  have hXc : Continuous Xs := by fun_prop
  have hDc : Continuous D := by fun_prop
  have hD0 : ∀ p : unitInterval × closedBall (0 : ℂ) 1,
      ((p.2 : ℂ) = I → Xs p = π ∧ D p = 0) ∧ ((p.2 : ℂ) = -I → Xs p = 0 ∧ D p = 0) := by
    intro p
    constructor <;> intro h
    · have ha : angle (p.2 : ℂ) = π := by rw [h, angle]; simp; ring
      have hx : Xs p = π := by simp only [hXs, hX₁' _ h, ha]; ring
      exact ⟨hx, by simp [hDdef, hx, hX₁' _ h, ha]⟩
    · have ha : angle (p.2 : ℂ) = 0 := by rw [h, angle]; simp
      have hx : Xs p = 0 := by simp only [hXs, hX₀ _ h, ha]; ring
      exact ⟨hx, by simp [hDdef, hx, hX₀ _ h, ha]⟩
  have hFc : Continuous fun p => share (p.2 : ℂ) * D p := continuous_share_mul hDc fun p hp =>
    (eq_corner hp).elim (fun h => ((hD0 p).1 h).2) fun h => ((hD0 p).2 h).2
  have hYc : Continuous Ys := by
    have hh : Continuous fun p : unitInterval × closedBall (0 : ℂ) 1 => height (p.2 : ℂ) :=
      continuous_height.domRestrict.comp _root_.continuous_snd
    fun_prop
  have hright : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ = 1 → 0 ≤ (p.2 : ℂ).re →
      Ys p = 0 := by
    intro p hp hre
    have hshare : share (p.2 : ℂ) * D p = 0 := by
      rcases hre.eq_or_lt with h | h
      · have hd := (eq_corner (z := p.2) (fun h' => by
          have := Complex.normSq_eq_norm_sq (p.2 : ℂ)
          rw [hp, Complex.normSq_apply, ← h] at this
          nlinarith)).elim (fun h => ((hD0 p).1 h).2) fun h => ((hD0 p).2 h).2
        rw [hd, mul_zero]
      · rw [share_of_norm_eq_one hp h.ne', if_pos h, zero_mul]
    simp [hYs, hYr _ hp hre, (height_of_norm_eq_one hp).1 hre, hshare]
  have hleft : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ = 1 → (p.2 : ℂ).re ≤ 0 →
      Ys p = Real.sin (Xs p) := by
    intro p hp hre
    have hshare : share (p.2 : ℂ) * D p = D p := by
      rcases hre.eq_or_lt with h | h
      · have hd := (eq_corner (z := p.2) (fun h' => by
          have := Complex.normSq_eq_norm_sq (p.2 : ℂ)
          rw [hp, Complex.normSq_apply, h] at this
          nlinarith)).elim (fun h => ((hD0 p).1 h).2) fun h => ((hD0 p).2 h).2
        rw [hd, mul_zero]
      · rw [share_of_norm_eq_one hp h.ne, if_neg (not_lt.2 hre), one_mul]
    simp only [hYs, hYl _ hp hre, (height_of_norm_eq_one hp).2 hre, hshare]
    simp only [hDdef]
    ring
  have hcorner : ∀ p : unitInterval × closedBall (0 : ℂ) 1,
      ((p.2 : ℂ) = -I ∨ (p.2 : ℂ) = I) → Ys p = 0 :=
    fun p h => hright p (by rcases h with h | h <;> simp [h]) (by rcases h with h | h <;> simp [h])
  refine Quot.sound ⟨⟨⟨⟨fun p => single (AngleTorus.mk (Circle.exp (Xs p)) (Circle.exp (Ys p))),
    ?_⟩, fun z => ?_, fun z => ?_⟩, fun t => ?_⟩⟩
  · exact SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun _ =>
      AngleTorus.continuous_mk (Circle.exp.continuous.comp hXc) (Circle.exp.continuous.comp hYc))
  · simp [hvz, hXs, hYs, hDdef]
  · simp [bigonDisk_apply, hXs, hYs, hDdef]
  · refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
    · show single _ = _
      rw [((hD0 (t, z)).2 hz).1, hcorner (t, z) (Or.inl hz)]
      simp [startGenerator]
    · show single _ = _
      rw [((hD0 (t, z)).1 hz).1, hcorner (t, z) (Or.inr hz)]
      simp [finishGenerator]
    · refine single_mem_torus_iff.2 (mem_range_flat.2 ?_)
      show Circle.exp (Ys (t, z)) = 1
      rw [hright (t, z) hz hre, Circle.exp_zero]
    · refine single_mem_torus_iff.2 (mem_range_wave.2 ?_)
      show Circle.exp (Ys (t, z)) = Circle.exp ((Circle.exp (Xs (t, z)) : ℂ).im)
      rw [hleft (t, z) hz hre, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

end SineBigon

end FloerAnalysis
