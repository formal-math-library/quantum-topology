/-
The classes of Whitney disks of the meridian and the sine wave with the basepoint off the band.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Canon.Models.FloerAnalysis.SineBigonClass
import Canon.Lemmas.FloerAnalysis.HAT.Conclusion

/-!
# The diagram of `S¹ × S²` of genus one

The meridian and the wave `y = sin x` are isotopic.  With the basepoint `(0, π)` off the band
`|y| ≤ 1` every class of Whitney disks has multiplicity zero and the Maslov index of its corners.
Some class joins every two corners.  The reflection `(x, y) ↦ (-x, -y)` fixes both corners and
both curves and moves every class from the angle `0` to the angle `π`, so for the complex
structure the differential vanishes.

## Main results

* `FloerAnalysis.SineBigon.isMaslovIndex_iff_height`: the index of every class.
* `FloerAnalysis.SineBigon.multiplicity_outerPoint_eq_zero`: the multiplicity of every class.
* `FloerAnalysis.SineBigon.exists_class_outerPoint`: the classes that join the corners.
* `FloerAnalysis.SineBigon.levelCount_eq_zero`: the complex structure gives a zero differential.
-/

noncomputable section

namespace FloerAnalysis

namespace SineBigon

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel
open scoped Manifold ContDiff Real

/-- The basepoint `(0, π)`, off both bigons. -/
def outerPoint : AngleTorus := AngleTorus.mk 1 (Circle.exp π)

/-- The basepoint is off the meridian. -/
theorem outerPoint_notMem_flat (k : Fin 1) : outerPoint ∉ range (TorusSlopes.flat k) := fun h =>
  GenusOneDiagrams.exp_ne_exp Real.pi_ne_zero
    (by rw [sub_zero, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
    ((mem_range_flat.1 h).trans Circle.exp_zero.symm)

/-- The basepoint is off the wave. -/
theorem outerPoint_notMem_wave (k : Fin 1) : outerPoint ∉ range (wave 1 k) := fun h => by
  have h' := mem_range_wave.1 h
  simp only [outerPoint, AngleTorus.mk, Circle.coe_one, Complex.one_im] at h'
  exact GenusOneDiagrams.exp_ne_exp Real.pi_ne_zero
    (by rw [sub_zero, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]) h'

/-- The generators of the two curves. -/
abbrev Gen : Type := ↥(torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ wave 1))

/-- The crossing at the angle `0`. -/
def upperGen : Gen := ⟨startGenerator.1, startGenerator.2⟩

/-- The crossing at the angle `π`. -/
def lowerGen : Gen := ⟨finishGenerator.1, finishGenerator.2⟩

/-- The two crossings are all the generators. -/
theorem eq_upperGen_or_eq_lowerGen (x : Gen) : x = upperGen ∨ x = lowerGen := by
  obtain ⟨x, ⟨p, ha, rfl⟩, hb⟩ := x
  have hp : SymmetricProductSpace.mk p = single (p 0) :=
    congrArg _ (funext fun k => congrArg p (Subsingleton.elim k 0))
  have h2 : (p 0).2 = 1 := mem_range_flat.1 (ha 0)
  have h1 := mem_range_wave.1 (single_mem_torus_iff.1 (hp ▸ hb))
  rw [h2] at h1
  obtain ⟨t, ht⟩ := Circle.exp_surjective (p 0).1
  rw [← ht, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h1
  have hs : Real.sin t = 0 := by
    by_contra hne
    exact GenusOneDiagrams.exp_ne_exp hne
      (by rw [sub_zero]; linarith [Real.abs_sin_le_one t, Real.pi_gt_three])
      (h1.symm.trans Circle.exp_zero.symm)
  have hz : (((p 0).1 : Circle) : ℂ) = (Real.cos t : ℂ) := by
    rw [← ht, Circle.coe_exp]
    apply Complex.ext <;>
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hs, Complex.cos_ofReal_re,
        Complex.cos_ofReal_im]
  rcases Real.sin_eq_zero_iff_cos_eq.1 hs with e | e
  · refine Or.inl (Subtype.ext (hp.trans (congrArg single (Prod.ext ?_ h2))))
    exact Subtype.ext (by simp [hz, e, AngleTorus.mk])
  · refine Or.inr (Subtype.ext (hp.trans (congrArg single (Prod.ext ?_ h2))))
    exact Subtype.ext (by simp [hz, e, AngleTorus.mk, Circle.coe_exp, Complex.exp_pi_mul_I])

/-- The two crossings differ. -/
theorem upperGen_ne_lowerGen : upperGen ≠ lowerGen := fun h =>
  GenusOneDiagrams.exp_ne_exp Real.pi_ne_zero.symm
    (by rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
    (congrArg Prod.fst (single_injective (congrArg Subtype.val h)))

open Classical in
/-- The height of a crossing: `1` at the angle `0` and `0` at the angle `π`. -/
def crossingHeight (x : Gen) : ℤ := if x = upperGen then 1 else 0

/-- The height at the angle `0`. -/
@[simp]
theorem crossingHeight_upperGen : crossingHeight upperGen = 1 := by simp [crossingHeight]

/-- The height at the angle `π`. -/
@[simp]
theorem crossingHeight_lowerGen : crossingHeight lowerGen = 0 := by
  simp [crossingHeight, upperGen_ne_lowerGen.symm]

/-! ### The Maslov index -/

/-- The corner angle at a crossing of first coordinate `r = ±1`. -/
theorem lineAngle_sub_arctan {r : ℝ} (hr : r = 1 ∨ r = -1) :
    lineAngle 1 (1 + (r : ℂ) * I) - Real.arctan r = π / 2 * (1 - r) := by
  rcases hr with rfl | rfl
  · have h : (0 : ℝ) < ((1 : ℂ) + ((1 : ℝ) : ℂ) * I).im := by simp
    rw [lineAngle, div_one, if_pos h, arg_one_add_mul_I]
    ring
  · have h : ((1 : ℂ) + ((-1 : ℝ) : ℂ) * I).im < 0 := by simp
    rw [lineAngle, div_one, if_neg (not_lt.2 h.le), Complex.arg_neg_eq_arg_add_pi_of_im_neg h,
      arg_one_add_mul_I]
    ring

/-- A disk between the two curves has the index of its corners. -/
theorem hasMaslovIndex_of_corners {p q : AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    (hu : IsWhitneyDisk (torus.model (fun p : Fin 1 → AngleTorus => p)
        fun k => range (TorusSlopes.flat k))
      (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (wave 1 k))
      (fun _ => p) (fun _ => q) u)
    (hp : (p.1 : ℂ).re = 1 ∨ (p.1 : ℂ).re = -1) (hq : (q.1 : ℂ).re = 1 ∨ (q.1 : ℂ).re = -1)
    {μ : ℤ} (hμ : 2 * (μ : ℝ) = (p.1 : ℂ).re - (q.1 : ℂ).re) :
    HasMaslovIndex (fun p : Fin 1 → AngleTorus => p) (fun k => range (TorusSlopes.flat k))
      (fun k => range (wave 1 k)) (fun _ => p) (fun _ => q) u μ := by
  set v : AngleTorus → ℂ := fun z => 1 + (((z.1 : ℂ).re : ℝ) : ℂ) * I with hv
  have hv0 : ∀ z, v z ≠ 0 := fun z h => by simpa [hv] using congrArg Complex.re h
  have htan₀ : ∀ (k : Fin 1) (z : AngleTorus), z ∈ range (TorusSlopes.flat k) →
      IsTangentVector (range (TorusSlopes.flat k)) z 1 := by
    rintro k z ⟨s, rfl⟩
    simpa [TorusSlopes.velocity_flat] using CurveFamily.isTangentVector_range_real_mul
      ((TorusSlopes.flat_eq ▸ TorusSlopes.isCurveFamily_sloped 0 :
        CurveFamily.IsCurveFamily TorusSlopes.flat).contMDiff k) s 1
  have htan : ∀ (k : Fin 1) (z : AngleTorus), z ∈ range (wave 1 k) →
      IsTangentVector (range (wave 1 k)) z (v z) := by
    rintro k z ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    simpa [velocity_wave, hv, wave, AngleTorus.mk, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re] using
      CurveFamily.isTangentVector_range_real_mul (contMDiff_wave 1 k) (Circle.exp t) 1
  have hα : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → ∀ k,
      u z k ∈ range (TorusSlopes.flat k) := fun z h h' k => by
    obtain ⟨w, hw, he⟩ := hu.2.2.1 z h h'
    exact (show w = u z from he) ▸ hw k
  have hβ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → ∀ k,
      u z k ∈ range (wave 1 k) := fun z h h' k => by
    obtain ⟨w, hw, he⟩ := hu.2.2.2 z h h'
    exact (show w = u z from he) ▸ hw k
  have hext : ∀ t : ℝ, diskExtension u (Complex.exp (t * I)) = u (circlePt t) := by
    intro t
    have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  have hcorner : ∀ (r : AngleTorus) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 →
      u z = (fun _ => r) → IsCornerAngle (fun p : Fin 1 → AngleTorus => p)
        (fun k => range (TorusSlopes.flat k)) (fun k => range (wave 1 k)) (fun _ => r)
        (lineAngle 1 (v r)) := by
    intro r z hn hre he
    refine ⟨fun _ => r, fun _ => 1, fun _ => v r, rfl, fun k => ?_, by simp⟩
    have ha : r ∈ range (TorusSlopes.flat k) := congrFun he k ▸ hα z hn hre.ge k
    have hb : r ∈ range (wave 1 k) := congrFun he k ▸ hβ z hn hre.le k
    exact ⟨ha, htan₀ k _ ha, one_ne_zero, MaslovUnique.isTangentVector_of_subset
      (Set.subset_iUnion (fun k => range (wave 1 k)) k) (htan k _ hb), hv0 _⟩
  have hends : u (circlePt (π / 2)) = (fun _ => q) ∧ u (circlePt (3 * π / 2)) = fun _ => p :=
    ⟨hu.2.1 _ coe_circlePt_pi_div_two, hu.1 _ coe_circlePt_three_pi_div_two⟩
  have hc : Continuous fun t : ℝ => u (circlePt t) 0 :=
    (continuous_apply 0).comp (u.continuous.comp continuous_circlePt)
  refine ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), fun _ => 0,
    fun t => 2 * Real.arctan ((u (circlePt t) 0).1 : ℂ).re,
    lineAngle 1 (v p), lineAngle 1 (v q),
    (TorusModel.isTrivialization_iff _ _).2 fun _ _ =>
      ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
    ⟨continuousOn_const, fun t => u (circlePt t), fun _ _ => 1, fun _ => 1, fun t ht => ?_⟩,
    ⟨(continuous_const.mul (Real.continuous_arctan.comp (Complex.continuous_re.comp
        (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp hc))))).continuousOn,
      fun t => u (circlePt t), fun t k => v (u (circlePt t) k), fun t => v (u (circlePt t) 0),
      fun t ht => ?_⟩,
    hcorner p (circlePt (3 * π / 2)) (norm_circlePt _)
      (by simp [coe_circlePt_three_pi_div_two]) hends.2,
    hcorner q (circlePt (π / 2)) (norm_circlePt _) (by simp [coe_circlePt_pi_div_two]) hends.1,
    ?_⟩
  · refine ⟨(hext t).symm, fun k => ?_, ?_, one_ne_zero, by simp⟩
    · have := hα (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonneg_of_mem ht) k
      exact ⟨this, htan₀ k _ this⟩
    · exact ((TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (Complex.exp (t * I)) (u (circlePt t)) (fun _ => 1)).trans (by simp [scalar])).symm
  · refine ⟨(hext t).symm, fun k => ?_, ?_, hv0 _, ?_⟩
    · have := hβ (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ht) k
      exact ⟨this, htan k _ this⟩
    · exact ((TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (Complex.exp (t * I)) (u (circlePt t)) (fun k => v (u (circlePt t) k))).trans
          (by simp [scalar])).symm
    · simp only [hv]
      conv_lhs => rw [one_add_mul_I]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
  · simp only [hends.1, hends.2]
    have e1 := lineAngle_sub_arctan hp
    have e2 := lineAngle_sub_arctan hq
    simp only [hv]
    linear_combination (π : ℝ) * hμ - 2 * e2 + 2 * e1

/-- The first coordinate of a crossing. -/
theorem exists_eq_single (x : Gen) : ∃ p : AngleTorus, x.1 = single p ∧
    (p.1 : ℂ).re = 2 * crossingHeight x - 1 := by
  rcases eq_upperGen_or_eq_lowerGen x with rfl | rfl
  · exact ⟨_, rfl, by norm_num [AngleTorus.mk, Circle.exp_zero]⟩
  · exact ⟨_, rfl, by simp [AngleTorus.mk, Circle.coe_exp]⟩

/-- **Every class has the index of its corners, and no other.** -/
theorem isMaslovIndex_iff_height (x y : Gen)
    (φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) x.1 y.1)
    (μ : ℤ) :
    IsMaslovIndex (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ μ ↔
      μ = crossingHeight x - crossingHeight y := by
  suffices h0 : IsMaslovIndex (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ
      (crossingHeight x - crossingHeight y) from
    ⟨fun h => FloerAnalysis.isMaslovIndex_unique (D := diagram) (x := ⟨x.1, x.2⟩)
      (y := ⟨y.1, y.2⟩) h h0, fun h => h ▸ h0⟩
  obtain ⟨p, hxp, hp⟩ := exists_eq_single x
  obtain ⟨q, hyq, hq⟩ := exists_eq_single y
  have hpm : ∀ z : Gen, (2 : ℝ) * crossingHeight z - 1 = 1 ∨
      (2 : ℝ) * crossingHeight z - 1 = -1 := fun z => by
    rcases eq_upperGen_or_eq_lowerGen z with rfl | rfl <;> norm_num
  set μ₀ := crossingHeight x - crossingHeight y with hμ₀
  have hμ : 2 * (μ₀ : ℝ) = (p.1 : ℂ).re - (q.1 : ℂ).re := by
    rw [hp, hq, hμ₀]; push_cast; ring
  clear_value μ₀
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  subst hxp hyq
  set Φ : (Fin 1 → AngleTorus) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
      SymmetricProductSpace AngleTorus 1 :=
    ⟨TorusModel.symmDiffeomorph.toEquiv, TorusModel.symmDiffeomorph.contMDiff.of_le le_top,
      TorusModel.symmDiffeomorph.symm.contMDiff.of_le le_top⟩
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv (q := fun p : Fin 1 → AngleTorus => p)
    (q' := SymmetricProductSpace.mk) Φ.toHomeomorph (fun _ => rfl)
    (range ∘ TorusSlopes.flat) (range ∘ wave 1) (fun _ => p) (fun _ => q)).surjective φ
  refine (MaslovTransport.hasClassMaslovIndex_classEquiv_iff Φ (fun _ => rfl) _ _ ψ _).2 ?_
  induction ψ using Quot.ind with
  | _ uh =>
    exact ⟨uh.1, uh.2, rfl, hasMaslovIndex_of_corners uh.2 (by rw [hp]; exact hpm _)
      (by rw [hq]; exact hpm _) hμ⟩

/-! ### The multiplicity -/

/-- **Every class has multiplicity zero at the basepoint off the band.** -/
theorem multiplicity_outerPoint_eq_zero (x y : Gen)
    (φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) x.1 y.1)
    {n : ℤ} (h : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat)
      (range ∘ wave 1) outerPoint φ n) : n = 0 := by
  refine DiagramClasses.hasClassMultiplicity_unique outerPoint_notMem_flat outerPoint_notMem_wave
    h ?_
  induction φ using Quot.ind with
  | _ vh =>
    obtain ⟨v, hv⟩ := vh
    obtain ⟨p, hp⟩ := exists_point v
    set z₀ := circlePt (-(π / 2))
    obtain ⟨q, hxq, hq⟩ := exists_eq_single x
    have hp₀ : p z₀ = q :=
      single_injective (((hp z₀).symm.trans (hv.1 z₀ coe_circlePt_neg_pi_div_two)).trans hxq)
    have hq2 : q.2 = 1 := mem_range_flat.1 (single_mem_torus_iff.1 (hxq ▸ x.2.1))
    have hq1 : (q.1 : ℂ).im = 0 := by
      have h1 := Complex.normSq_apply (q.1 : ℂ)
      rw [Circle.normSq_coe, hq] at h1
      rcases eq_upperGen_or_eq_lowerGen x with rfl | rfl <;> norm_num at h1 <;> nlinarith
    obtain ⟨θ, hθ⟩ := exists_argument ⟨fun z => (p z).2,
      AngleTorus.continuous_snd.comp p.continuous⟩
    set Y : C(closedBall (0 : ℂ) 1, ℝ) := θ - ContinuousMap.const _ (θ z₀)
    have hY : ∀ z, Circle.exp (Y z) = (p z).2 := fun z => by
      simp [Y, Circle.exp_sub, hθ, hp₀, hq2]
    have hY₀ : Y z₀ = 0 := by simp [Y]
    have hband : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → |Y z| ≤ 1 := by
      intro z hz
      rcases le_total 0 (z : ℂ).re with hre | hre
      · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonneg hz hre
        have h0 : Y (circlePt t) = 0 := eq_zero_of_exp_eq_one (f := fun t => Y (circlePt t))
          (Y.continuous.comp continuous_circlePt).continuousOn (fun s hs => by
            have h := hv.2.2.1 (circlePt s) (norm_circlePt s)
              (by rw [re_circlePt]; exact cos_nonneg_of_mem hs)
            rw [hp] at h
            rw [hY]
            exact mem_range_flat.1 (single_mem_torus_iff.1 h))
          (left_mem_Icc.2 (by linarith [Real.pi_pos])) hY₀ ht
        rw [h0]; simp
      · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonpos hz hre
        have h0 : Y (circlePt t) - ((p (circlePt t)).1 : ℂ).im = 0 := by
          refine eq_zero_of_exp_eq_one
            (f := fun t => Y (circlePt t) - ((p (circlePt t)).1 : ℂ).im)
            ((Y.continuous.comp continuous_circlePt).sub (Complex.continuous_im.comp
              (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp
                (p.continuous.comp continuous_circlePt))))).continuousOn
            (fun s hs => ?_) (right_mem_Icc.2 (by linarith [Real.pi_pos])) ?_ ht
          · have h := hv.2.2.2 (circlePt s) (norm_circlePt s)
              (by rw [re_circlePt]; exact cos_nonpos_of_mem hs)
            rw [hp] at h
            rw [Circle.exp_sub, hY, mem_range_wave.1 (single_mem_torus_iff.1 h), div_self']
          · have e : circlePt (3 * π / 2) = z₀ :=
              Subtype.ext (coe_circlePt_three_pi_div_two.trans coe_circlePt_neg_pi_div_two.symm)
            simp [e, hY₀, hp₀, hq1]
        rw [sub_eq_zero.1 h0]
        exact abs_le.2 (im_circle_mem _)
    set Z : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun z => max (-1) (min 1 (Y z)), by fun_prop⟩
    set v' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
      ⟨fun z => single (AngleTorus.mk (p z).1 (Circle.exp (Z z))),
        SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun _ =>
          AngleTorus.continuous_mk (AngleTorus.continuous_fst.comp p.continuous)
            (Circle.exp.continuous.comp Z.continuous))⟩
    have hrel : v.HomotopicRel v' {z | ‖(z : ℂ)‖ = 1} := by
      refine ⟨⟨⟨⟨fun w => single (AngleTorus.mk (p w.2).1
        (Circle.exp ((1 - (w.1 : ℝ)) * Y w.2 + w.1 * Z w.2))), ?_⟩, fun z => ?_, fun z => ?_⟩,
        fun t z hz => ?_⟩⟩
      · exact SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun _ =>
          AngleTorus.continuous_mk (AngleTorus.continuous_fst.comp
            (p.continuous.comp _root_.continuous_snd)) (Circle.exp.continuous.comp (by fun_prop)))
      · simp [hp, hY, AngleTorus.mk]
        rfl
      · simp [v']
      · obtain ⟨h1, h2⟩ := abs_le.1 (hband z hz)
        have hZ : Z z = Y z := by simp [Z, max_eq_right h1, min_eq_right h2]
        simp only [ContinuousMap.coe_mk]
        rw [hZ, ← add_mul, sub_add_cancel, one_mul]
        simp [hp, hY, AngleTorus.mk]
        rfl
    obtain ⟨hv', hvv'⟩ := CLS.homotopicWith_of_homotopicRel hv hrel
    refine ⟨v', hv', (Quot.sound hvv').symm, ∅, 0, fun z hz => iff_of_false ?_ (by simp),
      fun z h => absurd h (by simp), by simp⟩
    rintro ⟨r, hr, k, hk⟩
    rw [diskExtension, dif_pos hz] at hr
    have h2 := congrArg Prod.snd
      ((congrFun (TorusModel.mk_injective hr) k).symm.trans hk)
    obtain ⟨h3, h4⟩ : -1 ≤ Z ⟨z, hz⟩ ∧ Z ⟨z, hz⟩ ≤ 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    refine GenusOneDiagrams.exp_ne_exp (by linarith [Real.pi_gt_three]) ?_ h2
    rw [abs_lt]
    constructor <;> linarith [Real.pi_gt_three]

/-! ### The classes -/

/-- The bigon read backwards, from the angle `π` to the angle `0`. -/
theorem isWhitneyDisk_bigonDisk_conj :
    IsWhitneyDisk (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      lowerGen.1 upperGen.1 (bigonDisk.comp conjDisk) := by
  obtain ⟨e1, e2, e3, e4⟩ := isWhitneyDisk_bigonDisk
  refine ⟨fun z hz => e2 _ ?_, fun z hz => e1 _ ?_, fun z hn hr => e3 _ ?_ ?_,
    fun z hn hr => e4 _ ?_ ?_⟩ <;> simp_all [ModelDisk.coe_conjDisk]

/-- **Every two crossings are joined by a class with an index and a multiplicity.** -/
theorem exists_class_outerPoint (x y : Gen) :
    ∃ (φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) x.1 y.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ μ ∧
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1)
          outerPoint φ n := by
  obtain ⟨φ⟩ : Nonempty (WhitneyClass (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ wave 1)) x.1 y.1) := by
    have hconst : ∀ z : Gen, IsWhitneyDisk (torus (range ∘ TorusSlopes.flat))
        (torus (range ∘ wave 1)) z.1 z.1 (ContinuousMap.const _ z.1) := fun z =>
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => z.2.1, fun _ _ _ => z.2.2⟩
    rcases eq_upperGen_or_eq_lowerGen x with rfl | rfl <;>
      rcases eq_upperGen_or_eq_lowerGen y with rfl | rfl
    · exact ⟨Quot.mk _ ⟨_, hconst _⟩⟩
    · exact ⟨bigonClass⟩
    · exact ⟨Quot.mk _ ⟨_, isWhitneyDisk_bigonDisk_conj⟩⟩
    · exact ⟨Quot.mk _ ⟨_, hconst _⟩⟩
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity outerPoint_notMem_flat outerPoint_notMem_wave φ
  exact ⟨φ, _, n, (isMaslovIndex_iff_height x y φ _).2 rfl, hn⟩

/-! ### The reflection -/

/-- The reflection `(x, y) ↦ (-x, -y)` of the torus. -/
def reflect (p : AngleTorus) : AngleTorus := AngleTorus.mk p.1⁻¹ p.2⁻¹

/-- The reflection undoes itself. -/
theorem reflect_reflect (p : AngleTorus) : reflect (reflect p) = p :=
  Prod.ext (inv_inv p.1) (inv_inv p.2)

/-- The reflection is holomorphic. -/
theorem contMDiff_reflect : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω reflect := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(AngleTorus.continuous_mk (AngleTorus.continuous_fst.inv)
    (AngleTorus.continuous_snd.inv)).continuousAt, ?_⟩
  set w₀ : ℂ := chartAt ℂ p p + (((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * I)
  have hneg : ∀ w : ℂ, reflect (AngleTorus.proj w) = AngleTorus.proj (-w) := fun w => by
    simp [reflect, AngleTorus.proj, AngleTorus.mk, Circle.exp_neg]
    rfl
  have h1 : AngleTorus.proj w₀ = p :=
    (AngleTorus.chart_symm_eq_proj p _).symm.trans
      ((chartAt ℂ p).left_inv (mem_chart_source ℂ p))
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (reflect p) (-w₀)
    (by rw [← hneg, h1]; exact mem_chart_source ℂ _)
  have hcont : ContinuousAt (fun z : ℂ => -(z + (((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * I)))
      (chartAt ℂ p p) := by fun_prop
  have hev : (extChartAt 𝓘(ℂ) (reflect p) ∘ reflect ∘ (extChartAt 𝓘(ℂ) p).symm) =ᶠ[
      𝓝 (chartAt ℂ p p)]
      fun z => -(z + (((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * I)) + c := by
    filter_upwards [hcont.eventually hc] with z hz
    show chartAt ℂ (reflect p) (reflect ((AngleTorus.chart p).symm z)) = _
    rw [AngleTorus.chart_symm_eq_proj, hneg]
    exact hz
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
  fun_prop

/-- The reflection of the first power of the torus, a biholomorphism. -/
def reflectPower : (Fin 1 → AngleTorus) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
    (Fin 1 → AngleTorus) where
  toFun p := fun _ => reflect (p 0)
  invFun p := fun _ => reflect (p 0)
  left_inv p := funext fun k => (reflect_reflect _).trans (congrArg p (Subsingleton.elim 0 k))
  right_inv p := funext fun k => (reflect_reflect _).trans (congrArg p (Subsingleton.elim 0 k))
  contMDiff_toFun p := TorusModel.contMDiffAt_const_pi
    ((contMDiff_reflect.comp TorusModel.contMDiff_eval) p)
  contMDiff_invFun p := TorusModel.contMDiffAt_const_pi
    ((contMDiff_reflect.comp TorusModel.contMDiff_eval) p)

/-- The reflection of the first symmetric product, a biholomorphism. -/
def reflection : SymmetricProductSpace AngleTorus 1 ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
    SymmetricProductSpace AngleTorus 1 :=
  (TorusModel.symmDiffeomorph.symm.trans reflectPower).trans TorusModel.symmDiffeomorph

/-- The reflection on a point. -/
theorem reflection_single (q : AngleTorus) : reflection (single q) = single (reflect q) := by
  show TorusModel.symmDiffeomorph (reflectPower
    (TorusModel.symmDiffeomorph.symm (TorusModel.symmDiffeomorph fun _ => q))) = _
  rw [Diffeomorph.symm_apply_apply]
  rfl

/-- The reflection undoes itself on the symmetric product. -/
theorem reflection_reflection (s : SymmetricProductSpace AngleTorus 1) :
    reflection (reflection s) = s := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
  rw [show SymmetricProductSpace.mk p = single (p 0) from
    congrArg _ (funext fun k => congrArg p (Subsingleton.elim k 0)), reflection_single,
    reflection_single, reflect_reflect]

/-- The reflection preserves both tori. -/
theorem mapsTo_reflection :
    MapsTo reflection (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ TorusSlopes.flat)) ∧
      MapsTo reflection (torus (range ∘ wave 1)) (torus (range ∘ wave 1)) := by
  constructor <;> rintro _ ⟨p, hp, rfl⟩ <;>
    rw [show SymmetricProductSpace.mk p = single (p 0) from
      congrArg _ (funext fun k => congrArg p (Subsingleton.elim k 0)), reflection_single] <;>
    refine single_mem_torus_iff.2 ?_
  · exact mem_range_flat.2 (inv_eq_one.2 (mem_range_flat.1 (hp 0)))
  · refine mem_range_wave.2 ?_
    show (p 0).2⁻¹ = _
    rw [mem_range_wave.1 (hp 0), ← Circle.exp_neg]
    simp [reflect, AngleTorus.mk]

/-- The reflection fixes the two crossings. -/
theorem reflection_fixed : reflection upperGen.1 = upperGen.1 ∧
    reflection lowerGen.1 = lowerGen.1 := by
  constructor
  · refine (reflection_single _).trans (congrArg single ?_)
    simp [reflect, AngleTorus.mk]
    rfl
  · refine (reflection_single _).trans (congrArg single ?_)
    refine Prod.ext (Subtype.ext ?_) inv_one
    simp [reflect, AngleTorus.mk, Circle.coe_inv, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The disks from the angle `0` to the angle `π`. -/
abbrev Disks : Type :=
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) //
    IsWhitneyDisk (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      upperGen.1 lowerGen.1 u}

/-- The reflected disk. -/
def reflectDisk (u : Disks) : Disks :=
  ⟨(reflection.toHomeomorph : C(_, _)).comp u.1,
    MaslovTransport.isWhitneyDisk_comp _ mapsTo_reflection.1 mapsTo_reflection.2
      reflection_fixed.1 reflection_fixed.2 u.2⟩

/-- The reflection of the classes from the angle `0` to the angle `π`. -/
def reflectClass :
    WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      upperGen.1 lowerGen.1 →
    WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      upperGen.1 lowerGen.1 :=
  Quot.map reflectDisk fun _ _ h => MaslovTransport.homotopicWith_comp _ mapsTo_reflection.1
    mapsTo_reflection.2 reflection_fixed.1 reflection_fixed.2 h

/-- The reflection of the classes undoes itself. -/
theorem reflectClass_reflectClass
    (φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      upperGen.1 lowerGen.1) : reflectClass (reflectClass φ) = φ := by
  induction φ using Quot.ind with
  | _ u =>
    exact congrArg (Quot.mk _)
      (Subtype.ext (ContinuousMap.ext fun z => reflection_reflection (u.1 z)))

/-- **No disk from the angle `0` to the angle `π` is homotopic to its reflection**: the change
of the first angle from one corner to the other would be a multiple of a turn. -/
theorem not_homotopicWith_reflectDisk (u : Disks) :
    ¬ u.1.HomotopicWith (reflectDisk u).1 (IsWhitneyDisk (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ wave 1)) upperGen.1 lowerGen.1) := by
  rintro ⟨H⟩
  set e := TorusModel.symmDiffeomorph.toHomeomorph
  set P : SymmetricProductSpace AngleTorus 1 → AngleTorus := fun s => e.symm s 0
  have hP : ∀ q, P (single q) = q := fun q => congrFun (e.symm_apply_apply fun _ => q) 0
  have hPc : Continuous P := by fun_prop
  have hbox : ∀ t s : ℝ, t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      (t : ℂ) + (s : ℂ) * I ∈ closedBall (0 : ℂ) 1 := fun t s ht hs => by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith [abs_le.2 ⟨ht.1, ht.2⟩, abs_le.2 ⟨hs.1, hs.2⟩]
  set seg : ℝ → closedBall (0 : ℂ) 1 := fun s =>
    ⟨((max (-1) (min 1 (2 * s)) : ℝ) : ℂ) * I, by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ with hseg
  have hsegc : Continuous seg := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  obtain ⟨θ, hθ⟩ := exists_argument
    ⟨fun z => (P (H (projIcc 0 1 zero_le_one ((z : ℂ).re + 1 / 2), seg (z : ℂ).im))).1, by
      refine AngleTorus.continuous_fst.comp (hPc.comp (H.continuous.comp ?_))
      exact (continuous_projIcc.comp (by fun_prop)).prodMk (hsegc.comp (by fun_prop))⟩
  set pt : ℝ → ℝ → closedBall (0 : ℂ) 1 := fun t s =>
    ⟨((max (-(1 / 2)) (min (1 / 2) t) : ℝ) : ℂ) + ((max (-(1 / 2)) (min (1 / 2) s) : ℝ) : ℂ) * I,
      hbox _ _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hptc : Continuous fun w : ℝ × ℝ => pt w.1 w.2 := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hval : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      Circle.exp (θ (pt t s)) = (P (H (projIcc 0 1 zero_le_one (t + 1 / 2), seg s))).1 :=
    fun t ht s hs => by
      have e : (pt t s : ℂ).re = t ∧ (pt t s : ℂ).im = s := by
        simp only [pt]
        rw [min_eq_right ht.2, max_eq_right ht.1, min_eq_right hs.2, max_eq_right hs.1]
        simp
      simp only [hθ, ContinuousMap.coe_mk, e.1, e.2]
  have hbot : (seg (-(1 / 2)) : ℂ) = -I := by simp [hseg]
  have htop : (seg (1 / 2) : ℂ) = I := by simp [hseg]
  -- the change of the angle from one corner to the other
  set A : ℝ → ℝ := fun t => θ (pt t (1 / 2)) - θ (pt t (-(1 / 2)))
  have hA : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), Circle.exp (A t) = Circle.exp π := fun t ht => by
    simp only [A, Circle.exp_sub, hval t ht _ ⟨by norm_num, le_rfl⟩,
      hval t ht _ ⟨le_rfl, by norm_num⟩]
    erw [(H.prop' _).2.1 _ htop, (H.prop' _).1 _ hbot, hP, hP]
    simp [AngleTorus.mk]
  have hAc : Continuous A := by
    have h1 : Continuous fun t : ℝ => pt t (1 / 2) :=
      hptc.comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun t : ℝ => pt t (-(1 / 2)) :=
      hptc.comp (continuous_id.prodMk continuous_const)
    exact (θ.continuous.comp h1).sub (θ.continuous.comp h2)
  have hconst : A (-(1 / 2)) = A (1 / 2) :=
    Circle.isCoveringMap_exp.constOn_of_comp isPreconnected_Icc hAc.continuousOn
      (fun s hs s' hs' => (hA s hs).trans (hA s' hs').symm) ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩
  -- the angles along the two edges add up to a constant
  set B : ℝ → ℝ := fun s => θ (pt (-(1 / 2)) s) + θ (pt (1 / 2) s)
  have hB : ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2), Circle.exp (B s) = 1 := fun s hs => by
    obtain ⟨q, hq⟩ : ∃ q, u.1 (seg s) = single q := by
      obtain ⟨p, hp⟩ := exists_point u.1
      exact ⟨_, hp _⟩
    simp only [B, Circle.exp_add, hval _ ⟨le_rfl, by norm_num⟩ s hs,
      hval _ ⟨by norm_num, le_rfl⟩ s hs]
    rw [show projIcc (0 : ℝ) 1 zero_le_one (-(1 / 2) + 1 / 2) = 0 from
        Subtype.ext (by simp [projIcc]),
      show projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + 1 / 2) = 1 from
        Subtype.ext (by norm_num [projIcc]),
      H.apply_zero, H.apply_one]
    show (P (u.1 (seg s))).1 * (P (reflection (u.1 (seg s)))).1 = 1
    rw [hq, reflection_single, hP, hP]
    exact mul_inv_cancel q.1
  have hBc : Continuous B := by
    have h1 : Continuous fun s : ℝ => pt (-(1 / 2)) s :=
      hptc.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous fun s : ℝ => pt (1 / 2) s :=
      hptc.comp (continuous_const.prodMk continuous_id)
    exact (θ.continuous.comp h1).add (θ.continuous.comp h2)
  have hBconst : B (-(1 / 2)) = B (1 / 2) :=
    Circle.isCoveringMap_exp.constOn_of_comp isPreconnected_Icc hBc.continuousOn
      (fun s hs s' hs' => (hB s hs).trans (hB s' hs').symm) ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩
  have h0 : A (1 / 2) = 0 := by
    simp only [A, B] at hconst hBconst ⊢
    linarith
  have h := hA (1 / 2) ⟨by norm_num, le_rfl⟩
  rw [h0] at h
  exact GenusOneDiagrams.exp_ne_exp Real.pi_ne_zero.symm
    (by rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]) h

/-- The reflection fixes no class from the angle `0` to the angle `π`. -/
theorem reflectClass_ne
    (φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      upperGen.1 lowerGen.1) : reflectClass φ ≠ φ := by
  induction φ using Quot.ind with
  | _ u =>
    intro h
    refine not_homotopicWith_reflectDisk u (Relation.EqvGen.rec (fun _ _ h => h)
      (fun v => ContinuousMap.HomotopicWith.refl v.1 v.2) (fun _ _ _ h => h.symm)
      (fun _ _ _ _ _ h h' => h.trans h') (Quot.eqvGen_exact h.symm))

/-- The moduli of a class and of its reflection have as many points. -/
theorem ncard_unparametrizedModuli_reflectClass
    (φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      upperGen.1 lowerGen.1) :
    (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ wave 1)) upperGen.1 lowerGen.1 (reflectClass φ)).ncard =
    (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ wave 1)) upperGen.1 lowerGen.1 φ).ncard := by
  refine ModuliTransport.ncard_unparametrizedModuli_eq
    (ModuliTransport.intertwines_smul_I reflection) (fun u => ⟨fun h => ?_, fun h => ?_⟩)
    fun u hu hu' => ?_
  · have h2 := MaslovTransport.isWhitneyDisk_comp
      (reflection.toHomeomorph : C(SymmetricProductSpace AngleTorus 1,
        SymmetricProductSpace AngleTorus 1))
      mapsTo_reflection.1 mapsTo_reflection.2 reflection_fixed.1 reflection_fixed.2 h
    convert h2 using 1
    exact ContinuousMap.ext fun z => (reflection_reflection (u z)).symm
  · exact (reflectDisk ⟨u, h⟩).2
  · have h1 : (Quot.mk _ ⟨ModuliTransport.compEquiv (ModuliTransport.realDiffeomorph reflection) u,
        hu'⟩ : WhitneyClass _ _ _ _) = reflectClass (Quot.mk _ ⟨u, hu⟩) :=
      congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun _ => rfl))
    rw [h1]
    refine ⟨fun h => ?_, fun h => congrArg reflectClass h⟩
    have h2 := congrArg reflectClass h
    erw [reflectClass_reflectClass, reflectClass_reflectClass] at h2
    exact h2

/-- **The complex structure counts no disk.** -/
theorem levelCount_eq_zero (x y : Gen) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1) outerPoint
      StandardDisk.smulI x.1 y.1 n = 0 := by
  classical
  unfold levelCount
  split_ifs
  · rfl
  unfold diskCount
  by_cases hxy : x = upperGen ∧ y = lowerGen
  · obtain ⟨rfl, rfl⟩ := hxy
    set f : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
        upperGen.1 lowerGen.1 → ZMod 2 := fun φ =>
      if IsMaslovIndex (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ 1 ∧
          ((∀ μ, IsMaslovIndex (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ μ → μ = 1) ∧
            ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat)
              (range ∘ wave 1) outerPoint φ k ↔ k = n) then
        ((unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI
          (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
          upperGen.1 lowerGen.1 φ).ncard : ZMod 2)
      else 0
    suffices h : ∀ φ, f (reflectClass φ) = f φ by
      refine (finsum_congr fun φ => ?_).trans (show ∑ᶠ φ, f φ = 0 from ?_)
      · simp only [f]
        split_ifs <;> first | rfl | contradiction
      by_cases hfin : (Function.support f).Finite
      · rw [finsum_eq_sum f hfin]
        refine Finset.sum_involution (fun φ _ => reflectClass φ)
          (fun φ _ => by rw [h]; exact CharTwo.add_self_eq_zero _) (fun φ _ _ => reflectClass_ne φ)
          (fun φ hφ => ?_) fun φ _ => reflectClass_reflectClass φ
        simpa [h] using hφ
      · exact finsum_of_infinite_support (mt id hfin)
    intro φ
    have hn : ∀ ψ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
        upperGen.1 lowerGen.1, ∀ k, HasClassMultiplicity SymmetricProductSpace.mk
          (range ∘ TorusSlopes.flat) (range ∘ wave 1) outerPoint ψ k ↔ k = 0 := fun ψ k =>
      ⟨multiplicity_outerPoint_eq_zero upperGen lowerGen ψ, fun hk => by
        obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity outerPoint_notMem_flat
          outerPoint_notMem_wave ψ
        rw [hk, ← multiplicity_outerPoint_eq_zero upperGen lowerGen ψ hm]
        exact hm⟩
    simp only [f, isMaslovIndex_iff_height upperGen lowerGen, hn,
      ncard_unparametrizedModuli_reflectClass]
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => hxy ?_
    have h1 := (isMaslovIndex_iff_height x y φ 1).1 h.1
    rcases eq_upperGen_or_eq_lowerGen x with rfl | rfl <;>
      rcases eq_upperGen_or_eq_lowerGen y with rfl | rfl <;> simp at h1 ⊢

end SineBigon

end FloerAnalysis

end
