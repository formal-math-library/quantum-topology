/-
The chart at the crossing of a turned resolution.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Pieces
import Canon.Lemmas.Skein.RogerYang.Quantum.Germ
import Canon.Lemmas.Skein.OrientedBall

/-!
# The chart at the crossing of a turned resolution

The standard ball is carried onto a small box around the point of the second axis at the radius
`1 / 2`: the radius changes with the difference of the two horizontal coordinates and the angle
against the second axis is the sum of the angles of the two legs, so that either leg runs along
one half of the turned resolution.  A shear of the heights by the two hills makes the standard
crossing flat.

## Main definitions and statements

* `Skein.RogerYang.Quantum.crossChart`.
* `Skein.RogerYang.Quantum.preserves_crossChart`, `injOn_crossChart`: it is an oriented chart.
* `Skein.RogerYang.Quantum.crossChart_of_mem`: its values on the standard ball.
* `Skein.RogerYang.Quantum.isOrientedBall_comp_crossChart`: inside an axis ball it gives an
  oriented ball off all lines over punctures.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.RogerYang.Quantum

/-- The chart at the crossing of a turned resolution. -/
def crossChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  polarAt (1 / 2 + crossScale * (2 * compressLine 1 ((p 0 - p 1) / 2)))
    (π / 2 + (crossAngle (crossScale * compressLine 1 (p 0)) +
      crossAngle (crossScale * compressLine 1 (p 1))))
    (squashLine (p 2 + hill (p 1) - hill (p 0)))

theorem contDiff_crossChart : ContDiff ℝ ∞ crossChart := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_euclidean.1 contDiff_id k
  have hC := contDiff_compressLine 1
  have hf : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      crossAngle (crossScale * compressLine 1 (p k)) := fun k =>
    contDiff_crossAngle.comp (contDiff_const.mul (hC.comp (hk k)))
  exact contDiff_polarAt
    (contDiff_const.add (contDiff_const.mul
      (contDiff_const.mul (hC.comp (((hk 0).sub (hk 1)).div_const 2)))))
    (contDiff_const.add ((hf 0).add (hf 1)))
    (contDiff_squashLine.comp (((hk 2).add (contDiff_hill.comp (hk 1))).sub
      (contDiff_hill.comp (hk 0))))

/-- The radius in the chart lies between `3 / 8` and `5 / 8`. -/
theorem crossChart_radius (p : EuclideanSpace ℝ (Fin 3)) :
    1 / 2 + crossScale * (2 * compressLine 1 ((p 0 - p 1) / 2)) ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_compressLine_lt (ε := 1) one_pos ((p 0 - p 1) / 2))
  constructor <;> simp only [crossScale] <;> linarith

/-- The scaled coordinates stay where the angle of a leg increases. -/
theorem abs_crossScale_mul_compressLine_lt (t : ℝ) :
    |crossScale * compressLine 1 t| < 1 / 4 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_compressLine_lt (ε := 1) one_pos t)
  rw [abs_lt]
  constructor <;> simp only [crossScale] <;> linarith

theorem preserves_crossChart :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      crossChart := by
  intro p
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt crossChart (fderiv ℝ crossChart p) p :=
    (contDiff_crossChart.differentiable (by simp) p).hasFDerivAt
  have hC := fun t => ((contDiff_compressLine 1).differentiable (by simp) t).hasDerivAt
  have hm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (y 0 - y 1) / 2)
      ((2 : ℝ)⁻¹ • ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        EuclideanSpace.proj 1)) p := by
    simpa [div_eq_inv_mul] using ((hp 0).sub (hp 1)).const_mul (2 : ℝ)⁻¹
  have hr := ((((hC ((p 0 - p 1) / 2)).comp_hasFDerivAt p hm).const_mul 2).const_mul
    crossScale).const_add (1 / 2 : ℝ)
  have hf : ∀ i : Fin 3, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) => crossAngle (crossScale * compressLine 1 (y i)))
      ((deriv crossAngle (crossScale * compressLine 1 (p i)) *
          (crossScale * deriv (compressLine 1) (p i))) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := fun i =>
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => crossAngle (crossScale * compressLine 1 t))
      (f := fun y : EuclideanSpace ℝ (Fin 3) => y i) p
      ((contDiff_crossAngle.differentiable (by simp) _).hasDerivAt.comp (p i)
        ((hC (p i)).const_mul crossScale)) (hp i)
  have ha := ((hf 0).add (hf 1)).const_add (π / 2)
  have hh : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => hill (y i))
      (deriv hill (p i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := fun i =>
    ((contDiff_hill.differentiable (by simp) (p i)).hasDerivAt).comp_hasFDerivAt
      (f := fun y : EuclideanSpace ℝ (Fin 3) => y i) p (hp i)
  have hz := ((contDiff_squashLine.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt
    (f := fun y : EuclideanSpace ℝ (Fin 3) => y 2 + hill (y 1) - hill (y 0)) p
      (((hp 2).add (hh 1)).sub (hh 0))
  have g0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p hd).unique
    ((hr.mul ha.cos).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [crossChart]))
  have g1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p hd).unique
    ((hr.mul ha.sin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [crossChart]))
  have g2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p hd).unique
    (hz.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [crossChart]))
  have h0 := fun w => DFunLike.congr_fun g0 w
  have h1 := fun w => DFunLike.congr_fun g1 w
  have h2 := fun w => DFunLike.congr_fun g2 w
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h0 h1 h2
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, h0, h1, h2]
  simp
  have hr0 : 0 < 1 / 2 + crossScale * (2 * compressLine 1 ((p 0 - p 1) / 2)) :=
    lt_trans (by norm_num) (crossChart_radius p).1
  have hs := crossScale_pos
  have d0 := deriv_compressLine_pos (ε := 1) one_pos (p 0)
  have d1 := deriv_compressLine_pos (ε := 1) one_pos (p 1)
  have dm := deriv_compressLine_pos (ε := 1) one_pos ((p 0 - p 1) / 2)
  have f0 := deriv_crossAngle_pos (abs_crossScale_mul_compressLine_lt (p 0))
  have f1 := deriv_crossAngle_pos (abs_crossScale_mul_compressLine_lt (p 1))
  have dz := deriv_squashLine_pos (p 2 + hill (p 1) - hill (p 0))
  have hcs := sin_sq_add_cos_sq (π / 2 + (crossAngle (crossScale * compressLine 1 (p 0)) +
    crossAngle (crossScale * compressLine 1 (p 1))))
  simp only [one_div] at hr0
  nlinarith [mul_pos (mul_pos (mul_pos hr0 dz) (mul_pos hs dm))
    (add_pos (mul_pos f0 (mul_pos hs d0)) (mul_pos f1 (mul_pos hs d1)))]

theorem crossChart_mem_standardBall (p : EuclideanSpace ℝ (Fin 3)) :
    crossChart p ∈ standardBall := by
  obtain ⟨h1, h2⟩ := crossChart_radius p
  exact polarAt_mem_standardBall (abs_le.2 ⟨by linarith, by linarith⟩)
    ((abs_squashLine_lt _).le.trans (by norm_num)) _

theorem crossChart_ne_axis (p : EuclideanSpace ℝ (Fin 3)) :
    ¬(crossChart p 0 = 0 ∧ crossChart p 1 = 0) :=
  polarAt_ne_axis (lt_trans (by norm_num) (crossChart_radius p).1) _ _

theorem crossChart_of_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    crossChart p = polarAt (1 / 2 + crossScale * (p 0 - p 1))
      (π / 2 + (crossAngle (crossScale * p 0) + crossAngle (crossScale * p 1)))
      (squashLine (p 2 + hill (p 1) - hill (p 0))) := by
  obtain ⟨a1, a2⟩ := abs_le.1 (hp 0)
  obtain ⟨b1, b2⟩ := abs_le.1 (hp 1)
  rw [crossChart, compressLine_of_abs_le one_pos (hp 0), compressLine_of_abs_le one_pos (hp 1),
    compressLine_of_abs_le one_pos (abs_le.2 ⟨by linarith, by linarith⟩),
    mul_div_cancel₀ (p 0 - p 1) two_ne_zero]

theorem injOn_crossChart : InjOn crossChart standardBall := by
  intro p hp q hq h
  have hsmall : ∀ t : ℝ, |t| ≤ 3 →
      crossScale * t ∈ Icc (-(1 / 4) : ℝ) (1 / 4) ∧ |crossAngle (crossScale * t)| < π / 2 := by
    intro t ht
    obtain ⟨t1, t2⟩ := abs_le.1 ht
    refine ⟨?_, abs_crossAngle_lt (abs_lt.2 ?_)⟩ <;>
      constructor <;> simp only [crossScale] <;> linarith
  obtain ⟨a1, a2⟩ := abs_le.1 (hp 0)
  obtain ⟨b1, b2⟩ := abs_le.1 (hp 1)
  obtain ⟨c1, c2⟩ := abs_le.1 (hq 0)
  obtain ⟨d1, d2⟩ := abs_le.1 (hq 1)
  rw [crossChart_of_mem hp, crossChart_of_mem hq] at h
  obtain ⟨e0, e2, k, e1⟩ := polarAt_eq_imp (by simp only [crossScale]; linarith)
    (by simp only [crossScale]; linarith) h
  obtain ⟨mp0, hp0⟩ := hsmall _ (hp 0)
  obtain ⟨mp1, hp1⟩ := hsmall _ (hp 1)
  obtain ⟨mq0, hq0⟩ := hsmall _ (hq 0)
  obtain ⟨mq1, hq1⟩ := hsmall _ (hq 1)
  rw [abs_lt] at hp0 hp1 hq0 hq1
  have hk : k = 0 := by
    have hlo : (-1 : ℝ) < k := by nlinarith [pi_pos]
    have hhi : (k : ℝ) < 1 := by nlinarith [pi_pos]
    have h4 : (-1 : ℤ) < k := by exact_mod_cast hlo
    have h5 : k < 1 := by exact_mod_cast hhi
    omega
  subst hk
  have hd : p 0 - p 1 = q 0 - q 1 :=
    mul_left_cancel₀ crossScale_pos.ne' (add_left_cancel e0)
  have key : ∀ x y x' y' : ℝ, x < x' → x - y = x' - y' →
      crossScale * x ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → crossScale * y ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      crossScale * x' ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      crossScale * y' ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      crossAngle (crossScale * x) + crossAngle (crossScale * y) <
        crossAngle (crossScale * x') + crossAngle (crossScale * y') :=
    fun x y x' y' hx hxy m1 m2 m3 m4 => add_lt_add
      (strictMonoOn_crossAngle m1 m3 (mul_lt_mul_of_pos_left hx crossScale_pos))
      (strictMonoOn_crossAngle m2 m4 (mul_lt_mul_of_pos_left (by linarith) crossScale_pos))
  have e01 : p 0 = q 0 := by
    rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hlt
    · have := key _ _ _ _ hlt hd mp0 mp1 mq0 mq1
      push_cast at e1
      linarith
    · exact heq
    · have := key _ _ _ _ hlt hd.symm mq0 mq1 mp0 mp1
      push_cast at e1
      linarith
  have e11 : p 1 = q 1 := by linarith
  ext i
  fin_cases i
  · exact e01
  · exact e11
  · have := squashLine_strictMono.injective e2
    simp only [e01, e11] at this
    simpa using this

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- Inside an axis ball the chart gives an oriented ball which meets no line over a puncture. -/
theorem isOrientedBall_comp_crossChart (hφ : IsAxisBall o V v φ) :
    IsOrientedBall (thickenedOrientation o) (φ ∘ crossChart) ∧
      ∀ p, (φ (crossChart p)).1 ∉ V :=
  ⟨⟨hφ.isOrientedBall.1.comp contDiff_crossChart.contMDiff,
      fun x => Manifold.Orientation.PreservesAt.comp (f := crossChart) (g := φ)
        (hφ.isOrientedBall.2.1 (crossChart x)) (preserves_crossChart x)
        (hφ.isOrientedBall.1.mdifferentiableAt (by simp))
        (contDiff_crossChart.contMDiff.mdifferentiableAt (by simp)),
      hφ.injective.comp_injOn injOn_crossChart⟩,
    fun p h => crossChart_ne_axis p ((hφ.mem_iff _).1 h)⟩

end Skein.RogerYang.Quantum
