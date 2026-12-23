/-
The round three-sphere in monopole Floer theory.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ScalarCurvature

/-!
# The round three-sphere

The quaternions `p i`, `p j`, `p k` are a frame of the unit sphere, orthonormal in the round
metric.  Its structure functions are constants.  So the scalar curvature is positive, the field
`p i` has a flat connection, and any two of them differ by an exact form: for a closed and coclosed
form the squares of the derivatives of its components in the frame add up to a divergence.

## Main results

* `MonopoleFloer.quarterScalar_sphere_pos`: the scalar curvature is positive.
* `MonopoleFloer.eq_zero_of_mem_harmonicForms_sphere`: there are no harmonic one-forms.
* `MonopoleFloer.exists_starCurvature_sphere_eq_zero`: a flat connection.
* `MonopoleFloer.exists_eq_sub_frameDeriv_sphere`: all flat connections.
-/

open scoped Manifold ContDiff
open Set Manifold Metric MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The spin connection of the quaternion frame. -/
theorem spinCoeff_quatFrame (i : Fin 3) :
    spinCoeff isLocalFrameOn_quatFrame i = fun _ => imQ (Pi.single i 1) := by
  funext p
  simp only [spinCoeff, frameLeviCivitaCoeff_quatFrame]
  fin_cases i <;> simp [epsVec, imQ] <;> rfl

/-- **The scalar curvature of the round sphere is positive.** -/
theorem quarterScalar_sphere_pos (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < SeibergWitten.quarterScalar isLocalFrameOn_quatFrame x := by
  have h : quarterScalar isLocalFrameOn_quatFrame x = 3 / 2 := by
    simp only [quarterScalar, spinCurvature, leftCurvature, spinCoeff_quatFrame,
      structureFunction_quatFrame, FrameHodge.frameDeriv_constant, Quaternion.inner_def,
      Fin.sum_univ_three]
    simp [epsVec, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    norm_num
  rw [h]
  norm_num

/-- The fields of the quaternion frame have constant directions. -/
theorem direction_quatFrame (j : Fin 3) :
    direction isLocalFrameOn_quatFrame (roundQuatField j) = fun _ => Pi.single j 1 := by
  funext p
  have h (i) : isLocalFrameOn_quatFrame.coeff i p (roundQuatField j p) =
      (Pi.single j 1 : Fin 3 → ℝ) i := by
    rw [show roundQuatField j p = ∑ k, (Pi.single j 1 : Fin 3 → ℝ) k • roundQuatField k p by
      simp [Pi.single_apply, ite_smul]]
    exact isLocalFrameOn_quatFrame.coeff_sum_smul (mem_univ p) _ i
  simp only [direction, h]
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- **A flat connection** for the field `p i`. -/
theorem exists_starCurvature_sphere_eq_zero :
    ∃ a : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Fin 3 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a ∧ starCurvature isLocalFrameOn_quatFrame
        (fun p => quatFrame p (EuclideanSpace.single 0 1)) a = 0 :=
  ⟨0, contMDiff_const, funext fun x => funext fun k => by
    rw [FurtherProofs.MonopoleKnot.starCurvature_eq_frameCurl_sub, direction_quatFrame]
    simp [areaComponent, frameCurl, FrameHodge.frameDeriv_constant]⟩

/-- The exterior derivative of a one-form in the quaternion frame. -/
theorem frameCurl_quatFrame (f : Fin 3 → RoundThree → ℝ) (k : Fin 3) (x : RoundThree) :
    frameCurl isLocalFrameOn_quatFrame f k x = frameDeriv roundQuatField (k + 1) (f (k + 2)) x -
      frameDeriv roundQuatField (k + 2) (f (k + 1)) x - 2 * f k x := by
  simp only [frameCurl, structureFunction_quatFrame]
  fin_cases k <;> simp [Fin.sum_univ_three, epsVec]

/-- The fields of the quaternion frame have no divergence. -/
theorem frameDivergence_quatFrame (i : Fin 3) (x : RoundThree) :
    frameDivergence isLocalFrameOn_quatFrame i x = 0 := by
  simp only [frameDivergence, structureFunction_quatFrame]
  fin_cases i <;> simp [Fin.sum_univ_three, epsVec]

/-- The commutators of the fields of the quaternion frame. -/
theorem frameDeriv_frameDeriv_quatFrame {g : RoundThree → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (k : Fin 3) (x : RoundThree) :
    frameDeriv roundQuatField (k + 1) (frameDeriv roundQuatField (k + 2) g) x =
      frameDeriv roundQuatField (k + 2) (frameDeriv roundQuatField (k + 1) g) x +
        2 * frameDeriv roundQuatField k g x := by
  have h := frameDeriv_frameDeriv_sub isLocalFrameOn_quatFrame (k + 1) (k + 2) hg x
  simp only [structureFunction_quatFrame] at h
  fin_cases k <;> simp [Fin.sum_univ_three, epsVec] at h ⊢ <;> linarith

variable {b : RoundThree → Fin 3 → ℝ}

/-- For a closed and coclosed form the squares of the derivatives of its components add up to a
divergence. -/
theorem sum_frameDeriv_quatFrame (hb : b ∈ FrameHodge.harmonicForms isLocalFrameOn_quatFrame)
    (x : RoundThree) : ∑ i, frameDeriv roundQuatField i
      (fun y => ∑ j, b y j * frameDeriv roundQuatField j (fun z => b z i) y) x =
        ∑ i, ∑ j, frameDeriv roundQuatField i (fun z => b z j) x ^ 2 := by
  obtain ⟨hs, hcurl, hdiv⟩ := (FrameHodge.mem_harmonicForms _).1 hb
  have hf (i) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => b y i := contMDiff_pi_space.1 hs i
  have hD (i j) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (frameDeriv roundQuatField i fun y => b y j) :=
    contMDiff_frameDeriv (contMDiff_quatFrame _) (hf j)
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hsum (i) : frameDeriv roundQuatField i
      (fun y => ∑ j, b y j * frameDeriv roundQuatField j (fun z => b z i) y) x =
        ∑ j, (b x j * frameDeriv roundQuatField i (frameDeriv roundQuatField j fun z => b z i) x +
          frameDeriv roundQuatField i (fun z => b z j) x *
            frameDeriv roundQuatField j (fun z => b z i) x) :=
    (frameDeriv_finsetSum _ i _ fun j _ => ((hf j).mul (hD j i)).mdifferentiableAt h0).trans
      (Finset.sum_congr rfl fun j _ => frameDeriv_mul_of_contMDiff (hf j) (hD j i) i x)
  have hd (j) :
      ∑ i, frameDeriv roundQuatField j (frameDeriv roundQuatField i fun z => b z i) x = 0 := by
    rw [← frameDeriv_finsetSum _ _ _ fun i _ => (hD i i).mdifferentiableAt h0,
      show (fun y => ∑ i, frameDeriv roundQuatField i (fun z => b z i) y) = fun _ => 0 from
        funext fun y => by
          simpa [FrameHodge.codifferential, frameDivergence_quatFrame] using hdiv y,
      FrameHodge.frameDeriv_constant]
  have hk (i k) := frameDeriv_frameDeriv_quatFrame (hf i) k x
  have c0 := hcurl 0 x
  have c1 := hcurl 1 x
  have c2 := hcurl 2 x
  have k0 := hk 1 0
  have k0' := hk 2 0
  have k1 := hk 0 1
  have k1' := hk 2 1
  have k2 := hk 0 2
  have k2' := hk 1 2
  simp only [frameCurl_quatFrame, Fin.isValue, zero_add, Fin.reduceAdd]
    at c0 c1 c2 k0 k0' k1 k1' k2 k2'
  simp only [hsum]
  simp only [Fin.sum_univ_three] at hd ⊢
  let D (i j : Fin 3) : ℝ := frameDeriv roundQuatField i (fun z => b z j) x
  linear_combination b x 0 * (hd 0 - k2' + k1') + b x 1 * (hd 1 + k2 - k0') +
    b x 2 * (hd 2 - k1 + k0) - (D 1 2 - D 2 1) * c0 - (D 2 0 - D 0 2) * c1 - (D 0 1 - D 1 0) * c2

/-- **The three-sphere has no harmonic one-forms.** -/
theorem eq_zero_of_mem_harmonicForms_sphere
    (hb : b ∈ FrameHodge.harmonicForms isLocalFrameOn_quatFrame) : b = 0 := by
  have := isLocallyFiniteMeasure_frameVolume isLocalFrameOn_quatFrame
  have := isOpenPosMeasure_frameVolume isLocalFrameOn_quatFrame
  obtain ⟨hs, hcurl, -⟩ := (FrameHodge.mem_harmonicForms _).1 hb
  have hf (i) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => b y i := contMDiff_pi_space.1 hs i
  have hD (i j) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (frameDeriv roundQuatField i fun y => b y j) :=
    contMDiff_frameDeriv (contMDiff_quatFrame _) (hf j)
  have hV (i) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y =>
      ∑ j, b y j * frameDeriv roundQuatField j (fun z => b z i) y :=
    ContMDiff.sum fun j _ => (hf j).mul (hD j i)
  have hI {F : RoundThree → ℝ} (hF : Continuous F) : Integrable F (frameVolume roundQuatField) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq : Continuous fun x => ∑ i, ∑ j, frameDeriv roundQuatField i (fun z => b z j) x ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hD i j).continuous.pow 2
  have h0 : ∫ x, ∑ i, ∑ j, frameDeriv roundQuatField i (fun z => b z j) x ^ 2
      ∂frameVolume roundQuatField = 0 := by
    simp only [← sum_frameDeriv_quatFrame hb]
    rw [integral_finsetSum _ fun i _ =>
      hI (contMDiff_frameDeriv (contMDiff_quatFrame _) (hV i)).continuous]
    refine Finset.sum_eq_zero fun i _ => ?_
    simpa [frameDivergence_quatFrame] using
      integral_frameDeriv_add_frameDivergence_smul isLocalFrameOn_quatFrame i
        ((hV i).of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  have hn (x) (i : Fin 3) : 0 ≤ ∑ j, frameDeriv roundQuatField i (fun z => b z j) x ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 := (hq.ae_eq_iff_eq _ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun i _ => hn x i) (hI hq)).1 h0)
  have h2 (i j x) : frameDeriv roundQuatField i (fun z => b z j) x = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn x i).1 (congrFun h1 x) i (Finset.mem_univ i))
      j (Finset.mem_univ j)
  funext x k
  have h3 := hcurl k x
  rw [frameCurl_quatFrame, h2, h2] at h3
  simpa using h3

/-- **Flat connections on the sphere differ by exact forms.** -/
theorem exists_eq_sub_frameDeriv_sphere
    {a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (ha0 : starCurvature isLocalFrameOn_quatFrame
      (fun p => quatFrame p (EuclideanSpace.single 0 1)) a = 0)
    (hb0 : starCurvature isLocalFrameOn_quatFrame
      (fun p => quatFrame p (EuclideanSpace.single 0 1)) b = 0) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      b = fun y k => a y k - 2 * frameDeriv
        (fun i (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
          quatFrame p (EuclideanSpace.single i 1)) k f y := by
  obtain ⟨h, f, hh, hf, hab⟩ := FrameHodge.exists_harmonic_add_frameDeriv isLocalFrameOn_quatFrame
    (b := a - b) (ha.sub hb) fun k x => by
      rw [frameCurl_sub (u := fun p => quatFrame p (EuclideanSpace.single 0 1)) ha hb, ha0, hb0,
        sub_self]
  obtain rfl := eq_zero_of_mem_harmonicForms_sphere hh
  refine ⟨fun y => 1 / 2 * f y, contMDiff_const.mul hf, funext fun y => funext fun k => ?_⟩
  rw [frameDeriv_mul_of_contMDiff contMDiff_const hf, FrameHodge.frameDeriv_constant]
  have h := hab y k
  simp only [Pi.sub_apply, Pi.zero_apply, zero_add] at h
  linear_combination -h

end MonopoleFloer
