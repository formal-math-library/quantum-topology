/-
The curvature of a connection by a harmonic spinor.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VectorJet

/-!
# The curvature of a connection with a harmonic spinor

Let `φ` be a spinor that solves the Dirac equation for a connection.  Then the curvature of the
connection times `|φ|²` is given by the second derivatives of the vector of `φ` and the vectors of
the derivatives of `φ`.

## Main results

* `SeibergWitten.LargeField.norm_sq_mul_starCurvature_eq`
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

/-- The vectors of the derivatives of a harmonic spinor. -/
theorem sum_spinorVector_eq (n : Fin 3 → ℝ) {X : Fin 3 → ℍ[ℝ]}
    (hX : ∑ k, imQ (Pi.single k 1) * X k = 0) (m : Fin 3) :
    ∑ k, spinorVector n (X k) m = 2 * ⟪X (m + 2) * imQ n, X (m + 1)⟫ := by
  have h1 : X 0 =
      imQ (Pi.single 0 1) * (imQ (Pi.single 1 1) * X 1 + imQ (Pi.single 2 1) * X 2) := by
    rw [Fin.sum_univ_three, add_assoc, ← eq_neg_iff_add_eq_zero] at hX
    rw [← neg_neg (imQ (Pi.single 1 1) * X 1 + _), ← hX, mul_neg, ← mul_assoc,
      imQ_mul_self_of_dotProduct_self (by simp), neg_one_mul, neg_neg]
  have h2 : (X 0).re = (X 2).imJ - (X 1).imK ∧ (X 0).imI = -(X 1).imJ - (X 2).imK ∧
      (X 0).imJ = (X 1).imI - (X 2).re ∧ (X 0).imK = (X 1).re + (X 2).imI := by
    rw [h1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  obtain ⟨h2, h3, h4, h5⟩ := h2
  fin_cases m <;>
  · simp [Fin.sum_univ_three, spinorVector, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
      h2, h3, h4, h5]
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **The curvature of a connection with a harmonic spinor** by the second derivatives of the vector
of the spinor. -/
theorem norm_sq_mul_starCurvature_eq
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {x : MonopoleFloer.Field Y} {y : Y}
    (hx : IsSmoothField x)
    (hd : ∀ᶠ z in 𝓝 y, dirac he u z (x.1 z) (x.2 z) (fun i => frameDeriv e i x.2 z) = 0)
    (k : Fin 3) :
    ‖x.2 y‖ ^ 2 * MonopoleFloer.starCurvature he u x.1 y k =
      2 * ⟪leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
          (fun i j => frameDeriv e i (spinCoeff he j) y) k,
        imQ (spinorVector (direction he u y) (x.2 y))⟫ -
      frameCurl he (fun i => frameCurl he
        (fun i y => spinorVector (direction he u y) (x.2 y) i) i) k y -
      2 * ∑ j, spinorVector (direction he u y)
        (covariantPath he u (fun _ => x.1) (some j) (fun _ => x.2) 0 y) k := by
  have ha : IsSmoothFunctionFamily fun (_ : ℝ) => x.1 := isSmoothFunctionFamily_const hx.1
  have hφ : IsSmoothFunctionFamily fun (_ : ℝ) => x.2 := isSmoothFunctionFamily_const hx.2
  have h0 : covariantPath he u (fun _ => x.1) none (fun _ => x.2) = fun _ _ => 0 := by
    funext t y
    rw [covariantPath_none, deriv_const]
  have hz : ∀ᶠ z in 𝓝 y, IsPathAt he u 0 (MonopoleFloer.starCurvature he u x.1) 0 (fun _ => x) 0
      z := by
    filter_upwards [hd.eventually_nhds] with z hz
    refine ⟨⟨ha, hφ⟩, .of_forall fun p k => by simp, ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually hz] with p hp
    rw [deriv_const, hp]
  have h1 := phaseDeriv_system hdir hn ha hφ k 0 y
  have h2 := covariantPath_none_spinor hz.self_of_nhds
  have h3 : phaseDeriv he u (fun _ => x.1) (fun _ => x.2) none = fun _ _ => 0 := by
    funext t y
    simp [phaseDeriv, h0]
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i =>
      phaseDeriv he u (fun _ => x.1) (fun _ => x.2) (some i) 0 y :=
    contMDiff_pi_space.2 fun i =>
      (isSmoothFunctionFamily_phaseDeriv hdir ha hφ (some i)).contMDiff 0
  have h4 : frameCurl he (fun i => frameCurl he
      (fun i y => spinorVector (direction he u y) (x.2 y) i) i) k y =
      -2 * frameCurl he
        (fun i y => phaseDeriv he u (fun _ => x.1) (fun _ => x.2) (some i) 0 y) k y := by
    have h5 := frameCurl_add_mul (he := he) hp hp (-3) k y
    refine Eq.trans (frameCurl_congr he (fun i => ?_) k) (h5.trans (by ring))
    filter_upwards [hz] with z hz
    rw [(spinorVector_system hdir hn hz).2 i, deriv_const]
    ring
  have h5 := sum_spinorVector_eq (direction he u y) (h2.symm.trans (congrFun (congrFun h0 0) y)) k
  have h6 : ⟪leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
      (fun i j => frameDeriv e i (spinCoeff he j) y) k * x.2 y * imQ (direction he u y), x.2 y⟫ =
      -⟪leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
        (fun i j => frameDeriv e i (spinCoeff he j) y) k,
          imQ (spinorVector (direction he u y) (x.2 y))⟫ := by
    simp [imQ_spinorVector, Quaternion.inner_def, star_imQ, mul_assoc]
  have h7 : deriv (fun t => phaseDeriv he u (fun _ => x.1) (fun _ => x.2) (some k) t y) 0 = 0 :=
    deriv_const 0 (phaseDeriv he u (fun _ => x.1) (fun _ => x.2) (some k) 0 y)
  rw [h4, h5]
  simp only [deriv_const, h7, h3, h0, FrameHodge.frameDeriv_constant, inner_zero_right, h6] at h1
  linarith

/-- The product with the conjugate is the adjoint. -/
theorem inner_star_mul (a b c : ℍ[ℝ]) : ⟪star a * b, c⟫ = ⟪b, a * c⟫ := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- The vector of a difference of spinors. -/
theorem inner_imQ_mul_sub (η n : Fin 3 → ℝ) (X B φ : ℍ[ℝ]) :
    ⟪imQ η * (X - B * φ), (X - B * φ) * imQ n⟫ = ⟪imQ η * X, X * imQ n⟫ -
      2 * ⟪imQ η * B, X * imQ n * star φ⟫ +
        ⟪star B * (imQ η * B), imQ (spinorVector n φ)⟫ := by
  have h1 : ⟪imQ η * B, X * imQ n * star φ⟫ = ⟪imQ η * (B * φ), X * imQ n⟫ := by
    simp only [Quaternion.inner_def, star_mul, star_star, mul_assoc]
  have h2 : ⟪star B * (imQ η * B), imQ (spinorVector n φ)⟫ =
      ⟪imQ η * (B * φ), B * φ * imQ n⟫ := by
    rw [inner_star_mul, imQ_spinorVector]
    simp only [Quaternion.inner_def, star_mul, star_star, mul_assoc]
  have h3 : ⟪imQ η * X, B * φ * imQ n⟫ = ⟪imQ η * (B * φ), X * imQ n⟫ := by
    have h4 := inner_star_mul (imQ η) X (B * φ * imQ n)
    have h5 := inner_mul_imQ n X (imQ η * (B * φ))
    rw [star_imQ, neg_mul, inner_neg_left] at h4
    rw [mul_assoc (imQ η)] at h5
    linarith [real_inner_comm (X * imQ n) (imQ η * (B * φ))]
  simp only [mul_sub, sub_mul, inner_sub_left, inner_sub_right, h1, h2, h3]
  ring

variable (he) in
/-- The part of the curvature in the direction of `η` that is linear in the vector `f` of a harmonic
spinor with derivatives near those by the left factors `B`. -/
def linearCurvature (η : Y → Fin 3 → ℝ) (B : Fin 3 → Y → ℍ[ℝ]) (f : Y → Fin 3 → ℝ) (y : Y) : ℝ :=
  ∑ k, η y k * frameCurl he (fun i => frameCurl he (fun i y => f y i) i) k y +
    ∑ j, ⟪(4 : ℝ) • (imQ (η y) * B j y), vectorJet he f j y⟫ -
    ⟪(2 : ℝ) • (∑ j, star (B j y) * (imQ (η y) * B j y) +
      ∑ k, η y k • leftCurvature (fun i j m => structureFunction he i j m y)
        (fun i => spinCoeff he i y) (fun i j => frameDeriv e i (spinCoeff he j) y) k), imQ (f y)⟫

/-- **The curvature of a connection with a harmonic spinor.** -/
theorem norm_sq_mul_dotProduct_starCurvature
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {x : MonopoleFloer.Field Y} {y : Y}
    (hx : IsSmoothField x)
    (hd : ∀ᶠ z in 𝓝 y, dirac he u z (x.1 z) (x.2 z) (fun i => frameDeriv e i x.2 z) = 0)
    (η : Y → Fin 3 → ℝ) (B : Fin 3 → Y → ℍ[ℝ]) :
    ‖x.2 y‖ ^ 2 * (η y ⬝ᵥ MonopoleFloer.starCurvature he u x.1 y) =
      -linearCurvature he η B (fun y => spinorVector (direction he u y) (x.2 y)) y -
        2 * ∑ j, ⟪imQ (η y) * (covariantPath he u (fun _ => x.1) (some j) (fun _ => x.2) 0 y -
            B j y * x.2 y), (covariantPath he u (fun _ => x.1) (some j) (fun _ => x.2) 0 y -
              B j y * x.2 y) * imQ (direction he u y)⟫ := by
  have h1 := norm_sq_mul_starCurvature_eq hdir hn hx hd
  have h2 := fun j => vectorJet_spinorVector hdir hn hx hd j
  have h3 (X : ℍ[ℝ]) := sum_spinorVector_mul_eq (direction he u y) (η y) X
  simp only [linearCurvature, inner_imQ_mul_sub, h2]
  simp only [← h3, dotProduct, h1, Fin.sum_univ_three, mul_add, mul_left_comm (‖x.2 y‖ ^ 2),
    inner_add_left, real_inner_smul_left]
  ring

/-- The linear part at a point depends on the field near the point only. -/
theorem linearCurvature_congr (η : Y → Fin 3 → ℝ) (B : Fin 3 → Y → ℍ[ℝ]) {f g : Y → Fin 3 → ℝ}
    {y : Y} (h : f =ᶠ[𝓝 y] g) : linearCurvature he η B f y = linearCurvature he η B g y := by
  have h1 (k : Fin 3) : frameCurl he (fun i => frameCurl he (fun i y => f y i) i) k y =
      frameCurl he (fun i => frameCurl he (fun i y => g y i) i) k y :=
    frameCurl_congr he (fun i => h.eventually_nhds.mono fun z hz =>
      frameCurl_congr he (fun i => hz.mono fun z hz => congrFun hz i) i) k
  simp only [linearCurvature, h1, vectorJet_congr h, h.self_of_nhds]

/-- The linear part is continuous. -/
theorem continuous_linearCurvature {η f : Y → Fin 3 → ℝ} {B : Fin 3 → Y → ℍ[ℝ]}
    (hη : Continuous η) (hB : ∀ j, Continuous (B j)) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f) :
    Continuous (linearCurvature he η B f) := by
  have h1 := (FrameHodge.contMDiff_frameCurl_pi he
    (FrameHodge.contMDiff_frameCurl_pi he hf)).continuous
  have h2 (j : Fin 3) : Continuous (vectorJet he f j) :=
    (((isFrameFamily_const he).vectorJet (fun _ => he)
      (isSmoothFunctionFamily_const (P := ℝ) hf) j).contMDiff 0).continuous
  have h3 (k : Fin 3) := (contMDiff_leftCurvature (he := he) k).continuous
  have h4 : Continuous fun y => imQ (η y) := imQCLM.continuous.comp hη
  have h5 : Continuous fun y => imQ (f y) := imQCLM.continuous.comp hf.continuous
  have h6 (k : Fin 3) : Continuous fun y => η y k := (continuous_apply k).comp hη
  have c1 : Continuous fun y => ∑ k, η y k * frameCurl he
      (fun i => frameCurl he (fun i y => f y i) i) k y :=
    continuous_finsetSum _ fun k _ => (h6 k).mul ((continuous_apply k).comp h1)
  have c2 : Continuous fun y => ∑ j, ⟪(4 : ℝ) • (imQ (η y) * B j y), vectorJet he f j y⟫ :=
    continuous_finsetSum _ fun j _ => ((h4.mul (hB j)).const_smul (4 : ℝ)).inner (h2 j)
  have c3 : Continuous fun y => ∑ j, star (B j y) * (imQ (η y) * B j y) :=
    continuous_finsetSum _ fun j _ => (continuous_star.comp (hB j)).mul (h4.mul (hB j))
  have c4 := continuous_finsetSum Finset.univ fun k _ => (h6 k).smul (h3 k)
  exact (c1.add c2).sub (((c3.add c4).const_smul (2 : ℝ)).inner h5)

/-- **Integration by parts** for the linear part. -/
theorem exists_integral_linearCurvature [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (hE : IsFrameFamily e)
    (he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ)
    {η : W → Y → Fin 3 → ℝ} {B : Fin 3 → W → Y → ℍ[ℝ]} (hη : IsSmoothFunctionFamily η)
    (hB : ∀ j, IsSmoothFunctionFamily (B j)) :
    ∃ H : W → Y → ℍ[ℝ], IsSmoothFunctionFamily H ∧ ∀ w (f : Y → Fin 3 → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f →
        ∫ y, linearCurvature (he w) (η w) (fun j => B j w) f y ∂frameVolume (e w) =
          ∫ y, ⟪H w y, imQ (f y)⟫ ∂frameVolume (e w) := by
  have hη' : IsSmoothFunctionFamily fun w y => imQ (η w y) := hη.clm_comp imQCLM
  have hηB (j : Fin 3) : IsSmoothFunctionFamily fun w y => imQ (η w y) * B j w y :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hη' (hB j)
  obtain ⟨H, hH, h⟩ := exists_integral_inner_vectorJet hE he fun j => (hηB j).const_smul 4
  have hc := hE.frameCurl (he := he) (hE.frameCurl (he := he) hη)
  have hL (k : Fin 3) : IsSmoothFunctionFamily fun w y => η w y k •
      leftCurvature (fun i j m => structureFunction (he w) i j m y) (fun i => spinCoeff (he w) i y)
        (fun i j => frameDeriv (e w) i (spinCoeff (he w) j) y) k :=
    (contMDiff_pi_space.1 hη k).smul (isSmoothFunctionFamily_leftCurvature hE k)
  have hBB (j : Fin 3) :
      IsSmoothFunctionFamily fun w y => star (B j w y) * (imQ (η w y) * B j w y) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) ((hB j).clm_comp starQuaternionCLM) (hηB j)
  have hS := ((IsSmoothFunctionFamily.sum (s := Finset.univ) hBB).add
    (IsSmoothFunctionFamily.sum (s := Finset.univ) hL)).const_smul 2
  refine ⟨_, ((hc.clm_comp imQCLM).add hH).sub hS, fun w f hf => ?_⟩
  have hf' := FrameHodge.contMDiff_frameCurl_pi (he w) hf
  have hη1 := FrameHodge.contMDiff_frameCurl_pi (he w) (hη.contMDiff w)
  have hη2 := FrameHodge.contMDiff_frameCurl_pi (he w) hη1
  have h1 : ∫ y, ∑ k, η w y k * frameCurl (he w)
      (fun i => frameCurl (he w) (fun i y => f y i) i) k y ∂frameVolume (e w) =
      ∫ y, ⟪imQ fun k => frameCurl (he w) (fun i => frameCurl (he w) (fun i y => η w y i) i) k y,
        imQ (f y)⟫ ∂frameVolume (e w) := by
    refine (FrameHodge.integral_sum_mul_frameCurl_comm (he w) (hη.contMDiff w) hf').trans
      (Eq.trans ?_ ((FrameHodge.integral_sum_mul_frameCurl_comm (he w) hη1 hf).trans ?_))
    · simp only [mul_comm]
    · simp only [inner_imQ, mul_comm]
  have c1 := (FrameHodge.contMDiff_frameCurl_pi (he w) hf').continuous
  have c2 : Continuous fun y => ∑ k, η w y k * frameCurl (he w)
      (fun i => frameCurl (he w) (fun i y => f y i) i) k y :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp (hη.contMDiff w).continuous).mul
      ((continuous_apply k).comp c1)
  have c3 : Continuous fun y => ∑ j, ⟪(4 : ℝ) • (imQ (η w y) * B j w y), vectorJet (he w) f j y⟫ :=
    continuous_finsetSum _ fun j _ => (((hηB j).const_smul 4).contMDiff w).continuous.inner
      (((isFrameFamily_const (he w)).vectorJet (fun _ => he w)
        (isSmoothFunctionFamily_const (P := ℝ) hf) j).contMDiff 0).continuous
  have c4 : Continuous fun y => imQ (f y) := imQCLM.continuous.comp hf.continuous
  have c5 := (hS.contMDiff w).continuous.inner (𝕜 := ℝ) c4
  have c6 := ((hc.clm_comp imQCLM).contMDiff w).continuous.inner (𝕜 := ℝ) c4
  have c7 := (hH.contMDiff w).continuous.inner (𝕜 := ℝ) c4
  simp only [linearCurvature, inner_sub_left, inner_add_left]
  have hi {f : Y → ℝ} (hf : Continuous f) := integrable_frameVolume (he w) hf
  refine (integral_sub (hi (c2.add c3)) (hi c5)).trans
    (Eq.trans ?_ (integral_sub (hi (c6.add c7)) (hi c5)).symm)
  congr 1
  exact (integral_add (hi c2) (hi c3)).trans ((congrArg₂ _ h1 (h w f hf)).trans
    (integral_add (hi c6) (hi c7)).symm)

end SeibergWitten.LargeField
