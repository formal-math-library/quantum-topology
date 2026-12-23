/-
Clocks of two functions along holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ClockOnCurve
import Canon.Lemmas.SeibergWitten.MovingPath.GradientClock
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator

/-!
# The density of a clock along a curve

A clock that is given by two functions has a normal field along a holomorphic curve. In coordinates
its product with another normal field is an integral over the curve, with a density that consists of
determinants of derivatives.

## Main definition

* `SeibergWitten.MovingPath.clockDensity`: the density.

## Main results

* `SeibergWitten.MovingPath.inner_clockNormal`: the product at a point.
* `SeibergWitten.MovingPath.curveIntegral_clockNormal`: the integral over the curve.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*}

/-- The determinant of the derivatives of the time and of the functions `G` and `g` in coordinates
in which a curve is a part of the first complex line. -/
def clockDeterminant (Ψ : ℂ × ℂ → ℝ × Y) (G g : Y → ℝ) (z c : ℂ) : ℝ :=
  let D (f : ℝ × Y → ℝ) (x : ℂ × ℂ) : ℝ := fderiv ℝ (fun q => f (Ψ q)) (z, 0) x
  Matrix.det !![D Prod.fst (0, c), D Prod.fst (1, 0), D Prod.fst (I, 0);
    D (fun p => G p.2) (0, c), D (fun p => G p.2) (1, 0), D (fun p => G p.2) (I, 0);
    D (fun p => g p.2) (0, c), D (fun p => g p.2) (1, 0), D (fun p => g p.2) (I, 0)]

/-- The density of the clock with the weight `b` and the one-form `G dg` along a curve. -/
def clockDensity (Ψ : ℂ × ℂ → ℝ × Y) (b : ℝ → ℝ) (G g : Y → ℝ) (z : ℂ) : ℂ :=
  b (Ψ (z, 0)).1 • ⟨clockDeterminant Ψ G g z 1, clockDeterminant Ψ G g z I⟩

/-- The determinants are linear. -/
theorem clockDeterminant_eq (Ψ : ℂ × ℂ → ℝ × Y) (G g : Y → ℝ) (z c : ℂ) :
    clockDeterminant Ψ G g z c =
      c.re * clockDeterminant Ψ G g z 1 + c.im * clockDeterminant Ψ G g z I := by
  have h1 (f : ℝ × Y → ℝ) : fderiv ℝ (fun q => f (Ψ q)) (z, 0) (0, c) =
      c.re * fderiv ℝ (fun q => f (Ψ q)) (z, 0) (0, 1) +
        c.im * fderiv ℝ (fun q => f (Ψ q)) (z, 0) (0, I) := by
    have h2 : ((0 : ℂ), c) = c.re • ((0 : ℂ), (1 : ℂ)) + c.im • ((0 : ℂ), I) := by
      simp
    rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [clockDeterminant, h1 Prod.fst, h1 fun p => G p.2, h1 fun p => g p.2,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
  ring

/-- The density and the determinants. -/
theorem inner_clockDensity (Ψ : ℂ × ℂ → ℝ × Y) (b : ℝ → ℝ) (G g : Y → ℝ) (z c : ℂ) :
    ⟪clockDensity Ψ b G g z, c⟫ = b (Ψ (z, 0)).1 * clockDeterminant Ψ G g z c := by
  rw [clockDensity, real_inner_smul_left, Complex.inner, clockDeterminant_eq _ _ _ _ c]
  simp

/-- The density lives where the clock does. -/
theorem mem_tsupport_of_clockDensity_ne_zero [TopologicalSpace Y] {Ψ : ℂ × ℂ → ℝ × Y} {b : ℝ → ℝ}
    {G g : Y → ℝ} {z : ℂ} (hΨ : ContinuousAt Ψ (z, 0)) (h : clockDensity Ψ b G g z ≠ 0) :
    Ψ (z, 0) ∈ tsupport b ×ˢ tsupport G := by
  refine ⟨subset_tsupport b fun h0 => h (by rw [clockDensity, h0, zero_smul]),
    by_contra fun h0 => h ?_⟩
  have h1 : fderiv ℝ (fun q => G (Ψ q).2) (z, 0) = 0 := by
    have h2 : (fun q => G (Ψ q).2) =ᶠ[𝓝 (z, 0)] fun _ => 0 :=
      hΨ.snd.eventually (notMem_tsupport_iff_eventuallyEq.1 h0)
    rw [h2.fderiv_eq, fderiv_const_apply]
  have h2 (c : ℂ) : clockDeterminant Ψ G g z c = 0 := by
    simp [clockDeterminant, Matrix.det_fin_three, h1]
  rw [clockDensity, h2, h2]
  exact smul_zero _

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hS : IsCurveSetting he u v Ω σ P B d foot R) {N : Set (ℂ × ℂ)} {Ψ : ℂ × ℂ → ℝ × Y}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsComplexChart he v N Ψ J) {G g : Y → ℝ}
  (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (b : ℝ → ℝ)
include hS hΨ hG hg

/-- **The product of the normal field of a clock with another normal field**, at a point of a
curve. -/
theorem inner_clockNormal {z : ℂ} (hz : (z, 0) ∈ N) (hJ : J (z, 0) (1, 0) = (I, 0))
    (h0 : ∀ᶠ x in 𝓝 z, Ψ (x, 0) ∈ Ω ∧ σ (Ψ (x, 0)).1 (Ψ (x, 0)).2 = 0) (a c : ℂ) :
    ⟪clockNormal he u v σ b (gradientForm e G g) (Ψ (z, 0)).1 (Ψ (z, 0)).2,
        derivMap e σ (Ψ (z, 0)) (boxQuaternion he Ψ (z, 0) (a, c))⟫ *
      ‖boxQuaternion he Ψ (z, 0) (1, 0)‖ ^ 2 = ⟪clockDensity Ψ b G g z, c⟫ := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ (z, 0) :=
    (hΨ.contMDiffOn.contMDiffAt (hΨ.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  obtain ⟨h1, h2⟩ := h0.self_of_nhds
  have h3 : boxQuaternion he Ψ (z, 0) (I, 0) =
      imQ (v (Ψ (z, 0)).1 (Ψ (z, 0)).2) * boxQuaternion he Ψ (z, 0) (1, 0) := by
    rw [← hJ, hΨ.boxQuaternion_apply hz]
  have h4 (a : ℂ) : derivMap e σ (Ψ (z, 0)) (boxQuaternion he Ψ (z, 0) (a, 0)) = 0 := by
    have hσ := hS.isNormalSection.contMDiff
    have h5 := ((hσ.mdifferentiableAt (by simp)).comp _ hd).differentiableAt.hasFDerivAt
    have h6 : HasFDerivAt (fun x => σ (Ψ (x, 0)).1 (Ψ (x, 0)).2) _ z :=
      (h5.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)) :)
    rw [derivMap_apply, ← fderiv_comp_eq_pathDeriv hσ hd]
    exact DFunLike.congr_fun (h6.unique ((hasFDerivAt_const 0 z).congr_of_eventuallyEq
      (h0.mono fun x hx => hx.2))) a
  have h5 : derivMap e σ (Ψ (z, 0)) (boxQuaternion he Ψ (z, 0) (a, c)) =
      derivMap e σ (Ψ (z, 0)) (boxQuaternion he Ψ (z, 0) (0, c)) := by
    have h6 : (a, c) = (a, 0) + ((0 : ℂ), c) := by simp
    rw [h6, map_add, map_add, h4, zero_add]
  have h6 : DifferentiableAt ℝ (fun q => (Ψ q).1) (z, 0) := hd.fst.differentiableAt
  have h7 {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      DifferentiableAt ℝ (fun q => f (Ψ q).2) (z, 0) :=
    ((hf.mdifferentiableAt (by simp)).comp _ hd.snd).differentiableAt
  rw [h5, hS.isNormalSection.clockNormal_eq h1 h2 hn hn1 hS.contMDiff hS.dotProduct_self,
    inner_neg_left, real_inner_smul_left, neg_mul, mul_assoc,
    ← lineVolume_eq_inner hS.isNormalSection hn hn1 hS.contMDiff hS.dotProduct_self h2 h1 (h4 1),
    lineVolume_gradientForm hG hg hn hn1 hΨ.isOpen hΨ.contMDiffOn hz h3 h6.hasFDerivAt
      (h7 hG).hasFDerivAt (h7 hg).hasFDerivAt, inner_clockDensity, mul_neg, neg_neg]
  rfl

/-- **The product of the normal field of a clock with another normal field** is an integral over the
curve. -/
theorem curveIntegral_clockNormal [MeasurableSpace Y] [BorelSpace Y] (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) {U : Set ℂ} (hU : IsOpen U)
    (hUN : ∀ z ∈ U, (z, 0) ∈ N ∧ J (z, 0) (1, 0) = (I, 0) ∧
      Function.Injective (boxQuaternion he Ψ (z, 0)))
    (hi : InjOn (fun z => Ψ (z, 0)) U)
    (h0 : ∀ z ∈ U, Ψ (z, 0) ∈ interior Ω ∧ σ (Ψ (z, 0)).1 (Ψ (z, 0)).2 = 0)
    (hf : HasCompactSupport (clockDensity Ψ b G g)) (hfU : tsupport (clockDensity Ψ b G g) ⊆ U)
    (hUσ : ∀ t y, σ t y = 0 → clockNormal he u v σ b (gradientForm e G g) t y ≠ 0 →
      ∃ z ∈ U, Ψ (z, 0) = (t, y))
    {x : ℝ → Y → ℍ[ℝ]} (hx : Continuous fun p : ℝ × Y => x p.1 p.2) {c : ℂ → ℂ}
    (hxc : ∀ z ∈ tsupport (clockDensity Ψ b G g), x (Ψ (z, 0)).1 (Ψ (z, 0)).2 =
      derivMap e σ (Ψ (z, 0)) (boxQuaternion he Ψ (z, 0) (0, c z))) :
    curveIntegral e σ foot
        (fun t y => ⟪clockNormal he u v σ b (gradientForm e G g) t y, x t y⟫) =
      ∫ z, ⟪clockDensity Ψ b G g z, c z⟫ := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have h0' {z : ℂ} (hz : z ∈ U) :
      ∀ᶠ x in 𝓝 z, Ψ (x, 0) ∈ Ω ∧ σ (Ψ (x, 0)).1 (Ψ (x, 0)).2 = 0 :=
    eventually_of_mem (hU.mem_nhds hz) fun x hx => ⟨interior_subset (h0 x hx).1, (h0 x hx).2⟩
  have h1 {z : ℂ} (hz : z ∈ U) : boxQuaternion he Ψ (z, 0) (1, 0) ≠ 0 := fun h =>
    one_ne_zero (congrArg Prod.fst ((hUN z hz).2.2 (h.trans (map_zero _).symm)))
  -- the normal field vanishes where the density does
  have h2 {z : ℂ} (hz : z ∈ U) (hz0 : clockDensity Ψ b G g z = 0) :
      clockNormal he u v σ b (gradientForm e G g) (Ψ (z, 0)).1 (Ψ (z, 0)).2 = 0 := by
    have h3 := hS.isNormalSection.clockNormal_eq (b := b) (η := gradientForm e G g)
      (interior_subset (h0 z hz).1) (h0 z hz).2 hn hn1 hS.contMDiff hS.dotProduct_self
    set q := clockNormal he u v σ b (gradientForm e G g) (Ψ (z, 0)).1 (Ψ (z, 0)).2
    rw [← map_smul, ← map_neg] at h3
    have h4 : Function.Surjective (boxQuaternion he Ψ (z, 0)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (boxQuaternion he Ψ (z, 0)).toLinearMap) (by simp [Quaternion.finrank_eq_four])).1
          (hUN z hz).2.2
    obtain ⟨⟨a, c⟩, h5⟩ := h4 _
    have h6 := inner_clockNormal hS hΨ hG hg b (hUN z hz).1 (hUN z hz).2.1 (h0' hz) a c
    rw [h5, ← h3, hz0, inner_zero_left, mul_eq_zero] at h6
    exact inner_self_eq_zero.1 (h6.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 (h1 hz))))
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun z => Ψ (z, 0)) U :=
    hΨ.contMDiffOn.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun z hz => (hUN z hz).1
  have hd {z : ℂ} (hz : z ∈ U) := (hΨ.contMDiffOn.contMDiffAt
    (hΨ.isOpen.mem_nhds (hUN z hz).1)).mdifferentiableAt (n := ∞) (by simp)
  have hFd {z : ℂ} (hz : z ∈ U) (a : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => Ψ (z, 0)) z a =
        tangentVector e (Ψ (z, 0)) (boxQuaternion he Ψ (z, 0) (a, 0)) := by
    rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv (hd hz)]
    exact DFunLike.congr_fun ((hd hz).hasMFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)).hasMFDerivAt).mfderiv a
  have h3 (t : ℝ) (y : Y) (ht : σ t y = 0)
      (h : ⟪clockNormal he u v σ b (gradientForm e G g) t y, x t y⟫ ≠ 0) :
      (t, y) ∈ (fun z => Ψ (z, 0)) '' tsupport (clockDensity Ψ b G g) := by
    have h4 : clockNormal he u v σ b (gradientForm e G g) t y ≠ 0 := fun h4 =>
      h (by rw [h4, inner_zero_left])
    obtain ⟨z, hz, hzt⟩ := hUσ t y ht h4
    refine ⟨z, subset_tsupport _ fun h5 => h4 ?_, hzt⟩
    have h6 := h2 hz h5
    rwa [hzt] at h6
  have hT := isTestField_clockNormal (he := he) (η := gradientForm e G g)
    hS.isNormalSection.contMDiff hn hS.contMDiff hb hbc (contMDiff_gradientForm hG hg he)
  have hfc : IsCurveFunction σ Ω
      fun t y => ⟪clockNormal he u v σ b (gradientForm e G g) t y, x t y⟫ := by
    refine ⟨hT.1.continuous.inner hx, hT.2.1.mono fun p hp h4 => hp ?_, ?_⟩
    · exact (congrArg (⟪·, x p.1 p.2⟫) h4).trans (inner_zero_left _)
    · refine (closure_minimal (fun p hp => h3 p.1 p.2 hp.1 hp.2)
        (hf.isCompact.image_of_continuousOn (hF.continuousOn.mono hfU)).isClosed).trans ?_
      rintro _ ⟨z, hz, rfl⟩
      exact interior_subset (h0 z (hfU hz)).1
  refine (hS.curveIntegral_eq_setIntegral hU hf.isCompact hfU hF hi
    (h := fun z => boxQuaternion he Ψ (z, 0) (1, 0))
    (h' := fun z => boxQuaternion he Ψ (z, 0) (I, 0))
    (fun z hz => ⟨hFd hz 1, hFd hz I, ?_⟩) hfc (fun z hz _ => h0 z hz) h3).trans
      ((setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun z hz => ?_).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_left]))
  · refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h2 : boxQuaternion he Ψ (z, 0) ((s : ℂ) + t * I, 0) = 0 := by
      rw [← hst, ← map_smul, ← map_smul, ← map_add]
      simp
    have h3 := congrArg Prod.fst ((hUN z hz).2.2 (h2.trans (map_zero _).symm))
    exact ⟨by simpa using congrArg re h3, by simpa using congrArg im h3⟩
  · have hz' := hfU hz
    have h4 := inner_clockNormal hS hΨ hG hg b (hUN z hz').1 (hUN z hz').2.1 (h0' hz') 0 (c z)
    rw [← hxc z hz] at h4
    have h5 : boxQuaternion he Ψ (z, 0) (I, 0) =
        imQ (v (Ψ (z, 0)).1 (Ψ (z, 0)).2) * boxQuaternion he Ψ (z, 0) (1, 0) := by
      rw [← (hUN z hz').2.1, hΨ.boxQuaternion_apply (hUN z hz').1]
    have h6 := inner_imQ_mul (v (Ψ (z, 0)).1 (Ψ (z, 0)).2) (boxQuaternion he Ψ (z, 0) (1, 0))
      (boxQuaternion he Ψ (z, 0) (1, 0))
    rw [real_inner_comm] at h6
    have h7 : ⟪boxQuaternion he Ψ (z, 0) (1, 0), boxQuaternion he Ψ (z, 0) (I, 0)⟫ = 0 := by
      rw [h5]
      linarith
    simp only [h7]
    rw [← h4, h5, norm_mul, norm_imQ (hS.dotProduct_self _ _), one_mul, zero_pow two_ne_zero,
      sub_zero, ← mul_pow, Real.sqrt_sq (by positivity), sq]

end SeibergWitten.MovingPath
