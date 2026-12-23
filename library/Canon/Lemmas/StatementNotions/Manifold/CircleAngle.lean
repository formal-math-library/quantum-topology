/-
Local sections of a circle bundle differ by smooth angles.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Maps with values in the same orbits of a circle action

Let the circle act freely and smoothly on a manifold `P`.  If two maps `σ` and `τ` to `P` have their
values in the same orbits, then `τ = exp (√-1 s) • σ` for a function `s`, which is as smooth as `σ`
and `τ` are.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

section Topology

variable {P : Type*} [TopologicalSpace P] [MulAction Circle P]
  (hrot : Continuous fun q : ℝ × P => Circle.exp q.1 • q.2)
include hrot

/-- An action of the circle is continuous if the rotations are continuous in the angle. -/
theorem continuous_circle_smul : Continuous fun q : Circle × P => q.1 • q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨c, p⟩ => ?_
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  have h1 : ContinuousAt (fun q : Circle × P => Complex.arg ((q.1 * (Circle.exp t)⁻¹ : Circle) : ℂ))
      (Circle.exp t, p) := by
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) ?_
    · simp
    · fun_prop
  have h2 : ContinuousAt (fun q : Circle × P =>
      (Complex.arg ((q.1 * (Circle.exp t)⁻¹ : Circle) : ℂ) + t, q.2)) (Circle.exp t, p) :=
    (h1.add continuousAt_const).prodMk continuousAt_snd
  refine (hrot.continuousAt.comp h2).congr (Eventually.of_forall fun q => ?_)
  change Circle.exp (Complex.arg ((q.1 * (Circle.exp t)⁻¹ : Circle) : ℂ) + t) • q.2 = q.1 • q.2
  rw [Circle.exp_add, Circle.exp_arg, inv_mul_cancel_right]

/-- Two maps with values in the same orbits of a free action of the circle on a Hausdorff space
differ by a continuous angle. -/
theorem exists_tendsto_angle [T2Space P] (hfree : ∀ (c : Circle) (p : P), c • p = p → c = 1)
    {M : Type*} [TopologicalSpace M] {σ τ : M → P} {x₀ : M} (hσ : ContinuousAt σ x₀)
    (hτ : ContinuousAt τ x₀) (h0 : σ x₀ = τ x₀) (h : ∀ᶠ x in 𝓝 x₀, ∃ c : Circle, c • σ x = τ x) :
    ∃ s : M → ℝ, Tendsto s (𝓝 x₀) (𝓝 0) ∧ ∀ᶠ x in 𝓝 x₀, Circle.exp (s x) • σ x = τ x := by
  classical
  let c : M → Circle := fun x => if hx : ∃ c : Circle, c • σ x = τ x then hx.choose else 1
  have hc : ∀ᶠ x in 𝓝 x₀, c x • σ x = τ x := h.mono fun x hx => by
    simpa only [c, dif_pos hx] using hx.choose_spec
  have hlim : Tendsto c (𝓝 x₀) (𝓝 1) := by
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun _ =>
      mem_univ _) fun z _ hz => ?_
    obtain ⟨U, hU, hUz⟩ := mapClusterPt_iff_ultrafilter.1 hz
    have h1 : Tendsto (fun x => c x • σ x) U (𝓝 (z • σ x₀)) :=
      ((continuous_circle_smul hrot).tendsto (z, σ x₀)).comp
        (hUz.prodMk_nhds (hσ.tendsto.mono_left hU))
    have h2 : Tendsto (fun x => c x • σ x) U (𝓝 (τ x₀)) :=
      (hτ.tendsto.mono_left hU).congr' ((hc.filter_mono hU).mono fun x hx => hx.symm)
    exact hfree z (σ x₀) ((tendsto_nhds_unique h1 h2).trans h0.symm)
  refine ⟨fun x => Complex.arg (c x), ?_, hc.mono fun x hx => by rwa [Circle.exp_arg]⟩
  have h1 : ContinuousAt Complex.arg ((1 : Circle) : ℂ) := Complex.continuousAt_arg (by simp)
  have h2 : Continuous fun z : Circle => (z : ℂ) := by fun_prop
  have h3 := h1.tendsto.comp ((h2.tendsto 1).comp hlim)
  rw [Circle.coe_one, Complex.arg_one] at h3
  exact h3

end Topology

section Smooth

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace K P] [IsManifold J ∞ P] [MulAction Circle P]
  (hrot : ContMDiff (𝓘(ℝ).prod J) J ∞ fun q : ℝ × P => Circle.exp q.1 • q.2)
include hrot

/-- The angle between points of the same orbit near `p` is a smooth function of the two points. -/
theorem exists_contMDiffAt_angle_of_ne {p : P}
    (hp : (mfderiv 𝓘(ℝ) J (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ) : F) ≠ 0) :
    ∃ A : P × P → ℝ, ContMDiffAt (J.prod J) 𝓘(ℝ) ∞ A (p, p) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), p), A (q.2, Circle.exp q.1 • q.2) = q.1 := by
  set φ := extChartAt J p
  have hrot0 : Circle.exp (0 : ℝ) • p = p := by simp
  have hφ : ContMDiffAt J 𝓘(ℝ, F) ∞ φ p := contMDiffAt_extChartAt
  -- the rotations, in the chart
  let R : ℝ × F → F := fun z => φ (Circle.exp z.1 • φ.symm z.2)
  have hφs : φ.symm (φ p) = p := extChartAt_to_inv p
  have h1 : ContMDiffAt 𝓘(ℝ, F) J ∞ φ.symm (φ p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (extChartAt_target_mem_nhds p)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × F) (𝓘(ℝ).prod J) ∞ (fun z : ℝ × F => (z.1, φ.symm z.2))
      (0, φ p) :=
    contDiffAt_fst.contMDiffAt.prodMk (ContMDiffAt.comp (x := ((0 : ℝ), φ p)) (g := φ.symm)
      (f := Prod.snd) h1 contDiffAt_snd.contMDiffAt)
  have hR : ContDiffAt ℝ ∞ R (0, φ p) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := φ) (0, φ p) ?_
      (hrot.contMDiffAt.comp (0, φ p) h2))
    simpa [hφs] using hφ
  -- the velocity of the rotation, in the chart
  have hγ : ContMDiff 𝓘(ℝ) J ∞ fun t : ℝ => Circle.exp t • p :=
    hrot.comp (contMDiff_id.prodMk contMDiff_const)
  have hd : fderiv ℝ R (0, φ p) (1, 0) ≠ 0 := by
    have h3 : HasFDerivAt (fun t : ℝ => (t, φ p)) (ContinuousLinearMap.inl ℝ ℝ F) 0 :=
      hasFDerivAt_prodMk_left 0 (φ p)
    have h4 := ((hR.differentiableAt (by simp)).hasFDerivAt.comp (0 : ℝ) h3).fderiv
    have h5 := (hγ.mdifferentiableAt (x := 0) (by simp)).mfderiv
    rw [h5] at hp
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, comp_id, id_eq, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, hrot0] at hp
    refine fun h => hp ?_
    have h6 : (R ∘ fun t : ℝ => (t, φ p)) = φ ∘ fun t : ℝ => Circle.exp t • p :=
      funext fun t => by simp [R, hφs]
    rw [← h6, h4]
    exact h
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hd
  let L : ℝ × F →L[ℝ] ℝ := ℓ.comp (fderiv ℝ R (0, φ p))
  have hL : ∀ a v, L (a, v) = a + L (0, v) := fun a v => by
    have h3 : ((a, v) : ℝ × F) = a • (1, 0) + (0, v) := by simp
    rw [h3, map_add, map_smul, show L (1, 0) = 1 from hℓ, smul_eq_mul, mul_one]
  let D : (ℝ × F) ≃L[ℝ] ℝ × F := ContinuousLinearEquiv.equivOfInverse
    (L.prod (ContinuousLinearMap.snd ℝ ℝ F))
    ((ContinuousLinearMap.fst ℝ ℝ F - L.comp ((ContinuousLinearMap.inr ℝ ℝ F).comp
      (ContinuousLinearMap.snd ℝ ℝ F))).prod (ContinuousLinearMap.snd ℝ ℝ F))
    (fun z => Prod.ext (by simp [hL z.1 z.2]) rfl)
    (fun z => Prod.ext (by simp [hL (z.1 - _) z.2]) rfl)
  let Γ : ℝ × F → ℝ × F := fun z => (ℓ (R z), z.2)
  have hΓ : ContDiffAt ℝ ∞ Γ (0, φ p) := (ℓ.contDiff.contDiffAt.comp _ hR).prodMk contDiffAt_snd
  have hΓd : HasFDerivAt Γ (D : ℝ × F →L[ℝ] ℝ × F) (0, φ p) :=
    (ℓ.hasFDerivAt.comp _ (hR.differentiableAt (by simp)).hasFDerivAt).prodMk hasFDerivAt_snd
  let ψ := hΓ.localInverse hΓd (by simp)
  have hψ : ContDiffAt ℝ ∞ ψ (Γ (0, φ p)) := hΓ.to_localInverse hΓd (by simp)
  have hψl : ∀ᶠ z in 𝓝 ((0 : ℝ), φ p), ψ (Γ z) = z :=
    (hΓ.hasStrictFDerivAt' hΓd (by simp)).eventually_left_inverse
  refine ⟨fun q => (ψ (ℓ (φ q.2), φ q.1)).1, ?_, ?_⟩
  · have h0 : Γ (0, φ p) = (ℓ (φ p), φ p) := by simp [Γ, R, hφs]
    rw [h0] at hψ
    refine contDiffAt_fst.contMDiffAt.comp (p, p) (ContMDiffAt.comp (g := ψ) (p, p) hψ.contMDiffAt
      ((ℓ.contMDiff.contMDiffAt.comp (p, p) ?_).prodMk_space ?_))
    · exact ContMDiffAt.comp (g := φ) (p, p) hφ contMDiffAt_snd
    · exact ContMDiffAt.comp (g := φ) (p, p) hφ contMDiffAt_fst
  · have h0 : Tendsto (fun q : ℝ × P => (q.1, φ q.2)) (𝓝 (0, p)) (𝓝 (0, φ p)) :=
      continuousAt_fst.tendsto.prodMk_nhds
        ((continuousAt_extChartAt p).tendsto.comp continuousAt_snd.tendsto)
    filter_upwards [h0.eventually hψl, continuousAt_snd.tendsto.eventually
      (extChartAt_source_mem_nhds (I := J) p)] with q hq hqs
    have h3 : φ.symm (φ q.2) = q.2 := φ.left_inv hqs
    have h4 : Γ (q.1, φ q.2) = (ℓ (φ (Circle.exp q.1 • q.2)), φ q.2) := by simp [Γ, R, h3]
    rw [← h4, hq]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {σ τ : M → P} {x₀ : M}

/-- Two smooth maps with values in the same orbits differ by a smooth angle. -/
theorem exists_contMDiffAt_angle [T2Space P] (hfree : ∀ (c : Circle) (p : P), c • p = p → c = 1)
    (hvert : ∀ p : P, (mfderiv 𝓘(ℝ) J (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ) : F) ≠ 0)
    (hσ : ContMDiffAt I J ∞ σ x₀) (hτ : ContMDiffAt I J ∞ τ x₀)
    (h : ∀ᶠ x in 𝓝 x₀, ∃ c : Circle, c • σ x = τ x) :
    ∃ s : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ s x₀ ∧ ∀ᶠ x in 𝓝 x₀, Circle.exp (s x) • σ x = τ x := by
  obtain ⟨c, hc⟩ := h.self_of_nhds
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  have hσ' : ContMDiffAt I J ∞ (fun x => Circle.exp t • σ x) x₀ :=
    hrot.contMDiffAt.comp x₀ (contMDiffAt_const.prodMk hσ)
  obtain ⟨s, hs, hsτ⟩ := exists_tendsto_angle (σ := fun x => Circle.exp t • σ x) (τ := τ)
    hrot.continuous hfree hσ'.continuousAt hτ.continuousAt hc (h.mono fun x ⟨c, hx⟩ =>
      ⟨c * (Circle.exp t)⁻¹, by rw [smul_smul, inv_mul_cancel_right, hx]⟩)
  obtain ⟨A, hA, hAs⟩ := exists_contMDiffAt_angle_of_ne hrot (hvert (τ x₀))
  have h1 : Tendsto (fun x => (s x, Circle.exp t • σ x)) (𝓝 x₀) (𝓝 (0, τ x₀)) :=
    hs.prodMk_nhds (hc ▸ hσ'.continuousAt.tendsto)
  refine ⟨fun x => A (Circle.exp t • σ x, τ x) + t, ?_, ?_⟩
  · refine ContMDiffAt.add (ContMDiffAt.comp (g := A) x₀ ?_ (hσ'.prodMk hτ)) contMDiffAt_const
    rwa [hc]
  · filter_upwards [h1.eventually hAs, hsτ] with x hx hxτ
    rw [hxτ] at hx
    rw [hx, Circle.exp_add, mul_smul, hxτ]

omit [CompleteSpace F] [J.Boundaryless] [IsManifold J ∞ P] in
/-- A connection form on two maps that differ by an angle. -/
theorem form_mfderiv_of_angle {θ : Π p : P, TangentSpace J p →L[ℝ] ℝ}
    (hvert : ∀ p, θ p (mfderiv 𝓘(ℝ) J (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ) : F) = 1)
    (hinv : ∀ (c : Circle) (p : P) (v : TangentSpace J p),
      θ (c • p) (mfderiv J J (fun q => c • q) p v) = θ p v)
    {s : M → ℝ} (hs : MDifferentiableAt I 𝓘(ℝ) s x₀) (hσ : MDifferentiableAt I J σ x₀)
    (h : ∀ᶠ x in 𝓝 x₀, Circle.exp (s x) • σ x = τ x) (v : TangentSpace I x₀) :
    θ (τ x₀) (mfderiv I J τ x₀ v) =
      (id (mfderiv I 𝓘(ℝ) s x₀ v) : ℝ) + θ (σ x₀) (mfderiv I J σ x₀ v) := by
  let θ' (p : P) : F →L[ℝ] ℝ := θ p
  set p := σ x₀
  set t := s x₀
  have hrd : MDifferentiableAt (𝓘(ℝ).prod J) J (fun q : ℝ × P => Circle.exp q.1 • q.2) (t, p) :=
    hrot.contMDiffAt.mdifferentiableAt (by simp)
  have h1 := ((hrd.hasMFDerivAt.comp x₀
    (hs.hasMFDerivAt.prodMk hσ.hasMFDerivAt)).congr_of_eventuallyEq
      (h.mono fun x hx => hx.symm)).mfderiv
  -- the velocity of the rotation
  have h2 : ∀ a : ℝ, θ' (Circle.exp t • p)
      (mfderiv 𝓘(ℝ) J (fun u : ℝ => Circle.exp u • p) t a) = a := fun a => by
    let γ (u : ℝ) : P := Circle.exp u • Circle.exp t • p
    have hγ : ContMDiff 𝓘(ℝ) J ∞ γ := hrot.comp (contMDiff_id.prodMk contMDiff_const)
    have e1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => u - t) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
    have e2 : (fun u : ℝ => Circle.exp u • p) = γ ∘ fun u => u - t := funext fun u => by
      simp only [γ, comp_apply, smul_smul, ← Circle.exp_add, sub_add_cancel]
    have e3 := (HasMFDerivAt.comp (g := γ) (f := fun u : ℝ => u - t) t
      (hγ.mdifferentiableAt (x := t - t) (by simp)).hasMFDerivAt e1).mfderiv
    have e4 : (mfderiv 𝓘(ℝ) J (fun u : ℝ => Circle.exp u • p) t a : F) =
        a • (mfderiv 𝓘(ℝ) J γ 0 (1 : ℝ) : F) := by
      rw [e2]
      refine (congrArg (fun T : ℝ →L[ℝ] F => T a) e3).trans ((congrArg (fun u : ℝ =>
        (mfderiv 𝓘(ℝ) J γ u a : F)) (sub_self t)).trans ?_)
      refine Eq.trans ?_ (ContinuousLinearMap.map_smul (show ℝ →L[ℝ] F from mfderiv 𝓘(ℝ) J γ 0) a 1)
      rw [smul_eq_mul, mul_one]
      rfl
    exact ((congrArg (θ' (Circle.exp t • p)) e4).trans ((θ' (Circle.exp t • p)).map_smul a _)).trans
      ((congrArg (a * ·) (hvert (Circle.exp t • p))).trans (mul_one a))
  have h3 : θ' (Circle.exp t • p) (mfderiv J J (fun q => Circle.exp t • q) p
      (mfderiv I J σ x₀ v)) = θ p (mfderiv I J σ x₀ v) := hinv _ _ _
  have h4 := mfderiv_prod_eq_add_apply (v := ((mfderiv I 𝓘(ℝ) s x₀ v, mfderiv I J σ x₀ v) : ℝ × F))
    hrd
  have h5 : τ x₀ = Circle.exp t • p := h.self_of_nhds.symm
  have h6 : θ' (τ x₀) (mfderiv I J τ x₀ v) = θ' (Circle.exp t • p) (mfderiv I J τ x₀ v) := by
    rw [h5]
  refine h6.trans ((congrArg (fun T : E →L[ℝ] F => θ' (Circle.exp t • p) (T v)) h1).trans
    ((congrArg (θ' (Circle.exp t • p)) h4).trans (((θ' (Circle.exp t • p)).map_add _ _).trans ?_)))
  exact congrArg₂ (· + ·) (h2 _) h3

end Smooth

end StatementNotions

end
