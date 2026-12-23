/-
The shift of a connection along a wall, and its curvature.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatGluing
import Canon.Lemmas.Manifold.Divergence.WeakDerivative

/-!
# Shifts along walls

Adding `f η du` to a connection, `η` parallel, adds `η df ∧ du` to the curvature.  If `f` is the
integral of a bump function along the height `v` over a wall with width `u`, this is the bump
times `η dv ∧ du`: zero above the layer, and in it the gradient of the holonomy.

* `FarTopology.InstantonClosed.Casson.starCurvature_add_wall`: the curvature of a shift.
* `FarTopology.InstantonClosed.Casson.cross_frameDeriv_eq_coeff_div`: the two-form of two
  coordinates in the frame is the first velocity divided by the Jacobian.
* `FarTopology.InstantonClosed.Casson.exists_wallProfile`: the integral of the bump function.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed Manifold

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **The curvature of a shift along a wall**: adding `f η du` with `η` parallel adds
`η df ∧ du`. -/
theorem starCurvature_add_wall [T2Space M] {B : Form M} {η : M → ℍ[ℝ]} {f u : M → ℝ} {x : M}
    {W : Set M} (hW : IsOpen W) (hx : x ∈ W) (hu : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ u W)
    (hB : ∀ b, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (B b) x)
    (hη : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) η x) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f x)
    (hpar : ∀ b, covDeriv e B η b x = 0) (a : Fin 3) :
    starCurvature e (fun b y => B b y + (f y * frameDeriv e.toFun b u y) • η y) a x =
      starCurvature e B a x +
        (frameDeriv e.toFun (a + 1) f x * frameDeriv e.toFun (a + 2) u x -
          frameDeriv e.toFun (a + 2) f x * frameDeriv e.toFun (a + 1) u x) • η x := by
  obtain ⟨G, hG, hGu⟩ := Gauge.exists_contMDiff_eventuallyEq hW
    (fun y hy => hu.contMDiffAt (hW.mem_nhds hy)) hx
  have hgerm : ∀ b, (fun y => frameDeriv e.toFun b G y) =ᶠ[𝓝 x]
      fun y => frameDeriv e.toFun b u y := fun b =>
    hGu.eventuallyEq_nhds.mono fun y hy => by
      simp only [frameDeriv]
      rw [hy.mfderiv_eq]
      rfl
  rw [starCurvature_congr_germ e (A' := fun b y => B b y + (f y * frameDeriv e.toFun b G y) • η y)
    (fun b => (hgerm b).mono fun y hy => congrArg (fun r => B b y + (f y * r) • η y) hy.symm) a,
    ← (hgerm (a + 1)).eq_of_nhds, ← (hgerm (a + 2)).eq_of_nhds]
  have hGd : ∀ b, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (frameDeriv e.toFun b G) x := fun b =>
    (contMDiff_frameDeriv (e.contMDiff_toFun b) hG x).mdifferentiableAt (by simp)
  have hfd : ∀ b, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => f y * frameDeriv e.toFun b G y) x :=
    fun b => hf.mul (hGd b)
  have hη' : ∀ c, e.deriv c η x = -⁅B c x, η x⁆ := fun c =>
    eq_neg_of_add_eq_zero_left (hpar c)
  have hD : ∀ c b, e.deriv c (fun y => B b y + (f y * frameDeriv e.toFun b G y) • η y) x =
      e.deriv c (B b) x + ((f x * frameDeriv e.toFun b G x) • -⁅B c x, η x⁆ +
        (f x * frameDeriv e.toFun c (frameDeriv e.toFun b G) x +
          frameDeriv e.toFun c f x * frameDeriv e.toFun b G x) • η x) := by
    intro c b
    rw [e.deriv_fun_add c (q := fun y => (f y * frameDeriv e.toFun b G y) • η y) (hB b)
      ((hfd b).smul hη)]
    show _ + frameDeriv e.toFun c _ x = _
    rw [frameDeriv_fun_smul e.toFun c (hfd b) hη, frameDeriv_fun_mul e.toFun c hf (hGd b),
      show frameDeriv e.toFun c η x = -⁅B c x, η x⁆ from hη' c]
  have hs : ∑ k, structureFunction e.isFrame (a + 1) (a + 2) k x •
      (B k x + (f x * frameDeriv e.toFun k G x) • η x) =
      (∑ k, structureFunction e.isFrame (a + 1) (a + 2) k x • B k x) +
        (f x * (frameDeriv e.toFun (a + 1) (frameDeriv e.toFun (a + 2) G) x -
          frameDeriv e.toFun (a + 2) (frameDeriv e.toFun (a + 1) G) x)) • η x := by
    rw [frameDeriv_frameDeriv_sub e.isFrame (a + 1) (a + 2) hG x, Finset.mul_sum,
      Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_add, smul_smul, smul_eq_mul, mul_left_comm]
  simp only [starCurvature, hD, hs, Ring.lie_def, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm]
  match_scalars <;> ring

/-- The cross product of the gradients of two functions with given derivatives along three
velocities is the first velocity times the determinant of the two derivatives over that of the
velocities. -/
theorem cross_frameDeriv_eq_coeff_div {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {φ : P → M} {t : P} (hφ : MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) φ t) (w : Fin 3 → P)
    {u v : M → ℝ} (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ) u (φ t))
    (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ) v (φ t)) {α β γ δ : ℝ}
    (hu' : ∀ i, fderiv ℝ (u ∘ φ) t (w i) = ![0, α, β] i)
    (hv' : ∀ i, fderiv ℝ (v ∘ φ) t (w i) = ![0, γ, δ] i)
    (hJ : (Matrix.of fun b i =>
      e.isFrame.coeff b (φ t) (mfderiv 𝓘(ℝ, P) (𝓡 3) φ t (w i))).det ≠ 0) (a : Fin 3) :
    frameDeriv e.toFun (a + 1) u (φ t) * frameDeriv e.toFun (a + 2) v (φ t) -
        frameDeriv e.toFun (a + 2) u (φ t) * frameDeriv e.toFun (a + 1) v (φ t) =
      (α * δ - β * γ) * e.isFrame.coeff a (φ t) (mfderiv 𝓘(ℝ, P) (𝓡 3) φ t (w 0)) /
        (Matrix.of fun b i =>
          e.isFrame.coeff b (φ t) (mfderiv 𝓘(ℝ, P) (𝓡 3) φ t (w i))).det := by
  set C : Fin 3 → Fin 3 → ℝ := fun b i =>
    e.isFrame.coeff b (φ t) (mfderiv 𝓘(ℝ, P) (𝓡 3) φ t (w i)) with hC
  set p : Fin 3 → ℝ := fun b => frameDeriv e.toFun b u (φ t) with hp
  set q : Fin 3 → ℝ := fun b => frameDeriv e.toFun b v (φ t) with hq
  have hpC : ∀ i, ∑ b, C b i * p b = ![(0 : ℝ), α, β] i := fun i =>
    ((fderiv_comp_eq_sum_coeff e.isFrame hφ hu (w i)).trans
      (Finset.sum_congr rfl fun b _ => smul_eq_mul ..)).symm.trans (hu' i)
  have hqC : ∀ i, ∑ b, C b i * q b = ![(0 : ℝ), γ, δ] i := fun i =>
    ((fderiv_comp_eq_sum_coeff e.isFrame hφ hv (w i)).trans
      (Finset.sum_congr rfl fun b _ => smul_eq_mul ..)).symm.trans (hv' i)
  show p (a + 1) * q (a + 2) - p (a + 2) * q (a + 1) =
    (α * δ - β * γ) * C a 0 / (Matrix.of C).det
  rw [eq_div_iff hJ]
  have key : (p (a + 1) * q (a + 2) - p (a + 2) * q (a + 1)) * (Matrix.of C).det =
      ∑ i, C a i * ((∑ b, C b (i + 1) * p b) * (∑ b, C b (i + 2) * q b) -
        (∑ b, C b (i + 2) * p b) * (∑ b, C b (i + 1) * q b)) := by
    fin_cases a <;>
      simp [Matrix.det_fin_three, Fin.sum_univ_three] <;> ring
  rw [key]
  simp [hpC, hqC, Fin.sum_univ_three]
  ring

/-- **The profile of a wall**: the integral along the height of a function supported in the disc
of radius `1/2`. -/
theorem exists_wallProfile {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (h0 : ∀ y : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖y‖ → μ y = 0) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ F ∧ (∀ y, y 1 ≤ -(1 / 2) → F y = 0) ∧
      (∀ y, 1 / 2 ≤ |y 0| → F y = 0) ∧ (∀ y y', y 0 = y' 0 → 1 / 2 ≤ y 1 → 1 / 2 ≤ y' 1 →
        F y = F y') ∧
      ∀ y, HasDerivAt (fun r : ℝ => F !₂[y 0, r]) (μ y) (y 1) := by
  set G : ℝ → ℝ → ℝ := fun a r => μ !₂[a, r] with hGdef
  have hGs : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2 := hμ.comp ((contDiff_piLp (p := 2)).2
    fun i => by fin_cases i <;> simp <;> fun_prop)
  have hG0 : ∀ a r, 1 / 2 ≤ |a| ∨ 1 / 2 ≤ |r| → G a r = 0 := fun a r h => h0 _ <| by
    have := PiLp.norm_apply_le (!₂[a, r] : EuclideanSpace ℝ (Fin 2)) 0
    have := PiLp.norm_apply_le (!₂[a, r] : EuclideanSpace ℝ (Fin 2)) 1
    simp at *
    rcases h with h | h <;> linarith
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y =>
    (y 1 + 1) * ∫ r in (0 : ℝ)..1, G (y 0) (-1 + (y 1 + 1) * r)
  have hint : ∀ a b, (b + 1) * ∫ r in (0 : ℝ)..1, G a (-1 + (b + 1) * r) =
      ∫ σ in (-1 : ℝ)..b, G a σ := fun a b => by
    rw [intervalIntegral.mul_integral_comp_add_mul (f := G a)]
    simp
  have hc : ∀ a, Continuous (G a) := fun a =>
    hGs.continuous.comp (f := fun r : ℝ => (a, r)) (by fun_prop)
  refine ⟨F, ?_, fun y hy => ?_, fun y hy => ?_, fun y y' hyy hy hy' => ?_, fun y => ?_⟩
  · exact (ContDiff.add (by fun_prop) contDiff_const).mul
      (contDiff_intervalIntegral_of_contDiff
        (ψ := fun (y : EuclideanSpace ℝ (Fin 2)) r => G (y 0) (-1 + (y 1 + 1) * r))
        (hGs.comp (f := fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (p.1 0, -1 + (p.1 1 + 1) * p.2))
          (by fun_prop)))
  · show (y 1 + 1) * _ = 0
    rw [hint]
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun σ hσ => hG0 _ _ (Or.inr ?_))
    rcases Set.mem_uIoc.1 hσ with h | h <;> rw [abs_of_nonpos (by linarith)] <;> linarith
  · show (y 1 + 1) * _ = 0
    rw [hint]
    exact intervalIntegral.integral_zero_ae (ae_of_all _ fun σ _ => hG0 _ _ (Or.inl hy))
  · show (y 1 + 1) * _ = (y' 1 + 1) * _
    rw [hint, hint, ← hyy,
      ← intervalIntegral.integral_add_adjacent_intervals ((hc _).intervalIntegrable _ _)
        ((hc (y 0)).intervalIntegrable (y 1) (y' 1)), left_eq_add]
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun σ hσ => hG0 _ _ (Or.inr ?_))
    rcases Set.mem_uIoc.1 hσ with h | h <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  · have hF : (fun r : ℝ => F !₂[y 0, r]) = fun r => ∫ σ in (-1 : ℝ)..r, G (y 0) σ :=
      funext fun r => by simp [F]
    rw [hF, show μ y = G (y 0) (y 1) from congrArg μ (by ext i; fin_cases i <;> rfl)]
    exact ((hc (y 0)).integral_hasStrictDerivAt (-1) (y 1)).hasDerivAt

end FarTopology.InstantonClosed.Casson
