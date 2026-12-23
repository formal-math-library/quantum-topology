/-
Curves that are given by polynomials near the short orbit of a plug.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.BasepointMultiplicity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence

/-!
# Curves at the short orbit

Near the short orbit the limits of solutions that leave a generator of a Heegaard diagram are given
by polynomials in the exponential of the complex time. So they are holomorphic curves in a closed
surface, on which the orbit is a point.

## Main result

* `SeibergWitten.HeegaardPlug.HasPolynomials.meetsPlaneAt`
-/

open Complex FloerAnalysis Metric Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S R : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {B E : ℂ → ℂ → ℕ∞} {k : ℕ} {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ}
  {f : ℂ → Polynomial ℂ} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℂ) ω R]

/-- **At the short orbit** a curve that is given by the polynomials of a limit has the multiplicity
of a root. -/
theorem HasPolynomials.meetsPlaneAt (hf : HasPolynomials F B E k δ η k₀ f) (hT : T ≠ 0)
    {κ : OpenPartialHomeomorph R ℂ} (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω R) (h0 : 0 ∈ κ.target)
    {N : ℂ → R → ℕ∞} {ζ : ℂ} (hN : ∀ᶠ x in 𝓝 (ζ, (0 : ℂ)), N x.1 (κ.symm x.2) = analyticOrderAt
      (fun q => (f (exp (-(2 * π * (I * (2 - x.1)))) * η q)).eval
        (exp (2 * π * (I * (2 - x.1)) / T))) x.2) :
    MeetsPlaneAt N (ζ, κ.symm 0) ((f 0).rootMultiplicity (exp (2 * π * (I * (2 - ζ)) / T))) := by
  have hζ : κ (κ.symm 0) = 0 := κ.right_inv h0
  have h1 : (0 : ℂ) ∈ ball 0 1 := by simp
  let X (x : ℂ × ℂ) : ℂ := exp (-(2 * π * (I * (2 - x.1)))) * η x.2
  let z (σ : ℂ) : ℂ := exp (2 * π * (I * (2 - σ)) / T)
  have hX0 (σ : ℂ) : X (σ, 0) = 0 := by simp [X, hf.map_zero]
  have hX : AnalyticAt ℂ X (ζ, 0) :=
    (AnalyticAt.comp_of_eq (g := fun σ : ℂ => exp (-(2 * π * (I * (2 - σ))))) (by fun_prop)
      analyticAt_fst rfl).mul
        (AnalyticAt.comp_of_eq (hf.analyticOnNhd 0 (mem_ball_self hf.pos)) analyticAt_snd rfl)
  have hz (σ : ℂ) : AnalyticAt ℂ z σ := by fun_prop
  refine ⟨κ, hκ, κ.map_target h0, fun x => (f (X x)).eval (z x.1), ?_, ?_, by rwa [hζ]⟩
  · rw [hζ]
    have h2 : AnalyticAt ℂ (fun x : ℂ × ℂ => ∑ j ∈ Finset.range (k + 1),
        (f (X x)).coeff j * z x.1 ^ j) (ζ, 0) := by
      refine Finset.analyticAt_fun_sum _ fun j _ => ?_
      exact (AnalyticAt.comp_of_eq (g := fun X => (f X).coeff j) (hf.analyticOnNhd_coeff j 0 h1) hX
        (hX0 ζ)).mul ((AnalyticAt.comp_of_eq (hz ζ) analyticAt_fst rfl).pow j)
    refine h2.congr ?_
    have h3 : ball 0 1 ∈ 𝓝 (X (ζ, 0)) := by
      rw [hX0]
      exact ball_mem_nhds 0 one_pos
    filter_upwards [hX.continuousAt.eventually_mem h3] with x hx
    exact (Polynomial.eval_eq_sum_range' (by rw [(hf.monic _ hx).2]; exact k.lt_succ_self) _).symm
  · have h2 : HasDerivAt z (z ζ * (-(2 * π * I) / T)) ζ := by
      have h3 := ((((hasDerivAt_id ζ).const_sub 2).const_mul I).const_mul (2 * π : ℂ)).div_const
        (T : ℂ) |>.cexp
      refine h3.congr_deriv ?_
      simp only [z, id]
      ring
    have h3 : deriv z ζ ≠ 0 := by
      rw [h2.deriv]
      refine mul_ne_zero (exp_ne_zero _) (div_ne_zero (neg_ne_zero.2 ?_) (ofReal_ne_zero.2 hT))
      exact two_pi_I_ne_zero
    rw [← analyticOrderAt_eval (hf.monic 0 h1).1.ne_zero,
      ← analyticOrderAt_comp_of_deriv_ne_zero (f := fun w => (f 0).eval w) (hz ζ) h3]
    congr 1
    ext σ
    simp only [hζ, hX0]
    rfl

end SeibergWitten.HeegaardPlug
