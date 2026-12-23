/-
The monopole equations on a cut-off jet.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.MonopoleMap.Map

/-!
# The equations on a cut-off jet

Let two jets solve the equations at a point, `J₀` and `J₀ + K`.  At the jet `J₀ + cut (θ K)` the
equations leave `(θ² - θ) q (K, K)` and the principal symbol on `dθ ⊗ K`, with constants which are
the same for all framed manifolds and all configurations.  Along an identification of framed
manifolds the equations are given by the same formula.

## Main results

* `SeibergWitten.Cylinder.exists_norm_monopoleQuadratic_le`: the part of degree two.
* `SeibergWitten.Cylinder.seibergWittenAt_of_identification`: the equations agree.
* `SeibergWitten.Cylinder.norm_seibergWittenAt_cut_le`: the residual of a cut-off jet.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold Quaternion

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- **The part of degree two has one bound for all unit directions.** -/
theorem exists_norm_monopoleQuadratic_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Fin 3 → ℝ), ‖n‖ ≤ 1 → ∀ p q : C₇,
      ‖monopoleQuadratic n p q‖ ≤ K * (‖p‖ * ‖q‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_potentialAt_le
  set P : TripleSpace →L[ℝ] C₇ := tripleToPair ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  refine ⟨‖P‖ * (K * ‖pairToTriple‖), by positivity, fun n hn p q => ?_⟩
  have h : monopoleQuadratic n p q = (1 / 2 : ℝ) • P (potentialAt n p (pairToTriple q)) := by
    rw [monopoleQuadratic_apply, potentialAt_apply]
    simp [P]
  calc ‖monopoleQuadratic n p q‖ ≤ ‖P (potentialAt n p (pairToTriple q))‖ := by
        rw [h, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    _ ≤ ‖P‖ * (K * ‖p‖ * (‖pairToTriple‖ * ‖q‖)) :=
        P.le_opNorm_of_le ((hK n hn _ _).trans
          (mul_le_mul_of_nonneg_left (pairToTriple.le_opNorm q) (by positivity)))
    _ = _ := by ring

/-- The principal symbol on pairs. -/
def pairPrincipal (i : Fin 3) : C₇ →L[ℝ] C₇ :=
  tripleToPair ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈) ∘L doubleFunction ∘L
    frameClifford i ∘L doubleFunction ∘L (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L pairToTriple

/-- The constant of the residual of a cut-off jet, the same for all framed manifolds. -/
def residualConstant : ℝ :=
  (∑ i, ‖pairPrincipal i‖) + exists_norm_monopoleQuadratic_le.choose

/-- It is not negative. -/
theorem residualConstant_nonneg : 0 ≤ residualConstant :=
  add_nonneg (Finset.sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
    exists_norm_monopoleQuadratic_le.choose_spec.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The expansion of the equations with the part of degree two. -/
theorem seibergWittenAt_add_quadratic (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J K : C₇ × (Fin 3 → C₇)) :
    seibergWittenAt he u η x (J + K) = seibergWittenAt he u η x J
      + tripleToPair (linearizationSymbol he u x J.1.1 J.1.2 (pairJetToTriple K))
      + monopoleQuadratic (direction he u x) K.1 K.1 :=
  (seibergWittenAt_add he u η x J K).trans (by rw [monopoleQuadratic_apply])

/-- **The residual of a cut-off jet.**  If the equations hold at `J + K` where `θ ≠ 0` and at `J`
where `θ ≠ 1`, at `J + cut (θ K)` they are of size `|dθ| |K| + |θ² - θ| |K|²`. -/
theorem norm_seibergWittenAt_cut_le (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J K : C₇ × (Fin 3 → C₇)) (θ : ℝ) (dθ : Fin 3 → ℝ)
    (h1 : θ ≠ 0 → seibergWittenAt he u η x (J + K) = 0)
    (h0 : θ ≠ 1 → seibergWittenAt he u η x J = 0) :
    ‖seibergWittenAt he u η x (J + (θ • K.1, fun i => θ • K.2 i + dθ i • K.1))‖ ≤
      residualConstant * (‖dθ‖ * ‖K.1‖ + |θ ^ 2 - θ| * (‖K.1‖ * ‖K.1‖)) := by
  set K₂ := exists_norm_monopoleQuadratic_le.choose
  obtain ⟨hK₂0, hK₂⟩ : 0 ≤ K₂ ∧ ∀ (n : Fin 3 → ℝ), ‖n‖ ≤ 1 → ∀ p q : C₇,
      ‖monopoleQuadratic n p q‖ ≤ K₂ * (‖p‖ * ‖q‖) := exists_norm_monopoleQuadratic_le.choose_spec
  set P : TripleSpace →L[ℝ] C₇ := tripleToPair ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  set G : Fin 3 → C₇ →L[ℝ] C₇ := pairPrincipal
  show _ ≤ ((∑ i, ‖G i‖) + K₂) * _
  set n := direction he u x
  set L : C₇ × (Fin 3 → C₇) → C₇ := fun j =>
    tripleToPair (linearizationSymbol he u x J.1.1 J.1.2 (pairJetToTriple j))
  have hLadd : ∀ a b, L (a + b) = L a + L b := fun a b => by
    simp only [L, map_add, linearizationSymbol_add]
  have hLsmul : ∀ (s : ℝ) a, L (s • a) = s • L a := fun s a => by
    simp only [L, map_smul, linearizationSymbol_smul]
  have hprin : L (0, fun i => dθ i • K.1) = ∑ i, dθ i • G i K.1 := by
    have hzero : linearizationSymbol he u x 0 0 ((0 : V₈), fun _ => (0 : V₈)) = 0 := by
      have := linearizationSymbol_smul he u x 0 0 0 ((0 : V₈), fun _ => (0 : V₈))
      rwa [zero_smul, zero_smul] at this
    have h : L (0, fun i => dθ i • K.1) = P (tripleEquiv (linearizationSymbol he u x J.1.1 J.1.2
        (pairJetToTriple (0, fun i => dθ i • K.1)))) := by
      simp [L, P]
    rw [h, show J.1.1 = (J.1.1, J.1.2).1 from rfl, linearizationSymbol_eq_add]
    simp only [pairJetToTriple_apply]
    rw [show (((0 : C₇).1, (0 : C₇).2, (0 : ℝ)) : V₈) = 0 from rfl,
      show ((0 : V₈), (0 : Fin 3 → V₈)) = ((0 : V₈), fun _ => (0 : V₈)) from rfl, hzero,
      map_zero, map_zero, zero_add, zero_add, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show G i (dθ i • K.1) = _
    rw [map_smul]
  have hcut : ((θ • K.1, fun i => θ • K.2 i + dθ i • K.1) : C₇ × (Fin 3 → C₇)) =
      θ • K + (0, fun i => dθ i • K.1) := by
    refine Prod.ext ?_ (funext fun i => ?_) <;> simp
  have key : seibergWittenAt he u η x (J + (θ • K.1, fun i => θ • K.2 i + dθ i • K.1)) =
      (θ ^ 2 - θ) • monopoleQuadratic n K.1 K.1 + L (0, fun i => dθ i • K.1) := by
    rw [seibergWittenAt_add_quadratic]
    show seibergWittenAt he u η x J + L (θ • K.1, fun i => θ • K.2 i + dθ i • K.1) +
      monopoleQuadratic n (θ • K.1) (θ • K.1) = _
    have hJK : θ ≠ 0 →
        seibergWittenAt he u η x J + L K + monopoleQuadratic n K.1 K.1 = 0 := fun h => by
      rw [← h1 h, seibergWittenAt_add_quadratic]
    simp only [hcut, hLadd, hLsmul, map_smul, smul_apply, smul_smul, ← pow_two]
    by_cases hθ1 : θ = 1
    · subst hθ1
      simp only [one_smul, one_pow, sub_self, zero_smul, zero_add]
      linear_combination (norm := module) hJK one_ne_zero
    rw [h0 hθ1, zero_add]
    by_cases hθ0 : θ = 0
    · subst hθ0
      simp
    have hL : L K = -monopoleQuadratic n K.1 K.1 := by
      have h := hJK hθ0
      rw [h0 hθ1, zero_add] at h
      exact eq_neg_of_add_eq_zero_left h
    rw [hL]
    module
  rw [key, hprin]
  have hq : ‖(θ ^ 2 - θ) • monopoleQuadratic n K.1 K.1‖ ≤
      K₂ * (|θ ^ 2 - θ| * (‖K.1‖ * ‖K.1‖)) := by
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK₂ n (norm_direction_le_one he u x) _ _) (abs_nonneg _)
  have hp : ‖∑ i, dθ i • G i K.1‖ ≤ (∑ i, ‖G i‖) * (‖dθ‖ * ‖K.1‖) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul (norm_le_pi_norm dθ i) ((G i).le_opNorm _) (norm_nonneg _) (norm_nonneg _)
  have h3 : 0 ≤ ∑ i, ‖G i‖ := by positivity
  refine (norm_add_le _ _).trans ((add_le_add hq hp).trans ?_)
  nlinarith [mul_nonneg h3 (mul_nonneg (abs_nonneg (θ ^ 2 - θ))
      (mul_self_nonneg ‖K.1‖)), mul_nonneg hK₂0 (mul_nonneg (norm_nonneg dθ) (norm_nonneg K.1))]

variable [CompleteSpace E] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {e' : Fin 3 → (x : N) → TangentSpace I' x} {j : OpenPartialHomeomorph N M}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}

/-- **The equations agree** where the frames, the directions and the perturbations do. -/
theorem seibergWittenAt_of_identification (hj : IsFrameIdentification e' e j)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x ∈ j.source, direction he' u' x = direction he u (j x))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η' : (x : N) → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ} {x : N} (hx : x ∈ j.source)
    (hη : ∀ k, η' x ![e' (k + 1) x, e' (k + 2) x] = η (j x) ![e (k + 1) (j x), e (k + 2) (j x)])
    (J : C₇ × (Fin 3 → C₇)) :
    seibergWittenAt he' u' η' x J = seibergWittenAt he u η (j x) J := by
  have hd : ∀ i, frameDeriv e' i (direction he' u') x = frameDeriv e i (direction he u) (j x) :=
    fun i => by
    have hev : direction he' u' =ᶠ[𝓝 x] direction he u ∘ j := by
      filter_upwards [j.open_source.mem_nhds hx] with y hy
      exact hdir y hy
    exact (congrArg (fun L : TangentSpace I' x →L[ℝ] (Fin 3 → ℝ) => L (e' i x))
      (hev.mfderiv_eq (I := I') (I' := 𝓘(ℝ, Fin 3 → ℝ)))).trans
      (hj.frameDeriv_comp hx i ((contMDiff_direction he u hu.1 hu.2).mdifferentiableAt (by simp)))
  rw [← seibergWittenAt_zero_add he' u' η', ← seibergWittenAt_zero_add he u η,
    linearizationSymbol_of_identification hj hu hdir hx, hdir x hx, seibergWittenAt_zero,
    seibergWittenAt_zero]
  simp only [hd, hη, hdir x hx]

end SeibergWitten.Cylinder
