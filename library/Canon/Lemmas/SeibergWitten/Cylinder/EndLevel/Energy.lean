/-
The energy of a monopole of given level on a manifold with a cylindrical end.
-/
import Canon.Lemmas.SeibergWitten.Compactness.BaseRemainder
import Canon.Lemmas.SeibergWitten.Cylinder.EndEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.EndLevel

/-!
# The energy of a monopole of given level on a manifold with a cylindrical end

Let the end be flat up to rotation along the direction `n₀` of a field `u`, let `θ` be a closed
one-form which is `n₀` on the end and let `η = r ⋆θ` there.  As the Weitzenböck remainder is the
same for all unit fields, for every field `v` with direction `n₀` outside a compact set the
combined integrand on the end is minus
`∑ |∇ψ|² + (|ψ|² - 4r)² / 8 + r (|ψ|² + ∑ θ_k β_k)`, whose last term is non-negative.  A smooth
monopole of `v` whose spinor is a constant plus a field of class `L²_1` and whose gauge field is
square integrable loses nothing at the cut-offs, so its energy is bounded by the level of `v` and
a constant which does not depend on `v`.

## Main results

* `SeibergWitten.endIntegrand_add_eq_zero`, `SeibergWitten.abs_sum_mul_cliffordCLM_le`: the
  integrand on the end and its sign.
* `SeibergWitten.Cylinder.IsVolumeEnd.tendsto_integral_cutoff_loss`: nothing is lost.
* `SeibergWitten.Cylinder.IsVolumeEnd.energy_le`: the bound.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {θ : M → Fin 3 → ℝ}

/-- The pairings against a unit covector are at most `|ψ|²`. -/
theorem abs_sum_mul_cliffordCLM_le {n t : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (ht : t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 = 1) (p : ℍ[ℝ]) :
    |∑ k, t k * cliffordCLM k p (p * imQ n)| ≤ ‖p‖ ^ 2 := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [sum_cliffordCLM_sq hn, Fin.sum_univ_three, ht, one_mul]
  ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] in
/-- **The combined integrand** where the remainder vanishes and `η = r ⋆θ` for a unit `θ`. -/
theorem endIntegrand_add_eq_zero
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ} {x : M}
    (hR : ∀ (f : ℍ[ℝ]) (W : Fin 3 → ℍ[ℝ]), ∑ k, ⟪f, spinorRemainder he u k x (f, W)⟫ = 0)
    (hη : ∀ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] = r * θ x k)
    (hθ : θ x 0 ^ 2 + θ x 1 ^ 2 + θ x 2 ^ 2 = 1)
    {J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))}
    (hJ : seibergWittenAt he u η x J = 0) :
    ∑ i, ‖spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) i‖ ^ 2
        + (‖J.1.1‖ ^ 2 - 4 * r) ^ 2 / 8
        + r * (‖J.1.1‖ ^ 2 + ∑ k, θ x k * cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x)))
        + (weitzenbockDensity he u x J + 2 * r * ∑ k : Fin 3,
          curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2) * θ x k) = 0 := by
  rw [weitzenbockDensity_of_seibergWittenAt hJ, hR]
  simp only [curvature_eq_of_seibergWittenAt hJ]
  have h4 := sum_cliffordCLM_sq (hn x) J.1.1
  simp only [hη, Fin.sum_univ_three] at h4 ⊢
  linear_combination (-1 / 8 : ℝ) * h4 - 2 * r ^ 2 * hθ

namespace Cylinder

variable [T2Space M] [SigmaCompactSpace M] {τ : M → ℝ}

/-- **The boundary terms vanish in the limit**: a product of cut-off derivatives with
`|ψ| |dψ| + |θ| |a|` has small integral far out if `a`, `dψ` and `ψ - ψ₀` are square
integrable and `θ` is bounded on the end. -/
theorem IsVolumeEnd.tendsto_integral_cutoff_loss (h : IsVolumeEnd he τ)
    (hθb : ∀ x, 0 < τ x → ∑ k, |θ x k| ≤ 3) {χ : ℕ → M → ℝ} {C : ℝ}
    (hχd : ∀ n i x, |frameDeriv e i (χ n) x| ≤ C ∧
      (τ x ∉ Icc (n : ℝ) (n + 1) → frameDeriv e i (χ n) x = 0))
    {ψ : M → ℍ[ℝ]} {ψ₀ : ℍ[ℝ]} {V : Fin 3 → M → ℍ[ℝ]} {a : M → Fin 3 → ℝ}
    (hψ : MemLp (fun x => ψ x - ψ₀) 2 (frameVolume e)) (hV : ∀ i, MemLp (V i) 2 (frameVolume e))
    (ha : MemLp a 2 (frameVolume e)) :
    Tendsto (fun n => ∫ x, (∑ k, |frameDeriv e k (χ n) x|)
      * (‖ψ x‖ * (∑ i, ‖V i x‖) + (∑ k, |θ x k|) * ∑ k, |a x k|) ∂frameVolume e)
      atTop (𝓝 0) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set S : M → ℝ := fun x => ∑ i, ‖V i x‖
  set A : M → ℝ := fun x => 3 * ∑ k, |a x k|
  set Q : ℕ → Set M := fun n => {x | τ x ∈ Icc (n : ℝ) (n + 1)}
  set g : M → ℝ := fun x => ‖ψ x - ψ₀‖ * S x
  have hS : MemLp S 2 (frameVolume e) := memLp_finsetSum _ fun i _ => (hV i).norm
  have ha' : ∀ k, MemLp (fun x => |a x k|) 2 (frameVolume e) := fun k => by
    simpa only [Real.norm_eq_abs] using (ha.eval k).norm
  have hA : MemLp A 2 (frameVolume e) :=
    (memLp_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => ha' k).const_mul (3 : ℝ)
  have hg : Integrable g (frameVolume e) := hψ.norm.integrable_mul hS
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun i _ => norm_nonneg _
  have hA0 : ∀ x, 0 ≤ A x := fun x =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => abs_nonneg _)
  have hQ : ∀ n, MeasurableSet (Q n) := fun n => (h.isCompact_shell _ _).isClosed.measurableSet
  have hgQ : Tendsto (fun n => ∫ x in Q n, g x ∂frameVolume e) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫ x, (Q n).indicator g x ∂frameVolume e) atTop
        (𝓝 (∫ _, (0 : ℝ) ∂frameVolume e)) := by
      refine tendsto_integral_of_dominated_convergence _
        (fun n => (hg.indicator (hQ n)).aestronglyMeasurable) hg.norm
        (fun n => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) (ae_of_all _ fun x => ?_)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (indicator_of_notMem
        (fun hx => (hx.1.trans_lt hN).not_ge (by exact_mod_cast hn)) _).symm
    rw [integral_zero] at h1
    exact h1.congr fun n => integral_indicator (hQ n)
  have habs : ∀ {f : M → ℝ}, (∀ x, 0 ≤ f x) → (fun x => ‖f x‖) = f := fun hf =>
    funext fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf x)]
  have hlim := ((((h.tendsto_setIntegral_shell hS).const_mul ‖ψ₀‖).add hgQ).add
    (h.tendsto_setIntegral_shell hA)).const_mul (3 * C)
  simp only [habs hS0, habs hA0, mul_zero, add_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : Fact (frameVolume e (Q n) < ⊤) := ⟨(h.isCompact_shell _ _).measure_lt_top⟩
  have i2 : ∀ {f : M → ℝ}, MemLp f 2 (frameVolume e) → IntegrableOn f (Q n) (frameVolume e) :=
    fun hf => memLp_one_iff_integrable.1 ((hf.restrict _).mono_exponent (by norm_num))
  have j1 : IntegrableOn (fun x => ‖ψ₀‖ * S x + g x) (Q n) (frameVolume e) :=
    ((i2 hS).const_mul _).add hg.integrableOn
  have j2 : IntegrableOn (fun x => ‖ψ₀‖ * S x + g x + A x) (Q n) (frameVolume e) :=
    j1.add (i2 hA)
  rw [← integral_const_mul, ← integral_add ((i2 hS).const_mul _) hg.integrableOn,
    ← integral_add j1 (i2 hA), ← integral_const_mul, ← integral_indicator (hQ n)]
  refine norm_integral_le_of_norm_le (IntegrableOn.integrable_indicator (j2.const_mul _) (hQ n))
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Q n
  · rw [indicator_of_mem hx, norm_mul]
    have h1 : ‖∑ k, |frameDeriv e k (χ n) x|‖ ≤ 3 * C := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)]
      exact (Finset.sum_le_sum fun k _ => (hχd n k x).1).trans_eq (by simp)
    have h2 : ‖‖ψ x‖ * S x + (∑ k, |θ x k|) * ∑ k, |a x k|‖ ≤
        ‖ψ₀‖ * S x + g x + A x := by
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (hS0 x))
        (mul_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)
          (Finset.sum_nonneg fun k _ => abs_nonneg _)))]
      have := mul_le_mul_of_nonneg_right (norm_le_norm_add_norm_sub' (ψ x) ψ₀) (hS0 x)
      rw [add_mul] at this
      have := mul_le_mul_of_nonneg_right
        (hθb x ((Nat.cast_pos.2 hn).trans_le (show (n : ℝ) ≤ τ x from hx.1)))
        (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => abs_nonneg (a x k))
      linarith [show g x = ‖ψ x - ψ₀‖ * S x from rfl,
        show A x = 3 * ∑ k, |a x k| from rfl]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · rw [indicator_of_notMem hx]
    simp [(hχd n _ x).2 hx]

/-- **The energy per level.**  On a manifold with an end flat up to rotation along `u` the energy
of a smooth monopole of a field `v` with the direction of `u` outside a compact set, whose spinor
is a constant plus a square integrable field with square integrable derivatives and whose gauge
field is square integrable, is at most `2 r` times the level of `v`, up to a constant in the
bounds off the end of the remainder and the one-form, the volume there and the perturbation. -/
theorem IsVolumeEnd.energy_le (h : IsVolumeEnd he τ)
    (hU : IsTurningRegion he u {x | 0 < τ x})
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hθU : ∀ x, 0 < τ x → θ x = direction he u x) {K₀ T : ℝ} (hK₀ : 0 ≤ K₀)
    (hrem : ∀ x, τ x ≤ 0 → ∀ k, ‖spinorRemainder he u k x‖ ≤ K₀)
    (hT : ∀ x, τ x ≤ 0 → ∀ k, |θ x k| ≤ T) :
    ∀ (r : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      (v : (x : M) → TangentSpace I x) (w : M → ℍ[ℝ] × (Fin 3 → ℝ)) (ψ₀ : ℍ[ℝ]) (K : Set M),
      0 ≤ r →
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v) →
      (∀ x, direction he v x 0 ^ 2 + direction he v x 1 ^ 2 + direction he v x 2 ^ 2 = 1) →
      IsCompact K → (∀ x ∉ K, direction he v x = direction he u x) →
      (∀ x, 0 < τ x → ∀ k : Fin 3,
        η x ![e (k + 1) x, e (k + 2) x] = r * direction he u x k) →
      IntegrableOn (fun x => ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) {x | τ x ≤ 0}
        (frameVolume e) →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w →
      (∀ x, seibergWittenAt he v η x (w x, fun i => frameDeriv e i w x) = 0) →
      MemLp (fun x => (w x).1 - ψ₀) 2 (frameVolume e) →
      MemLp (fun x => (w x).2) 2 (frameVolume e) →
      (∀ i, MemLp (fun x => (frameDeriv e i w x).1) 2 (frameVolume e)) →
      IntegrableOn (fun x => ∑ i, ‖spinorDeriv he v x (w x).2 (w x).1
          (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + (‖(w x).1‖ ^ 2 - 4 * r) ^ 2 / 8
        + r * (‖(w x).1‖ ^ 2 + ∑ k, θ x k *
          cliffordCLM k (w x).1 ((w x).1 * imQ (direction he v x)))) {x | 0 < τ x}
        (frameVolume e) ∧
      IntegrableOn (fun x => (1 / 2) * ∑ i, ‖spinorDeriv he v x (w x).2 (w x).1
          (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + ‖(w x).1‖ ^ 4 / 16) {x | τ x ≤ 0}
        (frameVolume e) ∧
      (∫ x in {x | 0 < τ x}, (∑ i, ‖spinorDeriv he v x (w x).2 (w x).1
            (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + (‖(w x).1‖ ^ 2 - 4 * r) ^ 2 / 8
          + r * (‖(w x).1‖ ^ 2 + ∑ k, θ x k *
            cliffordCLM k (w x).1 ((w x).1 * imQ (direction he v x)))) ∂frameVolume e)
        + ∫ x in {x | τ x ≤ 0}, ((1 / 2) * ∑ i, ‖spinorDeriv he v x (w x).2 (w x).1
            (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + ‖(w x).1‖ ^ 4 / 16) ∂frameVolume e ≤
      2 * r * (∫ x, ∑ k : Fin 3, areaComponent e (direction he v) (k + 1) (k + 2) x * θ x k
          ∂frameVolume e)
        + (8 * (3 * K₀ + 14 * K₀ ^ 2) ^ 2 + 9 * T ^ 2) * (frameVolume e).real {x | τ x ≤ 0} *
          (1 + r ^ 2)
        + 3 * ∫ x in {x | τ x ≤ 0}, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 := h.isCompact_le 0
  have hUc : {x | 0 < τ x}ᶜ = {x | τ x ≤ 0} := by
    ext x
    simp [not_lt]
  set V := (frameVolume e).real {x | τ x ≤ 0}
  intro r η v w ψ₀ K hr hdv hnv hK hvK hηU hη hw hsol hψ ha hdψ
  have heq : ∀ k, spinorRemainder he v k = spinorRemainder he u k :=
    spinorRemainder_eq_of_unit hdv hnv hdir hn
  obtain ⟨C, χ, -, hχ⟩ := h.exists_shellCutoff
  choose hχs hχc hχb hχ1 hχd using hχ
  have hA : Integrable (fun x => ∑ k : Fin 3,
      areaComponent e (direction he v) (k + 1) (k + 2) x * θ x k) (frameVolume e) :=
    (continuous_finsetSum _ fun k _ => (contMDiff_areaComponent he hdv _ _).continuous.mul
      ((continuous_apply k).comp hθ.continuous)).integrable_of_hasCompactSupport
        (h.hasCompactSupport_areaComponent_mul hK hvK
          (fun x hx i j => hU.areaComponent_direction_eq_zero hdir i j hx) θ)
  have hθb : ∀ x, 0 < τ x → ∑ k, |θ x k| ≤ 3 := fun x hx => by
    rw [hθU x hx, Fin.sum_univ_three]
    have := hn x
    have h1 : ∀ k, direction he u x k ^ 2 ≤ 1 := fun k => by
      have h2 := Finset.single_le_sum (f := fun i => direction he u x i ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ k)
      rw [Fin.sum_univ_three, this] at h2
      exact h2
    linarith [(sq_le_one_iff_abs_le_one _).1 (h1 0), (sq_le_one_iff_abs_le_one _).1 (h1 1),
      (sq_le_one_iff_abs_le_one _).1 (h1 2)]
  have hnk : ∀ k, Continuous fun x => θ x k := fun k => (continuous_apply k).comp hθ.continuous
  have hψc : Continuous fun x => (w x).1 := continuous_fst.comp hw.continuous
  have hβ : ∀ k, Continuous fun x =>
      cliffordCLM k (w x).1 ((w x).1 * imQ (direction he v x)) := fun k =>
    ((cliffordCLM k).continuous.comp hψc).clm_apply
      (hψc.mul (continuous_imQ.comp hdv.continuous))
  obtain ⟨h1, h2, h3⟩ := energy_le_of_integrand_le (U := {x | 0 < τ x}) (K := K₀) (Θ := T)
    (G := fun x => ∑ i, ‖spinorDeriv he v x (w x).2 (w x).1
        (fun j => (frameDeriv e j w x).1) i‖ ^ 2 + (‖(w x).1‖ ^ 2 - 4 * r) ^ 2 / 8
      + r * (‖(w x).1‖ ^ 2 + ∑ k, θ x k *
        cliffordCLM k (w x).1 ((w x).1 * imQ (direction he v x))))
    hdv hnv hU.isOpen
    (((continuous_finsetSum _ fun i _ =>
        (continuous_spinorDeriv_of_contMDiff hdv hw i).norm.pow 2).add
      ((((hψc.norm.pow 2).sub continuous_const).pow 2).div_const 8)).add
      (continuous_const.mul ((hψc.norm.pow 2).add
        (continuous_finsetSum _ fun k _ => (hnk k).mul (hβ k)))))
    (fun x hx => by
      have hb := abs_sum_mul_cliffordCLM_le (hnv x) (hn x) (w x).1
      rw [hθU x hx]
      have : 0 ≤ r * (‖(w x).1‖ ^ 2 + ∑ k, direction he u x k *
          cliffordCLM k (w x).1 ((w x).1 * imQ (direction he v x))) :=
        mul_nonneg hr (by linarith [(abs_le.1 hb).1])
      exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (div_nonneg (sq_nonneg _) (by norm_num))) this)
    (fun x hx => (endIntegrand_add_eq_zero (u := v) hnv
      (fun f W => by simp only [heq]; exact hU.sum_inner_spinorRemainder hdir hn hx f W)
      (fun k => by rw [hηU x hx k, hθU x hx]) (by rw [hθU x hx]; exact hn x) (hsol x)).le)
    hθ hθc hr (hUc ▸ h0.measure_lt_top.ne) (hUc ▸ hη) hA hK₀
    (fun x hx k => by rw [heq]; exact hrem x (not_lt.1 hx) k)
    (fun x hx => hT x (not_lt.1 hx))
    hw hsol hχs hχc (fun n x => ⟨(hχb n x).1, (hχb n x).2⟩)
    (fun x => tendsto_const_nhds.congr' (by
      obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (hχ1 n x (hN.le.trans (by exact_mod_cast hn))).symm))
    (h.tendsto_integral_cutoff_loss hθb hχd hψ hdψ ha)
  rw [hUc] at h2 h3
  refine ⟨h1, h2, h3.trans ?_⟩
  have hV0 : 0 ≤ V := measureReal_nonneg
  nlinarith [mul_nonneg hV0 (sq_nonneg T), mul_nonneg hV0 (sq_nonneg (3 * K₀ + 14 * K₀ ^ 2)),
    mul_nonneg (mul_nonneg hV0 (sq_nonneg (3 * K₀ + 14 * K₀ ^ 2))) (sq_nonneg r)]

end Cylinder

end SeibergWitten

end
