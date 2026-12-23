/-
The a priori bound for monopoles of the frame model.
-/
import Canon.Lemmas.SeibergWitten.Compactness.Weitzenbock

/-!
# The a priori bound for monopoles

For a monopole `(ψ, A₀ + i a)` of the perturbation `i η` on a closed three-manifold with a frame,
the integrated Weitzenböck formula and the equations give
`∫ (8 ∑ |∇ψ|² + |ψ|⁴) ≤ 128 L² vol + 32 ∫ ∑ η_k²` and
`∫ ∑ F_k² ≤ 16 L² vol + 6 ∫ ∑ η_k²`, where `L = 3 K + 14 K²` and `K` bounds the remainder field
`SeibergWitten.spinorRemainder`.  Nothing is assumed on the gauge.

## Main results

* `SeibergWitten.weitzenbock_pointwise_le`: the pointwise inequality.
* `SeibergWitten.memLp_configuration_fields`: the fields of the formula are square integrable.
* `SeibergWitten.integral_le_of_configuration`: the bound for every configuration.
* `SeibergWitten.IsMonopole.integral_le`: the bound for a monopole.
* `SeibergWitten.exists_bound_spinorRemainder`: a bound `K` exists on a closed manifold.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

/-- The inequality of Young behind the bound: the error `3 K |ψ| (|ψ| + ∑ |V|)` and the pairing
with `η` are absorbed by half of `∑ |V|²` and a sixteenth of `|ψ|⁴`. -/
theorem weitzenbock_pointwise_le {V η β : Fin 3 → ℝ} {p K : ℝ} (hβ : ∑ k, β k ^ 2 = p ^ 4) :
    3 * K * p * (p + ∑ i, V i) + (1 / 2) * ∑ k, |η k * β k| ≤
      (1 / 2) * ∑ i, V i ^ 2 + (1 / 16) * p ^ 4
        + (8 * (3 * K + 14 * K ^ 2) ^ 2 + 2 * ∑ k, η k ^ 2) := by
  have h1 : ∀ i, 3 * K * p * V i ≤ (1 / 2) * V i ^ 2 + 9 / 2 * K ^ 2 * p ^ 2 := fun i => by
    nlinarith [sq_nonneg (V i - 3 * K * p)]
  have h2 : ∀ k, (1 / 2) * |η k * β k| ≤ (1 / 32) * β k ^ 2 + 2 * η k ^ 2 := fun k => by
    rw [abs_mul]
    nlinarith [sq_nonneg (|β k| - 8 * |η k|), sq_abs (β k), sq_abs (η k)]
  have h3 : (3 * K + 14 * K ^ 2) * p ^ 2 ≤ (1 / 32) * p ^ 4 + 8 * (3 * K + 14 * K ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (p ^ 2 - 16 * (3 * K + 14 * K ^ 2))]
  simp only [Fin.sum_univ_three] at hβ ⊢
  have h4 : (27 / 2) * K ^ 2 * p ^ 2 ≤ 14 * K ^ 2 * p ^ 2 := by nlinarith [sq_nonneg (K * p)]
  have h5 : 3 * K * p * (p + (V 0 + V 1 + V 2)) =
      3 * K * p ^ 2 + 3 * K * p * V 0 + 3 * K * p * V 1 + 3 * K * p * V 2 := by ring
  linarith [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A bound of the remainder field exists. -/
theorem exists_bound_spinorRemainder (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k x, ‖spinorRemainder he u k x‖ ≤ K := by
  have hb : ∀ k, ∃ K : ℝ, ∀ x, ‖spinorRemainder he u k x‖ ≤ K := fun k => by
    have hc : Continuous fun x => ‖spinorRemainder he u k x‖ :=
      (continuous_norm (E := (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) →L[ℝ] ℍ[ℝ])).comp
        (f := spinorRemainder he u k) (continuous_spinorRemainder hdir k :)
    obtain ⟨K, hK⟩ := (isCompact_range hc).bddAbove
    exact ⟨K, fun x => hK ⟨x, rfl⟩⟩
  choose K hK using hb
  exact ⟨∑ k, |K k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun k x =>
    (hK k x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (K k)) (Finset.mem_univ k)))⟩

/-- The spinor of a configuration is of class `L⁴`, its covariant derivatives and the curvature
are square integrable, and so are the pairings `⟪ψ, εₖ ψ n⟫`. -/
theorem memLp_configuration_fields (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (c : Configuration he) :
    MemLp (fun x => (c.1 x).1) 4 (frameVolume e) ∧
    (∀ i, MemLp (fun x => spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
      (fun j => ((c.1 x).2 j).1) i) 2 (frameVolume e)) ∧
    (∀ i j, MemLp (fun x => curvature he u x (c.1 x).1.2
      (fun m => ((c.1 x).2 m).2) i j) 2 (frameVolume e)) ∧
    ∀ k, MemLp (fun x => cliffordCLM k (c.1 x).1.1
      ((c.1 x).1.1 * imQ (direction he u x))) 2 (frameVolume e) := by
  obtain ⟨v, -, h2, h4, hd⟩ := exists_seq_contMDiff_configuration hE c
  exact ⟨h4.2.1, fun i => (convergesInMean_spinorDeriv hdir h2 h4 hd i).2.1,
    fun i j => (convergesInMean_curvature hdir h2 hd i j).2.1,
    fun k => (convergesInMean_cliffordCLM hdir h4 k).2.1⟩

/-- **The a priori bound of a configuration.**  With `σ k = F_k + β_k / 4`, which is minus the
perturbation for a monopole, and `D` the Dirac operator, the spinor is bounded in `L⁴`, its
covariant derivative and the curvature in `L²`, by the `L²` norms of `σ` and `D ψ`. -/
theorem integral_le_of_configuration (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ k x, ‖spinorRemainder he u k x‖ ≤ K)
    (c : Configuration he) {σ : Fin 3 → M → ℝ}
    (hσ : ∀ k : Fin 3, ∀ᵐ x ∂frameVolume e, σ k x =
      curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2)
        + (1 / 4) * cliffordCLM k (c.1 x).1.1 ((c.1 x).1.1 * imQ (direction he u x))) :
    ∫ x, (8 * ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
        (fun j => ((c.1 x).2 j).1) i‖ ^ 2 + ‖(c.1 x).1.1‖ ^ 4) ∂frameVolume e ≤
      128 * (3 * K + 14 * K ^ 2) ^ 2 * (frameVolume e).real univ
        + 32 * ∫ x, ∑ k, σ k x ^ 2 ∂frameVolume e
        + 16 * ∫ x, ‖dirac he u x (c.1 x).1.2 (c.1 x).1.1
            (fun j => ((c.1 x).2 j).1)‖ ^ 2 ∂frameVolume e ∧
    ∫ x, ∑ k : Fin 3, curvature he u x (c.1 x).1.2
        (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2 ∂frameVolume e ≤
      16 * (3 * K + 14 * K ^ 2) ^ 2 * (frameVolume e).real univ
        + 6 * ∫ x, ∑ k, σ k x ^ 2 ∂frameVolume e
        + 2 * ∫ x, ‖dirac he u x (c.1 x).1.2 (c.1 x).1.1
            (fun j => ((c.1 x).2 j).1)‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨-, hV, hF, hβ⟩ := memLp_configuration_fields hE hdir c
  obtain ⟨hwi, hw0⟩ := integral_weitzenbockDensity hE hdir hn c
  set ψ : M → ℍ[ℝ] := fun x => (c.1 x).1.1
  set V : Fin 3 → M → ℍ[ℝ] := fun i x =>
    spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1 (fun j => ((c.1 x).2 j).1) i
  set F : Fin 3 → M → ℝ := fun k x =>
    curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2)
  set β : Fin 3 → M → ℝ := fun k x => cliffordCLM k (ψ x) (ψ x * imQ (direction he u x))
  set D : M → ℍ[ℝ] := fun x =>
    dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun j => ((c.1 x).2 j).1)
  have hψ4 : ∀ x, ∑ k, β k x ^ 2 = ‖ψ x‖ ^ 4 := fun x => sum_cliffordCLM_sq (hn x) _
  have hσm : ∀ k, MemLp (σ k) 2 (frameVolume e) := fun k =>
    (memLp_congr_ae (hσ k)).2 ((hF _ _).add ((hβ k).const_mul (1 / 4)))
  have hD : MemLp D 2 (frameVolume e) :=
    (memLp_congr_ae (ae_of_all _ fun x => by simp [D, dirac_eq_sum, clifford])).2
      (memLp_finsetSum Finset.univ fun i _ =>
        (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))).comp_memLp' (hV i))
  have iσ : Integrable (fun x => ∑ k, σ k x ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun k _ => (hσm k).integrable_sq
  have iD : Integrable (fun x => ‖D x‖ ^ 2) (frameVolume e) := hD.norm.integrable_sq
  have iψ : Integrable (fun x => ‖ψ x‖ ^ 4) (frameVolume e) :=
    (integrable_finsetSum Finset.univ fun k _ => (hβ k).integrable_sq).congr (ae_of_all _ hψ4)
  have iV : Integrable (fun x => ∑ i, ‖V i x‖ ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun i _ => (hV i).norm.integrable_sq
  have hpt : ∀ᵐ x ∂frameVolume e,
      8 * (∑ i, ‖V i x‖ ^ 2) + ‖ψ x‖ ^ 4 ≤
        -16 * weitzenbockDensity he u x (c.1 x) + (128 * (3 * K + 14 * K ^ 2) ^ 2
          + 32 * (∑ k, σ k x ^ 2) + 16 * ‖D x‖ ^ 2) := by
    filter_upwards [hσ 0, hσ 1, hσ 2] with x h0 h1 h2
    have hx : ∀ k, σ k x = F k x + (1 / 4) * β k x := Fin.forall_fin_succ.2
      ⟨h0, Fin.forall_fin_succ.2 ⟨h1, Fin.forall_fin_succ.2 ⟨h2, fun k => k.elim0⟩⟩⟩
    have hR : ∀ k, -⟪ψ x, spinorRemainder he u k x (ψ x, fun i => V i x)⟫ ≤
        K * ‖ψ x‖ * (‖ψ x‖ + ∑ i, ‖V i x‖) := fun k => by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [mul_comm K, mul_assoc]
      refine mul_le_mul_of_nonneg_left (((spinorRemainder he u k x).le_opNorm _).trans
        (mul_le_mul (hK k x) ?_ (norm_nonneg _) hK0)) (norm_nonneg _)
      refine norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
          norm_nonneg _),
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      exact (Finset.single_le_sum (fun i _ => norm_nonneg (V i x)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    have habs : ∀ k, σ k x * β k x ≤ |σ k x * β k x| := fun k => le_abs_self _
    have key := weitzenbock_pointwise_le (V := fun i => ‖V i x‖) (η := fun k => σ k x)
      (β := fun k => β k x) (p := ‖ψ x‖) (K := K) (hψ4 x)
    have hFk : ∀ k, F k x = σ k x - (1 / 4) * β k x := fun k => by rw [hx k]; ring
    have hw : weitzenbockDensity he u x (c.1 x) = ‖D x‖ ^ 2 - (∑ i, ‖V i x‖ ^ 2)
        + (1 / 2) * (∑ k, (σ k x - (1 / 4) * β k x) * β k x)
        - ∑ k, ⟪ψ x, spinorRemainder he u k x (ψ x, fun i => V i x)⟫ := by
      simp only [← hFk]
      rfl
    rw [hw]
    have h4 := hψ4 x
    have hR0 := hR 0; have hR1 := hR 1; have hR2 := hR 2
    have ha0 := habs 0; have ha1 := habs 1; have ha2 := habs 2
    simp only [Fin.sum_univ_three] at key h4 hR0 hR1 hR2 ⊢
    linarith
  have i2 : Integrable (fun x => 128 * (3 * K + 14 * K ^ 2) ^ 2 + 32 * (∑ k, σ k x ^ 2)
      + 16 * ‖D x‖ ^ 2) (frameVolume e) :=
    ((integrable_const _).add (iσ.const_mul 32)).add (iD.const_mul 16)
  have hle := integral_mono_ae ((iV.const_mul 8).add iψ) ((hwi.const_mul (-16)).add i2) hpt
  rw [integral_add' (hwi.const_mul (-16)) i2, integral_const_mul, hw0, mul_zero, zero_add,
    integral_add ((integrable_const _).fun_add (iσ.const_mul 32)) (iD.const_mul 16),
    integral_add (integrable_const _) (iσ.const_mul 32), integral_const, integral_const_mul,
    integral_const_mul, smul_eq_mul, mul_comm ((frameVolume e).real univ)] at hle
  refine ⟨hle, ?_⟩
  have hpt2 : ∀ᵐ x ∂frameVolume e, ∑ k, F k x ^ 2 ≤
      (1 / 8) * (8 * (∑ i, ‖V i x‖ ^ 2) + ‖ψ x‖ ^ 4) + 2 * ∑ k, σ k x ^ 2 := by
    filter_upwards [hσ 0, hσ 1, hσ 2] with x h0 h1 h2
    have hV0 : 0 ≤ ∑ i, ‖V i x‖ ^ 2 := by positivity
    have h4 := hψ4 x
    simp only [F, β, ψ, Fin.sum_univ_three] at h0 h1 h2 h4 hV0 ⊢
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (0 + 1) (0 + 2)
        + cliffordCLM 0 (c.1 x).1.1 ((c.1 x).1.1 * imQ (direction he u x)) / 2),
      sq_nonneg (curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (1 + 1) (1 + 2)
        + cliffordCLM 1 (c.1 x).1.1 ((c.1 x).1.1 * imQ (direction he u x)) / 2),
      sq_nonneg (curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (2 + 1) (2 + 2)
        + cliffordCLM 2 (c.1 x).1.1 ((c.1 x).1.1 * imQ (direction he u x)) / 2)]
  have iF : Integrable (fun x => ∑ k, F k x ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun k _ => (hF _ _).integrable_sq
  have iA : Integrable (fun x => 8 * (∑ i, ‖V i x‖ ^ 2) + ‖ψ x‖ ^ 4) (frameVolume e) :=
    (iV.const_mul 8).add iψ
  have hle2 := integral_mono_ae iF ((iA.const_mul (1 / 8)).add (iσ.const_mul 2)) hpt2
  rw [integral_add' (iA.const_mul (1 / 8)) (iσ.const_mul 2), integral_const_mul,
    integral_const_mul] at hle2
  have hA : ∫ x, (8 * (∑ i, ‖V i x‖ ^ 2) + ‖ψ x‖ ^ 4) ∂frameVolume e ≤ _ := hle
  linarith

/-- **The a priori bound.**  The spinor of a monopole is bounded in `L⁴`, its covariant
derivative and the curvature in `L²`, by the `L²` norm of the perturbation. -/
theorem IsMonopole.integral_le (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ k x, ‖spinorRemainder he u k x‖ ≤ K)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration he} (hc : IsMonopole he u η c) :
    ∫ x, (8 * ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
        (fun j => ((c.1 x).2 j).1) i‖ ^ 2 + ‖(c.1 x).1.1‖ ^ 4) ∂frameVolume e ≤
      128 * (3 * K + 14 * K ^ 2) ^ 2 * (frameVolume e).real univ
        + 32 * ∫ x, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e ∧
    ∫ x, ∑ k : Fin 3, curvature he u x (c.1 x).1.2
        (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2 ∂frameVolume e ≤
      16 * (3 * K + 14 * K ^ 2) ^ 2 * (frameVolume e).real univ
        + 6 * ∫ x, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e := by
  have h := integral_le_of_configuration hE hdir hn hK0 hK c
    (σ := fun k x => -η x ![e (k + 1) x, e (k + 2) x]) fun k => by
      filter_upwards [hc] with x hx
      have h := congrFun (congrArg Prod.snd hx) k
      simp only [seibergWittenAt, Prod.snd_zero, Pi.zero_apply,
        im_quadratic_eq_cliffordCLM] at h
      linarith
  have hD : ∫ x, ‖dirac he u x (c.1 x).1.2 (c.1 x).1.1
      (fun j => ((c.1 x).2 j).1)‖ ^ 2 ∂frameVolume e = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hc] with x hx
    have h : dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun j => ((c.1 x).2 j).1) = 0 :=
      congrArg Prod.fst hx
    simp [h]
  simpa only [hD, neg_sq, mul_zero, add_zero] using h

end SeibergWitten
