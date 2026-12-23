/-
Normal form, under conjugation, of representations near a diagonal one.
-/
import Canon.Lemmas.SU2Rep.RepSpaceTopology
import Canon.Lemmas.SU2Rep.SU2
import Canon.Lemmas.Walker.Perturbation.Velocity

/-!
# Normal form near a diagonal representation

Representations that tend to a diagonal one can be conjugated, along a subsequence, such that they
still tend to it, that a given group element with a limit that is not central has a diagonal value,
and that the upper right entry of the value of another one is a non-negative real number.

## Main results

* `ComparisonTheorems.Walker.exists_conj_normalised`
-/

open Matrix Topology Filter Set SU2Rep
open scoped ComplexConjugate

namespace ComparisonTheorems.Walker

attribute [local instance] homTopology

variable {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]

/-- If a diagonal matrix of `SU(2)` that is not central stays diagonal under conjugation by `k`,
then so do all diagonal matrices under conjugation by the inverse of `k`. -/
theorem inv_mul_mul_apply_eq_zero {k D D' : specialUnitaryGroup (Fin 2) ℂ} (hD : D.1 0 1 = 0)
    (hDc : (D.1 0 0).im ≠ 0) (hk : (k * D * k⁻¹).1 0 1 = 0) (hD' : D'.1 0 1 = 0) :
    (k⁻¹ * D' * k).1 0 1 = 0 := by
  obtain ⟨k11, k10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff k.1).1 k.2
  obtain ⟨d11, d10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff D.1).1 D.2
  obtain ⟨e11, e10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff D'.1).1 D'.2
  have h1 : k.1 0 0 * k.1 0 1 * (D.1 0 0 - conj (D.1 0 0)) = 0 := by
    have h := hk
    simp only [Submonoid.coe_mul, coe_inv_su2, star_eq_conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_two, conjTranspose_apply, k11, k10, d11, d10, hD, map_zero, neg_zero, mul_zero,
      add_zero, zero_add, map_neg, RCLike.star_def, Complex.conj_conj] at h
    linear_combination -h
  have h2 : D.1 0 0 - conj (D.1 0 0) ≠ 0 := fun h => hDc (by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith)
  simp only [Submonoid.coe_mul, coe_inv_su2, star_eq_conjTranspose, Matrix.mul_apply,
    Fin.sum_univ_two, conjTranspose_apply, k11, k10, e11, e10, hD', map_zero, neg_zero, mul_zero,
    add_zero, zero_add, RCLike.star_def]
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2) with h | h
  · rw [h]
    simp
  · rw [h]
    simp

/-- Some conjugation by a diagonal matrix makes the upper right entry real and non-negative. -/
theorem exists_torusSU2_conj_apply (A : specialUnitaryGroup (Fin 2) ℂ) : ∃ z : Circle, ∃ r : ℝ,
    0 ≤ r ∧ (Gauge.torusSU2 z * A * (Gauge.torusSU2 z)⁻¹).1 0 1 = r := by
  refine ⟨Circle.exp (-(A.1 0 1).arg / 2), ‖A.1 0 1‖, norm_nonneg _, ?_⟩
  have h1 := abelianRep_mul_mul_inv_apply (MonoidHom.id Circle)
    (Circle.exp (-(A.1 0 1).arg / 2)) A.1
  refine Eq.trans h1 ?_
  have h2 : ((MonoidHom.id Circle (Circle.exp (-(A.1 0 1).arg / 2)) : Circle) : ℂ) ^ 2 =
      Complex.exp (-((A.1 0 1).arg * Complex.I)) := by
    rw [MonoidHom.id_apply, Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc _ = Complex.exp (-((A.1 0 1).arg * Complex.I)) *
        (‖A.1 0 1‖ * Complex.exp ((A.1 0 1).arg * Complex.I)) := by
        rw [h2, Complex.norm_mul_exp_arg_mul_I]
    _ = ‖A.1 0 1‖ := by
        rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Diagonal representations are fixed by conjugation with diagonal matrices. -/
theorem conj_torusSU2_eq {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ∀ γ, (ρ γ).1 0 1 = 0)
    (z : Circle) : SU2Rep.conj (Gauge.torusSU2 z) ρ = ρ := by
  refine MonoidHom.ext fun γ => Subtype.ext ?_
  have h1 : (ρ γ).1.IsDiag := by
    obtain ⟨-, h, -⟩ := (mem_specialUnitaryGroup_fin_two_iff (ρ γ).1).1 (ρ γ).2
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all
  have h2 := Gauge.conj_diagonal (Gauge.torusSU2 z) (Gauge.isDiag_torusSU2 z) ((ρ γ).1.diag)
  rw [h1.diagonal_diag] at h2
  exact h2

/-- **Normal form near a diagonal representation.**  Let `σ n` and `τ n` tend to the diagonal
representations `σ₀` and `τ₀`, let `Q` be a continuous map of representations that commutes with
conjugation, and let `Q σ₀ α` be diagonal and not central.  Along a subsequence `σ n` and `τ n` are
conjugate to representations that still tend to `σ₀` and `τ₀`, such that the value of `Q` at `α`
becomes diagonal and the upper right entry of the value at `γ` real and non-negative. -/
theorem exists_conj_normalised
    {Q : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hQ : Continuous Q) (hQc : ∀ k σ, Q (SU2Rep.conj k σ) = SU2Rep.conj k (Q σ))
    {σ : ℕ → G₁ →* specialUnitaryGroup (Fin 2) ℂ} {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ}
    {τ : ℕ → G₂ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : Tendsto σ atTop (𝓝 σ₀)) (hτ : Tendsto τ atTop (𝓝 τ₀)) (hσ₀ : ∀ a, (σ₀ a).1 0 1 = 0)
    (hτ₀ : ∀ b, (τ₀ b).1 0 1 = 0) {α : Γ} (hα : (Q σ₀ α).1 0 1 = 0)
    (hαc : ((Q σ₀ α).1 0 0).im ≠ 0) (γ : Γ) :
    ∃ (φ : ℕ → ℕ) (k : ℕ → specialUnitaryGroup (Fin 2) ℂ), StrictMono φ ∧
      Tendsto (fun n => SU2Rep.conj (k n) (σ (φ n))) atTop (𝓝 σ₀) ∧
      Tendsto (fun n => SU2Rep.conj (k n) (τ (φ n))) atTop (𝓝 τ₀) ∧
      ∀ n, (Q (SU2Rep.conj (k n) (σ (φ n))) α).1 0 1 = 0 ∧
        ∃ r : ℝ, 0 ≤ r ∧ (Q (SU2Rep.conj (k n) (σ (φ n))) γ).1 0 1 = r := by
  have := compactSpace_su2
  have := secondCountableTopology_su2
  have hconj₁ : Continuous fun p : specialUnitaryGroup (Fin 2) ℂ ×
      (G₁ →* specialUnitaryGroup (Fin 2) ℂ) => SU2Rep.conj p.1 p.2 :=
    continuous_conj isInducing_homTopology
  have hconj₂ : Continuous fun p : specialUnitaryGroup (Fin 2) ℂ ×
      (G₂ →* specialUnitaryGroup (Fin 2) ℂ) => SU2Rep.conj p.1 p.2 :=
    continuous_conj isInducing_homTopology
  have hent : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (ρ α).1 0 1 :=
    (continuous_subtype_val.comp (continuous_hom_apply α)).matrix_elem 0 1
  -- conjugate the values at `α` to diagonal matrices
  choose g hg using fun n => exists_conj_eq_su2Diag (Q (σ n) α)
  have hg0 : ∀ n, (g n * Q (σ n) α * (g n)⁻¹).1 0 1 = 0 := fun n => by
    rw [hg]
    simp [su2Diag, su2Mk]
  obtain ⟨k, -, φ, hφ, hk⟩ := (isCompact_univ :
    IsCompact (univ : Set (specialUnitaryGroup (Fin 2) ℂ))).tendsto_subseq (x := g)
      fun n => mem_univ _
  have hσφ := hσ.comp hφ.tendsto_atTop
  have hval : ∀ k σ β, Q (SU2Rep.conj k σ) β = k * Q σ β * k⁻¹ := fun k σ β =>
    DFunLike.congr_fun (hQc k σ) β
  have hk0 : (k * Q σ₀ α * k⁻¹).1 0 1 = 0 := by
    have h1 := (hconj₁.tendsto (k, σ₀)).comp (hk.prodMk_nhds hσφ)
    have h2 := (hent.tendsto _).comp ((hQ.tendsto _).comp h1)
    have h3 : ((fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (ρ α).1 0 1) ∘ Q ∘
        (fun p : specialUnitaryGroup (Fin 2) ℂ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) =>
          SU2Rep.conj p.1 p.2) ∘ fun n => ((g ∘ φ) n, (σ ∘ φ) n)) = fun _ => 0 := funext fun n => by
      simp only [Function.comp_apply, hval, hg0]
    rw [h3, hval] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  -- correct the conjugations, so that they tend to `1`
  let h : ℕ → specialUnitaryGroup (Fin 2) ℂ := fun n => k⁻¹ * g (φ n)
  have hh : Tendsto h atTop (𝓝 1) := by
    have h1 := hk.const_mul k⁻¹
    rwa [inv_mul_cancel] at h1
  have hh0 : ∀ n, (h n * Q (σ (φ n)) α * (h n)⁻¹).1 0 1 = 0 := fun n => by
    have h1 := inv_mul_mul_apply_eq_zero hα hαc hk0 (hg0 (φ n))
    have h2 : k⁻¹ * (g (φ n) * Q (σ (φ n)) α * (g (φ n))⁻¹) * k =
        h n * Q (σ (φ n)) α * (h n)⁻¹ := by
      simp only [h]
      group
    rwa [h2] at h1
  -- turn the upper right entry at `γ`
  choose z r hr hzr using fun n => exists_torusSU2_conj_apply (h n * Q (σ (φ n)) γ * (h n)⁻¹)
  obtain ⟨w, -, ψ, hψ, hw⟩ := (isCompact_univ : IsCompact (univ : Set Circle)).tendsto_subseq
    (x := z) fun n => mem_univ _
  have hT : Continuous Gauge.torusSU2 := continuous_induced_rng.2 (Continuous.matrix_diagonal
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_subtype_val
      · exact continuous_subtype_val.comp continuous_inv))
  have ht : Tendsto (fun n => Gauge.torusSU2 (z (ψ n)) * h (ψ n)) atTop (𝓝 (Gauge.torusSU2 w)) := by
    have h1 := ((hT.tendsto w).comp hw).mul (hh.comp hψ.tendsto_atTop)
    rwa [mul_one] at h1
  have hmul : ∀ n β, Q (SU2Rep.conj (Gauge.torusSU2 (z n) * h n) (σ (φ n))) β =
      Gauge.torusSU2 (z n) * (h n * Q (σ (φ n)) β * (h n)⁻¹) * (Gauge.torusSU2 (z n))⁻¹ :=
    fun n β => by
      rw [hval]
      group
  refine ⟨φ ∘ ψ, fun n => Gauge.torusSU2 (z (ψ n)) * h (ψ n), hφ.comp hψ, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
  · have h1 := (hconj₁.tendsto (Gauge.torusSU2 w, σ₀)).comp
      (ht.prodMk_nhds (hσφ.comp hψ.tendsto_atTop))
    rwa [conj_torusSU2_eq hσ₀] at h1
  · have h1 := (hconj₂.tendsto (Gauge.torusSU2 w, τ₀)).comp
      (ht.prodMk_nhds ((hτ.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop))
    rwa [conj_torusSU2_eq hτ₀] at h1
  · have h1 := hmul (ψ n) α
    have h2 := abelianRep_mul_mul_inv_apply (MonoidHom.id Circle) (z (ψ n))
      (h (ψ n) * Q (σ (φ (ψ n))) α * (h (ψ n))⁻¹).1
    rw [hh0, mul_zero] at h2
    exact (congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h1).trans h2
  · exact ⟨r (ψ n), hr _,
      (congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) (hmul (ψ n) γ)).trans (hzr _)⟩

end ComparisonTheorems.Walker
