/-
The non-perturbative kernels for any rule of integration.
-/
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Integrable
import Canon.Lemmas.TopologicalRecursion.ExplicitRoot

/-!
# The kernels for any rule of integration

The integrals of the forms `ω^h_n` from a ramification point diverge, and their values depend on how
they are fixed.  The kernels are written here with a rule for these integrals.

## Main definitions

* `TopologicalRecursion.seriesWith`: the exponential of the series of all integrals of the forms.
* `TopologicalRecursion.kernelWith`: the kernel `ψ^[n|n]`.

## Main results

* `TopologicalRecursion.kernelWith_iteratedIntegral`: with the ordinary integrals it is
  `nonperturbativeKernel`.
* `TopologicalRecursion.isRamifiedRoot_iff_kernelWith`: with a ramification point as base point, the
  root is that of the kernel for finite parts.
-/

noncomputable section

open Filter Set RiemannSurface FurtherTheory PowerSeries
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B)

/-- The exponential of the series `∑ X^(2h-2+n) / n! ∫_c ⋯ ∫_c ω^h_n` of `chainSeries`, with the
integrals that `I` takes. -/
def seriesWith (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (γ : ι → ℝ → X) : PowerSeries ℂ :=
  (exp ℂ).subst (mk fun χ => if χ = 0 then 0 else
    ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
      ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
        I (χ + 2 - 2 * h) (γ ∘ e) (S.form h (χ + 2 - 2 * h)))

/-- The kernel `ψ^[n|n](p₁, o₁; …; pₙ, oₙ)` at `ħ`, where `I` takes the integrals of the forms
`ω^h_n` and the number `E` stands for the factor made of prime forms.  It is
`E exp (ħ⁻¹ ∫ v du) {exp (∑ (-ħ)^(2h-2+n) / n! ∫ ⋯ ∫ ω^h_n)} ϑ(ζ + a) / {…} ϑ(ζ)`, integrated
over the paths `γ k` from `o_k` to `p_k` and over the cycles `B`, as a pair of a number and a
series.  With the ordinary integrals it is `nonperturbativeKernel`:
`TopologicalRecursion.kernelWith_iteratedIntegral`. -/
def kernelWith (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) (E : ℂ)
    (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ) (ħ : ℂ) {N : ℕ} (γ : Fin N → ℝ → X)
    (v : Fin N → ℝ → ℂ) : ℂ × PowerSeries ℂ :=
  let τ := periodMatrix A B (normalisedForm S)
  let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
  let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
  let a : Fin g → ℂ := fun i => ∑ k, integralAlong (normalisedForm S i) (γ k)
  (Complex.exp ((∑ k, action (γ k) (v k)) / ħ) * E *
      (thetaWithCharacteristic τ μ ν (ζ + a) / thetaWithCharacteristic τ μ ν ζ),
    thetaMean τ μ ν (ζ + a) (fun p => seriesWith S I (Sum.elim (fun _ => 1) p) (Sum.elim γ B)) *
      (thetaMean τ μ ν ζ fun p => seriesWith S I p B)⁻¹)

variable {S} {vA vB : Fin g → ℝ → ℂ}

/-- With the ordinary integrals this kernel is `nonperturbativeKernel`. -/
theorem kernelWith_iteratedIntegral {N : ℕ} {γ : Fin N → ℝ → X} {v : Fin N → ℝ → ℂ}
    (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    (hv : ∀ k, IsLogBranch ℓ (γ k) (v k)) (μ ν : Fin g → ℂ) (ħ : ℂ) :
    kernelWith S iteratedIntegral (primeFactor S γ) vA vB μ ν ħ γ v =
      nonperturbativeKernel S h hv μ ν ħ := by
  obtain ⟨η, τ, hη⟩ := Marking.exists_isPeriodData S.isMarking
  rw [nonperturbativeKernel_eq S μ ν ħ h hv hη]
  simp only [kernelWith, normalisedForm_eq S hη, Marking.periodMatrix_eq hη]
  rfl

/-- Only the integrals of the forms `ω^h_n` over the paths and the cycles `B` matter. -/
theorem kernelWith_congr {I J : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ} {N : ℕ}
    {γ : Fin N → ℝ → X} (hIJ : ∀ h n, 2 < 2 * h + n → ∀ e : Fin n → Fin N ⊕ Fin g,
      I n (Sum.elim γ B ∘ e) (S.form h n) = J n (Sum.elim γ B ∘ e) (S.form h n))
    (E : ℂ) (μ ν : Fin g → ℂ) (ħ : ℂ) (v : Fin N → ℝ → ℂ) :
    kernelWith S I E vA vB μ ν ħ γ v = kernelWith S J E vA vB μ ν ħ γ v := by
  have h1 {ι : Type} [Fintype ι] (w : ι → ℂ) (f : ι → Fin N ⊕ Fin g) :
      seriesWith S I w (Sum.elim γ B ∘ f) = seriesWith S J w (Sum.elim γ B ∘ f) := by
    rw [seriesWith, seriesWith]
    congr 3
    funext χ
    split_ifs with hχ
    · rfl
    · exact Finset.sum_congr rfl fun h _ => congrArg _ (Finset.sum_congr rfl fun e _ =>
        congrArg _ (hIJ h _ (by omega) (f ∘ e)))
  have h2 (p : Fin g → ℂ) : seriesWith S I p B = seriesWith S J p B := h1 p Sum.inr
  have h3 (w : Fin N ⊕ Fin g → ℂ) :
      seriesWith S I w (Sum.elim γ B) = seriesWith S J w (Sum.elim γ B) := h1 w id
  simp only [kernelWith, h2, h3]

variable {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {σ : X → X} {μ ν : Fin g → ℂ}
  {γ : ℝ → X} {v z : ℝ → ℂ} {ħ r : ℂ} {T : PowerSeries ℂ}

/-- **The root with its base point at a ramification point** `o` is the square root of the kernel
`ψ^[2|2](p, o; σ p, σ o)` with the finite parts of the integrals. -/
theorem isRamifiedRoot_iff_kernelWith {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ}
    (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) (hv : IsLogBranch ℓ γ v)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hB : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, B i s ∉ S.ramification) (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ↔ r ≠ 0 ∧ constantCoeff T = 1 ∧
      ∃ E, Tendsto (fun s => z s * primeFactor S ![cut s γ, σ ∘ cut s γ]) (𝓝[>] 0) (𝓝 E) ∧
        (r, T) ^ 2 =
          kernelWith S (iteratedFinitePart z) E vA vB μ ν ħ ![γ, σ ∘ γ] ![v, -v] := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S.ramification ↔ s = 0 := fun s hs =>
    ⟨fun h => by_contra fun h2 => h1 s ⟨hs.1.lt_of_ne' h2, hs.2⟩ h, fun h => h ▸ h0⟩
  have hγ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := hγ.of_le (by simp)
  have hz0 := (Supplements.RamifiedRoot.exists_hasFinitePart_of_mem_ramification hσ
    hγ1 h0 h1 hB hz hz2).1
  have hden (p : Fin g → ℂ) : seriesWith S (iteratedFinitePart z) p B = chainSeries S p B :=
    Supplements.RamifiedRoot.finitePartSeries_eq_chainSeries S hz0 p
      (fun i => (S.isMarking.contMDiff i).2) hB
  have key := Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff (S := S) (hη := hη) (hσ := hσ)
    (vA := vA) (vB := vB) (μ := μ) (ν := ν) (γ := γ) (v := v) (z := z) (ħ := ħ) (r := r) (T := T)
  rw [and_iff_left h0] at key
  rw [key]
  set ζ := thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
    (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ with hζ
  set a : Fin g → ℂ := fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ) with ha
  set ϑ := thetaWithCharacteristic τ μ ν with hϑ
  set L := Complex.exp (((∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t) +
    ∫ t in (0 : ℝ)..1, (-v) t * formAlong S.du (σ ∘ γ) t) / ħ) with hL
  have hK (E : ℂ) : kernelWith S (iteratedFinitePart z) E vA vB μ ν ħ ![γ, σ ∘ γ] ![v, -v] =
      (L * E * (ϑ (ζ + a) / ϑ ζ), IsRamifiedRoot.thetaQuotient τ μ ν ζ a
        (fun p => finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B))
        (fun p => chainSeries S p B)) := by
    simp only [kernelWith, normalisedForm_eq S hη, Marking.periodMatrix_eq hη, hden,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  have hkernel (s : ℝ) : (nonperturbativeKernel S (γ := ![cut s γ, σ ∘ cut s γ])
        (v := ![cut s v, -cut s v]) h (Fin.forall_fin_two.2
          ⟨isLogBranch_cut hv s, (isLogBranch_cut hv s).neg hσ⟩) μ ν ħ).1 =
      Complex.exp (((∫ t in (0 : ℝ)..1, cut s v t * formAlong S.du (cut s γ) t) +
        ∫ t in (0 : ℝ)..1, (-cut s v) t * formAlong S.du (σ ∘ cut s γ) t) / ħ) *
          ϑ (ζ + fun i => integralAlong (η i) (cut s γ) + integralAlong (η i) (σ ∘ cut s γ)) *
            primeFactor S ![cut s γ, σ ∘ cut s γ] / ϑ ζ := by
    rw [nonperturbativeKernel_eq S μ ν ħ h _ hη]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnum := tendsto_exp_mul_theta (μ := μ) (ν := ν) (ħ := ħ) S hη hσ hv hγ
    (intervalIntegrable_formAlong_du_of_sq hγ1 h0 hz hz2) ζ
  rw [← hL, ← ha, ← hϑ] at hnum
  constructor
  · rintro ⟨_, _, -, -, -, -, hr, h5, h6, h7⟩
    obtain ⟨hϑa, hϑ0⟩ := (exists_sq_eq_thetaMean_iff
      (fun _ => constantCoeff_finitePartSeries S z _ _)
        fun _ => constantCoeff_chainSeries S _ _).1 ⟨T, h6, h7⟩
    rw [← hϑ] at hϑa hϑ0
    have hL1 : L ≠ 0 := Complex.exp_ne_zero _
    have hL0 : L * ϑ (ζ + a) ≠ 0 := mul_ne_zero hL1 hϑa
    refine ⟨hr, h7, r ^ 2 * ϑ ζ / (L * ϑ (ζ + a)), ?_, ?_⟩
    · refine ((h5.mul_const (ϑ ζ)).div hnum hL0).congr' ?_
      filter_upwards [hnum.eventually_ne hL0] with s hs
      rw [Pi.div_apply, hkernel s, div_eq_iff hs, mul_assoc, div_mul_cancel₀ _ hϑ0]
      ring
    · rw [hK]
      refine Prod.ext ?_ h6
      simp only [Prod.pow_mk]
      field_simp
  · rintro ⟨hr, h7, E, hE, h8⟩
    rw [hK, Prod.pow_mk, Prod.mk.injEq] at h8
    refine ⟨h, hv, hγ, hmem, hz, hz2, hr, ?_, h8.2, h7⟩
    rw [h8.1]
    refine (((hE.mul hnum).div_const (ϑ ζ)).congr fun s => ?_).trans ?_
    · rw [hkernel s]
      ring
    · exact le_of_eq (congrArg 𝓝 (by ring))

end TopologicalRecursion

end
