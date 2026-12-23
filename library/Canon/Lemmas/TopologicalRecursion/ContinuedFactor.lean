/-
The branch of the non-perturbative root is unique up to one sign.
-/
import Canon.Analysis.Complex.TopologicalRecursion.ContinuedFactor
import Canon.Lemmas.TopologicalRecursion.ExplicitRoot
import Canon.Lemmas.TopologicalRecursion.RootExponential

/-!
# The sign of the non-perturbative root

The root of the kernel of Borot and Eynard is determined by its square up to a sign for every `ħ`.
Continued along the path from the base point it is determined up to one sign for all `ħ`.

## Main result

* `TopologicalRecursion.exists_forall_existsUnique_isContinuedFactor`: one of the two roots is
  continued from the base point.
-/

noncomputable section

open Filter Set RiemannSurface FurtherTheory
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

/-- A continuous function without zeros on the unit interval has a continuous square root. -/
theorem exists_continuousOn_sq_eq {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f s ≠ 0) (h0 : f 0 = 1) :
    ∃ ρ : ℝ → ℂ, ContinuousOn ρ (Icc 0 1) ∧ ρ 0 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ρ s ^ 2 = f s := by
  let F : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨f s, h s s.2⟩, (continuousOn_iff_continuous_restrict.1 hf).subtype_mk _⟩
  have hF : F 0 = ⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ :=
    Subtype.ext (h0.trans Complex.exp_zero.symm)
  let L := Complex.isCoveringMap_exp.liftPath F 0 hF
  have hL (s : unitInterval) : Complex.exp (L s) = f s :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts F 0 hF) s)
  have hL0 : L 0 = 0 := Complex.isCoveringMap_exp.liftPath_zero F 0 hF
  refine ⟨fun s => Complex.exp (L (projIcc 0 1 zero_le_one s) / 2), ?_, ?_, fun s hs => ?_⟩
  · exact (Complex.continuous_exp.comp
      ((L.continuous.comp continuous_projIcc).div_const 2)).continuousOn
  · change Complex.exp (L (projIcc 0 1 zero_le_one 0) / 2) = 1
    rw [projIcc_left]
    exact (congrArg (fun z => Complex.exp (z / 2)) hL0).trans (by simp)
  · change Complex.exp (L (projIcc 0 1 zero_le_one s) / 2) ^ 2 = f s
    rw [← Complex.exp_nat_mul, projIcc_of_mem zero_le_one hs]
    exact (congrArg Complex.exp (by push_cast; ring)).trans (hL ⟨s, hs⟩)

/-- One of the two signs carries a root to the other. -/
theorem existsUnique_units_mul_eq {r w : ℂ} (hr : r ≠ 0) (h : r ^ 2 = w ^ 2) :
    ∃! ε : ℤˣ, ((ε : ℤ) : ℂ) * r = w := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ((ε : ℤ) : ℂ) * r = w := by
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.1 h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  refine ⟨ε, hε, fun ε' h' => Units.ext ?_⟩
  have h1 : ((ε' : ℤ) : ℂ) = (ε : ℤ) := mul_right_cancel₀ hr (h'.trans hε.symm)
  exact_mod_cast h1

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : X → X} {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ}
  {μ ν : Fin g → ℂ} {γ : ℝ → X} {v z : ℝ → ℂ} {ħ r : ℂ} {T : PowerSeries ℂ}

/-- The square of the number in front of the series: the factor from the prime forms does not depend
on `ħ`. -/
theorem tendsto_primeFactor_of_isRamifiedRoot (h0 : γ 0 ∈ S.ramification)
    (H : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) {ζ a : Fin g → ℂ}
    (hζ : ζ = thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
      (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ)
    (ha : a = fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ))
    (hϑa : thetaWithCharacteristic τ μ ν (ζ + a) ≠ 0) :
    r ≠ 0 ∧ thetaWithCharacteristic τ μ ν ζ ≠ 0 ∧
      Tendsto (fun s => z s * primeFactor S ![cut s γ, σ ∘ cut s γ]) (𝓝[>] 0)
        (𝓝 (r ^ 2 * thetaWithCharacteristic τ μ ν ζ /
          (Complex.exp (2 * (∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t) / ħ) *
            thetaWithCharacteristic τ μ ν (ζ + a)))) := by
  obtain ⟨h, hv, K, hγ, h1, hz, hz2, -, hK, hr, hrT, -⟩ := H
  obtain ⟨hlim, -⟩ := hK h0
  have hγ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := hγ.of_le (by simp)
  have hK1 : r ^ 2 = K.1 := congrArg Prod.fst hrT
  rw [← hK1] at hlim
  have hkernel (s : ℝ) : (nonperturbativeKernel S (γ := ![cut s γ, σ ∘ cut s γ])
      (v := ![cut s v, -cut s v]) h (Fin.forall_fin_two.2
        ⟨isLogBranch_cut hv s, (isLogBranch_cut hv s).neg hσ⟩) μ ν ħ).1 =
      Complex.exp (((∫ t in (0 : ℝ)..1, cut s v t * formAlong S.du (cut s γ) t) +
        ∫ t in (0 : ℝ)..1, (-cut s v) t * formAlong S.du (σ ∘ cut s γ) t) / ħ) *
        thetaWithCharacteristic τ μ ν
          (ζ + fun i => integralAlong (η i) (cut s γ) + integralAlong (η i) (σ ∘ cut s γ)) *
          primeFactor S ![cut s γ, σ ∘ cut s γ] / thetaWithCharacteristic τ μ ν ζ := by
    rw [nonperturbativeKernel_eq S μ ν ħ h _ hη, hζ]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hϑ0 : thetaWithCharacteristic τ μ ν ζ ≠ 0 := fun h2 => pow_ne_zero 2 hr
    (tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0 : ℂ))).congr fun s => by
      rw [hkernel s, h2, div_zero, mul_zero]))
  have hnum := tendsto_exp_mul_theta (τ := τ) (μ := μ) (ν := ν) (ħ := ħ) S hη hσ hv hγ
    (intervalIntegrable_formAlong_du_of_sq hγ1 h0 hz hz2) ζ
  rw [integral_mul_formAlong_involution hσ hγ1, ← two_mul, ← ha] at hnum
  have hL := mul_ne_zero (Complex.exp_ne_zero
    (2 * (∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t) / ħ)) hϑa
  refine ⟨hr, hϑ0, ((hlim.mul_const _).div hnum hL).congr' ?_⟩
  filter_upwards [hnum.eventually_ne hL] with s hs
  rw [Pi.div_apply, hkernel s, div_eq_iff hs, mul_assoc, div_mul_cancel₀ _ hϑ0]
  ring

/-- **The root is determined up to one sign for all `ħ`.**  Let the path `γ` lead from a
ramification point to `p`.  There is a number `E` such that for every `ħ` exactly one of the two roots `r` and
`-r` is continued from the ramification point with the factor `E`, if the theta function does not
vanish on the way. -/
theorem exists_forall_existsUnique_isContinuedFactor (h0 : γ 0 ∈ S.ramification) :
    ∃ E : ℂ, ∀ (ħ r : ℂ) (T : PowerSeries ℂ), IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T →
      (∀ s ∈ Icc (0 : ℝ) 1, thetaWithCharacteristic τ μ ν
        (thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
          (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ + fun i =>
            (∫ t in (0 : ℝ)..s, formAlong (η i) γ t) +
              ∫ t in (0 : ℝ)..s, formAlong (η i) (σ ∘ γ) t) ≠ 0) →
      ∃! ε : ℤˣ, IsContinuedFactor S η τ σ vA vB μ ν γ v E ħ ((ε : ℤ) * r) := by
  by_cases hE : ∃ L, Tendsto (fun s => z s * primeFactor S ![cut s γ, σ ∘ cut s γ]) (𝓝[>] 0) (𝓝 L)
  swap
  · exact ⟨0, fun ħ r T H hϑ => (hE ⟨_, (tendsto_primeFactor_of_isRamifiedRoot h0 H rfl rfl
      (hϑ 1 (right_mem_Icc.2 zero_le_one))).2.2⟩).elim⟩
  obtain ⟨L, hL⟩ := hE
  obtain ⟨E, rfl⟩ := IsAlgClosed.exists_pow_nat_eq L two_pos
  refine ⟨E, fun ħ r T H hϑ => ?_⟩
  obtain ⟨hr, hϑ0, hlim⟩ := tendsto_primeFactor_of_isRamifiedRoot h0 H rfl rfl
    (hϑ 1 (right_mem_Icc.2 zero_le_one))
  have hγ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := by
    obtain ⟨_, _, _, hγ, _⟩ := id H
    exact hγ.of_le (by simp)
  have hσγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ γ) :=
    ((Supplements.RamifiedRoot.contMDiff_real hσ.contMDiff).of_le le_top).comp hγ1
  set ζ := thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
    (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ with hζ
  set a : ℝ → Fin g → ℂ := fun s i => (∫ t in (0 : ℝ)..s, formAlong (η i) γ t) +
    ∫ t in (0 : ℝ)..s, formAlong (η i) (σ ∘ γ) t with ha
  set ϑ := thetaWithCharacteristic τ μ ν
  set J := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
  have hprim {δ : ℝ → X} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (i : Fin g) :
      Continuous fun s => ∫ t in (0 : ℝ)..s, formAlong (η i) δ t := by
    have h1 : Continuous (formAlong (η i) δ) := continuousOn_univ.1
      (Supplements.RamifiedRoot.continuousOn_formAlong hδ fun t _ => hη.holomorphic i _)
    exact intervalIntegral.continuous_primitive (fun a b => h1.intervalIntegrable a b) 0
  have hac : Continuous a := continuous_pi fun i => (hprim hγ1 i).add (hprim hσγ i)
  have hϑc : Continuous ϑ := (Checks.RiemannTheta.differentiable_thetaWithCharacteristic
    (Marking.isSymm_and_posDef hη).2 μ ν).continuous
  have ha0 : a 0 = 0 := funext fun i => by simp [ha]
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ϑ (ζ + a s) / ϑ ζ ≠ 0 := fun s hs => div_ne_zero (hϑ s hs) hϑ0
  obtain ⟨ρ, hρ, hρ0, hρ2⟩ := exists_continuousOn_sq_eq (f := fun s => ϑ (ζ + a s) / ϑ ζ)
    ((hϑc.comp (continuous_const.add hac)).div_const _).continuousOn hne
    (by simp only [ha0, add_zero, div_self hϑ0])
  replace hρ2 : ∀ s ∈ Icc (0 : ℝ) 1, ρ s ^ 2 = ϑ (ζ + a s) / ϑ ζ := hρ2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsq : r ^ 2 = (Complex.exp (J / ħ) * E * ρ 1) ^ 2 := by
    have h2 : E ^ 2 = r ^ 2 * ϑ ζ / (Complex.exp (2 * J / ħ) * ϑ (ζ + a 1)) :=
      (tendsto_nhds_unique hL hlim :)
    have h3 : Complex.exp (J / ħ) ^ 2 = Complex.exp (2 * J / ħ) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h4 {R e p q : ℂ} (he : e ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
        R = e * (R * q / (e * p)) * (p / q) := by field_simp
    rw [mul_pow, mul_pow, hρ2 1 h1, h2, h3]
    exact h4 (Complex.exp_ne_zero _) (hϑ 1 h1) hϑ0
  have key {q : ℂ} : IsContinuedFactor S η τ σ vA vB μ ν γ v E ħ q ↔
      q = Complex.exp (J / ħ) * E * ρ 1 := by
    refine ⟨fun ⟨ρ', h2, h3, h4, h5⟩ => h5.trans ?_, fun h => ⟨ρ, hρ, hρ0, hρ2, h⟩⟩
    have h6 : EqOn ρ' ρ (Icc 0 1) := isPreconnected_Icc.eq_of_sq_eq h2 hρ
      (fun s hs => (h4 s hs).trans (hρ2 s hs).symm)
      (fun {s} hs h7 => hne s hs ((hρ2 s hs).symm.trans (by simp [h7])))
      (left_mem_Icc.2 zero_le_one) (h3.trans hρ0.symm)
    exact congrArg (fun w => Complex.exp (J / ħ) * E * w) (h6 h1)
  simp only [key]
  exact existsUnique_units_mul_eq hr hsq

end TopologicalRecursion

end
