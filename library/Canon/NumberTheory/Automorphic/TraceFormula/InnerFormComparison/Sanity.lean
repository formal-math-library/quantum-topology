import Canon.NumberTheory.Automorphic.TraceFormula.InnerFormComparison

noncomputable section

open MeasureTheory TraceFormula

namespace InnerFormComparisonSanity

/-- `Ĩ(f_G) = I(f)`. -/
theorem invariantFourierTransform_apply {H 𝓘 : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup 𝓘] [Module ℂ 𝓘] (fG : H →ₗ[ℂ] 𝓘) (hfG : Function.Surjective fG)
    (I : Module.Dual ℂ H) (hI : LinearMap.ker fG ≤ LinearMap.ker I) (f : H) :
    invariantFourierTransform fG hfG I hI (fG f) = I f := by
  have h : (fG.quotKerEquivOfSurjective hfG).symm (fG f) = Submodule.Quotient.mk f := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  show Submodule.liftQ _ I hI ((fG.quotKerEquivOfSurjective hfG).symm (fG f)) = I f
  rw [h, Submodule.liftQ_apply]

/-- The class transfer `Fin 2 ↪ Fin 3`, `i ↦ i`. -/
def classEmb : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective 2⟩

/-- `f ↦ f_G` is the identity on class functions `Fin 2 → ℂ`. -/
def orbId : (Fin 2 → ℂ) → Fin 2 → ℂ := id

/-- `f_G = (5, 7)`. -/
def f57 : Fin 2 → ℂ := ![5, 7]

/-- The projection `ℂ² → ℂ`, a model of `f ↦ f_{G*}`. -/
def fst2 : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ

theorem fst2_surj : Function.Surjective fst2 := fun z => ⟨(z, 0), rfl⟩

theorem ker_le_three : LinearMap.ker fst2 ≤ LinearMap.ker ((3 : ℂ) • fst2) := fun f hf =>
  LinearMap.mem_ker.2 (by rw [LinearMap.smul_apply, LinearMap.mem_ker.1 hf, smul_zero])

/-- `f ↦ f* = 2f`, `H(G) = ℂ → I(G*) = ℂ`. -/
def twoId : ℂ →ₗ[ℂ] ℂ := (2 : ℂ) • LinearMap.id

/-- `f_G(π) = f(π)` on `H(G) = ℂ^{Fin 2}`. -/
def evalChar : Fin 2 → (Fin 2 → ℂ) → ℂ := fun π f => f π

/-- `δ(τ, π) = c` if `τ = π`, `0` otherwise. -/
def kron (c : ℂ) : Fin 2 → Fin 2 → ℂ := fun τ π => if τ = π then c else 0

/-- `a^{G*}_disc = (2, 3)` on `Π_disc(G*) = Fin 2`. -/
def aS2 : Fin 2 → ℂ := ![2, 3]

/-- `δ_G(τ, π) = (i, 0)`, one `π`. -/
def δI : Fin 2 → Unit → ℂ := fun τ _ => ![Complex.I, 0] τ

/-- One Levi: `δ_M(τ, σ) = (1, 1)`. -/
def δPlus : Unit → Fin 2 → Unit → ℂ := fun _ τ _ => ![1, 1] τ

/-- One Levi: `δ_M(τ, σ) = (1, -1)`. -/
def δMinus : Unit → Fin 2 → Unit → ℂ := fun _ τ _ => ![1, -1] τ

/-- `Π^E_{t,disc}(M) = {0} ⊆ ℕ`. -/
def discZero : Unit → Set ℕ := fun _ => {0}

/-- `π^G_λ = π`. -/
def indId : ∀ _ : Unit, ℕ → Unit → ℕ := fun _ π _ => π

/-- The Dirac measure at `0` on `ℝ`. -/
def μ0 : Measure ℝ := Measure.dirac 0

/-- No simple roots: `P(M) = {G}`, `Δ_G = ∅`. -/
def Δ0 : ∀ _ : Unit, Empty → ℝ := fun _ e => e.elim

theorem theta_empty (p : Unit) (ν : ℝ →ₗ[ℝ] ℂ) : μ0.thetaPolynomial (Δ0 p) ν = 1 := by
  have h0 : (0 : ℝ) ∈ parallelepiped (Δ0 p) :=
    (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, fun e => e.elim⟩, by simp⟩
  simp [MeasureTheory.Measure.thetaPolynomial, μ0, Measure.dirac_apply_of_mem h0]

/-- With `r_G ≡ 2`, `r^G_G = 2`: `a^G = 2 a_disc`. -/
theorem inducedCoefficient_two (a : ℂ) :
    inducedCoefficient μ0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) Δ0 a (fun _ _ => 2) = a * 2 := by
  have h : gmFamilyValue μ0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) Δ0 (fun _ _ => (2 : ℂ)) 0 = 2 := by
    simp [gmFamilyValue, theta_empty]
    rw [tendsto_const_nhds.limUnder_eq]
  rw [inducedCoefficient, h]

/-- `f*(γ*) = f_G(γ)` at `γ* = γ^*`: `f*(1) = f_G(1) = 7`. -/
theorem orbitalIntegralTransfer_image : orbitalIntegralTransfer classEmb orbId f57 1 = 7 := by
  have h : (1 : Fin 3) = classEmb 1 := by decide
  rw [h, orbitalIntegralTransfer, classEmb.injective.extend_apply]
  simp [orbId, f57]

/-- Degenerate: `f*(γ*) = 0` off the image of `Γ(G)`: `f*(2) = 0`. -/
theorem orbitalIntegralTransfer_off_image : orbitalIntegralTransfer classEmb orbId f57 2 = 0 := by
  rw [orbitalIntegralTransfer, Function.extend_apply']
  · rfl
  · decide

/-- Agreement: `f* = Function.extend γ ↦ γ^* f_G 0`. -/
theorem orbitalIntegralTransfer_eq_extend :
    orbitalIntegralTransfer classEmb orbId f57 = Function.extend Fin.castSucc f57 0 := rfl

/-- Characterisation (`inv_v = 0`, `γ^* = γ`): `f* = f_G`. -/
theorem orbitalIntegralTransfer_refl {H C : Type*} (orb : H → C → ℂ) (f : H) :
    orbitalIntegralTransfer (Function.Embedding.refl C) orb f = orb f :=
  funext fun γ => (Function.Embedding.refl C).injective.extend_apply (orb f) 0 γ

/-- `I* = 3 fst2`, `f* = 2f`: `I^E(1) = Î*(2) = 6`. -/
theorem transferredDistribution_test :
    transferredDistribution fst2 fst2_surj ((3 : ℂ) • fst2) ker_le_three twoId 1 = 6 := by
  have h : twoId 1 = fst2 (2, 0) := by simp [twoId, fst2]
  show invariantFourierTransform fst2 fst2_surj ((3 : ℂ) • fst2) ker_le_three (twoId 1) = 6
  rw [h, invariantFourierTransform_apply]
  norm_num [fst2]

/-- Characterisation: `I^E(f) = I*(g)` for any `g ∈ H(G*)` with `g_{G*} = f*`. -/
theorem transferredDistribution_apply {H HS 𝓘S : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup HS] [Module ℂ HS] [AddCommGroup 𝓘S] [Module ℂ 𝓘S] (fGS : HS →ₗ[ℂ] 𝓘S)
    (hfGS : Function.Surjective fGS) (IStar : Module.Dual ℂ HS)
    (hI : LinearMap.ker fGS ≤ LinearMap.ker IStar) (fStar : H →ₗ[ℂ] 𝓘S) (f : H) (g : HS)
    (hg : fGS g = fStar f) : transferredDistribution fGS hfGS IStar hI fStar f = IStar g := by
  show invariantFourierTransform fGS hfGS IStar hI (fStar f) = IStar g
  rw [← hg, invariantFourierTransform_apply]

/-- Test (tempered): `f*_{G*}(τ) = f_G(τ)`: `δ_G(τ, π) = 1` if `τ = π*`, `0` otherwise. -/
theorem isSpectralTransferCoefficient_tempered :
    IsSpectralTransferCoefficient id (fun τ φ => φ τ) evalChar (kron 1) := by
  intro τ f
  refine ⟨Set.toFinite _, ?_⟩
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  fin_cases τ <;> simp [kron, evalChar]

/-- A non-real coefficient: `f*_{G*}(τ) = i f_G(τ)` gives `δ_G(τ, τ) = i` (not `-i`). -/
theorem isSpectralTransferCoefficient_kron_I :
    IsSpectralTransferCoefficient id (fun τ φ => Complex.I * φ τ) evalChar (kron Complex.I) := by
  intro τ f
  refine ⟨Set.toFinite _, ?_⟩
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  fin_cases τ <;> simp [kron, evalChar]

/-- Non-instance: `δ = 0` does not expand `f*_{G*}(τ) = f_G(τ)`. -/
theorem not_isSpectralTransferCoefficient_zero :
    ¬ IsSpectralTransferCoefficient id (fun τ φ => φ τ) evalChar (fun _ _ => 0) := fun h => by
  have := (h 0 1).2
  simp at this

/-- Characterisation (finite `Π_disc(G*)`): `a^{G,E}_disc(π) = Σ_τ a^{G*}_disc(τ) δ_G(τ, π)`. -/
theorem transferredDiscreteCoefficient_eq_sum {P PS : Type*} [Fintype PS] (aS : PS → ℂ)
    (δ : PS → P → ℂ) (hfin : ∀ π, (Set.univ ∩ Function.support fun τ => aS τ * δ τ π).Finite)
    (π : P) : transferredDiscreteCoefficient Set.univ aS δ hfin π = ∑ τ, aS τ * δ τ π := by
  rw [transferredDiscreteCoefficient]
  refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ => ?_
  rw [Set.Finite.mem_toFinset] at hτ
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Function.mem_support, not_not] at hτ
  exact hτ

/-- `a^{G*}_disc = (2, 3)`, `δ_G = (i, 0)`: `a^{G,E}_disc = 2i` (not `2 \bar i = -2i`). -/
theorem transferredDiscreteCoefficient_test :
    transferredDiscreteCoefficient Set.univ aS2 δI (fun _ => Set.toFinite _) () =
      2 * Complex.I := by
  rw [transferredDiscreteCoefficient_eq_sum, Fin.sum_univ_two]
  simp [aS2, δI]

/-- Degenerate: `Π_disc(G*) = ∅` gives `a^{G,E}_disc = 0`. -/
theorem transferredDiscreteCoefficient_empty {P PS : Type*} (aS : PS → ℂ) (δ : PS → P → ℂ)
    (hfin : ∀ π, ((∅ : Set PS) ∩ Function.support fun τ => aS τ * δ τ π).Finite) (π : P) :
    transferredDiscreteCoefficient ∅ aS δ hfin π = 0 :=
  Finset.sum_eq_zero fun τ hτ => by simp at hτ

/-- Cancellation: `a^{M*}_disc ≡ 1`, `δ_M = (1, -1)`: `a^{M,E}_disc(σ) = 0`. -/
theorem transferredDiscreteCoefficient_cancel :
    transferredDiscreteCoefficient Set.univ (fun _ : Fin 2 => (1 : ℂ)) (δMinus ())
      (fun _ => Set.toFinite _) () = 0 := by
  rw [transferredDiscreteCoefficient_eq_sum, Fin.sum_univ_two]
  simp [δMinus]

/-- `δ_M = (1, 1)`: `a^{M,E}_disc(σ) = 2 ≠ 0`, so the constituent `0` of `σ` lies in
`Π^E_{t,disc}(G)`. -/
theorem zero_mem_transferredDiscreteSupport :
    0 ∈ transferredDiscreteSupport (P := fun _ => Unit) (PS := fun _ => Fin 2)
      (Λ := fun _ => Unit) (T := fun _ => Unit) (W := fun _ => Unit) (Pg := ℕ)
      (fun _ _ => Set.univ) (fun _ => Set.univ) (fun _ _ => 1) δPlus
      (fun _ _ => Set.toFinite _) (fun _ _ _ => ()) (fun _ => Set.univ) (fun _ _ => {0}) 0 := by
  simp only [transferredDiscreteSupport, discreteSpectrumSupport, Set.mem_ofPred_eq]
  refine ⟨(), (), Set.mem_univ _, (), ?_, ⟨(), Set.mem_univ _, by trivial⟩, by simp⟩
  rw [transferredDiscreteCoefficient_eq_sum, Fin.sum_univ_two]
  norm_num [δPlus]

/-- `δ_M = (1, -1)`: `a^{M,E}_disc(σ) = 0`, so `0 ∉ Π^E_{t,disc}(G)` (though `a^{M*}_disc ≢ 0`). -/
theorem zero_not_mem_transferredDiscreteSupport :
    0 ∉ transferredDiscreteSupport (P := fun _ => Unit) (PS := fun _ => Fin 2)
      (Λ := fun _ => Unit) (T := fun _ => Unit) (W := fun _ => Unit) (Pg := ℕ)
      (fun _ _ => Set.univ) (fun _ => Set.univ) (fun _ _ => 1) δMinus
      (fun _ _ => Set.toFinite _) (fun _ _ _ => ()) (fun _ => Set.univ) (fun _ _ => {0}) 0 := by
  intro h
  simp only [transferredDiscreteSupport, discreteSpectrumSupport, Set.mem_ofPred_eq] at h
  obtain ⟨⟨⟩, ⟨⟩, -, -, hne, -, -⟩ := h
  exact hne transferredDiscreteCoefficient_cancel

/-- Agreement: `Π^E_{t,disc}(G)` is the variant `modifiedDiscreteSet` of `…InnerForm` at
`Pu M = Π_{t,unit}(M)` the subtype `Pt M t` and `a^{M,E}_disc` the transferred coefficient. -/
theorem transferredDiscreteSupport_eq_modifiedDiscreteSet {Lv Pg : Type*}
    {P PS Λ T W : Lv → Type*} [∀ M, Group (W M)] [∀ M, MulAction (W M) (T M)]
    (Pt : ∀ M, NNReal → Set (P M)) (PdiscS : ∀ M, Set (PS M)) (aS : ∀ M, PS M → ℂ)
    (δ : ∀ M, PS M → P M → ℂ)
    (hfin : ∀ M π, (PdiscS M ∩ Function.support fun τ => aS M τ * δ M τ π).Finite)
    (tw : ∀ M, P M → Λ M → T M) (reg : ∀ M, Set (W M)) (cons : ∀ M, T M → Set Pg) (t : NNReal) :
    transferredDiscreteSupport Pt PdiscS aS δ hfin tw reg cons t =
      modifiedDiscreteSet (Pu := fun M => Pt M t) (Y := Λ)
        (fun M σ => transferredDiscreteCoefficient (PdiscS M) (aS M) (δ M) (hfin M) σ) reg
        (fun M σ l => tw M σ l) (fun M σ l => cons M (tw M σ l)) := by
  ext π
  simp only [transferredDiscreteSupport, discreteSpectrumSupport, modifiedDiscreteSet,
    Set.mem_ofPred_eq, Subtype.exists, exists_prop]

/-- `0 = 0^G_λ` with `0 ∈ Π^E_{t,disc}(M)` lies in `Π^E_t(G)`. -/
theorem zero_mem_transferredInducedPacket : 0 ∈ transferredInducedPacket discZero indId :=
  ⟨(), ⟨0, rfl⟩, (), rfl⟩

/-- `1 ∉ Π^E_t(G)`: it is induced only from `1 ∉ Π^E_{t,disc}(M)`. -/
theorem one_not_mem_transferredInducedPacket : 1 ∉ transferredInducedPacket discZero indId := by
  rintro ⟨_, ⟨π, hπ⟩, _, h⟩
  exact zero_ne_one ((Set.mem_singleton_iff.mp hπ).symm.trans h)

/-- `|W_0^M||W_0^G|⁻¹ = 2`, `dλ` Dirac: `dπ^G_λ({0}) = 2`. -/
theorem transferredInducedMeasure_zero :
    transferredInducedMeasure (fun _ => 2) 1 (fun _ => Measure.dirac ()) discZero indId {0} =
      2 := by
  rw [transferredInducedMeasure, inducedMeasure, Measure.sum_apply _ (measurableSet_singleton 0),
    tsum_eq_single ⟨(), ⟨0, Set.mem_singleton 0⟩⟩]
  · simp [indId, Measure.map_dirac' (measurable_of_countable _)]
  · rintro ⟨⟨⟩, ⟨b, hb⟩⟩ hne
    obtain rfl := Set.mem_singleton_iff.mp hb
    exact absurd rfl hne

/-- `dπ^G_λ({1}) = 0`: `1 ∉ Π^E_{t,disc}(M)` carries no mass. -/
theorem transferredInducedMeasure_one :
    transferredInducedMeasure (fun _ => 2) 1 (fun _ => Measure.dirac ()) discZero indId {1} =
      0 := by
  rw [transferredInducedMeasure, inducedMeasure, Measure.sum_apply _ (measurableSet_singleton 1),
    ENNReal.tsum_eq_zero]
  rintro ⟨⟨⟩, ⟨b, hb⟩⟩
  obtain rfl := Set.mem_singleton_iff.mp hb
  simp [indId, Measure.map_dirac' (measurable_of_countable _)]

/-- `a^{M,E}_disc(π) = 2i`, `r^G_M = 2`: `a^{G,E}(π^G_λ) = 4i`. -/
theorem transferredInducedCoefficient_test :
    transferredInducedCoefficient μ0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) Δ0 Set.univ aS2 δI
      (fun _ => Set.toFinite _) () (fun _ _ => 2) = 4 * Complex.I := by
  rw [transferredInducedCoefficient, inducedCoefficient_two, transferredDiscreteCoefficient_test]
  ring

/-- Degenerate: `Π_disc(M*) = ∅` gives `a^{G,E} = 0` for every `(G,M)`-family. -/
theorem transferredInducedCoefficient_empty (r : Unit → (ℝ →L[ℝ] ℝ) → ℂ) :
    transferredInducedCoefficient μ0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) Δ0 ∅ aS2 δI
      (fun _ => Set.toFinite _) () r = 0 := by
  rw [transferredInducedCoefficient, transferredDiscreteCoefficient_empty, inducedCoefficient,
    zero_mul]

end InnerFormComparisonSanity

