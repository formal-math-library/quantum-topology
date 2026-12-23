import Canon.NumberTheory.Automorphic.TraceFormula.Stabilization.Global

noncomputable section

open MeasureTheory TraceFormula
open scoped NNReal

namespace TraceFormula.StabilizationGlobalSanity

/-- Test ((29.18), `G` not quasisplit): `ι = (2, 1)`, `b = (1, 5)`, `Δ_G(·, γ) = (3·[true],
1·[false])`: `a^{G,E}(γ) = 2·1·3 + 1·5·1 = 11` (not `a^G(γ) = 7`, not `8` without `ι`). -/
theorem globalEndoscopicCoefficient_example :
    globalEndoscopicCoefficient (D := fun _ : Bool => Bool) False Set.univ
      (fun G' => if G' then (2 : ℚ) else 1) (fun _ δ => if δ then 1 else 5)
      (fun G' (_ : Unit) => if G' then Finsupp.single true 3 else Finsupp.single false 1)
      (fun _ => 7) () = 11 := by
  rw [globalEndoscopicCoefficient, if_neg not_false, finsum_mem_univ, finsum_eq_sum_of_fintype,
    Fintype.sum_bool]
  simp [Finsupp.sum_single_index]
  norm_num

/-- Test (the trivial relation, `G` quasisplit): `a^{G,E}(γ) = a^G(γ) = 7`. -/
theorem globalEndoscopicCoefficient_quasisplit :
    globalEndoscopicCoefficient (D := fun _ : Bool => Bool) True Set.univ
      (fun G' => if G' then (2 : ℚ) else 1) (fun _ δ => if δ then 1 else 5)
      (fun G' (_ : Unit) => if G' then Finsupp.single true 3 else Finsupp.single false 1)
      (fun _ => 7) () = 7 := by
  rw [globalEndoscopicCoefficient, if_pos trivial]

/-- Degenerate (`G` not quasisplit, `E_ell(G, V) = ∅`): `a^{G,E} = 0`. -/
theorem globalEndoscopicCoefficient_empty {𝔈 Γ : Type*} {D : 𝔈 → Type*} (ι : 𝔈 → ℚ)
    (b : ∀ G', D G' → ℂ) (Δ : ∀ G', Γ → D G' →₀ ℂ) (a : Γ → ℂ) (γ : Γ) :
    globalEndoscopicCoefficient False ∅ ι b Δ a γ = 0 := by
  rw [globalEndoscopicCoefficient, if_neg not_false, finsum_mem_empty]

/-- Characterisation (`G` quasisplit, `G* ∈ E_ell(G, V)`, `ι(G, G*) = 1`, `b^{G̃*} = b^G`): (29.19)
and `a^{G,E} = a^G` give (29.18) itself, `a^{G,E}(γ) = Σ_{G' ∈ E_ell(G,V)} Σ_{δ'} ι b Δ`. -/
theorem globalEndoscopicCoefficient_eq_of_isGlobalStableCoefficient {𝔈 Γ : Type*}
    {D : 𝔈 → Type*} (E : Set 𝔈) (hE : E.Finite) (Gstar : 𝔈) (hG : Gstar ∈ E) (ι : 𝔈 → ℚ)
    (hι : ι Gstar = 1) (b : ∀ G', D G' → ℂ) (Δ : ∀ G', Γ → D G' →₀ ℂ) (a : Γ → ℂ)
    (h : IsGlobalStableCoefficient E Gstar ι b Δ (Δ Gstar) a (b Gstar)) (γ : Γ) :
    globalEndoscopicCoefficient True E ι b Δ a γ =
      ∑ᶠ G' ∈ E, (ι G' : ℂ) * (Δ G' γ).sum fun δ' c => b G' δ' * c := by
  have hn : Gstar ∉ E \ {Gstar} := fun h' => h'.2 (Set.mem_singleton Gstar)
  rw [globalEndoscopicCoefficient, if_pos trivial, ← Set.insert_sdiff_self_of_mem hG,
    finsum_mem_insert _ hn (hE.subset Set.sdiff_subset), hι, Rat.cast_one, one_mul, h γ,
    sub_add_cancel]

/-- Test ((29.19)): `E = {G*, G'}`, `ι(G, G') = 2`, `b^{G̃'} = 3`, `b^{G̃*} = 5`, all transfer
factors `1`, `a^G = 10`: `b^G = 10 − 2·3 = 4` satisfies (29.19) (`G*` is excluded). -/
theorem isGlobalStableCoefficient_example :
    IsGlobalStableCoefficient (D := fun _ : Bool => Unit) Set.univ true
      (fun G' => if G' then (1 : ℚ) else 2) (fun G' _ => if G' then 5 else 3)
      (fun _ _ => Finsupp.single () 1) (fun _ : Unit => Finsupp.single () 1) (fun _ => 10)
      (fun _ => 4) := by
  intro γ
  have hE : (Set.univ \ {true} : Set Bool) = {false} := by ext b; cases b <;> simp
  rw [hE, finsum_mem_singleton]
  simp [Finsupp.sum_single_index]
  norm_num

/-- Non-instance: in the same data, `b^G = 10 − 5 − 2·3 = −1` (subtracting the `G*` term too) does
not satisfy (29.19). -/
theorem not_isGlobalStableCoefficient_example :
    ¬ IsGlobalStableCoefficient (D := fun _ : Bool => Unit) Set.univ true
      (fun G' => if G' then (1 : ℚ) else 2) (fun G' _ => if G' then 5 else 3)
      (fun _ _ => Finsupp.single () 1) (fun _ : Unit => Finsupp.single () 1) (fun _ => 10)
      (fun _ => -1) := by
  intro h
  have hE : (Set.univ \ {true} : Set Bool) = {false} := by ext b; cases b <;> simp
  have h1 := h ()
  rw [hE, finsum_mem_singleton] at h1
  simp [Finsupp.sum_single_index] at h1
  norm_num at h1

/-- Characterisation (`Δ_G(δ, γ) = [δ = γ]`, e.g. `G` a torus): (29.19) solves to
`b^G(γ) = a^G(γ) − Σ_{G' ∈ E − {G*}} Σ_{δ'} ι(G, G') b^{G̃'}(δ') Δ_G(δ', γ)`. -/
theorem isGlobalStableCoefficient_single_iff {𝔈 Γ : Type*} {D : 𝔈 → Type*} (E : Set 𝔈)
    (Gstar : 𝔈) (ι : 𝔈 → ℚ) (b : ∀ G', D G' → ℂ) (Δ : ∀ G', Γ → D G' →₀ ℂ) (a bG : Γ → ℂ) :
    IsGlobalStableCoefficient E Gstar ι b Δ (fun γ => Finsupp.single γ 1) a bG ↔
      ∀ γ, bG γ = a γ - ∑ᶠ G' ∈ E \ {Gstar}, (ι G' : ℂ) * (Δ G' γ).sum fun δ' c => b G' δ' * c :=
  by simp [IsGlobalStableCoefficient, Finsupp.sum_single_index]

/-- Test (spectral (29.18), `G = D^×` an inner form of `GL(2)`, `E_ell(G, V) = {G*}`,
`ι(G, G*) = 1`, `Δ_G(φ, π) = −1` for `π` the Jacquet–Langlands image of `φ`):
`a^{G,E}(π) = −b^{G*}(φ)`. -/
theorem globalEndoscopicCoefficient_jacquetLanglands (c : ℂ) :
    globalEndoscopicCoefficient (D := fun _ : Unit => Unit) False Set.univ (fun _ => (1 : ℚ))
      (fun _ _ => c) (fun _ (_ : Unit) => Finsupp.single () (-1)) (fun _ => 0) () = -c := by
  rw [globalEndoscopicCoefficient, if_neg not_false, finsum_mem_univ, finsum_eq_sum_of_fintype,
    Fintype.sum_unique, Finsupp.sum_single_index (by rw [mul_zero])]
  simp

/-- Test (spectral (29.19), `G = GL(n)`, `E_ell(G, V) = {G*}`, `Φ = Π`, `Δ_G(φ, π) = [φ = π]`):
`E^0_ell(G, V) = ∅` and `b^G(φ) = a^G(φ)`. -/
theorem isGlobalStableCoefficient_gl {Γ : Type*} (a : Γ → ℂ) :
    IsGlobalStableCoefficient (D := fun _ : Unit => Γ) ({()} : Set Unit) () (fun _ => 1)
      (fun _ _ => 1) (fun _ γ => Finsupp.single γ 1) (fun γ => Finsupp.single γ 1) a a := by
  intro γ
  rw [Set.sdiff_self, finsum_mem_empty]
  simp [Finsupp.sum_single_index]

/-- Test ((29.20)): `ι = (2, 1)`, `S = (3, 5)`, transfers `(2, 1)`, `I = 7`:
`I^E(1) = 2·3·2 + 1·5·1 = 17`. -/
theorem globalEndoscopicLinearForm_example :
    globalEndoscopicLinearForm (H := ℂ) (SI := fun _ : Bool => ℂ) False Set.univ
      (fun G' => if G' then (2 : ℚ) else 1)
      (fun G' => if G' then (3 : ℂ) • LinearMap.id else (5 : ℂ) • LinearMap.id)
      (fun G' => if G' then (2 : ℂ) • LinearMap.id else LinearMap.id) ((7 : ℂ) • LinearMap.id)
      1 = 17 := by
  rw [globalEndoscopicLinearForm, endoscopicLinearForm, if_neg not_false, finsum_mem_univ,
    finsum_eq_sum_of_fintype, Fintype.sum_bool]
  norm_num

/-- Test ((29.22), `G` quasisplit): `I^E(1) = I(1) = 7`. -/
theorem globalEndoscopicLinearForm_quasisplit :
    globalEndoscopicLinearForm (H := ℂ) (SI := fun _ : Bool => ℂ) True Set.univ
      (fun G' => if G' then (2 : ℚ) else 1)
      (fun G' => if G' then (3 : ℂ) • LinearMap.id else (5 : ℂ) • LinearMap.id)
      (fun G' => if G' then (2 : ℂ) • LinearMap.id else LinearMap.id) ((7 : ℂ) • LinearMap.id)
      1 = 7 := by
  rw [globalEndoscopicLinearForm, endoscopicLinearForm, if_pos trivial]
  norm_num

/-- Degenerate (`G` not quasisplit, `E_ell(G, V) = ∅`): `I^E = 0`. -/
theorem globalEndoscopicLinearForm_empty {H 𝔈 : Type*} [AddCommGroup H] [Module ℂ H]
    {SI : 𝔈 → Type*} [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')] (ι : 𝔈 → ℚ)
    (S : ∀ G', Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G') (I : Module.Dual ℂ H) :
    globalEndoscopicLinearForm False ∅ ι S tr I = 0 := by
  rw [globalEndoscopicLinearForm, endoscopicLinearForm, if_neg not_false, finsum_mem_empty]

/-- Test ((29.21)): the data above, `G* = true`: `S^G(1) = 7 − 1·5·1 = 2` (not `7 − 17`). -/
theorem globalStableLinearForm_example :
    globalStableLinearForm (H := ℂ) (SI := fun _ : Bool => ℂ) Set.univ true
      (fun G' => if G' then (2 : ℚ) else 1)
      (fun G' => if G' then (3 : ℂ) • LinearMap.id else (5 : ℂ) • LinearMap.id)
      (fun G' => if G' then (2 : ℂ) • LinearMap.id else LinearMap.id) ((7 : ℂ) • LinearMap.id)
      1 = 2 := by
  have hE : (Set.univ \ {true} : Set Bool) = {false} := by ext b; cases b <;> simp
  rw [globalStableLinearForm, stableLinearForm, hE, finsum_mem_singleton]
  norm_num

/-- Degenerate (`G = GL(n)`-like, `E_ell(G, V) = {G*}`): `S^G = I`. -/
theorem globalStableLinearForm_singleton {H 𝔈 : Type*} [AddCommGroup H] [Module ℂ H]
    {SI : 𝔈 → Type*} [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')] (Gstar : 𝔈)
    (ι : 𝔈 → ℚ) (S : ∀ G', Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G')
    (I : Module.Dual ℂ H) : globalStableLinearForm {Gstar} Gstar ι S tr I = I := by
  rw [globalStableLinearForm, stableLinearForm, Set.sdiff_self, finsum_mem_empty, sub_zero]

/-- Characterisation ((29.21) with (29.22), `G` quasisplit):
`I^E(f) = S^G(f) + Σ_{G' ∈ E_ell(G,V) − {G*}} ι(G, G') Ŝ^{G̃'}(f')`. -/
theorem globalEndoscopicLinearForm_eq_globalStableLinearForm_add {H 𝔈 : Type*} [AddCommGroup H]
    [Module ℂ H] {SI : 𝔈 → Type*} [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')]
    (E : Set 𝔈) (Gstar : 𝔈) (ι : 𝔈 → ℚ) (S : ∀ G', Module.Dual ℂ (SI G'))
    (tr : ∀ G', H →ₗ[ℂ] SI G') (I : Module.Dual ℂ H) :
    globalEndoscopicLinearForm True E ι S tr I =
      globalStableLinearForm E Gstar ι S tr I +
        ∑ᶠ G' ∈ E \ {Gstar}, (ι G' : ℂ) • (S G').comp (tr G') := by
  rw [globalEndoscopicLinearForm, endoscopicLinearForm, if_pos trivial, globalStableLinearForm,
    stableLinearForm, sub_add_cancel]

/-- (29.24(a)) for finitely many `t`: `Σ_{t ∈ T} I^E_t = I^E` of `Σ_t I_t`, `Σ_t Ŝ^{G̃'}_t`. -/
theorem sum_gradedEndoscopicLinearForm {H 𝔈 : Type*} [AddCommGroup H] [Module ℂ H]
    {SI : 𝔈 → Type*} [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')] (qs : Prop)
    [Decidable qs] (E : Set 𝔈) (hE : E.Finite) (ι : 𝔈 → ℚ)
    (S : ∀ G', ℝ≥0 → Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G')
    (I : ℝ≥0 → Module.Dual ℂ H) (T : Finset ℝ≥0) :
    ∑ t ∈ T, gradedEndoscopicLinearForm qs E ι S tr I t =
      globalEndoscopicLinearForm qs E ι (fun G' => ∑ t ∈ T, S G' t) tr (∑ t ∈ T, I t) := by
  by_cases hq : qs
  · simp only [gradedEndoscopicLinearForm, globalEndoscopicLinearForm, endoscopicLinearForm,
      if_pos hq]
  · simp only [gradedEndoscopicLinearForm, globalEndoscopicLinearForm, endoscopicLinearForm,
      if_neg hq, finsum_mem_eq_finite_toFinset_sum _ hE]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun G' _ => ?_
    ext f
    simp [LinearMap.sum_apply, Finset.mul_sum]

/-- (29.24(b)) for finitely many `t`: `Σ_{t ∈ T} S^G_t = S^G` of `Σ_t I_t`, `Σ_t Ŝ^{G̃'}_t`. -/
theorem sum_gradedStableLinearForm {H 𝔈 : Type*} [AddCommGroup H] [Module ℂ H]
    {SI : 𝔈 → Type*} [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')] (E : Set 𝔈)
    (hE : E.Finite) (Gstar : 𝔈) (ι : 𝔈 → ℚ) (S : ∀ G', ℝ≥0 → Module.Dual ℂ (SI G'))
    (tr : ∀ G', H →ₗ[ℂ] SI G') (I : ℝ≥0 → Module.Dual ℂ H) (T : Finset ℝ≥0) :
    ∑ t ∈ T, gradedStableLinearForm E Gstar ι S tr I t =
      globalStableLinearForm E Gstar ι (fun G' => ∑ t ∈ T, S G' t) tr (∑ t ∈ T, I t) := by
  simp only [gradedStableLinearForm, globalStableLinearForm, stableLinearForm,
    Finset.sum_sub_distrib, finsum_mem_eq_finite_toFinset_sum _ (hE.subset Set.sdiff_subset)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G' _ => ?_
  ext f
  simp [LinearMap.sum_apply, Finset.mul_sum]

/-- Test (`G` not quasisplit): `ι = (2, 1)`, `Ŝ^{G̃'}_t = t`, `I_t = 7`, transfers `1`:
`I^E_3(1) = 2·3 + 1·3 = 9` (the `t = 3` forms, not those at `t = 0`). -/
theorem gradedEndoscopicLinearForm_example :
    gradedEndoscopicLinearForm (H := ℂ) (SI := fun _ : Bool => ℂ) False Set.univ
      (fun G' => if G' then (2 : ℚ) else 1) (fun _ t => ((t : ℝ) : ℂ) • LinearMap.id)
      (fun _ => LinearMap.id) (fun _ => (7 : ℂ) • LinearMap.id) 3 1 = 9 := by
  rw [gradedEndoscopicLinearForm, globalEndoscopicLinearForm, endoscopicLinearForm,
    if_neg not_false, finsum_mem_univ, finsum_eq_sum_of_fintype, Fintype.sum_bool]
  norm_num

/-- Test (`G` quasisplit, `G* = true`): `ι(G, G') = 2`, `Ŝ^{G̃'}_t = 1`, `I_t = t`, transfers `1`:
`S^G_3(1) = 3 − 2 = 1` (the `t = 3` summand, not `I_0 − 2 = −2`). -/
theorem gradedStableLinearForm_example :
    gradedStableLinearForm (H := ℂ) (SI := fun _ : Bool => ℂ) Set.univ true
      (fun G' => if G' then (1 : ℚ) else 2) (fun _ _ => LinearMap.id) (fun _ => LinearMap.id)
      (fun t => ((t : ℝ) : ℂ) • LinearMap.id) 3 1 = 1 := by
  have hE : (Set.univ \ {true} : Set Bool) = {false} := by ext b; cases b <;> simp
  rw [gradedStableLinearForm, globalStableLinearForm, stableLinearForm, hE, finsum_mem_singleton]
  norm_num

/-- Degenerate (`G` not quasisplit, `E_ell(G, V) = ∅`): `I^E_t = 0` for every `t`. -/
theorem gradedEndoscopicLinearForm_empty {H 𝔈 : Type*} [AddCommGroup H] [Module ℂ H]
    {SI : 𝔈 → Type*} [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')] (ι : 𝔈 → ℚ)
    (S : ∀ G', ℝ≥0 → Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G')
    (I : ℝ≥0 → Module.Dual ℂ H) (t : ℝ≥0) :
    gradedEndoscopicLinearForm False ∅ ι S tr I t = 0 := by
  rw [gradedEndoscopicLinearForm, globalEndoscopicLinearForm, endoscopicLinearForm,
    if_neg not_false, finsum_mem_empty]

/-- Degenerate (`G = GL(n)`-like, `E_ell(G, V) = {G*}`): `S^G_t = I_t` for every `t`. -/
theorem gradedStableLinearForm_singleton {H 𝔈 : Type*} [AddCommGroup H] [Module ℂ H]
    {SI : 𝔈 → Type*} [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')] (Gstar : 𝔈)
    (ι : 𝔈 → ℚ) (S : ∀ G', ℝ≥0 → Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G')
    (I : ℝ≥0 → Module.Dual ℂ H) (t : ℝ≥0) :
    gradedStableLinearForm {Gstar} Gstar ι S tr I t = I t := by
  rw [gradedStableLinearForm, globalStableLinearForm, stableLinearForm, Set.sdiff_self,
    finsum_mem_empty, sub_zero]

/-- `dπ = δ_true + δ_false` on `Bool`. -/
abbrev μBool : Measure Bool := Measure.dirac true + Measure.dirac false

/-- Test ((29.25)): `Π_t = {true}`, `a^G = (2, 3)`, `f_G(π) = (5, 11)·f`:
`I_{t,unit}(1) = 2·5 = 10` (not `5` without `a^G`, not `43` over all of `Bool`). -/
theorem unitaryComponent_example :
    unitaryComponent (H := ℂ) μBool {true} (fun π => if π then 2 else 3)
      (fun π => if π then (5 : ℂ) • LinearMap.id else (11 : ℂ) • LinearMap.id)
      (fun _ => Integrable.of_finite.integrableOn) 1 = 10 := by
  simp only [unitaryComponent, LinearMap.coe_mk, AddHom.coe_mk, integral_singleton]
  simp [Measure.real]
  norm_num

/-- Degenerate (`Π_t(G, V, ζ) = ∅`): `I_{t,unit} = 0`. -/
theorem unitaryComponent_empty {H Y : Type*} [AddCommGroup H] [Module ℂ H] [MeasurableSpace Y]
    (μ : Measure Y) (a : Y → ℂ) (Θ : Y → Module.Dual ℂ H)
    (hΘ : ∀ f, IntegrableOn (fun π => a π * Θ π f) ∅ μ) (f : H) :
    unitaryComponent μ ∅ a Θ hΘ f = 0 := by
  simp only [unitaryComponent, LinearMap.coe_mk, AddHom.coe_mk, setIntegral_empty]

/-- Test (the stable analogue, `E_ell(G, V) = {G*}`): `S^G_{t,unit}(1) = I_{t,unit}(1) = 10`. -/
theorem globalStableLinearForm_unitaryComponent :
    globalStableLinearForm (H := ℂ) (SI := fun _ : Bool => ℂ) {true} true (fun _ => 2)
      (fun _ => LinearMap.id) (fun _ => LinearMap.id)
      (unitaryComponent μBool {true} (fun π => if π then 2 else 3)
        (fun π => if π then (5 : ℂ) • LinearMap.id else (11 : ℂ) • LinearMap.id)
        (fun _ => Integrable.of_finite.integrableOn)) 1 = 10 := by
  rw [globalStableLinearForm_singleton, unitaryComponent_example]

end TraceFormula.StabilizationGlobalSanity
