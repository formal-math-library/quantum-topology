import Canon.NumberTheory.Automorphic.TraceFormula.Stabilization.InnerForm

noncomputable section

open MeasureTheory TraceFormula

namespace TraceFormula.StabilizationInnerFormSanity

/-- The discrete measurable structure on `S₃`. -/
instance : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤

/-- Singletons of `S₃` are measurable (every set is). -/
instance : MeasurableSingletonClass (Equiv.Perm (Fin 3)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `L(M) ∖ {M} = {L}` for the two-element index set `Bool` (cited by the `(25.8)` examples). -/
theorem erase_true : (Finset.univ.erase true : Finset Bool) = {false} := by decide

/-- The sign character `n ↦ (−1)^n` of `ℤ`. -/
def signZ : Multiplicative ℤ →* ℂˣ := zpowersHom ℂˣ (-1)

/-- The character `n ↦ 2^n` of `A = ℤ`. -/
def twoChar : (⊤ : Subgroup (Multiplicative ℤ)) →* ℂˣ :=
  (zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)).comp (⊤ : Subgroup (Multiplicative ℤ)).subtype

/-- `ℤˣ` acting on `ℂ` by `u ↦ u`. -/
def signRep : Representation ℂ ℤˣ ℂ where
  toFun u := ((u : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_comm]

/-- Agreement (`Z = 1`): with `a_Z → a_G` zero, `G_V^Z = H_G⁻¹(0) = comap H_G ⊥`. -/
theorem equivariantSubgroup_zero_eq_comap_bot {GV 𝔞G 𝔞Z : Type*} [Group GV] [AddCommGroup 𝔞G]
    [Module ℝ 𝔞G] [AddCommGroup 𝔞Z] [Module ℝ 𝔞Z] (HG : GV →* Multiplicative 𝔞G) :
    equivariantSubgroup HG (0 : 𝔞Z →ₗ[ℝ] 𝔞G) = Subgroup.comap HG ⊥ := by
  ext x
  simp [equivariantSubgroup]

/-- Degenerate (`Z = 1`): `G_V^Z = G(F_V)¹ = ker H_G`. -/
theorem equivariantSubgroup_zero_eq_ker {GV 𝔞G 𝔞Z : Type*} [Group GV] [AddCommGroup 𝔞G]
    [Module ℝ 𝔞G] [AddCommGroup 𝔞Z] [Module ℝ 𝔞Z] (HG : GV →* Multiplicative 𝔞G) :
    equivariantSubgroup HG (0 : 𝔞Z →ₗ[ℝ] 𝔞G) = HG.ker := by
  ext x
  simp [equivariantSubgroup]

/-- `a_G = ℝ²`, `H_G = id`, `a_Z = ℝ × 0`: `(1, 0) ∈ G_V^Z` and `(0, 1) ∉ G_V^Z`. -/
theorem equivariantSubgroup_inl :
    Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ)) ∈
        equivariantSubgroup (MonoidHom.id _) (LinearMap.inl ℝ ℝ ℝ) ∧
      Multiplicative.ofAdd ((0 : ℝ), (1 : ℝ)) ∉
        equivariantSubgroup (MonoidHom.id _) (LinearMap.inl ℝ ℝ ℝ) := by
  simp [equivariantSubgroup, LinearMap.range_inl]

/-- Degenerate: for `ζ = 1`, `Sram(G, ζ)` is the places where `G` or `Z` ramifies. -/
theorem equivariantRamifiedPlaces_one {V : Type*} {Zv : V → Type*} [∀ v, Group (Zv v)]
    (ramG ramZ : Set V) (KZ : ∀ v, Subgroup (Zv v)) :
    equivariantRamifiedPlaces ramG ramZ KZ (fun _ => 1) = ramG ∪ ramZ := by
  ext v
  simp [equivariantRamifiedPlaces]

/-- `ζ = sign` on `Z = ℤ` with `K_Z = ℤ` ramifies: the place is in `Sram`. -/
theorem equivariantRamifiedPlaces_sign_top :
    () ∈ equivariantRamifiedPlaces (Zv := fun _ : Unit => Multiplicative ℤ) ∅ ∅ (fun _ => ⊤)
      (fun _ => signZ) := by
  simp only [equivariantRamifiedPlaces, Set.mem_union, Set.mem_ofPred_eq]
  refine Or.inr ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _, fun h => ?_⟩
  have := congrArg Units.val h
  norm_num [signZ] at this

/-- Non-instance: `ζ = sign` is nontrivial but trivial on `K_Z = 1`: the place is unramified. -/
theorem equivariantRamifiedPlaces_sign_bot :
    () ∉ equivariantRamifiedPlaces (Zv := fun _ : Unit => Multiplicative ℤ) ∅ ∅ (fun _ => ⊥)
      (fun _ => signZ) := by
  simp [equivariantRamifiedPlaces, Subgroup.mem_bot]

/-- Characterisation: for trivial `π` and `ρ`, every vector is in the `π`-isotypic component. -/
theorem continuousIsotypicComponent_trivial (H : Type*) [Group H] :
    Representation.continuousIsotypicComponent (Representation.trivial ℂ H ℂ)
      (Representation.trivial ℂ H (ℂ × ℂ)) = ⊤ :=
  eq_top_iff.2 fun w _ => Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem
    ⟨ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w, fun h v => by simp⟩
    (LinearMap.mem_range.2 ⟨1, by simp⟩))

/-- Test (non-instance): the sign representation of `ℤˣ` has zero trivial-isotypic component. -/
theorem one_not_mem_continuousIsotypicComponent_sign :
    (1 : ℂ) ∉
      Representation.continuousIsotypicComponent (Representation.trivial ℂ ℤˣ ℂ) signRep := by
  have h : (⨆ T : {T : ℂ →L[ℂ] ℂ // ∀ h v, T (Representation.trivial ℂ ℤˣ ℂ h v) = signRep h (T v)},
      LinearMap.range (T.1 : ℂ →ₗ[ℂ] ℂ)) = ⊥ := by
    refine iSup_eq_bot.2 fun T => LinearMap.range_eq_bot.2 (LinearMap.ext fun v => ?_)
    have h2 := T.2 (-1) v
    simp [signRep] at h2
    have h3 : (2 : ℂ) * T.1 v = 0 := by linear_combination h2
    simpa using h3
  rw [Representation.continuousIsotypicComponent, h, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe, Submodule.bot_coe, closure_singleton]
  simp

/-- `A = G(𝔸) = ℤ`, `ζ(n) = 2^n`, `L` everything: `n ↦ 2^n` is `ζ`-equivariant. -/
theorem twoPow_mem_centralEquivariantSpace :
    (fun n : Multiplicative ℤ => (2 : ℂ) ^ Multiplicative.toAdd n) ∈
      centralEquivariantSpace ⊤ ⊥ twoChar ⊤ := by
  refine (show _ ∧ _ from ⟨fun z x => ?_, Submodule.mem_top⟩)
  simp only [twoChar, MonoidHom.comp_apply, Subgroup.coe_subtype, zpowersHom_apply,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, toAdd_mul, zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- Non-instance: the constant `1` is not `ζ`-equivariant for `ζ(n) = 2^n`. -/
theorem one_not_mem_centralEquivariantSpace :
    (fun _ : Multiplicative ℤ => (1 : ℂ)) ∉ centralEquivariantSpace ⊤ ⊥ twoChar ⊤ := by
  intro h
  have := (show _ ∧ _ from h).1 ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩ 1
  norm_num [twoChar] at this

/-- Characterisation: against `δ_g`, `(R(h)φ)(x) = h(g) φ(x g)` (right translation). -/
theorem rightConvolution_dirac {GA Gfin : Type*} [Group GA] [Group Gfin] [MeasurableSpace Gfin]
    [MeasurableSingletonClass Gfin] (ι : Gfin →* GA) (g : Gfin) (h : Gfin → ℂ) (φ : GA → ℂ)
    (x : GA) : rightConvolution ι (Measure.dirac g) h φ x = h g * φ (x * ι g) := by
  rw [rightConvolution, integral_dirac]

/-- Test (`S₃`, `μ = δ_{(1 2)}`, `h = 3`, `φ = 1_{(0 1 2)}`, `x = (0 1)`): `(0 1)(1 2) = (0 1 2)`,
so `(R(h)φ)(x) = 3` (left translation gives `(1 2)(0 1) ≠ (0 1 2)`, value `0`). -/
theorem rightConvolution_perm :
    rightConvolution (MonoidHom.id (Equiv.Perm (Fin 3))) (Measure.dirac (Equiv.swap 1 2))
      (fun _ => 3) (fun σ => if σ = finRotate 3 then 1 else 0) (Equiv.swap 0 1) = 3 := by
  rw [rightConvolution, integral_dirac, MonoidHom.id_apply, if_pos (by decide), mul_one]

/-- Degenerate (Bochner convention): the zero measure gives `R(h) = 0`. -/
theorem rightConvolution_zero_measure {GA Gfin : Type*} [Group GA] [Group Gfin]
    [MeasurableSpace Gfin] (ι : Gfin →* GA) (h : Gfin → ℂ) (φ : GA → ℂ) (x : GA) :
    rightConvolution ι 0 h φ x = 0 := by
  rw [rightConvolution, integral_zero_measure]

/-- Characterisation (Hecke unit, `K₀ = G(𝔸_fin)`, `μ` finite and nonzero): `h = vol(K₀)⁻¹ 1_{K₀}`
acts as the identity on right `ι(G(𝔸_fin))`-invariant `φ`. -/
theorem rightConvolution_unit {GA Gfin : Type*} [Group GA] [Group Gfin] [MeasurableSpace Gfin]
    (ι : Gfin →* GA) (μ : Measure Gfin) [IsFiniteMeasure μ] [NeZero μ] (φ : GA → ℂ)
    (hφ : ∀ x y, φ (x * ι y) = φ x) (x : GA) :
    rightConvolution ι μ (fun _ => ((μ.real Set.univ)⁻¹ : ℂ)) φ x = φ x := by
  simp only [rightConvolution, hφ, integral_const]
  have h : μ.real Set.univ ≠ 0 := by
    simp only [Measure.real, ne_eq, ENNReal.toReal_eq_zero_iff, Measure.measure_univ_eq_zero,
      NeZero.ne μ, measure_ne_top, or_self, not_false_eq_true]
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    mul_inv_cancel₀ h, Complex.ofReal_one, one_mul]

/-- `d = 2` (`q = 1`), `vol = 3`, `w = 2`: `χ = (−1)¹ · 3 · 2 = −6`. -/
theorem globalFactor_two : globalFactor 2 ⟨1, rfl⟩ 3 2 = -6 := by
  norm_num [globalFactor]

/-- Degenerate: `M_γ(ℝ)/A_M(ℝ)⁰` compact (`d = 0`): `χ = vol · w`. -/
theorem globalFactor_zero (vol : ℝ) (w : ℕ) : globalFactor 0 ⟨0, rfl⟩ vol w = vol * w := by
  simp [globalFactor]

/-- `L(M) = {M, L}`, `δ_M(τ, ·) = 2 δ_π`, `L`-term `3` (the `M`-slot `100` excluded),
`Î_{M*} = 11`: `I^E_M(π) = 4` satisfies (25.8) (`11 = 2·4 + 3`). -/
theorem isInductiveLinearForm_example :
    IsInductiveLinearForm (T := Unit) (P := Unit) (𝔞 := Unit) (H := Unit) true Finset.univ
      (fun _ _ _ => 11) (fun _ => Finsupp.single () 2) (fun L _ _ _ => if L then 100 else 3)
      (fun _ _ _ => 4) := by
  intro τ X f
  rw [erase_true, Finset.sum_singleton, Finsupp.sum_single_index (by simp)]
  norm_num

/-- Non-instance: in the same data `I^E_M(π) = 7` (ignoring `δ_M`) fails (25.8). -/
theorem not_isInductiveLinearForm_example :
    ¬ IsInductiveLinearForm (T := Unit) (P := Unit) (𝔞 := Unit) (H := Unit) true Finset.univ
      (fun _ _ _ => 11) (fun _ => Finsupp.single () 2) (fun L _ _ _ => if L then 100 else 3)
      (fun _ _ _ => 7) := by
  intro h
  have := h () () ()
  rw [erase_true, Finset.sum_singleton, Finsupp.sum_single_index (by simp)] at this
  norm_num at this

/-- Degenerate: `M` maximal (`L(M) = {M}`) and `δ_M(τ, ·) = δ_{e τ}`: `I^E_M(e τ) = Î_{M*}(τ)`. -/
theorem isInductiveLinearForm_base {T P 𝔞 H 𝓛 : Type*} [DecidableEq 𝓛] (M : 𝓛)
    (IStar : T → 𝔞 → H → ℂ) (e : T → P) (J : 𝓛 → T → 𝔞 → H → ℂ) (IE : P → 𝔞 → H → ℂ) :
    IsInductiveLinearForm M {M} IStar (fun τ => Finsupp.single (e τ) 1) J IE ↔
      ∀ τ X f, IStar τ X f = IE (e τ) X f := by
  simp [IsInductiveLinearForm, Finsupp.sum_single_index]

/-- `I^E_M = 5`, `I_M = 3`: `ε_M = 2` (not `−2`). -/
theorem localDiscrepancy_example :
    localDiscrepancy (fun (_ : Unit) (_ : Unit) => (5 : ℂ)) (fun _ _ => 3) () () = 2 := by
  norm_num [localDiscrepancy]

/-- Degenerate (`v ∉ S_ram`, `G ≅ G*` over `F_v`): `I^E_M = I_M` gives `ε_M = 0`. -/
theorem localDiscrepancy_self {Γ H : Type*} (I : Γ → H → ℂ) (γ : Γ) (f : H) :
    localDiscrepancy I I γ f = 0 :=
  sub_self _

/-- Test (`S₃`, `K = Stab(2)`): `γ_s = (0 2) ∉ K`, but `(1 2)⁻¹ (0 2) (1 2) = (0 1) ∈ K`, so
`a^M(γ) = a^M(S, γ) = 7`. -/
theorem modifiedCoefficient_conj :
    modifiedCoefficient (fun _ : Unit => 7) (fun _ => Equiv.swap (0 : Fin 3) 2)
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) () = 7 := by
  rw [modifiedCoefficient, if_pos ⟨Equiv.swap 1 2, by rw [MulAction.mem_stabilizer_iff]; decide⟩]

/-- Non-instance: `K = 1` and `γ_s = (0 1) ≠ 1` has no conjugate in `K`: `a^M(γ) = 0`. -/
theorem modifiedCoefficient_bot :
    modifiedCoefficient (fun _ : Unit => 7) (fun _ => Equiv.swap (0 : Fin 3) 1) ⊥ () = 0 := by
  rw [modifiedCoefficient, if_neg]
  rintro ⟨m, hm⟩
  have h : Equiv.swap (0 : Fin 3) 1 = m * (m⁻¹ * Equiv.swap 0 1 * m) * m⁻¹ := by
    simp [mul_assoc]
  rw [Subgroup.mem_bot.1 hm, mul_one, mul_inv_cancel] at h
  exact absurd h (by decide)

/-- Degenerate: `K = M(𝔸^S)`: `a^M(γ) = a^M(S, γ)`. -/
theorem modifiedCoefficient_top {Γ MS : Type*} [Group MS] (aS : Γ → ℂ) (γs : Γ → MS) (γ : Γ) :
    modifiedCoefficient aS γs ⊤ γ = aS γ := by
  rw [modifiedCoefficient, if_pos ⟨1, Subgroup.mem_top _⟩]

/-- Test (`S₃`, `n = (0 1 2)`, `δ` measures, `f = 1_{(0 2)}`): `n⁻¹ (0 1) n = (0 2)`, so
`ω((0 1), f) = 1` (`n (0 1) n⁻¹ = (1 2)` would give `0`). -/
theorem unipotentOrbitalIntegral_perm :
    unipotentOrbitalIntegral (Measure.dirac ()) (Measure.dirac 1) (fun _ => finRotate 3)
      (Equiv.swap 0 1) (fun σ => if σ = Equiv.swap 0 2 then 1 else 0) = 1 := by
  simp only [unipotentOrbitalIntegral, integral_dirac]
  rw [if_pos (by decide)]

/-- Degenerate (`γ ∈ Z_F`, the case the source excludes): `ω(γ, f) = |N| |K| f(γ)`. -/
theorem unipotentOrbitalIntegral_of_mem_center {G X : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace X] (dn : Measure X) (dk : Measure G) (n : X → G) (γ : G)
    (hγ : γ ∈ Subgroup.center G) (f : G → ℂ) :
    unipotentOrbitalIntegral dn dk n γ f = (dn.real Set.univ * dk.real Set.univ : ℝ) * f γ := by
  have hc : ∀ k x, k⁻¹ * (n x)⁻¹ * γ * n x * k = γ := fun k x => by
    rw [mul_assoc (k⁻¹ * (n x)⁻¹), (Subgroup.mem_center_iff.1 hγ (n x)).symm]
    rw [mul_assoc k⁻¹, ← mul_assoc (n x)⁻¹, inv_mul_cancel, one_mul]
    rw [mul_assoc, ← Subgroup.mem_center_iff.1 hγ k, inv_mul_cancel_left]
  simp only [unipotentOrbitalIntegral, hc, integral_const, Complex.real_smul]
  push_cast
  ring

/-- As in `unipotentOrbitalIntegral_perm` with `λ = e²`: `ω₁ = log e² · 1 = 2`. -/
theorem logUnipotentOrbitalIntegral_perm :
    logUnipotentOrbitalIntegral (Measure.dirac ()) (Measure.dirac 1) (fun _ => finRotate 3)
      (fun _ => Real.exp 2) (Equiv.swap 0 1) (fun σ => if σ = Equiv.swap 0 2 then 1 else 0) =
      2 := by
  simp only [logUnipotentOrbitalIntegral, integral_dirac, Real.log_exp]
  rw [if_pos (by decide)]
  norm_num

/-- Degenerate: `λ = 1` (`log λ = 0`): `ω₁ = 0`. -/
theorem logUnipotentOrbitalIntegral_one {G X : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace X] (dn : Measure X) (dk : Measure G) (n : X → G) (γ : G) (f : G → ℂ) :
    logUnipotentOrbitalIntegral dn dk n (fun _ => 1) γ f = 0 := by
  simp [logUnipotentOrbitalIntegral]

/-- `Γ_reg,ell = {true}` in `Γ = Bool`, `a^G = (2, 5)`, `f_G = 3`: `I_reg,ell = 6`
(not `21`, the sum over all classes, nor `3` without `a^G`). -/
theorem regularEllipticPart_example :
    regularEllipticPart {true} (fun γ => if γ then (2 : ℂ) else 5) (fun _ => 3) = 6 := by
  rw [regularEllipticPart, finsum_mem_singleton]
  norm_num

/-- Degenerate: no regular elliptic classes: `I_reg,ell = 0`. -/
theorem regularEllipticPart_empty {Γ : Type*} (a fG : Γ → ℂ) : regularEllipticPart ∅ a fG = 0 :=
  finsum_mem_empty

/-- `E_ell(G) = Bool`, `ι = (1, 2)`, `Ŝ' = (1, 3)`, transfers `id`:
`I = 1·1 + 2·3 = 7` has these stable components. -/
theorem isStableComponent_example :
    IsStableComponent (SI := fun _ : Bool => ℂ) Set.univ (fun G' => if G' then (1 : ℚ) else 2)
      (fun G' => (if G' then (1 : ℂ) else 3) • LinearMap.id) (fun _ => LinearMap.id)
      ((7 : ℂ) • LinearMap.id) := by
  intro f
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype, Fintype.sum_bool]
  simp
  ring

/-- Non-instance: the same family is not a stabilization of `I = 4` (the sum without `ι`). -/
theorem not_isStableComponent_example :
    ¬ IsStableComponent (SI := fun _ : Bool => ℂ) Set.univ (fun G' => if G' then (1 : ℚ) else 2)
      (fun G' => (if G' then (1 : ℂ) else 3) • LinearMap.id) (fun _ => LinearMap.id)
      ((4 : ℂ) • LinearMap.id) := by
  intro h
  have := h 1
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype, Fintype.sum_bool] at this
  norm_num at this

/-- Degenerate: `E_ell(G) = ∅`: `I` has stable components iff `I = 0`. -/
theorem isStableComponent_empty {𝔈 H : Type*} [AddCommGroup H] [Module ℂ H] {SI : 𝔈 → Type*}
    [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')] (ι : 𝔈 → ℚ)
    (S : ∀ G', Module.Dual ℂ (SI G')) (tr : ∀ G', H →ₗ[ℂ] SI G') (I : Module.Dual ℂ H) :
    IsStableComponent ∅ ι S tr I ↔ I = 0 := by
  simp [IsStableComponent, LinearMap.ext_iff]

/-- `reg = {true}`, `Δ(true, ·) = 2 δ_true`, `f_G = 16`: `f'^{G'}(true) = 32` matches;
the non-regular class `false` (where `f'^{G'} = 0 ≠ 32`) is not tested. -/
theorem isEndoscopicTransfer_example :
    Endoscopy.IsEndoscopicTransfer (H := Unit) (H' := Unit) {true}
      (fun _ => Finsupp.single true 2) (fun _ _ => 16) (fun _ δ' => if δ' then 32 else 0)
      () () := by
  intro δ' hδ'
  rw [Set.mem_singleton_iff.1 hδ', Finsupp.sum_single_index (by simp)]
  norm_num

/-- Non-instance: `f'^{G'}(true) = 16` (the transfer factor `2` dropped) is not a transfer. -/
theorem not_isEndoscopicTransfer_example :
    ¬ Endoscopy.IsEndoscopicTransfer (H := Unit) (H' := Unit) {true}
      (fun _ => Finsupp.single true 2) (fun _ _ => 16) (fun _ δ' => if δ' then 16 else 0)
      () () := by
  intro h
  have := h true rfl
  rw [Finsupp.sum_single_index (by simp)] at this
  norm_num at this

/-- Degenerate: with no `G`-regular classes every `f'` is a transfer of `f`. -/
theorem isEndoscopicTransfer_empty {H H' Γ Δ' : Type*} (Δ : Δ' → Γ →₀ ℂ) (O : H → Γ → ℂ)
    (SO : H' → Δ' → ℂ) (f : H) (f' : H') : Endoscopy.IsEndoscopicTransfer ∅ Δ O SO f f' := by
  simp [Endoscopy.IsEndoscopicTransfer]

end TraceFormula.StabilizationInnerFormSanity

