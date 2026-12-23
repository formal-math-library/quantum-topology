import Canon.NumberTheory.GaloisRepresentation.SemistableLAdic

open Polynomial TensorProduct

namespace SemistableLAdicSanity

section PK

variable {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks] (A : ValuationSubring Ks)
  (ℓ : ℕ) (ϖ : K)

/-- `P_{K,ℓ}` lies in the inertia group `I_K`. -/
theorem ellInertiaKernel_le_inertia : A.ellInertiaKernel ℓ ϖ ≤ A.inertiaSubgroup K :=
  fun _ h => h.1

/-- An element of `P_{K,ℓ}` fixes every `ℓ`-th root of the uniformiser. -/
theorem ellInertiaKernel_fixes_root {σ : A.decompositionSubgroup K}
    (hσ : σ ∈ A.ellInertiaKernel ℓ ϖ) {x : Ks} (hx : x ^ ℓ = algebraMap K Ks ϖ) :
    (σ : Ks ≃ₐ[K] Ks) x = x :=
  (mem_fixingSubgroup_iff _).1 hσ.2 x ⟨1, by simpa using hx⟩

/-- An inertia element fixing every `ℓ`-power root of the uniformiser lies in `P_{K,ℓ}`. -/
theorem mem_ellInertiaKernel {σ : A.decompositionSubgroup K} (hI : σ ∈ A.inertiaSubgroup K)
    (h : ∀ (n : ℕ) (x : Ks), x ^ ℓ ^ n = algebraMap K Ks ϖ → (σ : Ks ≃ₐ[K] Ks) x = x) :
    σ ∈ A.ellInertiaKernel ℓ ϖ :=
  ⟨hI, (mem_fixingSubgroup_iff _).2 fun x ⟨n, hx⟩ => h n x hx⟩

/-- Degenerate parameter `ϖ = 0`: the only `ℓ`-power root of `0` is `0`, so `P_{K,ℓ}(0) = I_K`. -/
theorem ellInertiaKernel_zero : A.ellInertiaKernel ℓ (0 : K) = A.inertiaSubgroup K := by
  refine le_antisymm (ellInertiaKernel_le_inertia A ℓ 0) fun σ hσ => ?_
  refine mem_ellInertiaKernel A ℓ 0 hσ fun n x hx => ?_
  rw [map_zero] at hx
  rw [eq_zero_of_pow_eq_zero hx, map_zero]

/-- Degenerate parameter `ℓ = 1`: the only `1`-power root of `ϖ` is `ϖ ∈ K`, fixed by all of
`D_A`, so `P_{K,1} = I_K`. -/
theorem ellInertiaKernel_one : A.ellInertiaKernel 1 ϖ = A.inertiaSubgroup K := by
  refine le_antisymm (ellInertiaKernel_le_inertia A 1 ϖ) fun σ hσ => ?_
  refine mem_ellInertiaKernel A 1 ϖ hσ fun n x hx => ?_
  rw [one_pow, pow_one] at hx
  rw [hx, AlgEquiv.commutes]

/-- Dependence on `ϖ`: multiplying `ϖ` by a unit `u` whose `ℓ`-power roots all exist and are fixed
by inertia (for `K` local and `ℓ ≠ p`, any unit of `𝒪_K`) can only enlarge `P_{K,ℓ}`; so, by
symmetry, `P_{K,ℓ}` does not depend on the uniformiser (characterisation 1). -/
theorem ellInertiaKernel_le_unit_mul (hℓ : ℓ ≠ 0) (u : K) (hu0 : u ≠ 0)
    (hroot : ∀ n : ℕ, ∃ y : Ks, y ^ ℓ ^ n = algebraMap K Ks u)
    (hfix : ∀ (n : ℕ) (y : Ks), y ^ ℓ ^ n = algebraMap K Ks u →
      ∀ g ∈ A.inertiaSubgroup K, (g : Ks ≃ₐ[K] Ks) y = y) :
    A.ellInertiaKernel ℓ ϖ ≤ A.ellInertiaKernel ℓ (u * ϖ) := by
  intro g hg
  refine mem_ellInertiaKernel A ℓ _ hg.1 fun n x hx => ?_
  obtain ⟨y, hy⟩ := hroot n
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero n hℓ)] at hy
    exact hu0 ((_root_.map_eq_zero_iff _ (algebraMap K Ks).injective).1 hy.symm)
  have h1 : (x / y) ^ ℓ ^ n = algebraMap K Ks ϖ := by
    rw [div_pow, hx, hy, map_mul, mul_div_cancel_left₀]
    exact (_root_.map_ne_zero _).2 hu0
  have h2 := (mem_fixingSubgroup_iff _).1 hg.2 (x / y) ⟨n, h1⟩
  have h3 := hfix n y hy g hg.1
  change (g : Ks ≃ₐ[K] Ks) (x / y) = x / y at h2
  calc (g : Ks ≃ₐ[K] Ks) x = (g : Ks ≃ₐ[K] Ks) (x / y * y) := by rw [div_mul_cancel₀ _ hy0]
    _ = x := by rw [map_mul, h2, h3, div_mul_cancel₀ _ hy0]

end PK

section Reduction

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type} [Group G] [TopologicalSpace G]

/-- Every representation of a finite discrete group has potentially good reduction. -/
theorem isPotentiallyGoodReduction_of_finite [Finite G] [DiscreteTopology G] (I : Subgroup G)
    (V : FDRep ℚ_[ℓ] G) : V.IsPotentiallyGoodReduction ℓ I :=
  ⟨fun _ => @continuous_of_discreteTopology _ _ _ _ (moduleTopology ℚ_[ℓ] V) _,
    (Set.toFinite (I : Set G)).image _⟩

/-- With trivial inertia, a continuous representation has potentially good reduction. -/
theorem isPotentiallyGoodReduction_bot (V : FDRep ℚ_[ℓ] G) (hV : PAdicHodge.IsContinuousRep ℓ V) :
    V.IsPotentiallyGoodReduction ℓ ⊥ :=
  ⟨hV, by rw [Subgroup.coe_bot]; exact (Set.finite_singleton _).image _⟩

/-- A semi-stable representation is potentially semi-stable. -/
theorem IsSemistable.isPotentiallyUnipotent {I : Subgroup G} {V : FDRep ℚ_[ℓ] G}
    (h : V.IsSemistable ℓ I) : PAdicHodge.IsPotentiallyUnipotent ℓ I V :=
  ⟨h.1, ⊤, fun g _ => h.2 g g.2⟩

/-- A continuous representation on which inertia acts trivially is semi-stable. -/
theorem isSemistable_of_trivial {I : Subgroup G} (V : FDRep ℚ_[ℓ] G)
    (hV : PAdicHodge.IsContinuousRep ℓ V) (h : ∀ g ∈ I, V.ρ g = 1) : V.IsSemistable ℓ I :=
  ⟨hV, fun g hg => by rw [h g hg, sub_self]; exact IsNilpotent.zero⟩

end Reduction

section Tate

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type} [Group G] (χ : G →* ℚ_[ℓ]ˣ) (κ : G → ℚ_[ℓ])

/-- In `V_ℓ(E)` the line `ℚ_ℓ e₁` is `ℚ_ℓ(1)`: `g e₁ = χ(g) e₁`. -/
theorem tateCurve_e₁ (hκ : ∀ g h, κ (g * h) = κ g + χ g * κ h) (g : G) :
    Representation.tateCurve χ κ hκ g ![1, 0] = ![(χ g : ℚ_[ℓ]), 0] := by
  ext i; fin_cases i <;> simp [Representation.tateCurve]

/-- In `V_ℓ(E)`, `g e₂ = e₂ + κ(g) e₁`: the extension class is `κ`. -/
theorem tateCurve_e₂ (hκ : ∀ g h, κ (g * h) = κ g + χ g * κ h) (g : G) :
    Representation.tateCurve χ κ hκ g ![0, 1] = ![κ g, 1] := by
  ext i; fin_cases i <;> simp [Representation.tateCurve]

/-- The quotient `V_ℓ(E) → ℚ_ℓ`, `v ↦ v₂`, is `G`-invariant. -/
theorem tateCurve_quotient (hκ : ∀ g h, κ (g * h) = κ g + χ g * κ h) (g : G) (v : Fin 2 → ℚ_[ℓ]) :
    Representation.tateCurve χ κ hκ g v 1 = v 1 := by
  simp [Representation.tateCurve, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The action on `B_ℓ` is multiplicative: `(gh)(b) = g(h(b))`. -/
theorem tateCurveAction_mul (hκ : ∀ g h, κ (g * h) = κ g + χ g * κ h) (g h : G) :
    tateCurveAction χ κ (g * h) = (tateCurveAction χ κ g).comp (tateCurveAction χ κ h) := by
  have hC : C (χ g : ℚ_[ℓ])⁻¹ * C (χ g : ℚ_[ℓ]) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (Units.ne_zero _), C_1]
  refine Polynomial.algHom_ext ?_
  simp only [AlgHom.comp_apply, tateCurveAction, aeval_X, map_add, aeval_C,
    Polynomial.algebraMap_eq, map_mul, Units.val_mul, mul_inv, hκ, Polynomial.smul_eq_C_mul]
  linear_combination (C (χ h : ℚ_[ℓ])⁻¹ * C (κ h)) * hC

/-- The identity of `G` acts trivially on `B_ℓ`. -/
theorem tateCurveAction_one (hκ : ∀ g h, κ (g * h) = κ g + χ g * κ h) :
    tateCurveAction χ κ 1 = AlgHom.id ℚ_[ℓ] ℚ_[ℓ][X] := by
  have h1 : κ 1 = 0 := by simpa using hκ 1 1
  refine Polynomial.algHom_ext ?_
  simp [tateCurveAction, h1]

/-- The monodromy operator has the source's sign: `N(u) = -1`. -/
theorem tateCurveMonodromy_X : tateCurveMonodromy (X : ℚ_[ℓ][X]) = -1 := by
  simp [tateCurveMonodromy]

/-- `N` kills the constants `ℚ_ℓ ⊂ B_ℓ`. -/
theorem tateCurveMonodromy_C (a : ℚ_[ℓ]) : tateCurveMonodromy (C a) = 0 := by
  simp [tateCurveMonodromy]

/-- `N : B_ℓ → B_ℓ(-1)` is `G`-equivariant: `N(g b) = χ(g)⁻¹ g(N b)`. -/
theorem tateCurveMonodromy_action (g : G) (b : ℚ_[ℓ][X]) :
    tateCurveMonodromy (tateCurveAction χ κ g b) =
      (χ g : ℚ_[ℓ])⁻¹ • tateCurveAction χ κ g (tateCurveMonodromy b) := by
  simp [tateCurveMonodromy, tateCurveAction, ← comp_eq_aeval, derivative_comp]

/-- `V_n`: `t` sends `u` to `u + 1` (the Jordan block; `g` to `u + t(g)`). -/
theorem indecomposableSemistable_X (t : G →* Multiplicative ℤ_[ℓ]) (g : G) :
    (Representation.indecomposableSemistable t 2 g
      ⟨X, mem_degreeLT.2 (by rw [degree_X]; exact WithBot.coe_lt_coe.2 (by norm_num))⟩ :
        ℚ_[ℓ][X]) = X + C ((Multiplicative.toAdd (t g) : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  simp [Representation.indecomposableSemistable, taylor_X]

/-- `V_n`: the constants form the fixed line `ℚ_ℓ ⊂ V_n`. -/
theorem indecomposableSemistable_C (t : G →* Multiplicative ℤ_[ℓ]) (g : G) (a : ℚ_[ℓ]) :
    (Representation.indecomposableSemistable t 1 g
      ⟨C a, mem_degreeLT.2 ((degree_C_le).trans_lt (WithBot.coe_lt_coe.2 zero_lt_one))⟩ :
        ℚ_[ℓ][X]) = C a := by
  simp [Representation.indecomposableSemistable, taylor_C]

/-- `V_n` has dimension `n`. -/
theorem finrank_indecomposableSemistable (n : ℕ) :
    Module.finrank ℚ_[ℓ] (degreeLT ℚ_[ℓ] n) = n :=
  (degreeLTEquiv ℚ_[ℓ] n).finrank_eq.trans (Module.finrank_fin_fun _)

end Tate

section Kummer

open PerfectoidTilt.CompatibleRoots

variable {ℓ : ℕ} [Fact ℓ.Prime] {K Ks : Type} [Field K] [Field Ks] [Algebra K Ks]
  {ε : PerfectoidTilt.CompatibleRoots Ks ℓ 1} (hε : ∀ n, IsPrimitiveRoot (ε.root n) (ℓ ^ n))

/-- The Kummer cocycle is a `χ`-cocycle: `κ_q(στ) = κ_q(σ) + χ(σ) κ_q(τ)`. -/
theorem padicKummerCocycle_mul {q : K} (hq : q ≠ 0)
    (c : PerfectoidTilt.CompatibleRoots Ks ℓ (algebraMap K Ks q)) (σ τ : Ks ≃ₐ[K] Ks) :
    c.padicKummerCocycle hq hε (σ * τ) = c.padicKummerCocycle hq hε σ +
      (cyclotomicCharacterGal ℓ ℚ_[ℓ] K Ks σ : ℚ_[ℓ]) * c.padicKummerCocycle hq hε τ := by
  have : ∀ i, HasEnoughRootsOfUnity Ks (ℓ ^ i) := fun i =>
    ⟨⟨_, hε i⟩, rootsOfUnity.isCyclic _ _⟩
  have ha : kummerExponent hq c hε (σ * τ) = kummerExponent hq c hε σ +
      (cyclotomicCharacter Ks ℓ (MulSemiringAction.toRingAut (Ks ≃ₐ[K] Ks) Ks σ) : ℤ_[ℓ]) *
        kummerExponent hq c hε τ := by
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [map_add, map_mul, toZModPow_kummerExponent, toZModPow_kummerExponent,
      toZModPow_kummerExponent, ← ZMod.natCast_zmod_val (PadicInt.toZModPow n _),
      ← ZMod.natCast_zmod_val (kummerExponentMod hq c hε τ n),
      ← ZMod.natCast_zmod_val (kummerExponentMod hq c hε σ n), ← Nat.cast_mul, ← Nat.cast_add]
    refine (natCast_eq_kummerExponentMod hq c hε ?_).symm
    have hτ : (ε.root n ^ (kummerExponentMod hq c hε τ n).val) ^ ℓ ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, (hε n).pow_eq_one, one_pow]
    rw [pow_add, pow_kummerExponentMod, pow_mul', ← cyclotomicCharacter.spec ℓ _ _ hτ,
      MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply_apply,
      pow_kummerExponentMod, kummerCocycle_root, kummerCocycle_root, kummerCocycle_root,
      AlgEquiv.smul_def, AlgEquiv.mul_apply, map_mul, map_inv₀]
    rcases eq_or_ne (c.root n) 0 with h | h
    · rw [h, inv_zero, mul_zero, mul_zero, zero_mul]
    · rw [mul_comm, mul_assoc, inv_mul_cancel_left₀ ((_root_.map_ne_zero σ).2 h)]
  rw [padicKummerCocycle, padicKummerCocycle, padicKummerCocycle, ha, PadicInt.coe_add,
    PadicInt.coe_mul]
  rfl

/-- Degenerate Tate parameter `q = 1` with `q^{1/ℓⁿ} = ζ_{ℓⁿ}`: the Kummer cocycle is `χ - 1`, a
coboundary, so `V_ℓ(E_1)` is split. -/
theorem padicKummerCocycle_one (c : PerfectoidTilt.CompatibleRoots Ks ℓ (algebraMap K Ks 1))
    (hc : ∀ n, c.root n = ε.root n) (σ : Ks ≃ₐ[K] Ks) :
    c.padicKummerCocycle one_ne_zero hε σ =
      (cyclotomicCharacterGal ℓ ℚ_[ℓ] K Ks σ : ℚ_[ℓ]) - 1 := by
  have : ∀ i, HasEnoughRootsOfUnity Ks (ℓ ^ i) := fun i =>
    ⟨⟨_, hε i⟩, rootsOfUnity.isCyclic _ _⟩
  have ha : kummerExponent one_ne_zero c hε σ =
      (cyclotomicCharacter Ks ℓ (MulSemiringAction.toRingAut (Ks ≃ₐ[K] Ks) Ks σ) : ℤ_[ℓ]) - 1 := by
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [toZModPow_kummerExponent, ← ZMod.natCast_zmod_val (PadicInt.toZModPow n _)]
    refine (natCast_eq_kummerExponentMod one_ne_zero c hε ?_).symm
    have hσ := cyclotomicCharacter.spec ℓ (MulSemiringAction.toRingAut (Ks ≃ₐ[K] Ks) Ks σ) _
      (hε n).pow_eq_one
    rw [MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply_apply,
      AlgEquiv.smul_def] at hσ
    rw [kummerCocycle_root, hc, hσ, eq_mul_inv_iff_mul_eq₀ ((hε n).ne_zero (NeZero.ne _)),
      ← pow_succ, ((hε n).isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq,
      ← (hε n).eq_orderOf, ← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, map_sub, map_one, Nat.cast_one, sub_add_cancel]
    rfl
  rw [padicKummerCocycle, ha, PadicInt.coe_sub, PadicInt.coe_one]
  rfl

/-- `κ_q(σ) = 0` when `σ` fixes every `q^{1/ℓⁿ}`. -/
theorem padicKummerCocycle_eq_zero {q : K} (hq : q ≠ 0)
    (c : PerfectoidTilt.CompatibleRoots Ks ℓ (algebraMap K Ks q)) (σ : Ks ≃ₐ[K] Ks)
    (hσ : ∀ n, σ (c.root n) = c.root n) : c.padicKummerCocycle hq hε σ = 0 := by
  have ha : kummerExponent hq c hε σ = 0 := by
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [toZModPow_kummerExponent, map_zero, ← Nat.cast_zero]
    refine (natCast_eq_kummerExponentMod hq c hε ?_).symm
    have h0 : c.root n ≠ 0 := fun h => by
      have h' := c.root_pow_pow n
      rw [h, zero_pow (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)] at h'
      exact hq ((_root_.map_eq_zero_iff _ (algebraMap K Ks).injective).1 h'.symm)
    rw [pow_zero, kummerCocycle_root, hσ, mul_inv_cancel₀ h0]
  rw [padicKummerCocycle, ha, PadicInt.coe_zero]

end Kummer

section DN

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type} [Group G] [TopologicalSpace G] {I : Subgroup G}
  {χ : G →* ℚ_[ℓ]ˣ}

/-- `1 ⊗ v ∈ D_ℓ(V)` as soon as some open normal subgroup of `I_K` fixes `v`. -/
theorem one_tmul_mem_tateD (κ : G → ℚ_[ℓ]) (V : FDRep ℚ_[ℓ] G) (H : OpenNormalSubgroup I) (v : V)
    (hv : ∀ σ ∈ (H : Subgroup I), V.ρ σ v = v) : (1 : ℚ_[ℓ][X]) ⊗ₜ v ∈ V.tateD I χ κ := by
  refine Submodule.mem_iSup_of_mem H ?_
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro σ hσ
  simp [TensorProduct.map_tmul, hv σ hσ]

/-- Every `H`-invariant of `B_ℓ ⊗ V`, for `H` open normal in `I_K`, lies in `D_ℓ(V)`. -/
theorem mem_tateD_of_invariant (κ : G → ℚ_[ℓ]) (V : FDRep ℚ_[ℓ] G) (H : OpenNormalSubgroup I)
    (x : ℚ_[ℓ][X] ⊗[ℚ_[ℓ]] V)
    (hx : ∀ σ ∈ (H : Subgroup I),
      TensorProduct.map (tateCurveAction χ κ (σ : G)).toLinearMap (V.ρ σ) x = x) :
    x ∈ V.tateD I χ κ := by
  refine Submodule.mem_iSup_of_mem H ?_
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  exact hx

/-- Exclusion: if `χ` is trivial on `I_K`, `v ≠ 0` is `I_K`-fixed and `κ` is non-zero somewhere on
every open normal subgroup of `I_K`, then `u ⊗ v ∉ D_ℓ(V)` (`σ` moves it by `κ(σ) (1 ⊗ v)`). -/
theorem X_tmul_not_mem_tateD (κ : G → ℚ_[ℓ]) (V : FDRep ℚ_[ℓ] G) (v : V) (hv0 : v ≠ 0)
    (hχ : ∀ g ∈ I, χ g = 1) (hv : ∀ g ∈ I, V.ρ g v = v)
    (hκ : ∀ H : OpenNormalSubgroup I, ∃ σ ∈ (H : Subgroup I), κ (σ : G) ≠ 0) :
    (X : ℚ_[ℓ][X]) ⊗ₜ v ∉ V.tateD I χ κ := by
  intro hx
  have : Nonempty (OpenNormalSubgroup I) := ⟨{ toSubgroup := ⊤, isOpen' := isOpen_univ }⟩
  rw [FDRep.tateD, Submodule.mem_iSup_of_directed] at hx
  · obtain ⟨H, hH⟩ := hx
    obtain ⟨σ, hσH, hσ⟩ := hκ H
    have h := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hH σ) hσH)
    rw [LinearMap.sub_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, hv σ σ.2, tateCurveAction, aeval_X, hχ σ σ.2, Units.val_one,
      inv_one, one_smul, TensorProduct.add_tmul, add_sub_cancel_left] at h
    have h' := congrArg ((TensorProduct.lid ℚ_[ℓ] V).toLinearMap ∘ₗ
      TensorProduct.map (lcoeff ℚ_[ℓ] 0) LinearMap.id) h
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, lcoeff_apply, coeff_C_zero,
      LinearMap.id_apply, TensorProduct.lid_tmul, map_zero] at h'
    exact hσ ((smul_eq_zero.1 h').resolve_right hv0)
  · intro H₁ H₂
    refine ⟨H₁ ⊓ H₂, ?_, ?_⟩
    · exact biInf_mono fun σ hσ => (inf_le_left : H₁ ⊓ H₂ ≤ H₁) hσ
    · exact biInf_mono fun σ hσ => (inf_le_right : H₁ ⊓ H₂ ≤ H₂) hσ

/-- Degenerate case: with `κ = 0` and `χ`, `ρ` trivial on `I_K`, every element of `B_ℓ ⊗ V` is
`I_K`-invariant, so `D_ℓ(V) = B_ℓ ⊗ V`. -/
theorem tateD_eq_top (V : FDRep ℚ_[ℓ] G) (hχ : ∀ g ∈ I, χ g = 1) (hρ : ∀ g ∈ I, V.ρ g = 1) :
    V.tateD I χ 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem
    ({ toSubgroup := ⊤, isOpen' := isOpen_univ } : OpenNormalSubgroup I) ?_
  refine (Submodule.mem_iInf _).2 fun σ => (Submodule.mem_iInf _).2 fun _ => ?_
  have h : tateCurveAction χ 0 (σ : G) = AlgHom.id ℚ_[ℓ] ℚ_[ℓ][X] := by
    refine Polynomial.algHom_ext ?_
    rw [tateCurveAction, aeval_X, hχ σ σ.2, Units.val_one, inv_one, one_smul, Pi.zero_apply,
      C_0, add_zero, AlgHom.id_apply]
  rw [LinearMap.mem_ker, h, hρ σ σ.2, AlgHom.toLinearMap_id, Module.End.one_eq_id,
    TensorProduct.map_id, LinearMap.sub_apply, LinearMap.id_apply, sub_self]

/-- If `g` acts trivially on `D` but `χ(g) ≠ 1`, then `N = 0` (the twist in `N : D → D(-1)`). -/
theorem DNPair.N_eq_zero (P : DNPair ℓ I χ) (g : G) (hρ : P.D.ρ g = 1) (hχ : (χ g : ℚ_[ℓ]) ≠ 1) :
    P.N = 0 := by
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun (P.N_comp g) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hρ, Module.End.one_apply] at h
  have hc : (χ g : ℚ_[ℓ])⁻¹ ≠ 1 := by rwa [Ne, inv_eq_one]
  have h0 : ((χ g : ℚ_[ℓ])⁻¹ - 1) • P.N v = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
  rw [LinearMap.zero_apply]
  exact (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hc)

/-- `N` is not the identity on a nonzero `D` (nilpotency). -/
theorem DNPair.N_ne_one (P : DNPair ℓ I χ) {v : P.D} (hv : v ≠ 0) : P.N ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := P.isNilpotent_N
  rw [h, one_pow] at hk
  exact hv (by simpa using LinearMap.congr_fun hk v)

/-- `V_ℓ(D, N) = Ker N` is stable under the diagonal action `tateCurveAction χ κ g ⊗ ρ(g)`, for
every `κ`: `N(g x) = χ(g)⁻¹ g(N x)`. -/
theorem DNPair.map_mem_ker_tensorMonodromy (P : DNPair ℓ I χ) (κ : G → ℚ_[ℓ]) (g : G)
    {x : ℚ_[ℓ][X] ⊗[ℚ_[ℓ]] P.D} (hx : x ∈ LinearMap.ker P.tensorMonodromy) :
    TensorProduct.map (tateCurveAction χ κ g).toLinearMap (P.D.ρ g) x ∈
      LinearMap.ker P.tensorMonodromy := by
  have hT (y : ℚ_[ℓ][X] ⊗[ℚ_[ℓ]] P.D) :
      P.tensorMonodromy (TensorProduct.map (tateCurveAction χ κ g).toLinearMap (P.D.ρ g) y) =
        (χ g : ℚ_[ℓ])⁻¹ • TensorProduct.map (tateCurveAction χ κ g).toLinearMap (P.D.ρ g)
          (P.tensorMonodromy y) := by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, smul_zero]
    | tmul b d =>
      have hB : tateCurveMonodromy (tateCurveAction χ κ g b) =
          (χ g : ℚ_[ℓ])⁻¹ • tateCurveAction χ κ g (tateCurveMonodromy b) := by
        simp [tateCurveMonodromy, tateCurveAction, ← comp_eq_aeval, derivative_comp]
      have hN : P.N (P.D.ρ g d) = (χ g : ℚ_[ℓ])⁻¹ • P.D.ρ g (P.N d) :=
        LinearMap.congr_fun (P.N_comp g) d
      simp only [DNPair.tensorMonodromy, LinearMap.add_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, AlgHom.toLinearMap_apply, hB, hN, map_add, smul_add,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add, smul_add]
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hT, hx, map_zero, smul_zero]

/-- `u ⊗ Nδ + 1 ⊗ δ ∈ V_ℓ(D, N)` when `N²δ = 0` (the copy of `V_2` in `B_ℓ ⊗ D`). -/
theorem DNPair.tmul_mem_tateV (P : DNPair ℓ I χ) (δ : P.D) (hδ : P.N (P.N δ) = 0) :
    (X : ℚ_[ℓ][X]) ⊗ₜ P.N δ + (1 : ℚ_[ℓ][X]) ⊗ₜ δ ∈ LinearMap.ker P.tensorMonodromy := by
  rw [LinearMap.mem_ker]
  simp [DNPair.tensorMonodromy, tateCurveMonodromy, TensorProduct.map_tmul, hδ,
    TensorProduct.neg_tmul]

/-- `1 ⊗ δ ∈ V_ℓ(D, N)` when `Nδ = 0`. -/
theorem DNPair.one_tmul_mem_tateV (P : DNPair ℓ I χ) (δ : P.D) (hδ : P.N δ = 0) :
    (1 : ℚ_[ℓ][X]) ⊗ₜ δ ∈ LinearMap.ker P.tensorMonodromy := by
  rw [LinearMap.mem_ker]
  simp [DNPair.tensorMonodromy, tateCurveMonodromy, TensorProduct.map_tmul, hδ]

/-- The `G_K`-action on `V_ℓ(D, N)` on the copy of `V_2`: for `N²δ = 0` and `δ' = ρ(g)δ`, `g` sends
`u ⊗ Nδ + 1 ⊗ δ` to `u ⊗ Nδ' + 1 ⊗ (δ' + κ(g) Nδ')`. The twist `χ` cancels between `B_ℓ` and `D`,
and the extension class `κ` is the unipotent part. -/
theorem DNPair.tateV_apply_tmul (κ : G → ℚ_[ℓ]) (hκ : ∀ g h, κ (g * h) = κ g + χ g * κ h)
    (P : DNPair ℓ I χ) (δ : P.D) (hδ : P.N (P.N δ) = 0) (g : G) :
    (P.tateV κ hκ g ⟨_, DNPair.tmul_mem_tateV P δ hδ⟩ : ℚ_[ℓ][X] ⊗[ℚ_[ℓ]] P.D) =
      (X : ℚ_[ℓ][X]) ⊗ₜ P.N (P.D.ρ g δ) +
        (1 : ℚ_[ℓ][X]) ⊗ₜ (P.D.ρ g δ + κ g • P.N (P.D.ρ g δ)) := by
  have hN : P.D.ρ g (P.N δ) = (χ g : ℚ_[ℓ]) • P.N (P.D.ρ g δ) := by
    have h : P.N (P.D.ρ g δ) = (χ g : ℚ_[ℓ])⁻¹ • P.D.ρ g (P.N δ) :=
      LinearMap.congr_fun (P.N_comp g) δ
    rw [h, smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]
  change TensorProduct.map (tateCurveAction χ κ g).toLinearMap (P.D.ρ g)
    ((X : ℚ_[ℓ][X]) ⊗ₜ P.N δ + (1 : ℚ_[ℓ][X]) ⊗ₜ δ) = _
  rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, map_one, tateCurveAction, aeval_X, hN, TensorProduct.smul_tmul,
    smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul, TensorProduct.add_tmul,
    ← mul_one (C (κ g)), ← smul_eq_C_mul, TensorProduct.smul_tmul, TensorProduct.tmul_add]
  abel

/-- The `(D, N)`-pair with the same `D` and `N = 0`. -/
noncomputable def DNPair.withZeroN (P : DNPair ℓ I χ) : DNPair ℓ I χ where
  D := P.D
  isPotentiallyGoodReduction := P.isPotentiallyGoodReduction
  N := 0
  N_comp g := by rw [LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]
  isNilpotent_N := IsNilpotent.zero

/-- Morphisms of `C` commute with `N`: the identity of `D` is a morphism `(D, N) → (D, 0)` exactly
when `N = 0`. -/
theorem DNPair.exists_hom_withZeroN_iff (P : DNPair ℓ I χ) :
    (∃ f : P ⟶ (DNPair.withZeroN P), f.hom = CategoryTheory.CategoryStruct.id P.D) ↔ P.N = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have h := f.comm
    rw [hf] at h
    exact h
  · intro h
    exact ⟨(⟨CategoryTheory.CategoryStruct.id P.D, by rw [h]; rfl⟩ :
      DNPair.Hom P (DNPair.withZeroN P)), rfl⟩

/-- Composition in `C` is composition of the underlying linear maps. -/
theorem DNPair.comp_hom_apply {P Q R : DNPair ℓ I χ} (f : P ⟶ Q) (g : Q ⟶ R) (x : P.D) :
    (CategoryTheory.CategoryStruct.comp f g).hom.hom.hom.hom x =
      g.hom.hom.hom.hom (f.hom.hom.hom.hom x) := rfl

end DN

section Elementary

variable {k : Type*} [Field k] [Fintype k] {Ω : Type*} [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω] {W : Type*} [Group W] [TopologicalSpace W]
  {π : W →* Gal(Ω/k)} {E : Type*} [Field E] [CharZero E] {V : Type*} [AddCommGroup V] [Module E V]
  [FiniteDimensional E V]

/-- The elementary representation attached to a semisimple `V` pure of weight `w` is elementary
and pure of weight `w + r` in the sense of `WeilDeligneRep.IsElementaryPure`. -/
theorem elementary_isElementaryPure (σ : Representation E π.weilGroup V)
    (hσ : σ.IsWeilContinuous π) (w : ℤ) (hw : σ.IsWeilPureOfWeight w)
    (hs : σ.IsSemisimpleRepresentation) (r : ℕ) :
    (WeilDeligneRep.elementary σ hσ r).IsElementaryPure w r := by
  refine ⟨V, inferInstance, inferInstance, inferInstance, σ, hσ, hw, hs, LinearEquiv.refl E _,
    fun g v i => rfl, fun v i => ?_⟩
  by_cases h : (i : ℕ) + 1 < r + 1
  · have h' : (i : ℕ) < r := by omega
    simp [WeilDeligneRep.elementary, h, h']
  · have h' : ¬(i : ℕ) < r := by omega
    simp [WeilDeligneRep.elementary, h, h']

/-- For `r = 1`, `N(v₀, v₁) = (v₁, 0)`: the shift goes down in the twist. -/
theorem elementary_N_one (σ : Representation E π.weilGroup V) (hσ : σ.IsWeilContinuous π)
    (v : Fin 2 → V) : (WeilDeligneRep.elementary σ hσ 1).N v 0 = v 1 := by
  simp [WeilDeligneRep.elementary]

end Elementary

section TateModel

/-- The group `G = ℤ × {±1}` of the model: Frobenius times a finite inertia quotient. -/
abbrev TateModelGroup : Type := Multiplicative ℤ × ℤˣ

/-- The inertia subgroup `I = {0} × {±1}` of `TateModelGroup`. -/
def tateModelInertia : Subgroup TateModelGroup := (MonoidHom.fst _ _).ker

/-- The unramified character `χ(n, s) = 2ⁿ ∈ ℚ₃ˣ` (the cyclotomic character for `q = 2`). -/
noncomputable def tateModelChi : TateModelGroup →* ℚ_[3]ˣ :=
  (zpowersHom ℚ_[3]ˣ (Units.mk0 2 two_ne_zero)).comp (MonoidHom.fst _ _)

/-- The quadratic inertia character `ε(n, s) = s`. -/
noncomputable def tateModelEps : TateModelGroup →* ℚ_[3]ˣ :=
  (Units.map (Int.castRingHom ℚ_[3]).toMonoidHom).comp (MonoidHom.snd _ _)

/-- The diagonal representation `g ↦ diag(ε(g) χ(g), ε(g))` on `ℚ₃²`. -/
noncomputable def tateModelRep : Representation ℚ_[3] TateModelGroup (Fin 2 → ℚ_[3]) where
  toFun g := LinearMap.pi fun i => (((tateModelEps g : ℚ_[3]) *
    if i = 0 then (tateModelChi g : ℚ_[3]) else 1) • LinearMap.proj i)
  map_one' := LinearMap.ext fun v => funext fun i => by simp
  map_mul' g h := LinearMap.ext fun v => funext fun i => by
    fin_cases i <;> simp <;> ring

/-- The monodromy `N_t(v₀, v₁) = (v₁, 0)`, i.e. `N_t e₁ = e₀`, `N_t e₀ = 0`. -/
noncomputable def tateModelN : Module.End ℚ_[3] (Fin 2 → ℚ_[3]) :=
  LinearMap.pi fun i => if i = 0 then LinearMap.proj 1 else 0

/-- `N_t² = 0`. -/
theorem tateModelN_sq : tateModelN * tateModelN = 0 :=
  LinearMap.ext fun v => funext fun i => by
    fin_cases i <;> simp [tateModelN]

/-- `N_t e₁ = e₀`. -/
theorem tateModelN_e₁ : tateModelN ![0, 1] = ![1, 0] :=
  funext fun i => by fin_cases i <;> simp [tateModelN]

/-- The inertia element `(0, -1)` acts on `e₁` by `-1`. -/
theorem tateModelRep_e₁ : tateModelRep ((1 : Multiplicative ℤ), -1) ![0, 1] = ![0, -1] :=
  funext fun i => by fin_cases i <;> simp [tateModelRep, tateModelEps]

/-- The quadratic twist of the Tate curve's `(D, N)`-pair: `D = ℚ₃(ε χ) ⊕ ℚ₃(ε)`, inertia
acting through `{±1}` (potentially good, not good, reduction), `N_t e₁ = e₀` nonzero with
`N_t² = 0`. See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 14. -/
noncomputable def tateModelDNPair : DNPair 3 tateModelInertia tateModelChi where
  D := FDRep.of tateModelRep
  isPotentiallyGoodReduction := by
    refine ⟨fun v => ?_, Set.Finite.image _ ?_⟩
    · let _ : TopologicalSpace (FDRep.of tateModelRep) := moduleTopology ℚ_[3] _
      exact continuous_of_discreteTopology
    · refine (Set.finite_singleton (1 : Multiplicative ℤ)).prod Set.finite_univ |>.subset ?_
      rintro ⟨a, b⟩ h
      exact ⟨h, Set.mem_univ _⟩
  N := tateModelN
  N_comp g := LinearMap.ext fun v => funext fun i => by
    fin_cases i
    · simp [tateModelN, FDRep.of_ρ', tateModelRep]; field_simp
    · simp [tateModelN, FDRep.of_ρ', tateModelRep]
  isNilpotent_N := ⟨2, by rw [pow_two]; exact tateModelN_sq⟩

/-- The model is non-degenerate: `N ≠ 0`. -/
theorem tateModelDNPair_N_ne_zero : tateModelDNPair.N ≠ 0 := fun h => by
  have h1 : tateModelN ![0, 1] = 0 := LinearMap.congr_fun h _
  have := congrFun (tateModelN_e₁.symm.trans h1) 0
  simp at this

/-- The model is non-degenerate: `χ` is nontrivial and inertia acts nontrivially. -/
theorem tateModel_nondegenerate : (tateModelChi (Multiplicative.ofAdd 1, 1) : ℚ_[3]) = 2 ∧
    tateModelDNPair.D.ρ ((1 : Multiplicative ℤ), -1) ≠ 1 := by
  refine ⟨by simp [tateModelChi], fun h => ?_⟩
  have h1 : tateModelRep ((1 : Multiplicative ℤ), -1) ![0, 1] = ![0, 1] :=
    LinearMap.congr_fun h _
  have := congrFun (tateModelRep_e₁.symm.trans h1) 1
  norm_num at this

/-- The line `ℚ₃(ε χ)`: `g` acts by `ε(g) χ(g)`. -/
noncomputable def tateModelLineRep : Representation ℚ_[3] TateModelGroup ℚ_[3] where
  toFun g := ((tateModelEps g : ℚ_[3]) * (tateModelChi g : ℚ_[3])) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp; ring

/-- The sub-pair `(ℚ₃(ε χ), 0)` of the model: the kernel line `ℚ₃ e₀` of `N_t`. -/
noncomputable def tateModelLinePair : DNPair 3 tateModelInertia tateModelChi where
  D := FDRep.of tateModelLineRep
  isPotentiallyGoodReduction := by
    refine ⟨fun v => ?_, Set.Finite.image _ ?_⟩
    · let _ : TopologicalSpace (FDRep.of tateModelLineRep) := moduleTopology ℚ_[3] _
      exact continuous_of_discreteTopology
    · refine (Set.finite_singleton (1 : Multiplicative ℤ)).prod Set.finite_univ |>.subset ?_
      rintro ⟨a, b⟩ h
      exact ⟨h, Set.mem_univ _⟩
  N := 0
  N_comp g := by rw [LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]
  isNilpotent_N := IsNilpotent.zero

/-- The inclusion `a ↦ a e₀` intertwines `ℚ₃(ε χ)` with the model's representation. -/
theorem tateModelRep_single (g : TateModelGroup) (a : ℚ_[3]) :
    tateModelRep g (Pi.single 0 a) = Pi.single 0 (tateModelLineRep g a) :=
  funext fun i => by fin_cases i <;> simp [tateModelRep, tateModelLineRep]

/-- A morphism of the category `C` of `(D, N)`-pairs (Fontaine–Ouyang p. 14): the inclusion
`(ℚ₃(ε χ), 0) → (D, N)` of the kernel line `ℚ₃ e₀ = Ker N_t` into the quadratic twist of the Tate
curve's pair, `a ↦ a e₀`; `G`-equivariant, and `N_t (a e₀) = 0`. Injective, not an isomorphism. -/
noncomputable def tateModelKerHom : DNPair.Hom tateModelLinePair tateModelDNPair where
  hom := ⟨CategoryTheory.InducedCategory.homMk
      (ModuleCat.ofHom (LinearMap.single ℚ_[3] (fun _ => ℚ_[3]) 0)),
    fun g => by
      ext1
      refine LinearMap.ext fun (a : ℚ_[3]) => ?_
      change Pi.single 0 (tateModelLineRep g a) = tateModelRep g (Pi.single 0 a)
      exact (tateModelRep_single g a).symm⟩
  comm := LinearMap.ext fun (a : ℚ_[3]) => by
    change Pi.single (0 : Fin 2) (0 : ℚ_[3]) = tateModelN (Pi.single 0 a)
    funext i
    fin_cases i <;> simp [tateModelN]

/-- The model morphism is non-degenerate: it sends `1` to `e₀ ≠ 0`, and `e₁` is not in its image,
so it is nonzero and not an isomorphism. -/
theorem tateModelKerHom_nondegenerate :
    tateModelKerHom.hom.hom.hom.hom (1 : ℚ_[3]) = (Pi.single 0 1 : Fin 2 → ℚ_[3]) ∧
      ∀ a : ℚ_[3], tateModelKerHom.hom.hom.hom.hom a ≠ (Pi.single 1 1 : Fin 2 → ℚ_[3]) := by
  refine ⟨rfl, fun a h => ?_⟩
  have h' : (Pi.single 0 a : Fin 2 → ℚ_[3]) = Pi.single 1 1 := h
  have := congrFun h' 1
  simp at this

end TateModel

end SemistableLAdicSanity
