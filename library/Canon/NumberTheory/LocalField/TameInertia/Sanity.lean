import Canon.NumberTheory.LocalField.TameInertia

noncomputable section

open IsLocalRing

/-- Degenerate case: the trivial representation of any topological group on `ℚ̄_ℓ^n` is a
continuous `ℓ`-adic representation (matrix coefficients `0, 1 ∈ ℚ_ℓ`, constant). Catches a
definition asking for a nontrivial action or coefficients outside every finite extension.
Catalogue: rt-def-continuous-ell-adic-galois-representation-local-galois-inert. -/
theorem isContinuousEllAdic_trivial (ℓ n : ℕ) [Fact ℓ.Prime] (H : Type*) [Group H]
    [TopologicalSpace H] : Representation.IsContinuousEllAdic ℓ
      (Representation.trivial (PadicAlgCl ℓ) H (Fin n → PadicAlgCl ℓ)) := by
  refine ⟨⊥, Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_bot]; exact one_pos),
    n, Pi.basisFun _ _, fun i j => ⟨fun h => ?_, ?_⟩⟩
  · rw [Representation.trivial_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · simp only [Representation.trivial_apply]; exact continuous_const

/-- Non-instance: the scalar character `u ↦ u` of `ℚ̄_ℓ^×` with the INDISCRETE topology is not a
continuous `ℓ`-adic representation, its matrix coefficient `u ↦ u` being discontinuous. Catches a
definition that forgets the continuity of the matrix coefficients.
Catalogue: rt-def-continuous-ell-adic-galois-representation-local-galois-inert. -/
theorem not_isContinuousEllAdic_indiscrete (ℓ : ℕ) [Fact ℓ.Prime] :
    ¬ @Representation.IsContinuousEllAdic ℓ _ (PadicAlgCl ℓ)ˣ _ ⊤ (PadicAlgCl ℓ) _ _
      ((algebraMap (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) (PadicAlgCl ℓ))).toMonoidHom.comp
        (Units.coeHom (PadicAlgCl ℓ))) := by
  rintro ⟨E, _, n, b, hb⟩
  let _ : TopologicalSpace (PadicAlgCl ℓ)ˣ := ⊤
  have hn : n = 1 := by simpa using (Module.finrank_eq_card_basis b).symm
  subst hn
  have hc : Continuous (fun u : (PadicAlgCl ℓ)ˣ => (u : PadicAlgCl ℓ)) :=
    (hb 0 0).2.congr fun u => by
      show b.coord 0 ((u : PadicAlgCl ℓ) • b 0) = u
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
  have h2 : (2 : PadicAlgCl ℓ) ≠ 1 := fun h => one_ne_zero (by linear_combination h)
  rcases (TopologicalSpace.isOpen_top_iff _).1 (hc.isOpen_preimage {1}ᶜ isOpen_compl_singleton)
    with h | h
  · have h1 : Units.mk0 (2 : PadicAlgCl ℓ) two_ne_zero ∈
        (fun u : (PadicAlgCl ℓ)ˣ => (u : PadicAlgCl ℓ)) ⁻¹' {1}ᶜ := h2
    rw [h] at h1; exact h1
  · have h1 : (1 : (PadicAlgCl ℓ)ˣ) ∈ (fun u : (PadicAlgCl ℓ)ˣ => (u : PadicAlgCl ℓ)) ⁻¹' {1}ᶜ :=
      h ▸ Set.mem_univ _
    exact h1 rfl

/-- Characterisation: the objects of `Rep_H` are exactly the continuous `ℓ`-adic
representations. Catches a category that takes every `FDRep` (or a different property).
Catalogue: rt-def-continuous-ell-adic-galois-representation-local-galois-inert. -/
theorem exists_obj_iff_isContinuousEllAdic (ℓ : ℕ) [Fact ℓ.Prime] (H : Type) [Group H]
    [TopologicalSpace H] (V : FDRep (PadicAlgCl ℓ) H) :
    (∃ X : ContinuousEllAdicRep ℓ H, X.obj = V) ↔ Representation.IsContinuousEllAdic ℓ V.ρ :=
  ⟨fun ⟨X, hX⟩ => hX ▸ X.property, fun h => ⟨⟨V, h⟩, rfl⟩⟩

/-- Characterisation: the contragredient acts by `(g · f)(v) = f(g⁻¹ v)`. Catches the alias to a
dual acting through `g` instead of `g⁻¹` (not a left action) or a transpose of the wrong map.
Catalogue: rt-def-contragredient-representation-2. -/
theorem dual_apply_apply {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G) (f : Module.Dual k V) (v : V) :
    Representation.dual ρ g f v = f (ρ g⁻¹ v) :=
  rfl

/-- Degenerate case: the contragredient of the trivial representation on `W` is the trivial
representation on `W^∨`. Catches a dual that twists the action (e.g. by a sign or a character) or
acts on a space other than `Module.Dual k W`.
Catalogue: rt-def-contragredient-representation-2. -/
theorem dual_trivial {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] :
    Representation.dual (Representation.trivial k G W) =
      Representation.trivial k G (Module.Dual k W) := by
  ext g f v
  rfl

/-- Degenerate case: over the single index `N = 1` the limit is trivial (`ζ_1 = 1`). Catches a
carrier that drops the condition `ζ_N^N = 1` (all of `∏ kˣ`).
Catalogue: rt-def-tame-quotient-inertia-group. -/
theorem rootsOfUnityLimitOn_singleton_one (k : Type*) [CommMonoid k] :
    rootsOfUnityLimitOn k {1} = ⊥ :=
  eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 <| funext fun N => by
    have h := (hx N N).1
    have hN : (N : ℕ) = 1 := N.2
    rw [hN, pow_one] at h
    exact h

/-- Over `ℤ` with indices `{1, 2}`, the family `(ζ_1, ζ_2) = (1, -1)` is a compatible
system of roots of unity. Catches a carrier that is trivial or asks `ζ_N = 1`.
Catalogue: rt-def-tame-quotient-inertia-group. -/
theorem mem_rootsOfUnityLimitOn_one_two :
    (fun N : ({1, 2} : Set ℕ) => if (N : ℕ) = 2 then (-1 : ℤˣ) else 1) ∈
      rootsOfUnityLimitOn ℤ {1, 2} := by
  rintro ⟨N, hN⟩ ⟨M, hM⟩
  rcases hN with rfl | rfl <;> rcases hM with rfl | rfl <;> decide

/-- Non-instance: over `ℤ` with indices `{2, 4}`, `(ζ_2, ζ_4) = (-1, 1)` lies in
`μ_2 × μ_4` but is not compatible (`ζ_4^2 = 1 ≠ ζ_2`). Catches a product `∏ μ_N` in place of the
inverse limit.
Catalogue: rt-def-tame-quotient-inertia-group. -/
theorem not_mem_rootsOfUnityLimitOn_two_four :
    (fun N : ({2, 4} : Set ℕ) => if (N : ℕ) = 2 then (-1 : ℤˣ) else 1) ∉
      rootsOfUnityLimitOn ℤ {2, 4} := fun h => by
  have := (h ⟨2, by simp⟩ ⟨4, by simp⟩).2 (by norm_num)
  revert this
  decide

section UpperNumbering

variable (A K L : Type*) [CommRing A] [IsLocalRing A] [Field K] [Field L] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- Characterisation: `G^w ⊆ G^{v+}` for `w > v` (`G^{v+}` is the closure of the supremum of the
`G^w` over `w > v`). Catches an intersection (or `G^v` itself) in place of the union over `w > v`.
Catalogue: rt-def-upper-numbering-ramification-filtration. -/
theorem le_upperRamificationGroupPlus {v w : ℝ} (h : v < w) :
    InfiniteGalois.upperRamificationGroup A K L w ≤
      InfiniteGalois.upperRamificationGroupPlus A K L v :=
  (le_iSup (fun w : Set.Ioi v => InfiniteGalois.upperRamificationGroup A K L w) ⟨w, h⟩).trans
    (Subgroup.le_topologicalClosure _)

/-- Characterisation: `v ↦ G^{v+}` is decreasing. Catches the opposite index range (`w < v`).
Catalogue: rt-def-upper-numbering-ramification-filtration. -/
theorem upperRamificationGroupPlus_anti {v v' : ℝ} (h : v' ≤ v) :
    InfiniteGalois.upperRamificationGroupPlus A K L v ≤
      InfiniteGalois.upperRamificationGroupPlus A K L v' :=
  Subgroup.topologicalClosure_mono <|
    iSup_le fun w => le_iSup_of_le (⟨w, lt_of_le_of_lt h w.2⟩ : Set.Ioi v') le_rfl

/-- Characterisation: `G^{v+}` is closed in `Gal(L/K)` (Krull topology), as Laumon requires of
`I^{λ+}`. Catches the bare union of the `G^w`, `w > v`, which need not be closed.
Catalogue: rt-def-upper-numbering-ramification-filtration. -/
theorem isClosed_upperRamificationGroupPlus (v : ℝ) :
    IsClosed (InfiniteGalois.upperRamificationGroupPlus A K L v : Set Gal(L/K)) :=
  Subgroup.isClosed_topologicalClosure _

end UpperNumbering

namespace HenselianLocalRing

variable (R K Ks : Type*) [CommRing R] [HenselianLocalRing R] [Field K] [Algebra R K] [Field Ks]
  [Algebra K Ks] [Algebra R Ks] [IsScalarTower R K Ks] [IsSepClosure K Ks]

local notation "𝒢" => Field.absoluteGaloisGroupOf K Ks
local notation "𝒪ₛ" => integralClosure R Ks
local notation "𝔪ₛ" => integralClosureMaximalIdeal R Ks

/-- Characterisation: the wild inertia lies in the inertia, `P ⊆ I`. Catches a carrier that is
not a subgroup of the inertia (e.g. `σ x ≡ x` only for units, or the whole of `G`).
Catalogue: rt-def-wild-inertia-subgroup. -/
theorem wildInertiaGroup_le_inertiaGroup : wildInertiaGroup R K Ks ≤ inertiaGroup R K Ks := by
  intro σ hσ
  refine AddSubgroup.mem_inertia.2 fun x => ?_
  show σ • x - x ∈ 𝔪ₛ
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨m, hm, e⟩ := (Subgroup.normalCore_le _ hσ).1 x hx
  rw [e, show x * (1 + m) - x = x * m by ring]
  exact Ideal.mul_mem_left _ _ hm

/-- Characterisation (lower bound): `σ ∈ P` iff `σ(x) = x(1 + m)`, `m ∈ 𝔪ₛ`, for every nonzero
`x ∈ 𝒪ₛ`, and likewise for `σ⁻¹`; the normal core equals the defining set, `𝒪ₛ` and `𝔪ₛ` being
`G`-stable. Catches a wild inertia that is too small (e.g. `⊥`).
Catalogue: rt-def-wild-inertia-subgroup. -/
theorem mem_wildInertiaGroup_iff (σ : 𝒢) :
    σ ∈ wildInertiaGroup R K Ks ↔
      (∀ x : 𝒪ₛ, x ≠ 0 → ∃ m ∈ 𝔪ₛ, σ • x = x * (1 + m)) ∧
        ∀ x : 𝒪ₛ, x ≠ 0 → ∃ m ∈ 𝔪ₛ, σ⁻¹ • x = x * (1 + m) := by
  have hstab (τ : 𝒢) (m : 𝒪ₛ) (hm : m ∈ 𝔪ₛ) : τ • m ∈ 𝔪ₛ := by
    let f : 𝒪ₛ →+* 𝒪ₛ := MulSemiringAction.toRingHom 𝒢 𝒪ₛ τ
    have hf : f.comp (algebraMap R 𝒪ₛ) = algebraMap R 𝒪ₛ := RingHom.ext fun r => Subtype.ext (by
      show τ (algebraMap R Ks r) = algebraMap R Ks r
      rw [IsScalarTower.algebraMap_apply R K Ks, τ.commutes])
    have hJ : (maximalIdeal R).map (algebraMap R 𝒪ₛ) ≤
        ((maximalIdeal R).map (algebraMap R 𝒪ₛ)).comap f := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hf]
    have h𝔪 : 𝔪ₛ ≤ Ideal.comap f 𝔪ₛ := by
      unfold integralClosureMaximalIdeal
      rw [Ideal.comap_radical]
      exact Ideal.radical_mono hJ
    exact h𝔪 hm
  have key (τ ρ : 𝒢) (hρ : ∀ x : 𝒪ₛ, x ≠ 0 → ∃ m ∈ 𝔪ₛ, ρ • x = x * (1 + m)) (x : 𝒪ₛ)
      (hx : x ≠ 0) : ∃ m ∈ 𝔪ₛ, (τ * ρ * τ⁻¹) • x = x * (1 + m) := by
    obtain ⟨m, hm, e⟩ := hρ (τ⁻¹ • x) ((smul_ne_zero_iff_ne _).2 hx)
    refine ⟨τ • m, hstab τ m hm, ?_⟩
    rw [mul_smul, mul_smul, e, smul_mul', smul_add, smul_one, smul_inv_smul]
  refine ⟨fun h => Subgroup.normalCore_le _ h, fun h τ => ⟨key τ σ h.1, ?_⟩⟩
  rw [show (τ * σ * τ⁻¹)⁻¹ = τ * σ⁻¹ * τ⁻¹ by group]
  exact key τ σ⁻¹ h.2

/-- Degenerate case: for `R = K` a field (trivial valuation, `𝔪ₛ = ⊥`) the wild inertia is
trivial. Catches a wild inertia that is too large (e.g. all of `G`, or a carrier not forcing
`σ x = x` when `𝔪ₛ = 0`).
Catalogue: rt-def-wild-inertia-subgroup. -/
theorem wildInertiaGroup_self_eq_bot (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] : wildInertiaGroup K K Ks = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => ?_
  obtain ⟨h1, -⟩ := Subgroup.normalCore_le _ hσ
  have hm : integralClosureMaximalIdeal K Ks = ⊥ := by
    unfold integralClosureMaximalIdeal
    rw [maximalIdeal_eq_bot, Ideal.map_bot, Ideal.radical_bot_of_isReduced]
  rw [Subgroup.mem_bot]
  refine AlgEquiv.ext fun y => ?_
  by_cases y0 : y = 0
  · rw [y0, map_zero, map_zero]
  have hy : y ∈ integralClosure K Ks := (Algebra.IsSeparable.isSeparable K y).isIntegral
  obtain ⟨m, hm', hσy⟩ := h1 ⟨y, hy⟩ fun h => y0 (congrArg Subtype.val h)
  rw [hm, Ideal.mem_bot] at hm'
  rw [hm', add_zero, mul_one] at hσy
  exact congrArg Subtype.val hσy

/-- Characterisation: the image of `P` in `G^tr = G/P` is trivial. Catches a tame quotient that
does not divide out by `P`.
Catalogue: rt-def-tamely-ramified-galois-representation. -/
theorem mk_eq_one_of_mem_wildInertiaGroup (σ : 𝒢) (hσ : σ ∈ wildInertiaGroup R K Ks) :
    (σ : tameGaloisGroup R K Ks) = 1 :=
  (QuotientGroup.eq_one_iff σ).2 hσ

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- Characterisation: a tame `G`-module factors through `G^tr`. Catches a tameness condition
weaker than `P` acting trivially.
Catalogue: rt-def-tamely-ramified-galois-representation. -/
theorem exists_factor_of_isTamelyRamified (ρ : Representation E 𝒢 V)
    (hρ : IsTamelyRamified R K Ks (MonoidHom.id _) ρ) :
    ∃ ρ' : Representation E (tameGaloisGroup R K Ks) V, ρ = ρ'.comp (QuotientGroup.mk' _) :=
  ⟨QuotientGroup.lift _ ρ fun σ hσ => (MonoidHom.mem_ker).2 (hρ σ hσ), MonoidHom.ext fun _ => rfl⟩

/-- Characterisation: the inflation of any representation of `G^tr` is tame. Catches tameness
read as ⸢unramified⸣ (`I`, not `P`, acting trivially).
Catalogue: rt-def-tamely-ramified-galois-representation. -/
theorem isTamelyRamified_comp_mk (ρ' : Representation E (tameGaloisGroup R K Ks) V) :
    IsTamelyRamified R K Ks (MonoidHom.id _) (ρ'.comp (QuotientGroup.mk' _)) := fun σ hσ => by
  show ρ' (σ : tameGaloisGroup R K Ks) = 1
  rw [(QuotientGroup.eq_one_iff σ).2 hσ, map_one]

section Slopes

variable {H : Type*} [Group H] (ι : H →* Field.absoluteGaloisGroupOf K Ks)
  (ρ : Representation E H V)

/-- If `I^{0+} = P` acts trivially, the slope-`0` part is everything. Catches a slope
part that imposes `W^{I^v} = 0` also at `v = 0`.
Catalogue: rt-def-break-wild-inertia-representation. -/
theorem slopePart_zero_eq_top_of_tame
    (htame : ∀ h, ι h ∈ InfiniteGalois.upperRamificationGroupPlus R K Ks 0 → ρ h = 1) :
    slopePart R K Ks ι ρ 0 = ⊤ :=
  eq_top_iff.2 (le_sSup ⟨le_rfl, fun _ _ _ _ => Submodule.mem_top,
    fun h hh w _ => by simp [htame h hh], fun h => absurd h (lt_irrefl 0)⟩)

/-- If `I^{0+} = P` acts trivially, `V_v = 0` for `v ≠ 0`. Catches a slope part that drops the
condition `W^{I^v} = 0` for `v > 0` (then every `v` would be a slope).
Catalogue: rt-def-break-wild-inertia-representation. -/
theorem slopePart_eq_bot_of_tame
    (htame : ∀ h, ι h ∈ InfiniteGalois.upperRamificationGroupPlus R K Ks 0 → ρ h = 1)
    {v : ℝ} (hv : v ≠ 0) : slopePart R K Ks ι ρ v = ⊥ := by
  refine sSup_eq_bot.2 fun W hW => eq_bot_iff.2 fun w hw => ?_
  obtain ⟨h0, -, -, h4⟩ := hW
  have hpos : 0 < v := lt_of_le_of_ne h0 (Ne.symm hv)
  refine (Submodule.mem_bot E).2 (h4 hpos w hw fun h hh => ?_)
  simp [htame h (le_upperRamificationGroupPlus R K Ks hpos hh)]

/-- A nonzero module on which `I^{0+} = P` acts trivially has slopes `{0}`. Catches a
slope set `{v | V_v = 0}` (negation flipped) or a wrong slope-`0` part.
Catalogue: rt-def-break-wild-inertia-representation. -/
theorem slopes_eq_singleton_zero_of_tame [Nontrivial V]
    (htame : ∀ h, ι h ∈ InfiniteGalois.upperRamificationGroupPlus R K Ks 0 → ρ h = 1) :
    slopes R K Ks ι ρ = {0} := by
  ext v
  by_cases hv : v = 0
  · subst hv
    simp only [Set.mem_singleton_iff, iff_true]
    show slopePart R K Ks ι ρ 0 ≠ ⊥
    rw [slopePart_zero_eq_top_of_tame R K Ks ι ρ htame]
    exact top_ne_bot
  · simp only [Set.mem_singleton_iff, hv, iff_false]
    show ¬slopePart R K Ks ι ρ v ≠ ⊥
    rw [slopePart_eq_bot_of_tame R K Ks ι ρ htame hv]
    exact fun h => h rfl

/-- Test in full: the slope-`0` part `V_0` is the subspace fixed by `I^{0+} = P`, for every `V`
(not only tame ones). Catches a slope part that drops the condition of being fixed by `P` (then
`V_0 = V` for every `V`).
Catalogue: rt-def-break-wild-inertia-representation. -/
theorem slopePart_zero_eq_iInf_ker :
    slopePart R K Ks ι ρ 0 =
      ⨅ (h : H) (_ : ι h ∈ InfiniteGalois.upperRamificationGroupPlus R K Ks 0),
        LinearMap.ker (ρ h - 1) := by
  refine le_antisymm (sSup_le fun W hW => le_iInf₂ fun h hh w hw => ?_) (le_sSup ⟨le_rfl,
    fun h hh w hw => ?_, fun h hh w hw => ?_, fun h => absurd h (lt_irrefl 0)⟩)
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hW.2.2.1 h hh w hw,
      sub_self]
  · have hw' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw h) hh
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hw'
    rwa [hw']
  · have hw' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw h) hh
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hw'

/-- Degenerate case: the zero module has no slopes. Catches a constant slope set (e.g. `{0}`).
Catalogue: rt-def-break-wild-inertia-representation. -/
theorem slopes_of_subsingleton [Subsingleton V] : slopes R K Ks ι ρ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => h (Submodule.eq_bot_of_subsingleton)

/-- The Swan conductor of a tame module is `0`. Catches a conductor summing the ranks
`r(V_v)` without the weight `v` (that would give `r(V)`).
Catalogue: rt-def-swan-conductor. -/
theorem swanConductor_eq_zero_of_tame
    (htame : ∀ h, ι h ∈ InfiniteGalois.upperRamificationGroupPlus R K Ks 0 → ρ h = 1) :
    swanConductor R K Ks ι ρ = 0 := by
  unfold swanConductor
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · rw [slopePart_eq_bot_of_tame R K Ks ι ρ htame hv]; simp

/-- Characterisation: the Swan conductor is nonnegative. Catches a sign flip (`-v · r(V_v)`)
together with slope parts at negative `v`.
Catalogue: rt-def-swan-conductor. -/
theorem swanConductor_nonneg : 0 ≤ swanConductor R K Ks ι ρ := by
  have hterm : ∀ v : ℝ, 0 ≤ v * (Module.finrank E (slopePart R K Ks ι ρ v) : ℝ) := fun v => by
    by_cases hv : 0 ≤ v
    · exact mul_nonneg hv (Nat.cast_nonneg _)
    · have : slopePart R K Ks ι ρ v = ⊥ := sSup_eq_bot.2 fun W hW => absurd hW.1 hv
      rw [this]; simp
  unfold swanConductor
  exact finsum_nonneg hterm

/-- If `V` is purely of slope `v > 0` (`I^{v+}` acts trivially and `V^{I^v} = 0`), then
`s(V) = v · r(V)`, Laumon's (2.1.2.5) with a single slope. Catches a constant conductor (e.g. `0`)
and a slope part without the condition `W^{I^v} = 0`.
Catalogue: rt-def-swan-conductor. -/
theorem swanConductor_of_pure {v : ℝ} (hv : 0 < v)
    (hplus : ∀ h, ι h ∈ InfiniteGalois.upperRamificationGroupPlus R K Ks v → ρ h = 1)
    (hinv : ∀ x : V, (∀ h, ι h ∈ InfiniteGalois.upperRamificationGroup R K Ks v → ρ h x = x) →
      x = 0) :
    swanConductor R K Ks ι ρ = v * Module.finrank E V := by
  have htop : slopePart R K Ks ι ρ v = ⊤ := eq_top_iff.2 (le_sSup ⟨hv.le,
    fun _ _ _ _ => Submodule.mem_top, fun h hh w _ => by rw [hplus h hh, Module.End.one_apply],
    fun _ w _ hw => hinv w hw⟩)
  have hbot (w : ℝ) (hw : w ≠ v) : slopePart R K Ks ι ρ w = ⊥ := by
    refine sSup_eq_bot.2 fun W hW => eq_bot_iff.2 fun x hx => (Submodule.mem_bot E).2 ?_
    obtain ⟨h0, -, hfix, hcond⟩ := hW
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · exact hinv x fun h hh => hfix h (le_upperRamificationGroupPlus R K Ks hlt hh) x hx
    · exact hcond (hv.trans hgt) x hx fun h hh => by
        rw [hplus h (le_upperRamificationGroupPlus R K Ks hgt hh), Module.End.one_apply]
  unfold swanConductor
  rw [finsum_eq_single _ v fun w hw => by rw [hbot w hw, finrank_bot, Nat.cast_zero, mul_zero],
    htop, finrank_top]

end Slopes

variable [IsFractionRing R K] (S : Set ℕ) (hS : 0 ∉ S)
  (π : R) (hπ : Irreducible π) (ϖ : ℕ → Ks) (hϖ : ∀ N ∈ S, ϖ N ^ N = algebraMap R Ks π)
  (hc : ∀ N ∈ S, ∀ M ∈ S, N ∣ M → ϖ M ^ (M / N) = ϖ N)

/-- Characterisation: if `σ(π^{1/N}) = ζ π^{1/N}` then the `N`-component of the tame quotient
map at `σ` is `ζ mod 𝔪ₛ`. Catches the inverse ratio `π^{1/N}/σ(π^{1/N})` (opposite sign of the
canonical generator) or a map that ignores the roots.
Catalogue: rt-def-tame-quotient-inertia-group. -/
theorem tameQuotientMap_apply_of_apply_eq (σ : inertiaGroup R K Ks) (N : S) (ζ : 𝒪ₛ)
    (h0 : ϖ N ≠ 0) (hζ : (σ : 𝒢) (ϖ N) = ζ * ϖ N) :
    ((tameQuotientMap R K Ks S hS π hπ ϖ hϖ hc σ : S → (𝒪ₛ ⧸ 𝔪ₛ)ˣ) N : 𝒪ₛ ⧸ 𝔪ₛ) =
      Ideal.Quotient.mk _ ζ := by
  show Ideal.Quotient.mk 𝔪ₛ (⟨(σ : 𝒢) (ϖ N) / ϖ N, _⟩ : 𝒪ₛ) = _
  congr 1
  apply Subtype.ext
  show (σ : 𝒢) (ϖ N) / ϖ N = ζ
  rw [hζ, mul_div_cancel_right₀ _ h0]

/-- Characterisation: the wild inertia lies in the kernel of the tame quotient map. Catches a
wild inertia that is too large (e.g. all of `I`).
Catalogue: rt-def-wild-inertia-subgroup. -/
theorem tameQuotientMap_eq_one_of_mem_wildInertiaGroup (σ : inertiaGroup R K Ks)
    (hσ : (σ : 𝒢) ∈ wildInertiaGroup R K Ks) :
    tameQuotientMap R K Ks S hS π hπ ϖ hϖ hc σ = 1 := by
  refine Subtype.ext (funext fun N => Units.ext ?_)
  have hπ0 : algebraMap R Ks π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K Ks]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero)
  have hN0 : (N : ℕ) ≠ 0 := fun h => hS (h ▸ N.2)
  have h0 : ϖ N ≠ 0 := fun h => hπ0 (by rw [← hϖ N N.2, h, zero_pow hN0])
  have hint : IsIntegral R (ϖ N) := IsIntegral.of_pow (Nat.pos_of_ne_zero hN0)
    (by rw [hϖ N N.2]; exact isIntegral_algebraMap)
  obtain ⟨m, hm, e⟩ := (Subgroup.normalCore_le _ hσ).1 ⟨ϖ N, (mem_integralClosure_iff R Ks).2 hint⟩
    (fun h => h0 (congrArg Subtype.val h))
  have e' : (σ : 𝒢) (ϖ N) = ϖ N * (1 + (m : Ks)) := congrArg Subtype.val e
  show Ideal.Quotient.mk 𝔪ₛ (⟨(σ : 𝒢) (ϖ N) / ϖ N, _⟩ : 𝒪ₛ) = 1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  convert hm using 1
  apply Subtype.ext
  show (σ : 𝒢) (ϖ N) / ϖ N - 1 = (m : Ks)
  rw [e', mul_div_cancel_left₀ _ h0]
  ring

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (hℓ : IsUnit (ℓ : integralClosure R Ks ⧸ integralClosureMaximalIdeal R Ks))
  (hϖℓ : ∀ N ∈ Set.range (ℓ ^ ·), ϖ N ^ N = algebraMap R Ks π)
  (hcℓ : ∀ N ∈ Set.range (ℓ ^ ·), ∀ M ∈ Set.range (ℓ ^ ·), N ∣ M → ϖ M ^ (M / N) = ϖ N)

/-- Characterisation: if `σ(π^{1/ℓ^n}) = ζ π^{1/ℓ^n}` then the `ℓ^n`-component of `t_ℓ(σ)` is
`ζ mod 𝔪ₛ`. Catches the opposite normalisation `t_ℓ⁻¹`.
Catalogue: rt-def-tame-character. -/
theorem tameCharacter_apply_of_apply_eq (σ : inertiaGroup R K Ks) (n : ℕ) (ζ : 𝒪ₛ)
    (h0 : ϖ (ℓ ^ n) ≠ 0) (hζ : (σ : 𝒢) (ϖ (ℓ ^ n)) = ζ * ϖ (ℓ ^ n)) :
    ((tameCharacter R K Ks ℓ hℓ π hπ ϖ hϖℓ hcℓ σ : Set.range (ℓ ^ ·) → (𝒪ₛ ⧸ 𝔪ₛ)ˣ)
      ⟨ℓ ^ n, n, rfl⟩ : 𝒪ₛ ⧸ 𝔪ₛ) = Ideal.Quotient.mk _ ζ :=
  tameQuotientMap_apply_of_apply_eq R K Ks _ _ π hπ ϖ hϖℓ hcℓ σ ⟨ℓ ^ n, n, rfl⟩ ζ h0 hζ

/-- Characterisation: the wild inertia lies in the kernel of `t_ℓ`. Catches a tame character
that does not factor through the tame quotient `I/P`.
Catalogue: rt-def-tame-character. -/
theorem tameCharacter_eq_one_of_mem_wildInertiaGroup (σ : inertiaGroup R K Ks)
    (hσ : (σ : 𝒢) ∈ wildInertiaGroup R K Ks) :
    tameCharacter R K Ks ℓ hℓ π hπ ϖ hϖℓ hcℓ σ = 1 :=
  tameQuotientMap_eq_one_of_mem_wildInertiaGroup R K Ks _ _ π hπ ϖ hϖℓ hcℓ σ hσ

end HenselianLocalRing

namespace PowerSeries

/-- Degenerate case: the zero module is not a square root of `ω_O`. Catches a definition without
the rank-one condition.
Catalogue: rt-def-square-root-o. -/
theorem isEmpty_completedDifferentialsSqrt_punit (k : Type*) [Field k] :
    IsEmpty (CompletedDifferentialsSqrt k PUnit) :=
  ⟨fun L => absurd L.finrank_eq_one
    (by rw [Module.finrank_zero_of_subsingleton]; exact zero_ne_one)⟩

/-- Characterisation: a square root of `ω_O` is isomorphic to `O` as an `O`-module. Catches a
wrong rank (e.g. two) or a missing freeness condition.
Catalogue: rt-def-square-root-o. -/
theorem CompletedDifferentialsSqrt.nonempty_linearEquiv {k L : Type*} [Field k] [AddCommGroup L]
    [Module (PowerSeries k) L] (h : CompletedDifferentialsSqrt k L) :
    Nonempty (L ≃ₗ[PowerSeries k] PowerSeries k) := by
  have := h.free
  have : Module.Finite (PowerSeries k) L :=
    Module.finite_of_finrank_pos (by rw [h.finrank_eq_one]; exact one_pos)
  exact ⟨(Module.finBasisOfFinrankEq _ L h.finrank_eq_one).equivFun.trans
    (LinearEquiv.funUnique (Fin 1) _ _)⟩

end PowerSeries
