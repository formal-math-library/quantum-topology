import Canon.NumberTheory.Automorphic.TraceFormula.Eisenstein
import Mathlib.Algebra.Lie.Classical

noncomputable section

open MeasureTheory AutomorphicForm AutomorphicRepresentation LieAlgebra

namespace EisensteinSanity

/-- The discrete σ-algebra on `ℤ/2` (multiplicative). -/
instance instMeasurableSpaceZ2 : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤

/-- The discrete σ-algebra on `ℤ/3` (multiplicative). -/
instance instMeasurableSpaceZ3 : MeasurableSpace (Multiplicative (ZMod 3)) := ⊤

/-- The right-invariant functions on a group `M` (a specific subspace of `M → ℂ`). -/
def rightInvariant (M : Type*) [Group M] : Submodule ℂ (M → ℂ) where
  carrier := {f | ∀ y m, f (y * m) = f y}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg y m => by simp only [Pi.add_apply, hf y m, hg y m]
  smul_mem' := fun c f hf y m => by simp only [Pi.smul_apply, hf y m]

section ZeroLie

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The zero Lie algebra (the bottom Lie subalgebra of `ℂ`): the `𝔤_ss = 0` of `𝔤𝔩₁`. -/
abbrev ZeroLie : Type := ↥(⊥ : LieSubalgebra ℂ ℂ)

instance instSubsingletonZeroLie : Subsingleton ZeroLie :=
  ⟨fun x y => Subtype.ext (((LieSubalgebra.mem_bot _).1 x.2).trans
    ((LieSubalgebra.mem_bot _).1 y.2).symm)⟩

instance instIsKillingZeroLie : LieAlgebra.IsKilling ℂ ZeroLie :=
  ⟨(LieSubmodule.subsingleton_iff ℂ ZeroLie ZeroLie).2 inferInstance |>.elim _ _⟩

/-- The empty base of the empty root system of `ZeroLie` (Cartan `⊤`). -/
def zeroLieBase :
    (LieAlgebra.IsKilling.rootSystem (⊤ : LieSubalgebra ℂ ZeroLie)).Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem i := isEmptyElim i
  coroot_mem_or_neg_mem i := isEmptyElim i

/-- The Harish-Chandra projection of `ZeroLie` exists and is unique (`U(⊤) ≅ U(ZeroLie)`, no
roots). -/
theorem zeroLie_hz (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ ZeroLie)) :
    ∃! u : UniversalEnvelopingAlgebra ℂ (⊤ : LieSubalgebra ℂ ZeroLie),
      (z : UniversalEnvelopingAlgebra ℂ ZeroLie) -
          lift ℂ ((ι ℂ).comp (⊤ : LieSubalgebra ℂ ZeroLie).incl) u ∈
        (⨆ (i : (⊤ : LieSubalgebra ℂ ZeroLie).root) (_ : zeroLieBase.IsPos i),
            (LieAlgebra.rootSpace (⊤ : LieSubalgebra ℂ ZeroLie)
              (i : LieModule.Weight ℂ (⊤ : LieSubalgebra ℂ ZeroLie) ZeroLie)).toSubmodule).map
          (ι ℂ).toLinearMap * ⊤ := by
  set f := lift ℂ ((ι ℂ).comp (⊤ : LieSubalgebra ℂ ZeroLie).incl)
  set g := lift ℂ ((ι ℂ).comp (LieSubalgebra.topEquiv (R := ℂ) (L := ZeroLie)).symm.toLieHom)
  have hfg : f.comp g = AlgHom.id ℂ _ := by
    ext x
    simp [-ι_apply, lift_ι_apply, f, g]
    rfl
  have hgf : g.comp f = AlgHom.id ℂ _ := by
    ext x
    simp [-ι_apply, lift_ι_apply, f, g]
    rfl
  simp only [iSup_of_empty, Submodule.map_bot, Submodule.bot_mul, Submodule.mem_bot, sub_eq_zero]
  refine ⟨g z, (congrArg (· (z : UniversalEnvelopingAlgebra ℂ ZeroLie)) hfg).symm, fun u hu => ?_⟩
  have := congrArg (· u) hgf
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this, ← hu]

end ZeroLie

/-- With no discrete spectrum (`D = 0`), `H_P = 0`. -/
theorem parabolicInducedSpace_disc_bot {G : Type*} [Group G] [MeasurableSpace G]
    (N Γ A : Subgroup G) {M₁ K : Subgroup G} (μ : Measure M₁) (dk : Measure K) [SFinite dk] :
    parabolicInducedSpace N Γ A (⊥ : Submodule ℂ (M₁ → ℂ)) μ dk = ⊥ := by
  refine eq_bot_iff.2 fun φ hφ => (Submodule.mem_bot ℂ).2 (funext fun x => ?_)
  obtain ⟨-, -, hD, -⟩ := hφ
  simpa using congrFun ((Submodule.mem_bot ℂ).1 (hD x)) 1

/-- If `N_P(𝔸)` is all of `G`, every `φ ∈ H_P` is constant (left `N`-invariance is imposed). -/
theorem parabolicInducedSpace_const_of_top {G : Type*} [Group G] [MeasurableSpace G]
    (Γ A : Subgroup G) {M₁ K : Subgroup G} (D : Submodule ℂ (M₁ → ℂ)) (μ : Measure M₁)
    (dk : Measure K) [SFinite dk] (φ : G → ℂ) (hφ : φ ∈ parabolicInducedSpace ⊤ Γ A D μ dk)
    (x : G) : φ x = φ 1 := by
  obtain ⟨hinv, -⟩ := hφ
  simpa using (hinv x⁻¹ (Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_top _))) x).symm

/-- On `ℤ/2` with `N = G`, the indicator of `1` is not in `H_P`. -/
theorem parabolicInducedSpace_test (Γ A : Subgroup (Multiplicative (ZMod 2)))
    {M₁ K : Subgroup (Multiplicative (ZMod 2))} (D : Submodule ℂ (M₁ → ℂ)) (μ : Measure M₁)
    (dk : Measure K) [SFinite dk] :
    (fun y : Multiplicative (ZMod 2) => if y = 1 then (1 : ℂ) else 0) ∉
      parabolicInducedSpace ⊤ Γ A D μ dk := by
  intro h
  have := parabolicInducedSpace_const_of_top Γ A D μ dk _ h (Multiplicative.ofAdd 1)
  simp at this

/-- `H_{P,χ,π} ⊆ H_{P,χ}`. -/
theorem parabolicInducedIsotypic_le {G : Type*} [Group G] (HP Hχ : Submodule ℂ (G → ℂ))
    {M₁ : Subgroup G} {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M₁ V)
    (D : Submodule ℂ (M₁ → ℂ)) : parabolicInducedIsotypic HP Hχ π D ≤ Hχ :=
  inf_le_left.trans inf_le_left

/-- The action intended is right translation: for the trivial `π`, every copy of `π` in the
isotypic sum is right-invariant, `f(y m) = f(y)`. -/
theorem isotypicSubspace_trivial_le_rightInvariant {M : Type*} [Group M]
    (D : Submodule ℂ (M → ℂ)) :
    isotypicSubspace (fun m => (Representation.trivial ℂ M ℂ) m) (fun m f y => f (y * m)) D ≤
      rightInvariant M := by
  refine iSup₂_le fun W hWe f hf y m => ?_
  obtain ⟨hW, e, -, he⟩ := hWe
  have h2 := congrFun (congrArg Subtype.val (he m ⟨f, hf⟩)) y
  simp at h2
  exact h2.symm

/-- On `ℤ/2`, for the trivial `π` on `ℂ`, the indicator of `1` is not in `H_{P,χ,π}`
(its restriction is not right-invariant, so lies in no copy of the trivial representation). -/
theorem parabolicInducedIsotypic_test :
    (fun y : Multiplicative (ZMod 2) => if y = 1 then (1 : ℂ) else 0) ∉
      parabolicInducedIsotypic ⊤ ⊤ (Representation.trivial ℂ (⊤ : Subgroup _) ℂ) ⊤ := by
  intro h
  have h1 := Submodule.mem_iInf _ |>.1 (Submodule.mem_inf.1 h).2 1
  rw [Submodule.mem_comap] at h1
  have := isotypicSubspace_trivial_le_rightInvariant _ h1 1
    ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩
  simp [LinearMap.funLeft_apply] at this

/-- On `ℤ/2`, for the trivial `π` on `ℂ`, the constant `1` lies in `H_{P,χ,π}`: its restrictions
span a copy `ℂ · 1` of the trivial representation. -/
theorem const_mem_parabolicInducedIsotypic :
    (fun _ : Multiplicative (ZMod 2) => (1 : ℂ)) ∈
      parabolicInducedIsotypic ⊤ ⊤ (Representation.trivial ℂ (⊤ : Subgroup _) ℂ) ⊤ := by
  set M := (⊤ : Subgroup (Multiplicative (ZMod 2)))
  set c : M → ℂ := fun _ => 1
  have hc : c ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have hW : ∀ m : M, ∀ w ∈ ℂ ∙ c, (fun y => w (y * m)) ∈ ℂ ∙ c := by
    intro m w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩
  have hiso : (ℂ ∙ c) ≤ isotypicSubspace (fun m => (Representation.trivial ℂ M ℂ) m)
      (fun m f y => f (y * m)) ⊤ := by
    refine le_iSup₂_of_le (ℂ ∙ c) ⟨hW, LinearEquiv.toSpanNonzeroSingleton ℂ _ c hc, le_top,
      fun m w => ?_⟩ le_rfl
    obtain ⟨w, hw⟩ := w
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp
    rfl
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨trivial, trivial⟩,
    (Submodule.mem_iInf _).2 fun x => ?_⟩
  exact hiso (Submodule.mem_span_singleton_self c)

/-- With no discrete spectrum (`D = 0`) and `π ≠ 0`, `H_{P,χ,π} = 0`. -/
theorem parabolicInducedIsotypic_disc_bot {G : Type*} [Group G] (HP Hχ : Submodule ℂ (G → ℂ))
    {M₁ : Subgroup G} {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (π : Representation ℂ M₁ V) : parabolicInducedIsotypic HP Hχ π ⊥ = ⊥ := by
  have hbot : isotypicSubspace (fun m => π m) (fun m f y => f (y * m))
      (⊥ : Submodule ℂ (M₁ → ℂ)) = ⊥ := by
    refine iSup₂_eq_bot.2 fun W hWe => ?_
    obtain ⟨_, e, hle, _⟩ := hWe
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact absurd (e.injective (Subtype.ext ((Submodule.mem_bot ℂ).1 (hle (e v).2) |>.trans
      (by simp)))) hv
  refine eq_bot_iff.2 fun φ hφ => (Submodule.mem_bot ℂ).2 (funext fun x => ?_)
  have h1 := (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hφ).2 x
  rw [Submodule.mem_comap, hbot, Submodule.mem_bot] at h1
  simpa [LinearMap.funLeft_apply] using congrFun h1 1

/-- For `P = G` (`P(ℚ) = G(ℚ)`) the series has the single term `φ(x) e^{(λ+ρ)(H(x))}`. -/
theorem eisensteinSeries_self {G 𝔞 : Type*} [Group G] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (S : Subgroup G) (H : G → 𝔞) (hH : ∀ p ∈ S, ∀ y, H (p * y) = H y) (ρ : Module.Dual ℝ 𝔞)
    (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → ℂ) (hφ : ∀ p ∈ S, ∀ y, φ (p * y) = φ y) (x : G) :
    eisensteinSeries S S H hH ρ ν φ hφ x = φ x * Complex.exp (ν (H x) + ρ (H x)) := by
  have hsub : ∀ q : Quotient (QuotientGroup.rightRel (S.subgroupOf S)),
      q = Quotient.mk _ 1 := fun q => Quotient.inductionOn q fun a =>
    Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_subgroupOf.2 (1 * a⁻¹).2))
  rw [eisensteinSeries, tsum_eq_single (Quotient.mk _ 1) fun q hq => absurd (hsub q) hq]
  simp

/-- Automorphy: `E(γx, φ, λ) = E(x, φ, λ)` for `γ ∈ G(ℚ)` (reindex `δ ↦ δγ` on `P(ℚ)\G(ℚ)`). -/
theorem eisensteinSeries_mul_left {G 𝔞 : Type*} [Group G] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (Gℚ Pℚ : Subgroup G) (H : G → 𝔞) (hH : ∀ p ∈ Pℚ, ∀ y, H (p * y) = H y)
    (ρ : Module.Dual ℝ 𝔞) (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → ℂ) (hφ : ∀ p ∈ Pℚ, ∀ y, φ (p * y) = φ y)
    (γ : Gℚ) (x : G) :
    eisensteinSeries Gℚ Pℚ H hH ρ ν φ hφ (γ * x) = eisensteinSeries Gℚ Pℚ H hH ρ ν φ hφ x := by
  let e : Quotient (QuotientGroup.rightRel (Pℚ.subgroupOf Gℚ)) ≃
      Quotient (QuotientGroup.rightRel (Pℚ.subgroupOf Gℚ)) :=
    Quotient.congr (Equiv.mulRight γ) fun a b => by
      simp only [QuotientGroup.rightRel_apply, Equiv.coe_mulRight, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
  symm
  rw [eisensteinSeries, eisensteinSeries, ← e.tsum_eq]
  congr 1
  funext q
  induction q using Quotient.inductionOn
  simp [e, mul_assoc]

/-- On `ℤ/2` with `P = G`, `𝔞 = ℝ`, `H ≡ 1`, `λ = 0`, `ρ = id`, `φ ≡ 1`: `E(1) = e`. -/
theorem eisensteinSeries_test :
    eisensteinSeries (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊤ (fun _ => (1 : ℝ))
      (fun _ _ _ => rfl) LinearMap.id 0 (fun _ => 1) (fun _ _ _ => rfl) 1 = Complex.exp 1 := by
  rw [eisensteinSeries_self]
  simp

/-- When `N_{P'} = 1` (`dn` the point mass), `(M(s,λ)φ)(x) =
e^{(λ+ρ_P)(H_P(w⁻¹x)) - (sλ+ρ_{P'})(H_{P'}(x))} φ(w⁻¹x)`. -/
theorem langlandsIntertwining_bot {G E 𝔞 𝔞' : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    [AddCommGroup 𝔞'] [Module ℝ 𝔞'] (N : Subgroup G) (w : G) (H : G → 𝔞)
    (hH : ∀ n ∈ N, ∀ y, H (n * y) = H y) (H' : G → 𝔞') (ρ : Module.Dual ℝ 𝔞)
    (ρ' : Module.Dual ℝ 𝔞') (s : 𝔞 ≃ₗ[ℝ] 𝔞') (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → E)
    (hφ : ∀ n ∈ N, ∀ y, φ (n * y) = φ y) (x : G) :
    langlandsIntertwining N ⊥ w (Measure.dirac (Quotient.mk _ 1)) H hH H' ρ ρ' s ν φ hφ x =
      Complex.exp (ν (H (w⁻¹ * x)) + ρ (H (w⁻¹ * x)) - (ν (s.symm (H' x)) + ρ' (H' x))) •
        φ (w⁻¹ * x) := by
  rw [langlandsIntertwining, integral_dirac' _ _ (stronglyMeasurable_const' fun a b => by
    rw [Subsingleton.elim a b])]
  refine (Quotient.lift_mk _ _ _).trans ?_
  simp

/-- On `ℤ/2`, `N_{P'} = 1`, `𝔞 = 𝔞' = ℝ`, `H ≡ H' ≡ 1`, `λ = 0`, `ρ_P = 0`, `ρ_{P'} = id`,
`φ ≡ 1`: `(M(s,λ)φ)(1) = e^{-1}` (the factor `e^{-ρ_{P'}(H_{P'}(x))}`). -/
theorem langlandsIntertwining_test :
    langlandsIntertwining (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥ 1
      (Measure.dirac (Quotient.mk _ 1)) (fun _ => (1 : ℝ)) (fun _ _ _ => rfl) (fun _ => (1 : ℝ))
      0 LinearMap.id (LinearEquiv.refl ℝ ℝ) 0 (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) 1 =
      Complex.exp (-1) := by
  rw [langlandsIntertwining_bot]
  simp

/-- When `N_Q = 1`, `(M(w̃, π_λ)φ)(x) = φ(w̃⁻¹ x)`: no modulus factor in the induced model. -/
theorem inducedIntertwining_bot {G V : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (N : Subgroup G) (w : G) (φ : G → V)
    (hφ : ∀ n ∈ N, ∀ y, φ (n * y) = φ y) (x : G) :
    inducedIntertwining N ⊥ w (Measure.dirac (Quotient.mk _ 1)) φ hφ x = φ (w⁻¹ * x) := by
  rw [inducedIntertwining, langlandsIntertwining_bot]
  simp

/-- On `ℤ/3`, `N_Q = 1`, `w̃ = g`, `φ = 1_{g²}`: `(Mφ)(1) = φ(g⁻¹) = 1`. -/
theorem inducedIntertwining_test :
    inducedIntertwining (⊥ : Subgroup (Multiplicative (ZMod 3))) ⊥ (Multiplicative.ofAdd 1)
      (Measure.dirac (Quotient.mk _ 1))
      (fun y => if y = Multiplicative.ofAdd 2 then (1 : ℂ) else 0)
      (fun n hn y => by rw [Subgroup.mem_bot.1 hn, one_mul]) 1 = 1 := by
  rw [inducedIntertwining_bot]
  simp only [mul_one, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  decide

/-- On `ℤ/2`, `N_Q = 1`, `𝔞_M = ℝ`, `H_P ≡ H_Q ≡ 1`, `λ = 0`, `ρ_P = 0`, `ρ_Q = id`, `φ ≡ 1`:
`J_{Q|P}φ(1) = e^{-1}` (the factor `e^{-(λ+ρ_Q)(H_Q(x))}`). -/
theorem localIntertwining_test :
    localIntertwining (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥
      (Measure.dirac (Quotient.mk _ 1)) (fun _ => (1 : ℝ)) (fun _ _ _ => rfl) (fun _ => (1 : ℝ))
      0 LinearMap.id 0 (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) 1 = Complex.exp (-1) := by
  rw [localIntertwining, langlandsIntertwining_bot]
  simp

/-- When `N_Q = 1`, `J_{Q|P}φ(x) = e^{(λ+ρ_P)(H_P(x)) - (λ+ρ_Q)(H_Q(x))} φ(x)`. -/
theorem localIntertwining_bot {G E 𝔞 : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    (NP : Subgroup G) (HP : G → 𝔞) (hH : ∀ n ∈ NP, ∀ y, HP (n * y) = HP y) (HQ : G → 𝔞)
    (ρP ρQ : Module.Dual ℝ 𝔞) (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → E) (hφ : ∀ n ∈ NP, ∀ y, φ (n * y) = φ y)
    (x : G) :
    localIntertwining NP ⊥ (Measure.dirac (Quotient.mk _ 1)) HP hH HQ ρP ρQ ν φ hφ x =
      Complex.exp (ν (HP x) + ρP (HP x) - (ν (HQ x) + ρQ (HQ x))) • φ x := by
  rw [localIntertwining, langlandsIntertwining_bot]
  simp

section Infinitesimal

open UniversalEnvelopingAlgebra LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K Z S L : Type*} [Field K] [CharZero K] [AddCommGroup Z] [Module K Z] [LieRing S]
  [LieAlgebra K S] [LieAlgebra.IsKilling K S] [FiniteDimensional K S] [LieRing L]
  [LieAlgebra K L] (D : ReductiveSplitting K Z S L) (H : LieSubalgebra K S)
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H S]
  (b : (LieAlgebra.IsKilling.rootSystem H).Base) {V : Type*} [AddCommGroup V] [Module K V]

/-- The zero module: every `λ` is in `ν_{π∞}` (the condition is vacuous). -/
theorem infinitesimalCharacterOrbit_subsingleton [Subsingleton V]
    (ρ : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K V) :
    D.infinitesimalCharacterOrbit H b ρ = Set.univ :=
  Set.eq_univ_of_forall fun _ =>
    ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- If `𝔷` acts on `V ≠ 0` by the scalars `c` and `Z(U(𝔤_ss))` by the scalars `d`, then
`λ ∈ ν_{π∞}` iff `λ|_𝔷 = c` and `χ_{λ_ss} = d`. -/
theorem mem_infinitesimalCharacterOrbit_iff [Nontrivial V]
    (ρ : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K V) (c : Z → K)
    (hc : ∀ (x : Z) (v : V), ρ (ι K (D.centre x)) v = c x • v)
    (d : Subalgebra.center K (UniversalEnvelopingAlgebra K S) → K)
    (hd : ∀ (z : Subalgebra.center K (UniversalEnvelopingAlgebra K S)) (v : V),
      ρ (lift K ((ι K).comp D.semisimple) z) v = d z • v)
    (l : Module.Dual K (Z × H)) :
    l ∈ D.infinitesimalCharacterOrbit H b ρ ↔ (∀ x, l (x, 0) = c x) ∧
      ∀ z, LieAlgebra.IsKilling.infinitesimalCharacter H b (l.comp (LinearMap.inr K Z H)) z =
        d z := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨fun h => ⟨fun x => smul_left_injective K hv ?_, fun z => smul_left_injective K hv ?_⟩,
    fun h => ⟨fun x w => by rw [hc, h.1], fun z w => by rw [hd, h.2]⟩⟩
  · simp only [← hc, h.1 x v]
  · simp only [← hd, h.2 z v]

/-- The one-dimensional module `K` on which `𝔤` acts by a Lie character `φ` vanishing on `𝔤_ss`
has `ν_{π∞} ∋ (φ|_𝔷, -ρ)`: `𝔷` acts by `φ`, and `z ∈ Z(U(𝔤_ss))` by its constant term `ε(z)`,
which is `χ_{-ρ}(z) = γ(z)(-ρ + ρ)` since `z - γ(z) ∈ 𝔫U(𝔤_ss)` (the covector argument of
`HarishChandraIsomorphism.Sanity.infinitesimalCharacter_covector` with `f = id`). Conditional on
the existence and uniqueness `hz` of the Harish-Chandra projection on `𝔤_ss`. -/
theorem lieCharacter_mem_infinitesimalCharacterOrbit (φ : L →ₗ⁅K⁆ K)
    (hφ : ∀ y, φ (D.semisimple y) = 0)
    (hz : ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K S),
      ∃! u : UniversalEnvelopingAlgebra K H,
        (z : UniversalEnvelopingAlgebra K S) - lift K ((ι K).comp H.incl) u ∈
          (⨆ (i : H.root) (_ : b.IsPos i),
              (LieAlgebra.rootSpace H (i : LieModule.Weight K H S)).toSubmodule).map
            (ι K).toLinearMap * ⊤) :
    ((φ : L →ₗ[K] K).comp D.centre).comp (LinearMap.fst K Z H) -
        b.rho.comp (LinearMap.snd K Z H) ∈
      D.infinitesimalCharacterOrbit H b ((Algebra.ofId K (Module.End K K)).comp (lift K φ)) := by
  refine ⟨fun x v => ?_, fun z v => ?_⟩
  · simp [-ι_apply, lift_ι_apply, Algebra.ofId_apply, smul_eq_mul]
  set ε := lift K (0 : S →ₗ⁅K⁆ K)
  have hcomp : (lift K φ).comp (lift K ((ι K).comp D.semisimple)) = ε := by
    ext y
    simp [-ι_apply, lift_ι_apply, hφ, ε]
  have hε : ε.comp (lift K ((ι K).comp H.incl)) =
      lift K (LieAlgebra.lieCharacterEquivLinearDual.symm (0 : Module.Dual K H)) := by
    ext x
    simp [-ι_apply, lift_ι_apply, ε]
    rfl
  have hI : ∀ a ∈ (⨆ (i : H.root) (_ : b.IsPos i),
      (LieAlgebra.rootSpace H (i : LieModule.Weight K H S)).toSubmodule).map
        (ι K).toLinearMap * ⊤, ε a = 0 := by
    intro a ha
    refine Submodule.mul_induction_on (C := fun a => ε a = 0) ha ?_ ?_
    · rintro m ⟨x, -, rfl⟩ n -
      simp [-ι_apply, lift_ι_apply, ε]
    · intro a a' h h'
      rw [map_add, h, h', add_zero]
  have hγ : ε z = LieAlgebra.IsKilling.infinitesimalCharacter H b (-b.rho) z := by
    rw [LieAlgebra.IsKilling.infinitesimalCharacter, neg_add_cancel, ← hε, AlgHom.comp_apply,
      LieAlgebra.IsKilling.harishChandraHom, LieSubalgebra.harishChandraProjection,
      dif_pos (hz z)]
    have := hI _ (hz z).exists.choose_spec
    rwa [map_sub, sub_eq_zero] at this
  have hl : (((φ : L →ₗ[K] K).comp D.centre).comp (LinearMap.fst K Z H) -
      b.rho.comp (LinearMap.snd K Z H)).comp (LinearMap.inr K Z H) = -b.rho := by
    ext y
    simp
  have h1 := congrArg (fun f => f (z : UniversalEnvelopingAlgebra K S)) hcomp
  simp only [AlgHom.comp_apply] at h1
  simp [Algebra.ofId_apply, h1, hl, ← hγ, smul_eq_mul]

/-- The trivial `U(𝔤)`-module `K` (`𝔤` acting by `0`) has `(0, -ρ) ∈ ν_{π∞}`
(`lieCharacter_mem_infinitesimalCharacterOrbit` with `φ = 0`, under the same hypothesis `hz`). -/
theorem neg_rho_mem_infinitesimalCharacterOrbit
    (hz : ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K S),
      ∃! u : UniversalEnvelopingAlgebra K H,
        (z : UniversalEnvelopingAlgebra K S) - lift K ((ι K).comp H.incl) u ∈
          (⨆ (i : H.root) (_ : b.IsPos i),
              (LieAlgebra.rootSpace H (i : LieModule.Weight K H S)).toSubmodule).map
            (ι K).toLinearMap * ⊤) :
    -b.rho.comp (LinearMap.snd K Z H) ∈ D.infinitesimalCharacterOrbit H b
      ((Algebra.ofId K (Module.End K K)).comp (lift K (0 : L →ₗ⁅K⁆ K))) := by
  have h0 : ((0 : L →ₗ⁅K⁆ K) : L →ₗ[K] K) = 0 := rfl
  simpa [h0] using lieCharacter_mem_infinitesimalCharacterOrbit D H b 0 (fun _ => rfl) hz

end Infinitesimal

section Archimedean

open UniversalEnvelopingAlgebra LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Z S L h : Type*} [AddCommGroup Z] [Module ℂ Z] [LieRing S] [LieAlgebra ℂ S]
  [LieAlgebra.IsKilling ℂ S] [FiniteDimensional ℂ S] [LieRing L] [LieAlgebra ℂ L]
  (D : ReductiveSplitting ℂ Z S L) (H : LieSubalgebra ℂ S) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H S] (b : (LieAlgebra.IsKilling.rootSystem H).Base)
  [NormedAddCommGroup h] [InnerProductSpace ℝ h] (F : CartanRealForm h Z H) {V : Type*}
  [AddCommGroup V] [Module ℂ V]

/-- Every `λ ∈ ν_{π∞}` gives the point `λ mod i𝔞_G^*` of `ν_π`. -/
theorem mkQ_mem_archimedeanInfinitesimalCharacter
    (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ V) (l : Module.Dual ℂ (Z × H))
    (hl : l ∈ D.infinitesimalCharacterOrbit H b ρ) :
    F.imaginarySplitCentreDual.mkQ l ∈ D.archimedeanInfinitesimalCharacter H b F ρ :=
  ⟨l, hl, rfl⟩

/-- The zero module: `ν_π` is all of `𝔥_ℂ^*/i𝔞_G^*`. -/
theorem archimedeanInfinitesimalCharacter_subsingleton [Subsingleton V]
    (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ V) :
    D.archimedeanInfinitesimalCharacter H b F ρ = Set.univ :=
  Set.eq_univ_of_forall fun q => by
    obtain ⟨l, rfl⟩ := F.imaginarySplitCentreDual.mkQ_surjective q
    exact ⟨l, infinitesimalCharacterOrbit_subsingleton D H b ρ ▸ trivial, rfl⟩

/-- The trivial `U(𝔤)`-module `ℂ` has `(0, -ρ) mod i𝔞_G^* ∈ ν_π` (from
`neg_rho_mem_infinitesimalCharacterOrbit`, under the same hypothesis `hz`). -/
theorem mkQ_neg_rho_mem_archimedeanInfinitesimalCharacter
    (hz : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ S),
      ∃! u : UniversalEnvelopingAlgebra ℂ H,
        (z : UniversalEnvelopingAlgebra ℂ S) - lift ℂ ((ι ℂ).comp H.incl) u ∈
          (⨆ (i : H.root) (_ : b.IsPos i),
              (LieAlgebra.rootSpace H (i : LieModule.Weight ℂ H S)).toSubmodule).map
            (ι ℂ).toLinearMap * ⊤) :
    F.imaginarySplitCentreDual.mkQ (-b.rho.comp (LinearMap.snd ℂ Z H)) ∈
      D.archimedeanInfinitesimalCharacter H b F
        ((Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (lift ℂ (0 : L →ₗ⁅ℂ⁆ ℂ))) :=
  ⟨_, neg_rho_mem_infinitesimalCharacterOrbit D H b hz, rfl⟩

end Archimedean

section GLOne

open UniversalEnvelopingAlgebra LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `𝔤𝔩₁ = ℂ` presented as `𝔷 ⊕ 𝔤_ss` with `𝔷 = ℂ`, `𝔤_ss = 0`: the DEGENERATE splitting
(semisimple part the zero Lie algebra, structure maps `id` and `0`); the nondegenerate model is
`glTwoSplitting`. -/
def glOneSplitting : ReductiveSplitting ℂ ℂ ZeroLie ℂ where
  centre := LinearMap.id
  semisimple := 0
  centre_central x y := by simp [LieRing.of_associative_ring_bracket, mul_comm]
  bijective := by
    refine ⟨fun p q hpq => Prod.ext (by simpa using hpq) (Subsingleton.elim _ _),
      fun y => ⟨(y, 0), by simp⟩⟩

/-- The character `t ↦ a t` of `𝔤𝔩₁`. -/
def glOneCharacter (a : ℂ) : ℂ →ₗ⁅ℂ⁆ ℂ :=
  { (a • LinearMap.id : ℂ →ₗ[ℂ] ℂ) with
    map_lie' := by simp [LieRing.of_associative_ring_bracket, mul_comm] }

/-- The real form `ℝ ⊆ ℂ = 𝔥_ℂ` of the Cartan of `𝔤𝔩₁`, with `𝔞_G = ℝ` (the source's `𝔥 = 𝔞_G`
for `G = GL₁`). -/
def glOneRealForm : CartanRealForm ℝ ℂ (⊤ : LieSubalgebra ℂ ZeroLie) where
  toLinearMap :=
    { toFun := fun t => ((t : ℂ), 0)
      map_add' := fun s t => by ext <;> simp
      map_smul' := fun c t => by ext <;> simp }
  bijective := by
    refine ⟨fun p q hpq => ?_, fun y => ⟨(y.1.re, y.1.im), Prod.ext ?_ (Subsingleton.elim _ _)⟩⟩
    · have h := congrArg Prod.fst hpq
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      exact Prod.ext h1 h2
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [mul_comm, Complex.re_add_im]
  aG := ⊤
  aG_central _ _ := rfl

/-- `𝔤𝔩₁`, `V = ℂ` with `X ∈ 𝔷` acting by `a X`: `ν_{π∞}` is the single point `λ|_𝔷 = a`. -/
theorem glOne_infinitesimalCharacterOrbit (a : ℂ) :
    glOneSplitting.infinitesimalCharacterOrbit ⊤ zeroLieBase
        ((Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (lift ℂ (glOneCharacter a))) =
      {a • LinearMap.fst ℂ ℂ (⊤ : LieSubalgebra ℂ ZeroLie)} := by
  ext l
  rw [Set.mem_singleton_iff]
  have hφ : ∀ t, glOneCharacter a t = a * t := fun _ => rfl
  constructor
  · rintro ⟨h1, -⟩
    have ha := h1 1 1
    simp [-ι_apply, lift_ι_apply, Algebra.ofId_apply, glOneSplitting, hφ] at ha
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    obtain rfl : y = 0 := Subsingleton.elim _ _
    have hx : l (x, 0) = x * l (1, 0) := by
      rw [← smul_eq_mul, ← map_smul]
      simp
    simp [hx, ← ha, mul_comm]
  · rintro rfl
    convert lieCharacter_mem_infinitesimalCharacterOrbit glOneSplitting ⊤ zeroLieBase
      (glOneCharacter a) (fun _ => by simp [glOneSplitting]) zeroLie_hz using 1
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    obtain rfl : y = 0 := Subsingleton.elim _ _
    simp [glOneSplitting, hφ]

/-- With `𝔞_G = 𝔥 = ℝ`: `i · pr_𝔷 ∈ i𝔞_G^*` and `pr_𝔷 ∉ i𝔞_G^*`. -/
theorem glOne_imaginarySplitCentreDual :
    Complex.I • LinearMap.fst ℂ ℂ (⊤ : LieSubalgebra ℂ ZeroLie) ∈
        glOneRealForm.imaginarySplitCentreDual ∧
      LinearMap.fst ℂ ℂ (⊤ : LieSubalgebra ℂ ZeroLie) ∉
        glOneRealForm.imaginarySplitCentreDual := by
  refine ⟨⟨1, trivial, fun x => ?_⟩, ?_⟩
  · simp [glOneRealForm]
  · rintro ⟨c, -, hc⟩
    have h := congrArg Complex.re (hc 1)
    simp [glOneRealForm] at h

/-- `𝔤𝔩₁`, `V = ℂ` with `X` acting by `a X`: `ν_π` is the single class of `λ|_𝔷 = a`. -/
theorem glOne_archimedeanInfinitesimalCharacter (a : ℂ) :
    glOneSplitting.archimedeanInfinitesimalCharacter ⊤ zeroLieBase glOneRealForm
        ((Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (lift ℂ (glOneCharacter a))) =
      {glOneRealForm.imaginarySplitCentreDual.mkQ
        (a • LinearMap.fst ℂ ℂ (⊤ : LieSubalgebra ℂ ZeroLie))} := by
  ext q
  refine ⟨fun ⟨l, hl, hq⟩ => ?_, fun hq => ⟨_, ?_, hq.symm⟩⟩
  · rw [glOne_infinitesimalCharacterOrbit, Set.mem_singleton_iff] at hl
    rw [Set.mem_singleton_iff, ← hq, hl]
  · rw [glOne_infinitesimalCharacterOrbit]
    rfl

/-- The unitary character `X ↦ iX` of `𝔤𝔩₁` (`𝔞_G = 𝔥 = ℝ`): `ν_π` is `{0}` in
`𝔥_ℂ^*/i𝔞_G^*`, its infinitesimal character lying in `i𝔞_G^*`. -/
theorem glOne_archimedeanInfinitesimalCharacter_I :
    glOneSplitting.archimedeanInfinitesimalCharacter ⊤ zeroLieBase glOneRealForm
        ((Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (lift ℂ (glOneCharacter Complex.I))) = {0} := by
  rw [glOne_archimedeanInfinitesimalCharacter, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).2 glOne_imaginarySplitCentreDual.1]

/-- `infinitesimalCharacterParts` applies to the representative `a · pr_𝔷` of `ν_π`, restricted
to the real form `ℝ` (`𝔞_P^* = 0`): `(X_π, Y_π) = (Re a, Im a)`. -/
theorem glOne_infinitesimalCharacterParts (a : ℂ) :
    infinitesimalCharacterParts (⊥ : Submodule ℝ ℝ) (LinearMap.toContinuousLinearMap
      (((a • LinearMap.fst ℂ ℂ (⊤ : LieSubalgebra ℂ ZeroLie)).restrictScalars ℝ).comp
        glOneRealForm.toLinearMap)) = (a.re, a.im) := by
  have key : ∀ f : StrongDual ℝ ℝ, (InnerProductSpace.toDual ℝ ℝ).symm f = f 1 := fun f => by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := 1) (y := f)
    simpa [RCLike.inner_apply] using this
  rw [infinitesimalCharacterParts, Submodule.starProjection_eq_self_iff.2
    (by rw [Submodule.bot_orthogonal_eq_top]; trivial), key, key]
  simp [glOneRealForm]

end GLOne

section GLTwo

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The reductive splitting of `𝔤𝔩₂ = Matrix (Fin 2) (Fin 2) ℂ` as `𝔷 ⊕ 𝔤_ss` with `𝔷 = ℂ · 1`
(`c ↦ c • 1`) and `𝔤_ss = 𝔰𝔩₂` (the inclusion of the trace-zero matrices), the Lie algebra of the
source's `G = GL₂`: `A = (tr A / 2) • 1 + (A - (tr A / 2) • 1)`, and a scalar matrix of trace zero
is zero. Neither structure map is zero or the identity, and `𝔤_ss ≠ 0`. -/
def glTwoSplitting :
    ReductiveSplitting ℂ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) where
  centre := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (1 : Matrix (Fin 2) (Fin 2) ℂ)
  semisimple := (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).incl
  centre_central c y := by
    simp [LieRing.of_associative_ring_bracket]
  bijective := by
    have htr : ∀ s : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ,
        Matrix.trace (s : Matrix (Fin 2) (Fin 2) ℂ) = 0 := fun s => s.2
    refine ⟨fun p q hpq => ?_, fun A => ⟨(Matrix.trace A / 2,
      ⟨A - (Matrix.trace A / 2) • 1, ?_⟩), ?_⟩⟩
    · simp at hpq
      have h1 := congrArg Matrix.trace hpq
      simp [htr] at h1
      exact Prod.ext h1 (Subtype.ext (add_left_cancel (h1 ▸ hpq)))
    · show Matrix.trace (A - (Matrix.trace A / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        Nat.cast_ofNat, smul_eq_mul, isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, IsUnit.div_mul_cancel, sub_self]
    · simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
      exact add_sub_cancel _ _

end GLTwo

section Parts

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℝ h] [CompleteSpace h]
  (a : Submodule ℝ h) [a.HasOrthogonalProjection] (ν : h →L[ℝ] ℂ)

/-- `Y_π` is orthogonal to `𝔞_P^*`: it is the smallest point of its coset. -/
theorem infinitesimalCharacterParts_snd_orthogonal (u : h) (hu : u ∈ a) :
    inner ℝ u (infinitesimalCharacterParts a ν).2 = 0 := by
  refine Submodule.inner_right_of_mem_orthogonal hu ?_
  rw [infinitesimalCharacterParts, Submodule.starProjection_apply]
  exact Submodule.coe_mem _

/-- `Y_π` lies in the coset of the imaginary part of `ν` modulo `𝔞_P^*`. -/
theorem infinitesimalCharacterParts_snd_sub_mem :
    (InnerProductSpace.toDual ℝ h).symm (Complex.imCLM.comp ν) -
      (infinitesimalCharacterParts a ν).2 ∈ a := by
  have := aᗮ.sub_starProjection_mem_orthogonal
    ((InnerProductSpace.toDual ℝ h).symm (Complex.imCLM.comp ν))
  rwa [Submodule.orthogonal_orthogonal] at this

/-- `X_π` is the Riesz representative of `Re ν`. -/
theorem infinitesimalCharacterParts_fst :
    (infinitesimalCharacterParts a ν).1 =
      (InnerProductSpace.toDual ℝ h).symm (Complex.reCLM.comp ν) :=
  rfl

end Parts

/-- On `𝔥 = ℝ`, `𝔞_P^* = 0`, `ν(t) = t(2 + 3i)`: `(X_π, Y_π) = (2, 3)`. -/
theorem infinitesimalCharacterParts_test :
    infinitesimalCharacterParts (⊥ : Submodule ℝ ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (2 + 3 * Complex.I)) = (2, 3) := by
  have key : ∀ f : StrongDual ℝ ℝ, (InnerProductSpace.toDual ℝ ℝ).symm f = f 1 := fun f => by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := 1) (y := f)
    simpa [RCLike.inner_apply] using this
  rw [infinitesimalCharacterParts, Submodule.starProjection_eq_self_iff.2
    (by rw [Submodule.bot_orthogonal_eq_top]; trivial), key, key]
  simp

/-- `(G, π)` with `W(𝔞_G, 𝔞_G) = 1`: the class `{(G, π)}` is unramified. -/
theorem isUnramifiedClass_test :
    IsUnramifiedClass (W := fun _ : Unit => Unit) (R := fun _ => Unit) {⟨(), ()⟩} :=
  fun _ _ => eq_bot_iff.2 fun x _ => (Subgroup.mem_bot).2 (Subsingleton.elim x 1)

/-- `W = ℤ/2` fixing `π`: the class `{(P, π)}` is not unramified. -/
theorem not_isUnramifiedClass :
    ¬ IsUnramifiedClass (W := fun _ : Unit => ConjAct (Multiplicative (ZMod 2)))
      (R := fun _ => Multiplicative (ZMod 2)) {⟨(), 1⟩} := by
  intro h
  have h1 := h ⟨(), 1⟩ rfl
  have hmem : ConjAct.toConjAct (Multiplicative.ofAdd (1 : ZMod 2)) ∈
      MulAction.stabilizer (ConjAct (Multiplicative (ZMod 2))) (1 : Multiplicative (ZMod 2)) := by
    simp [MulAction.mem_stabilizer_iff]
  rw [h1, Subgroup.mem_bot] at hmem
  simp at hmem

end EisensteinSanity
