import Canon.NumberTheory.Automorphic.TraceFormula.WeightedCharacter
import Canon.NumberTheory.Automorphic.TraceFormula.Truncation.Sanity
import Canon.NumberTheory.Automorphic.TraceFormula.RootDatum.Sanity
import Canon.Lemmas.ComplementaryLemmas.Automorphic.UnboundedTruncation
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section

open Set MeasureTheory Filter Topology AutomorphicForm Matrix.GeneralLinearGroup
open TruncationSanity (i₀ a0 a0_eq_top sα set_cases)

namespace WeightedCharacterSanity

/-- The discrete σ-algebra on `ℤ/2` (multiplicative). -/
instance instMeasurableSpaceZ2 : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤

/-- The discrete σ-algebra on `ℤ/3` (multiplicative). -/
instance instMeasurableSpaceZ3 : MeasurableSpace (Multiplicative (ZMod 3)) := ⊤

theorem bot_subsingleton {G : Type*} [Group G] (a c : (⊥ : Subgroup G)) : a = c :=
  Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 c.2).symm)

theorem quotient_eq_one_of_le {G : Type*} [Group G] {K L : Subgroup G} (h : L ≤ K)
    (q : Quotient (QuotientGroup.rightRel (K.subgroupOf L))) : q = Quotient.mk _ 1 :=
  Quotient.inductionOn q fun _ => Quotient.sound (QuotientGroup.rightRel_apply.2
    (Subgroup.mem_subgroupOf.2 (h (SetLike.coe_mem _))))

theorem tsum_quotient_of_le {G : Type*} [Group G] {K L : Subgroup G} (h : L ≤ K)
    (f : Quotient (QuotientGroup.rightRel (K.subgroupOf L)) → ℂ) :
    ∑' q, f q = f (Quotient.mk _ 1) :=
  tsum_eq_single _ fun q hq => absurd (quotient_eq_one_of_le h q) hq

theorem limUnder_eq_of_forall {X Y : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {F : Filter Y} (hF : F.NeBot) {g : Y → X} {x : X} (hg : ∀ y, g y = x) :
    limUnder F g = x := by
  rw [show g = fun _ => x from funext hg]
  exact tendsto_const_nhds.limUnder_eq

theorem limUnder_eq_of_tendsto {X Y : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {F : Filter Y} (hF : F.NeBot) {g : Y → X} {x : X} (hg : Tendsto g F (𝓝 x)) :
    limUnder F g = x :=
  haveI := hF; hg.limUnder_eq

/-- The operator `v ↦ v · e^z` on `ℂ`. -/
def scalarOp (z : ℂ) : ℂ →L[ℂ] ℂ :=
  ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))

theorem scalarOp_apply (z v : ℂ) : scalarOp z v = v * Complex.exp z := by
  simp [scalarOp, ContinuousLinearEquiv.unitsEquivAut]

theorem scalarOp_inverse (z v : ℂ) : (scalarOp z).inverse v = v * Complex.exp (-z) := by
  rw [scalarOp, ContinuousLinearMap.inverse_equiv]
  simp [ContinuousLinearEquiv.unitsEquivAut, Complex.exp_neg]

/-- `Fintype` on the top subgroup of `ℤ/2`. -/
instance : Fintype (⊤ : Subgroup (Multiplicative (ZMod 2))) := Fintype.ofFinite _

theorem sum_top_z2 (f : Multiplicative (ZMod 2) → ℂ) :
    ∑ a : (⊤ : Subgroup (Multiplicative (ZMod 2))), f a = f 1 + f (Multiplicative.ofAdd 1) := by
  rw [← Equiv.sum_comp Subgroup.topEquiv.symm.toEquiv, ← Equiv.sum_comp Multiplicative.ofAdd]
  exact Fin.sum_univ_two _

/-- `ℤ/4`. -/
abbrev G₄ := Multiplicative (ZMod 4)

instance instMeasurableSpaceZ4 : MeasurableSpace G₄ := ⊤

instance : MeasurableSingletonClass G₄ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem sum_z4 (f : G₄ → ℂ) : ∑ g, f g = f (Multiplicative.ofAdd 0) + f (Multiplicative.ofAdd 1) +
    f (Multiplicative.ofAdd 2) + f (Multiplicative.ofAdd 3) := by
  rw [← Equiv.sum_comp Multiplicative.ofAdd]
  exact Fin.sum_univ_four _

instance : IsEmpty {p : Fin 1 × Fin 1 // p.1 ≠ p.2} :=
  ⟨fun ⟨⟨a, c⟩, h⟩ => h (Subsingleton.elim a c)⟩

/-- The `GL(1)` base (no simple roots). -/
abbrev b₁ : (rootPairing 1).Base := standardBase 1

instance : IsEmpty b₁.support := ⟨fun α => isEmptyElim α.1⟩

instance (p : b₁.support → Prop) : IsEmpty (Subtype p) := ⟨fun α => isEmptyElim α.1⟩

instance : Unique (Set b₁.support) := ⟨⟨∅⟩, fun Θ => Set.eq_empty_of_isEmpty Θ⟩

theorem default_eq : (default : Set b₁.support) = ∅ := rfl

instance vanishingMeasurableSpace (S : Set {p : Fin 1 × Fin 1 // p.1 ≠ p.2}) :
    MeasurableSpace ((rootPairing 1).rootVanishingSubspace S) := ⊤

/-- `W(𝔞_G,𝔞_G) = {1}` for `GL(1)`: its Weyl group has no reflections. -/
theorem langlandsWeylSet_gl1 :
    (rootPairing 1).langlandsWeylSet (Subtype.val '' (∅ : Set b₁.support))
      (Subtype.val '' (∅ : Set b₁.support)) = {LinearEquiv.refl ℝ _} := by
  ext e
  rw [RootPairing.langlandsWeylSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨w, hw⟩, he⟩
    refine LinearEquiv.ext fun H => Subtype.ext ((he H).trans ?_)
    refine RootPairing.weylGroup.induction (rootPairing 1)
      (pred := fun w _ =>
        RootPairing.Equiv.coweightEquiv (rootPairing 1) (rootPairing 1) w (H : Fin 1 → ℝ) = H)
      (fun i => isEmptyElim i) rfl (fun x y _ _ hx hy => ?_) hw
    change RootPairing.Equiv.coweightEquiv _ _ y (RootPairing.Equiv.coweightEquiv _ _ x _) = _
    rw [hx, hy]
  · rintro rfl
    exact ⟨1, fun H => rfl⟩

instance vanishingMeasurableSpace₂ (S : Set {p : Fin 2 × Fin 2 // p.1 ≠ p.2}) :
    MeasurableSpace ((rootPairing 2).rootVanishingSubspace S) := ⊤

/-- A vector of `𝔞₀ = ℝ²`. -/
def toA0 (x : Fin 2 → ℝ) : a0 := ⟨x, by rw [a0_eq_top]; exact Submodule.mem_top⟩

/-- `α^∨ = (1, −1) ∈ 𝔞₀`. -/
def corootA0 : a0 := toA0 ((rootPairing 2).coroot i₀.1)

theorem coroot_i₀ : (rootPairing 2).coroot i₀.1 = ![1, -1] := by
  ext j
  change (Pi.single (0 : Fin 2) (1 : ℝ) - Pi.single 1 1 : Fin 2 → ℝ) j = _
  fin_cases j <;> simp

/-- `Δ_P^∨` of `GL(2)`: `α^∨` for `P = B`, nothing for `P = G`. -/
def c₂ (Θ' : Set (standardBase 2).support) (α : {α : (standardBase 2).support // α ∉ Θ'}) :
    (rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ') :=
  ⟨(standardBase 2).parabolicProjection Θ' ((rootPairing 2).coroot α.1.1), by
    rcases set_cases Θ' with rfl | rfl
    · simp [RootPairing.rootVanishingSubspace]
    · exact absurd (mem_univ _) α.2⟩

theorem hc₂ : ∀ Θ' α, (c₂ Θ' α : Fin 2 → ℝ) =
    (standardBase 2).parabolicProjection Θ' ((rootPairing 2).coroot α.1.1) := fun _ _ => rfl

theorem sα_apply (H : a0) : (sα H : Fin 2 → ℝ) = fun j => (H : Fin 2 → ℝ) (Equiv.swap 0 1 j) := by
  ext j
  simp only [TruncationSanity.sα, LinearEquiv.ofSubmodules_apply, RootPairing.coreflection_apply,
    RootPairing.root', TruncationSanity.gl2_root_apply, coroot_i₀]
  fin_cases j <;> simp

theorem langlandsWeylSet_gl2 : (rootPairing 2).langlandsWeylSet
    (Subtype.val '' (∅ : Set (standardBase 2).support))
    (Subtype.val '' (∅ : Set (standardBase 2).support)) = {LinearEquiv.refl ℝ _, sα} := by
  ext s
  constructor
  · intro hs
    obtain ⟨σ, hσ⟩ := TraceFormulaRootDatumSanity.gl_langlandsWeylSet_perm hs
    have h2 : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
    rcases h2 σ with rfl | rfl
    · left; exact LinearEquiv.ext fun H => Subtype.ext ((hσ H).trans rfl)
    · right; exact LinearEquiv.ext fun H => Subtype.ext ((hσ H).trans (sα_apply H).symm)
  · rintro (rfl | rfl)
    · exact TraceFormulaRootDatumSanity.refl_mem_langlandsWeylSet _ _
    · exact ⟨RootPairing.weylGroup.ofIdx (rootPairing 2) i₀.1, fun H => rfl⟩

theorem langlandsWeylSet_gl2_univ : (rootPairing 2).langlandsWeylSet
    (Subtype.val '' (∅ : Set (standardBase 2).support))
    (Subtype.val '' (univ : Set (standardBase 2).support)) = ∅ := by
  refine eq_empty_of_forall_notMem fun e ⟨v, he⟩ => ?_
  have hm : (RootPairing.Equiv.coweightEquiv _ _ v.1).symm (Pi.single 0 1) ∈ a0 := by
    rw [a0_eq_top]; exact Submodule.mem_top
  have h2 := (e ⟨_, hm⟩).2
  rw [he, LinearEquiv.apply_symm_apply] at h2
  simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at h2
  have := h2 i₀.1 ⟨i₀, mem_univ _, rfl⟩
  rw [TruncationSanity.gl2_root_apply] at this
  simp at this

theorem sα_corootA0 : sα corootA0 = -corootA0 := by
  refine Subtype.ext (funext fun j => ?_)
  rw [sα_apply]
  fin_cases j <;> simp [corootA0, toA0, coroot_i₀]

theorem sα_symm_corootA0 : sα.symm corootA0 = -corootA0 := by
  rw [LinearEquiv.symm_apply_eq, map_neg, sα_corootA0, neg_neg]

theorem sα_ne_refl : LinearEquiv.refl ℝ a0 ≠ sα := fun h => by
  have := congrArg (fun e : a0 ≃ₗ[ℝ] a0 => ((e corootA0 : a0) : Fin 2 → ℝ) 0) h
  simp only [LinearEquiv.refl_apply, sα_corootA0] at this
  simp [corootA0, toA0, coroot_i₀] at this
  norm_num at this

/-- When `N_{P'} = 1`,
`(M(w̃,λ)φ)(x) = e^{(λ+ρ_P)(H_P(w̃⁻¹x)) - (sλ+ρ_{P'})(H_{P'}(x))} φ(w̃⁻¹x)`. -/
theorem compactIntertwining_bot {G E 𝔞 𝔞' : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [AddCommGroup 𝔞] [Module ℝ 𝔞]
    [AddCommGroup 𝔞'] [Module ℝ 𝔞'] (K N : Subgroup G) (w : K) (H : G → 𝔞)
    (hH : ∀ n ∈ N, ∀ y, H (n * y) = H y) (H' : G → 𝔞') (ρ : Module.Dual ℝ 𝔞)
    (ρ' : Module.Dual ℝ 𝔞') (s : 𝔞 ≃ₗ[ℝ] 𝔞') (ν : 𝔞 →ₗ[ℝ] ℂ) (φ : G → E)
    (hφ : ∀ n ∈ N, ∀ y, φ (n * y) = φ y) (x : G) :
    compactIntertwining K N ⊥ w (Measure.dirac (Quotient.mk _ 1)) H hH H' ρ ρ' s ν φ hφ x =
      Complex.exp (ν (H ((w : G)⁻¹ * x)) + ρ (H ((w : G)⁻¹ * x)) -
        (ν (s.symm (H' x)) + ρ' (H' x))) • φ ((w : G)⁻¹ * x) := by
  rw [compactIntertwining, langlandsIntertwining, integral_dirac' _ _
    (stronglyMeasurable_const' fun a c => by rw [Subsingleton.elim a c])]
  refine (Quotient.lift_mk _ _ _).trans ?_
  simp

/-- On `ℤ/2`, `K = G`, `w̃ = 1`, `N_{P'} = 1`, `𝔞 = 𝔞' = ℝ`, `H_P ≡ H_{P'} ≡ 1`, `λ = 0`,
`ρ_P = 0`, `ρ_{P'} = id`, `φ ≡ 1`: `(M(w̃,λ)φ)(1) = e^{-1}` (the factor
`e^{-ρ_{P'}(H_{P'}(x))}`). -/
theorem compactIntertwining_test :
    compactIntertwining (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊤ ⊥ 1
      (Measure.dirac (Quotient.mk _ 1)) (fun _ => (1 : ℝ)) (fun _ _ _ => rfl) (fun _ => (1 : ℝ))
      0 LinearMap.id (LinearEquiv.refl ℝ ℝ) 0 (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) 1 =
      Complex.exp (-1) := by
  rw [compactIntertwining_bot]
  simp

/-- On `ℤ/3`, `N_P = N_{P'} = 1`, `w̃ = g`, `φ = 1_{g²}`, no exponents: `(M(w̃,λ)φ)(1) = φ(g⁻¹) = 1`
(the translation is by `w̃⁻¹`, not `w̃`). -/
theorem compactIntertwining_translate :
    compactIntertwining (⊤ : Subgroup (Multiplicative (ZMod 3))) ⊥ ⊥
      ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩ (Measure.dirac (Quotient.mk _ 1))
      (fun _ => (0 : ℝ)) (fun _ _ _ => rfl) (fun _ => (0 : ℝ)) 0 0 (LinearEquiv.refl ℝ ℝ) 0
      (fun y => if y = Multiplicative.ofAdd 2 then (1 : ℂ) else 0)
      (fun n hn y => by rw [Subgroup.mem_bot.1 hn, one_mul]) 1 = 1 := by
  rw [compactIntertwining_bot]
  have h : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ * 1 = Multiplicative.ofAdd 2 := by decide
  simp only [h]
  simp

/-- The Haar measure of the standard basis of `ℝ`. -/
def μ₁ : Measure ℝ := (Module.Basis.singleton (Fin 1) ℝ).addHaar

/-- `θ_Q(λ)` for `𝔞_Q^G = ℝ`, `Δ_Q^∨ = {3}`, `λ = i·id`: `vol(ℝ/3ℤ)⁻¹ · λ(3) = 3⁻¹ · 3i = i`. -/
theorem thetaPolynomial_three :
    μ₁.thetaPolynomial ![(3 : ℝ)] (Complex.I • Complex.ofRealCLM.toLinearMap) = Complex.I := by
  simp [MeasureTheory.Measure.thetaPolynomial, μ₁,
    MeasureTheory.Measure.addHaar_parallelepiped, Module.Basis.det_apply, Matrix.det_unique,
    Module.Basis.toMatrix_apply, Module.Basis.singleton_repr]
  field_simp

/-- `θ_G` (no coroots): `θ = vol({0})⁻¹`, the covolume of the zero lattice in the zero space. -/
theorem thetaPolynomial_empty {E κ : Type*} [Fintype κ] [IsEmpty κ] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (μ : Measure E) (c : κ → E) (ν : E →ₗ[ℝ] ℂ) :
    μ.thetaPolynomial c ν = ((μ {0}).toReal : ℂ)⁻¹ := by
  have h : parallelepiped c = {0} := by
    ext x
    rw [mem_parallelepiped_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, -, rfl⟩
      simp
    · rintro rfl
      exact ⟨0, ⟨le_rfl, fun i => isEmptyElim i⟩, by simp⟩
  simp [MeasureTheory.Measure.thetaPolynomial, h]

/-- When `A_Q(ℝ)⁰ ∩ G(𝔸)¹ = 1`, `Ψ_Q(µ,x) = e^{-(µ+ρ_Q)(H_Q(x))} ψ(x)`. -/
theorem parabolicFourierTransform_bot {G 𝔞 : Type*} [Group G] [MeasurableSpace G]
    [AddCommGroup 𝔞] [Module ℝ 𝔞] (H : G → 𝔞) (ρ : Module.Dual ℝ 𝔞) (ψ : G → ℂ)
    (μ : 𝔞 →ₗ[ℝ] ℂ) (x : G) :
    parabolicFourierTransform (⊥ : Subgroup G) (Measure.dirac 1) H ρ ψ μ x =
      Complex.exp (-(μ (H x) + ρ (H x))) * ψ x := by
  rw [parabolicFourierTransform, integral_dirac' _ _
    (stronglyMeasurable_const' fun a c => by rw [bot_subsingleton a c])]
  simp

/-- The height `H(1) = 0`, `H(g) = 1` on `ℤ/2`. -/
def heightZ2 : Multiplicative (ZMod 2) → ℝ := fun g => if g = 1 then 0 else 1

/-- On `ℤ/2`, `A = 1`, `H = heightZ2`, `ρ_Q = id`, `µ = id`, `ψ ≡ 1`: `Ψ_Q(µ,g) = e^{-2}`. -/
theorem parabolicFourierTransform_test :
    parabolicFourierTransform (⊥ : Subgroup (Multiplicative (ZMod 2))) (Measure.dirac 1)
      heightZ2 LinearMap.id (fun _ => 1) Complex.ofRealCLM.toLinearMap
      (Multiplicative.ofAdd 1) = Complex.exp (-2) := by
  rw [parabolicFourierTransform_bot]
  have h : heightZ2 (Multiplicative.ofAdd 1) = 1 := if_neg (by decide)
  rw [h]
  norm_num

/-- `ψ = 𝟙_{g}` on `ℤ/2`. -/
def ψZ2 : Multiplicative (ZMod 2) → ℂ := fun y => if y = 1 then 0 else 1

/-- On `ℤ/2`, `A = ℤ/2` with the counting measure, `H = heightZ2`, `ρ_Q = id`, `µ = id`,
`ψ = 𝟙_{g}`: `Ψ_Q(µ,1) = e^{-(µ+ρ_Q)(H(g))} ψ(g) = e^{-2}`; with `ψ(x)` or `H(x)` in place of
`ψ(ax)`, `H(ax)` the value would be `0` or `1`. -/
theorem parabolicFourierTransform_top :
    parabolicFourierTransform (⊤ : Subgroup (Multiplicative (ZMod 2))) Measure.count
      heightZ2 LinearMap.id ψZ2 Complex.ofRealCLM.toLinearMap 1 = Complex.exp (-2) := by
  rw [parabolicFourierTransform, integral_count, sum_top_z2 (fun a =>
    Complex.exp (-(Complex.ofRealCLM.toLinearMap (heightZ2 (a * 1)) +
      LinearMap.id (heightZ2 (a * 1)))) * ψZ2 (a * 1))]
  have h : heightZ2 (Multiplicative.ofAdd 1) = 1 := if_neg (by decide)
  have h' : ψZ2 (Multiplicative.ofAdd 1) = 1 := if_neg (by decide)
  simp only [mul_one, h, h']
  simp [heightZ2, ψZ2]
  norm_num

/-- The (empty) family of coroots of `GL(1)`. -/
def c₁ (Θ' : Set b₁.support) : {α : b₁.support // α ∉ Θ'} →
    (rootPairing 1).rootVanishingSubspace (Subtype.val '' Θ') :=
  fun α => isEmptyElim α

theorem hc₁ : ∀ Θ' α,
    (c₁ Θ' α : Fin 1 → ℝ) = b₁.parabolicProjection Θ' ((rootPairing 1).coroot α.1.1) :=
  fun _ α => isEmptyElim α

/-- The unitary `−1`. -/
def negOp : ℂ →L[ℂ] ℂ := (ContinuousLinearEquiv.neg ℂ : ℂ ≃L[ℂ] ℂ)

/-- `GL(1)`, `dμ = r δ₀` on `𝔞_G^G = 0`, `M(w̃,π_λ) = −1`: `M_G(π_λ) = r · 1` (`θ_G = r⁻¹`). -/
theorem inducedWeightOperator_gl1 (r : NNReal) (hr : r ≠ 0)
    (lam : (rootPairing 1).rootVanishingSubspace (Subtype.val '' (∅ : Set b₁.support)) →ₗ[ℝ] ℂ)
    (v : ℂ) :
    inducedWeightOperator b₁ ∅ (fun _ => (r : ENNReal) • Measure.dirac 0) c₁ hc₁
      (W := fun _ _ => ℂ) (fun _ _ _ => negOp) lam v = ((r : ℝ) : ℂ) • v := by
  have h0 : ⇑(0 : (rootPairing 1).rootVanishingSubspace (Subtype.val '' (∅ : Set b₁.support))
      →ₗ[ℝ] ℂ) = 0 := (LinearMap.coe_zero_iff _).2 rfl
  unfold inducedWeightOperator
  refine limUnder_eq_of_forall ?_ fun ζ => ?_
  · rw [inf_principal_neBot_iff]
    intro U hU
    obtain ⟨t, ht, hsub⟩ := mem_comap.1 hU
    refine ⟨0, hsub (by simp only [Set.mem_preimage, h0]; exact mem_of_mem_nhds ht),
      fun H => by simp, fun Θ' s _ => ?_⟩
    simp [thetaPolynomial_empty, Measure.dirac_apply_of_mem (Set.mem_singleton _), hr]
  · simp [default_eq, langlandsWeylSet_gl1, negOp, ContinuousLinearMap.inverse_equiv,
      thetaPolynomial_empty, Measure.dirac_apply_of_mem (Set.mem_singleton _)]

/-- Degenerate `P = G` with the point mass on `𝔞_G^G = 0`: `M_G(π_λ) = 1`. -/
theorem inducedWeightOperator_gl1_one
    (lam : (rootPairing 1).rootVanishingSubspace (Subtype.val '' (∅ : Set b₁.support)) →ₗ[ℝ] ℂ)
    (v : ℂ) :
    inducedWeightOperator b₁ ∅ (fun _ => (1 : ENNReal) • Measure.dirac 0) c₁ hc₁
      (W := fun _ _ => ℂ) (fun _ _ _ => negOp) lam v = v := by
  simpa using inducedWeightOperator_gl1 1 one_ne_zero lam v

/-- With twice the point mass, `θ_G = 1/2` enters inverted: `M_G(π_λ)1 = 2`. -/
theorem inducedWeightOperator_gl1_two
    (lam : (rootPairing 1).rootVanishingSubspace (Subtype.val '' (∅ : Set b₁.support)) →ₗ[ℝ] ℂ) :
    inducedWeightOperator b₁ ∅ (fun _ => ((2 : NNReal) : ENNReal) • Measure.dirac 0) c₁ hc₁
      (W := fun _ _ => ℂ) (fun _ _ _ => negOp) lam 1 = 2 := by
  rw [inducedWeightOperator_gl1 2 two_ne_zero lam 1]
  norm_num

/-- `𝔞_G = ℝ` of `GL(1)`. -/
abbrev a₁ := (rootPairing 1).rootVanishingSubspace (Subtype.val '' (∅ : Set b₁.support))

/-- `H₁ = 1 ∈ 𝔞_G = ℝ`. -/
def Hone : a₁ := ⟨fun _ => 1, by simp [RootPairing.rootVanishingSubspace]⟩

open Classical in
/-- `GL(1)`, point mass on `𝔞_G^G = 0`, the family `M(w̃,π_λ) = e^{λ(H₁)}`: the limit over `ζ`
of `e^{-λ(H₁)} e^{(λ+ζ)(H₁)} = e^{ζ(H₁)}` is taken, and `M_G(π_λ) = 1`. -/
theorem inducedWeightOperator_gl1_exp (lam : a₁ →ₗ[ℝ] ℂ) (v : ℂ) :
    inducedWeightOperator b₁ ∅ (fun _ => Measure.dirac 0) c₁ hc₁ (W := fun _ _ => ℂ)
      (fun _ _ l => scalarOp (l Hone)) lam v = v := by
  have h0 : ⇑(0 : a₁ →ₗ[ℝ] ℂ) = 0 := (LinearMap.coe_zero_iff _).2 rfl
  have hθ : ((Measure.dirac (0 : a₁) {0}).toReal : ℂ) = 1 := by
    simp [Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  unfold inducedWeightOperator
  refine limUnder_eq_of_tendsto (X := ℂ) ?_ ?_
  · rw [inf_principal_neBot_iff]
    intro U hU
    obtain ⟨t, ht, hsub⟩ := mem_comap.1 hU
    refine ⟨0, hsub (by simp only [Set.mem_preimage, h0]; exact mem_of_mem_nhds ht),
      fun H => by simp, fun Θ' s _ => ?_⟩
    obtain rfl : Θ' = ∅ := Subsingleton.elim _ _
    rw [thetaPolynomial_empty, hθ]; exact inv_ne_zero one_ne_zero
  have hsum : ∀ ζ : a₁ →ₗ[ℝ] ℂ, (∑ Θ' : Set b₁.support, ∑ᶠ s ∈ (rootPairing 1).langlandsWeylSet
      (Subtype.val '' (∅ : Set b₁.support)) (Subtype.val '' Θ'),
      ((Measure.dirac 0).thetaPolynomial (c₁ Θ') (ζ ∘ₗ s.symm.toLinearMap))⁻¹ •
        (scalarOp (lam Hone)).inverse (scalarOp ((lam + ζ) Hone) v)) =
      v * Complex.exp (ζ Hone) := by
    intro ζ
    simp only [Fintype.sum_unique, default_eq, langlandsWeylSet_gl1, finsum_mem_singleton,
      scalarOp_apply, scalarOp_inverse, LinearMap.add_apply]
    rw [thetaPolynomial_empty, hθ]
    simp only [inv_one, one_smul]
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  simp only [hsum]
  have hc : Tendsto (fun ζ : a₁ →ₗ[ℝ] ℂ => ζ Hone) (comap (fun ζ : a₁ →ₗ[ℝ] ℂ => ⇑ζ) (𝓝 0)) (𝓝 0) :=
    ((_root_.continuous_apply Hone).tendsto 0).comp tendsto_comap
  refine Tendsto.mono_left ?_ inf_le_left
  have := ((Complex.continuous_exp.tendsto 0).comp hc).const_mul v
  rwa [Complex.exp_zero, mul_one] at this

theorem thetaPolynomial_gl2 [Fintype {α : (standardBase 2).support // α ∉ (∅ : Set _)}]
    (ν : a0 →ₗ[ℝ] ℂ) :
    (Measure.dirac (0 : a0)).thetaPolynomial (c₂ ∅) ν = ν corootA0 := by
  have hc : c₂ ∅ ⟨i₀, notMem_empty _⟩ = corootA0 :=
    Subtype.ext (TruncationSanity.parabolicProjection_empty _ _)
  have h0 : (0 : a0) ∈ parallelepiped (c₂ ∅) :=
    (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, fun _ => zero_le_one⟩, by simp⟩
  rw [MeasureTheory.Measure.thetaPolynomial, Measure.dirac_apply_of_mem h0,
    Fintype.prod_subsingleton _ ⟨i₀, notMem_empty _⟩, hc]
  simp

/-- `M(w̃_s,π_λ)` on `GL(2)`, `P = B`: `1` for `s = 1` and `e^{λ(α^∨)}` for `s = s_α` (a
non-constant family), written `e^{(λ(α^∨) − λ(s α^∨))/2}`. -/
def Mw₂ (Θ' : Set (standardBase 2).support)
    (s : a0 ≃ₗ[ℝ] (rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ'))
    (l : a0 →ₗ[ℝ] ℂ) : ℂ →L[ℂ] ℂ :=
  scalarOp ((l corootA0 - l (toA0 (s corootA0))) / 2)

open Classical in
/-- `GL(2)`, `P = B` (rank one), `W(𝔞₀,𝔞₀) = {1, s_α}`, point mass on `𝔞₀`, `M(w̃_{s_α},π_λ) =
e^{λ(α^∨)}`: with `z = ζ(α^∨)` the sum is `θ_B(ζ)⁻¹ + θ_B(s_αζ)⁻¹ e^{z} = (1 − e^z)/z → −1`, so
`M_B(π_λ) = −1`. With `θ_B(s_αλ)⁻¹` in place of `θ_B(s_αζ)⁻¹` the limit would be `0`. -/
theorem inducedWeightOperator_gl2 (lam : a0 →ₗ[ℝ] ℂ) (v : ℂ) :
    inducedWeightOperator (standardBase 2) ∅ (fun _ => Measure.dirac 0) c₂ hc₂
      (W := fun _ _ => ℂ) Mw₂ lam v = -v := by
  have hsum : ∀ ζ : a0 →ₗ[ℝ] ℂ, (∑ Θ' : Set (standardBase 2).support,
      ∑ᶠ s ∈ (rootPairing 2).langlandsWeylSet (Subtype.val '' (∅ : Set (standardBase 2).support))
        (Subtype.val '' Θ'), ((Measure.dirac 0).thetaPolynomial (c₂ Θ')
          (ζ ∘ₗ s.symm.toLinearMap))⁻¹ • (Mw₂ Θ' s lam).inverse (Mw₂ Θ' s (lam + ζ) v)) =
      -(v * ((ζ corootA0)⁻¹ • (Complex.exp (0 + ζ corootA0) - Complex.exp 0))) := by
    intro ζ
    rw [Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h => TruncationSanity.set_cases_absurd Θ h,
      langlandsWeylSet_gl2_univ, finsum_mem_empty, add_zero, langlandsWeylSet_gl2,
      finsum_mem_pair sα_ne_refl]
    simp only [thetaPolynomial_gl2, Mw₂, scalarOp_apply, scalarOp_inverse, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.refl_symm, LinearEquiv.refl_apply, sα_symm_corootA0,
      sα_corootA0, LinearMap.add_apply, map_neg, smul_eq_mul]
    have h1 : toA0 (corootA0 : Fin 2 → ℝ) = corootA0 := rfl
    have h2 : toA0 ((-corootA0 : a0) : Fin 2 → ℝ) = -corootA0 := rfl
    rw [h1, h2]
    simp only [map_neg, sub_self, zero_div, neg_zero, Complex.exp_zero, mul_one, zero_add]
    have e : ∀ a z : ℂ, Complex.exp ((a + z - (-a + -z)) / 2) * Complex.exp (-((a - -a) / 2)) =
        Complex.exp z := fun a z => by rw [← Complex.exp_add]; congr 1; ring
    rw [mul_assoc v, e]
    simp only [inv_neg]
    ring
  have hθ : ∀ ζ : a0 →ₗ[ℝ] ℂ, ∀ s ∈ (rootPairing 2).langlandsWeylSet
      (Subtype.val '' (∅ : Set (standardBase 2).support))
      (Subtype.val '' (∅ : Set (standardBase 2).support)),
      (ζ ∘ₗ s.symm.toLinearMap) corootA0 = ζ corootA0 ∨
      (ζ ∘ₗ s.symm.toLinearMap) corootA0 = -ζ corootA0 := by
    intro ζ s hs
    rw [langlandsWeylSet_gl2] at hs
    rcases hs with rfl | rfl
    · left; rfl
    · right
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, sα_symm_corootA0, map_neg]
  unfold inducedWeightOperator
  refine limUnder_eq_of_tendsto (X := ℂ) ?_ ?_
  ·
    let ζ₀ : a0 →ₗ[ℝ] ℂ := (Complex.I • Complex.ofRealCLM.toLinearMap) ∘ₗ
      ((rootPairing 2).root' i₀.1 ∘ₗ a0.subtype)
    have hζ₀ : ζ₀ corootA0 = 2 * Complex.I := by
      simp only [ζ₀, LinearMap.comp_apply, Submodule.subtype_apply, RootPairing.root',
        TruncationSanity.gl2_root_apply, LinearMap.smul_apply]
      simp [corootA0, toA0, coroot_i₀]
      ring
    refine Tendsto.neBot (f := fun t : ℝ => t • ζ₀) (x := 𝓝[≠] 0) (tendsto_inf.2 ⟨?_, ?_⟩)
    · refine tendsto_comap_iff.2 (tendsto_pi_nhds.2 fun H => ?_)
      have h : Tendsto (fun t : ℝ => t • ζ₀ H) (𝓝 0) (𝓝 ((0 : ℝ) • ζ₀ H)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · refine tendsto_principal.2 (eventually_nhdsWithin_of_forall fun t ht => ⟨fun H => ?_, ?_⟩)
      · simp [ζ₀]
      · intro Θ' s hs
        rcases set_cases Θ' with rfl | rfl
        · have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
          beta_reduce
          simp only [thetaPolynomial_gl2]
          rcases hθ (t • ζ₀) s hs with h | h <;> rw [h] <;>
            simp [hζ₀, ht', Complex.I_ne_zero]
        · rw [langlandsWeylSet_gl2_univ] at hs; exact hs.elim
  · simp only [hsum]
    rw [show -v = -(v * Complex.exp 0) by simp]
    refine (((Complex.hasDerivAt_exp 0).tendsto_slope_zero.comp ?_).const_mul v).neg
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (((_root_.continuous_apply corootA0).tendsto 0).comp tendsto_comap).mono_left
        inf_le_left
    · refine mem_inf_of_right (mem_principal.2 fun ζ hζ => ?_)
      have := hζ.2 ∅ _ (TraceFormulaRootDatumSanity.refl_mem_langlandsWeylSet _ _)
      simp only [thetaPolynomial_gl2] at this
      exact this

instance : MeasurableSingletonClass (Multiplicative (ZMod 2)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `H₀ ≡ 0` on `ℤ/2`. -/
def H₀₁ : Multiplicative (ZMod 2) → Fin 1 → ℝ := fun _ => 0

/-- `P(ℚ) = G`. -/
abbrev top₁ : Set b₁.support → Subgroup (Multiplicative (ZMod 2)) := fun _ => ⊤

/-- `N_P(𝔸) = 1`. -/
abbrev bot₁ : Set b₁.support → Subgroup (Multiplicative (ZMod 2)) := fun _ => ⊥

/-- The point mass on `N_P(𝔸) = 1`. -/
def dn₁ : ∀ Θ, Measure (bot₁ Θ) := fun _ => Measure.dirac 1

/-- `E(x,φ,λ) = φ`, `H°_{G,χ} = H_{G,χ} = ℂ`. -/
def Eis₁ : (⊤ : Submodule ℂ ℂ) → Multiplicative (ZMod 2) → ℂ := fun φ _ => φ

theorem hE₁ : ∀ (φ : (⊤ : Submodule ℂ ℂ)) Θ, ∀ p ∈ top₁ Θ, ∀ y,
    ∫ n, Eis₁ φ (n * (p * y)) ∂dn₁ Θ = ∫ n, Eis₁ φ (n * y) ∂dn₁ Θ :=
  fun _ _ _ _ _ => rfl

theorem hH₁ : ∀ Θ, ∀ p ∈ top₁ Θ, ∀ y,
    b₁.parabolicProjection Θ (H₀₁ (p * y)) = b₁.parabolicProjection Θ (H₀₁ y) :=
  fun _ _ _ _ => rfl

theorem corootConeIndicator_gl1 (Θ : Set b₁.support) (H : Fin 1 → ℝ) :
    b₁.corootConeIndicator Θ H = 1 :=
  if_pos fun i => isEmptyElim i.1

theorem ncard_gl1 (Θ : Set b₁.support) : Θᶜ.ncard = 0 := by
  rw [Set.eq_empty_of_isEmpty Θᶜ, Set.ncard_empty]

/-- On `GL(1)` the truncation is the identity: `Λ^T E(·,φ,λ) = φ`. -/
theorem arthurTruncation_gl1 (φ : (⊤ : Submodule ℂ ℂ)) (T : Fin 1 → ℝ)
    (x : Multiplicative (ZMod 2)) :
    arthurTruncation b₁ H₀₁ top₁ bot₁ dn₁ T (Eis₁ φ) (hE₁ φ) hH₁ x = φ := by
  rw [arthurTruncation, Fintype.sum_unique, tsum_quotient_of_le le_rfl]
  simp [ncard_gl1, corootConeIndicator_gl1, Eis₁, dn₁]

theorem law₁ (φ'' φ : (⊤ : Submodule ℂ ℂ)) : inner ℂ φ φ'' =
    ∫ x, Eis₁ φ'' x * starRingEnd ℂ (arthurTruncation b₁ H₀₁ top₁ bot₁ dn₁ 0 (Eis₁ φ) (hE₁ φ)
      hH₁ x) ∂Measure.dirac 1 := by
  simp only [arthurTruncation_gl1]
  simp [Eis₁]

/-- `M^T_G = 1` on `H_{G,χ} = ℂ` for `GL(1)` (`Λ^T = 1` on cusp forms). -/
def gl1Operator : TruncatedEisensteinOperator b₁ H₀₁ top₁ bot₁ dn₁ (Measure.dirac 1)
    (⊤ : Submodule ℂ ℂ) Eis₁ hE₁ hH₁ 0 where
  toLinearMap := LinearMap.id
  integrable _ _ := integrable_dirac enorm_lt_top
  inner_apply := law₁

/-- The Hermitian law is satisfiable on `GL(1)`: `M^T_G = 1` satisfies
`⟪φ, M^T φ''⟫ = ∫ E(x,φ'',λ) conj(Λ^T E(x,φ,λ)) dx = φ'' · conj φ`. -/
theorem truncatedEisensteinOperator_gl1_nonempty :
    Nonempty (TruncatedEisensteinOperator b₁ H₀₁ top₁ bot₁ dn₁ (Measure.dirac 1)
      (⊤ : Submodule ℂ ℂ) Eis₁ hE₁ hH₁ 0) :=
  ⟨gl1Operator⟩

section General

variable {G : Type*} [Group G] [MeasurableSpace G] {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {b : P.Base} {H₀ : G → N}
  {Pℚ Nu : Set b.support → Subgroup G} {dn : ∀ Θ, Measure (Nu Θ)} {dx : Measure G} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {H0 : Submodule ℂ V} {Eis : H0 → G → ℂ} {hE hH}
  {T : N}

/-- The law determines `M^T`. -/
theorem truncatedEisensteinOperator_unique
    (MT MT' : TruncatedEisensteinOperator b H₀ Pℚ Nu dn dx H0 Eis hE hH T) : MT = MT' := by
  have h : MT.toLinearMap = MT'.toLinearMap := LinearMap.ext fun φ'' => ext_inner_left ℂ fun φ =>
    (MT.inner_apply φ'' φ).trans (MT'.inner_apply φ'' φ).symm
  cases MT
  cases MT'
  cases h
  rfl

/-- Equation (15.1): since `Λ^T` is a self-adjoint projection, it may be put before both factors,
and then `M^T` is self-adjoint and positive. -/
theorem truncatedEisensteinOperator_isPositive
    (MT : TruncatedEisensteinOperator b H₀ Pℚ Nu dn dx H0 Eis hE hH T)
    (hΛ : ∀ φ'' φ, ∫ x, Eis φ'' x *
        starRingEnd ℂ (arthurTruncation b H₀ Pℚ Nu dn T (Eis φ) (hE φ) hH x) ∂dx =
      ∫ x, arthurTruncation b H₀ Pℚ Nu dn T (Eis φ'') (hE φ'') hH x *
        starRingEnd ℂ (arthurTruncation b H₀ Pℚ Nu dn T (Eis φ) (hE φ) hH x) ∂dx) :
    MT.toLinearMap.IsPositive := by
  refine ⟨fun φ φ'' => ?_, fun φ => ?_⟩
  · rw [MT.inner_apply, hΛ, ← inner_conj_symm, MT.inner_apply, hΛ, ← integral_conj]
    simp only [map_mul, starRingEnd_self_apply, mul_comm]
  · rw [← inner_conj_symm, MT.inner_apply, hΛ, RCLike.conj_re]
    simp only [Complex.mul_conj]
    rw [integral_complex_ofReal]
    exact integral_nonneg fun x => Complex.normSq_nonneg _

/-- Real example (`P = G`): on cusp forms `φ`, where `E(x,φ,λ) = φ(x)` and the constant terms along
the proper parabolic subgroups vanish, `M^T_{G,χ} = 1`, for every group `G` and every `T`. -/
theorem truncatedEisensteinOperator_cuspidal
    (hcusp : ∀ φ Θ, Θ ≠ univ → ∀ y, ∫ n, Eis φ (n * y) ∂dn Θ = 0)
    (hG : ∀ φ y, ∫ n, Eis φ (n * y) ∂dn univ = Eis φ y) (hL : ∀ φ, MemLp (Eis φ) 2 dx)
    (hinner : ∀ φ'' φ, inner ℂ φ φ'' = ∫ x, Eis φ'' x * starRingEnd ℂ (Eis φ x) ∂dx) :
    ∃ MT : TruncatedEisensteinOperator b H₀ Pℚ Nu dn dx H0 Eis hE hH T,
      MT.toLinearMap = LinearMap.id := by
  have h (φ x) : arthurTruncation b H₀ Pℚ Nu dn T (Eis φ) (hE φ) hH x = Eis φ x :=
    TruncationSanity.arthurTruncation_of_cuspidal b H₀ Pℚ Nu dn T _ _ _ (hcusp φ) (hG φ) x
  refine ⟨⟨LinearMap.id, fun φ'' φ => ?_, fun φ'' φ => ?_⟩, rfl⟩
  · simp only [h]
    exact (hL φ'').integrable_mul (hL φ).star
  · simpa only [h, LinearMap.id_apply] using hinner φ'' φ

/-- If `I` preserves `H°_{P,χ}` (for `I_{P,χ}(λ,f)`: if `f` is `K`-finite) and `M^T` is
self-adjoint, the weighted character is `Σ_i ⟨M^T I e_i, e_i⟩`. -/
theorem weightedCharacter_eq_tsum (MT : TruncatedEisensteinOperator b H₀ Pℚ Nu dn dx H0 Eis hE hH T)
    (hM : MT.toLinearMap.IsSymmetric) {κ : Type*} (e : HilbertBasis κ ℂ V) (he : ∀ i, e i ∈ H0)
    (I : V →L[ℂ] V) (hI : ∀ φ ∈ H0, I φ ∈ H0) :
    MT.weightedCharacter e he I =
      ∑' i, inner ℂ (e i) (MT.toLinearMap ⟨I (e i), hI _ (he i)⟩ : V) :=
  tsum_congr fun i => hM ⟨e i, he i⟩ ⟨I (e i), hI _ (he i)⟩

end General

/-- `M^T_G = 1` is the only such operator on `GL(1)`. -/
theorem truncatedEisensteinOperator_gl1_eq (MT : TruncatedEisensteinOperator b₁ H₀₁ top₁ bot₁ dn₁
    (Measure.dirac 1) (⊤ : Submodule ℂ ℂ) Eis₁ hE₁ hH₁ 0) :
    MT.toLinearMap = LinearMap.id :=
  congrArg _ (truncatedEisensteinOperator_unique MT gl1Operator)

/-- The weighted character of `I = a · 1` on `GL(1)` is `a`. -/
theorem weightedCharacter_gl1 (a : ℂ) :
    gl1Operator.weightedCharacter (OrthonormalBasis.singleton (Fin 1) ℂ).toHilbertBasis
      (fun _ => trivial) (a • ContinuousLinearMap.id ℂ ℂ) = a := by
  simp [TruncatedEisensteinOperator.weightedCharacter, gl1Operator, tsum_fintype,
    OrthonormalBasis.coe_toHilbertBasis]

/-- The weighted character of `I = i · 1` on `GL(1)` is `i` (not `-i`). -/
theorem weightedCharacter_gl1_I :
    gl1Operator.weightedCharacter (OrthonormalBasis.singleton (Fin 1) ℂ).toHilbertBasis
      (fun _ => trivial) (Complex.I • ContinuousLinearMap.id ℂ ℂ) = Complex.I :=
  weightedCharacter_gl1 Complex.I

/-- `H₀` on `ℤ/4`: `(3, 0)` at `g³`, `(1, 0)` elsewhere. -/
def H₀₄ : G₄ → Fin 2 → ℝ := fun g => if g = Multiplicative.ofAdd 3 then ![3, 0] else ![1, 0]

/-- `P(ℚ) = N_P(𝔸) = 1` for both `P = B` and `P = G`. -/
abbrev triv₄ : Set (standardBase 2).support → Subgroup G₄ := fun _ => ⊥

/-- The point mass on `N_P(𝔸) = 1`. -/
def dn₄ : ∀ Θ, Measure (triv₄ Θ) := fun _ => Measure.dirac 1

theorem hφ₄ (φ : G₄ → ℂ) : ∀ Θ, ∀ p ∈ triv₄ Θ, ∀ y,
    ∫ n, φ (n * (p * y)) ∂dn₄ Θ = ∫ n, φ (n * y) ∂dn₄ Θ := by
  rintro Θ p hp y; rw [Subgroup.mem_bot.1 hp, one_mul]

theorem hH₄ : ∀ Θ, ∀ p ∈ triv₄ Θ, ∀ y, (standardBase 2).parabolicProjection Θ (H₀₄ (p * y)) =
    (standardBase 2).parabolicProjection Θ (H₀₄ y) := by
  rintro Θ p hp y; rw [Subgroup.mem_bot.1 hp, one_mul]

/-- `Λ^T φ = φ · (1 − τ̂_B(H₀ − T))` on this datum. -/
theorem arthurTruncation_z4 (T : Fin 2 → ℝ) (φ : G₄ → ℂ) (x : G₄) :
    arthurTruncation (standardBase 2) H₀₄ triv₄ triv₄ dn₄ T φ (hφ₄ φ) hH₄ x =
      φ x * (1 - ((standardBase 2).corootConeIndicator ∅ (H₀₄ x - T) : ℂ)) := by
  unfold arthurTruncation
  rw [Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h =>
    TruncationSanity.set_cases_absurd Θ h]
  rw [TruncationSanity.tsum_quotient_of_le le_rfl, TruncationSanity.tsum_quotient_of_le le_rfl]
  simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, dn₄,
    TruncationSanity.integral_dirac_bot, TruncationSanity.corootConeIndicator_univ,
    TruncationSanity.parabolicProjection_empty, compl_empty, compl_univ, ncard_empty,
    ncard_univ, Nat.card_unique]
  push_cast
  ring

/-- `H_{B,χ} = ℂ²`. -/
abbrev V₂ := EuclideanSpace ℂ (Fin 2)

/-- `E(g,φ,λ)`: `φ₀` on `{1, g}`, `φ₁` on `{g², g³}`, for `φ ∈ H°_{B,χ} = H_{B,χ}`. -/
def Eis₄ (φ : (⊤ : Submodule ℂ V₂)) (g : G₄) : ℂ :=
  if g = Multiplicative.ofAdd 0 ∨ g = Multiplicative.ofAdd 1 then φ.1 0 else φ.1 1

/-- `T = (2, 0)`. -/
def T₄ : Fin 2 → ℝ := ![2, 0]

/-- `Λ^T` cuts off `g³` (`H₀(g³) − T = (1, 0)` lies in the cone) and keeps the rest
(`H₀ − T = (−1, 0)`). -/
theorem truncation_z4 (φ : G₄ → ℂ) (g : G₄) :
    arthurTruncation (standardBase 2) H₀₄ triv₄ triv₄ dn₄ T₄ φ (hφ₄ φ) hH₄ g =
      if g = Multiplicative.ofAdd 3 then 0 else φ g := by
  rw [arthurTruncation_z4, TruncationSanity.corootInd_empty_gl2]
  by_cases h : g = Multiplicative.ofAdd 3
  · simp [h, H₀₄, T₄]
    norm_num
  · simp [h, H₀₄, T₄]

/-- `M^T = diag(2, 1)`. -/
def M₄ : (⊤ : Submodule ℂ V₂) →ₗ[ℂ] (⊤ : Submodule ℂ V₂) :=
  (Matrix.toEuclideanLin (Matrix.diagonal ![(2 : ℂ), 1])).restrict fun _ _ => trivial

theorem law₄ (φ'' φ : (⊤ : Submodule ℂ V₂)) : inner ℂ φ (M₄ φ'') =
    ∫ x, Eis₄ φ'' x * starRingEnd ℂ (arthurTruncation (standardBase 2) H₀₄ triv₄ triv₄ dn₄ T₄
      (Eis₄ φ) (hφ₄ (Eis₄ φ)) hH₄ x) ∂Measure.count := by
  rw [integral_count, sum_z4]
  simp only [truncation_z4, Eis₄]
  rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp (config := {decide := true}) [M₄, dotProduct, Fin.sum_univ_two, Matrix.mulVec,
    Matrix.diagonal]
  ring

/-- MODEL: rank one, `P = B`, with Arthur's truncation acting. On `GL(2)`'s root datum
(`Δ₀ = {α}`, so `Λ^T` has the two terms `P = G` and `P = B`), `G = ℤ/4` with `P(ℚ) = N_P(𝔸) = 1`,
`H₀(g³) = (3, 0)`, `H₀ = (1, 0)` elsewhere, `T = (2, 0)`, `dx` the counting measure,
`H_{B,χ} = ℂ²` and `E(·,φ,λ)` equal to `φ₀` on `{1, g}` and `φ₁` on `{g², g³}`: `Λ^T` kills `g³`,
so `⟨M^T φ'', φ⟩ = 2 φ''₀ conj φ₀ + φ''₁ conj φ₁` and `M^T = diag(2, 1)`, whereas the
untruncated form would give `2 · 1`. -/
def z4Operator : TruncatedEisensteinOperator (standardBase 2) H₀₄ triv₄ triv₄ dn₄ Measure.count
    (⊤ : Submodule ℂ V₂) Eis₄ (fun φ => hφ₄ (Eis₄ φ)) hH₄ T₄ where
  toLinearMap := M₄
  integrable _ _ := .of_finite
  inner_apply := law₄

/-- On this model the law forces `M^T = diag(2, 1)`. -/
theorem truncatedEisensteinOperator_z4_eq (MT : TruncatedEisensteinOperator (standardBase 2) H₀₄
    triv₄ triv₄ dn₄ Measure.count (⊤ : Submodule ℂ V₂) Eis₄ (fun φ => hφ₄ (Eis₄ φ)) hH₄ T₄) :
    MT.toLinearMap = M₄ :=
  congrArg _ (truncatedEisensteinOperator_unique MT z4Operator)

/-- `I = (i 1; 1 1)` (not diagonal). -/
def I₄ : V₂ →L[ℂ] V₂ := Matrix.toEuclideanCLM (𝕜 := ℂ) !![Complex.I, 1; 1, 1]

/-- `tr(M^T I) = 2i + 1` for `M^T = diag(2, 1)`, `I = (i 1; 1 1)`: not `tr I = i + 1`. -/
theorem weightedCharacter_z4 :
    z4Operator.weightedCharacter (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
      (fun _ => trivial) I₄ = 2 * Complex.I + 1 := by
  simp [TruncatedEisensteinOperator.weightedCharacter, z4Operator, tsum_fintype,
    OrthonormalBasis.coe_toHilbertBasis, Fin.sum_univ_two, M₄, I₄, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, Matrix.diagonal,
    map_ofNat, mul_comm]

section Unbounded

open ComplementaryLemmas.UnboundedTruncation

/-- An unbounded `M^T`, as for `SL(2)` at imaginary `λ`. In the rank one model of
`ComplementaryLemmas.UnboundedTruncation`, `H_{B,χ} = ℓ²(ℕ)` with `H°_{B,χ}` the sequences of finite
support, `E(·,φ,λ)` is not square integrable, `Λ^T` leaves `k + 1` points where it is `φ_k`, and
`M^T = diag(k + 1)`. Catches an operator that is asked to be bounded, or to be defined on all of
`H_{P,χ}`. -/
theorem truncatedEisensteinOperator_unbounded :
    Nonempty (TruncatedEisensteinOperator (standardBase 2) height triv triv
      ComplementaryLemmas.UnboundedTruncation.dn Measure.count lp.finitelySupported eis eis_invariant
      height_invariant 0) :=
  ⟨{ toLinearMap := multiplier
     integrable := integrable_integrand
     inner_apply := inner_multiplier }⟩

end Unbounded

end WeightedCharacterSanity
