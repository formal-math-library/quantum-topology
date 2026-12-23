import Canon.Lemmas.SatakeTheory.Factorisation.RootTensor
import Canon.Lemmas.LanglandsTheory.ChainSections.RootSplit
import Canon.Lemmas.SatakeTheory.Factorisation.RootedHom

/-!
# Roots on the parts give roots on the chain

Let a chain over an operation in which no Hecke input precedes another have morphisms to chains
with roots over the parts of the inputs.  The tensor products of the roots of the inputs are roots
of all runs, so the chain has roots with which these become morphisms of chains with roots.  This
uses that relative determinants are invertible, have images along morphisms and compose
associatively and, for runs of which neither is before the other, symmetrically.

With `exists_chain_of_parts` and `existsUnique_rootedHom` this makes the chains with roots over
such an operation the product of those over the parts.

## Main results

* `SatakeTheory.Factorisation.exists_rootedPoint_of_parts`
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsSpectral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.Factorisation

section Squares

variable {R : Type u} [CommRing R] {ρ : FactorisationOperation.{w}} {M : RootSet ρ → Type u}
  [∀ D, AddCommGroup (M D)] [∀ D, Module R (M D)]
  {μ : ∀ {D₁ D₂ D₃ : RootSet ρ}, RootSet.IsSplit D₁ D₂ D₃ → M D₁ ⊗[R] M D₂ →ₗ[R] M D₃}

/-- The product of squares of a product. -/
abbrev squareProduct (μ : ∀ {D₁ D₂ D₃ : RootSet ρ}, RootSet.IsSplit D₁ D₂ D₃ →
      M D₁ ⊗[R] M D₂ →ₗ[R] M D₃) {D₁ D₂ D₃ : RootSet ρ} (h : RootSet.IsSplit D₁ D₂ D₃) :
    (M D₁ ⊗[R] M D₁) ⊗[R] (M D₂ ⊗[R] M D₂) →ₗ[R] M D₃ ⊗[R] M D₃ :=
  (TensorProduct.map (μ h) (μ h)).comp
    (TensorProduct.tensorTensorTensorComm R (M D₁) (M D₁) (M D₂) (M D₂)).toLinearMap

/-- Squares of associative symmetric products are associative and symmetric. -/
theorem IsRootProduct.square (hμ : IsRootProduct @μ) :
    IsRootProduct (M := fun D => M D ⊗[R] M D) fun h => squareProduct @μ h where
  assoc h₁₂ h h₂₃ h' x y z := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul x₁ x₂ =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, ha, hb]
    | tmul y₁ y₂ =>
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
    | tmul z₁ z₂ =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, hμ.assoc h₁₂ h h₂₃ h']
  swap h h' x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, ha, hb]
    | tmul x₁ x₂ =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, ha, hb]
    | tmul y₁ y₂ =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, hμ.swap h h']

/-- Squares of bijective products are bijective. -/
theorem bijective_squareProduct {D₁ D₂ D₃ : RootSet ρ} (h : RootSet.IsSplit D₁ D₂ D₃)
    (hb : Function.Bijective (μ h)) : Function.Bijective (squareProduct @μ h) := by
  let e := LinearEquiv.ofBijective (μ h) hb
  have : squareProduct @μ h = ((TensorProduct.tensorTensorTensorComm R (M D₁) (M D₁) (M D₂)
      (M D₂)).trans (TensorProduct.congr e e)).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  rw [this]
  exact LinearEquiv.bijective _

/-- The tensor square of a surjective semilinear map is surjective. -/
theorem surjective_map_self {S : Type u} [CommRing S] {σ : R →+* S}
    {N N' : Type u} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module S N'] {r : N →ₛₗ[σ] N'}
    (hr : Function.Surjective r) : Function.Surjective (TensorProduct.map r r) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | tmul y z =>
    obtain ⟨y, rfl⟩ := hr y
    obtain ⟨z, rfl⟩ := hr z
    exact ⟨y ⊗ₜ z, TensorProduct.map_tmul _ _ _ _⟩

end Squares

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **Roots on the parts of the inputs give roots on the chain.** -/
theorem exists_rootedPoint_of_parts
    (hinv : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hpush : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hmul : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        Function.Bijective c ∧ ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hassoc : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H))
      {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
      (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
      (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a},
      P.IsRunComposite h₁₂ a₁ a₂ a₁₂ → P.IsRunComposite h a₁₂ a₃ a →
        P.IsRunComposite h₂₃ a₂ a₃ a₂₃ → P.IsRunComposite h' a₁ a₂₃ a)
    (hswap : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃) {a₁ a₂ a₃},
      P.IsRunComposite h a₁ a₂ a₃ → P.IsRunComposite h' a₂ a₁ a₃)
    (A : ChainPoint.{u, w} X (hopfGroup k H)) (hρ : ∀ a b, ¬ Precedes A.operation a b)
    {A' : heckeInputs A.operation → RootedChainPoint.{u, w} k H X}
    (π : ∀ a, A ⟶ (A' a).chain) (hπ : ∀ a, IsInputPart (ChainPoint.Hom.operation (π a)) a.1)
    [hi : ∀ a, IsIso (ChainPoint.Hom.map (π a))] :
    ∃ (B : RootedChainPoint.{u, w} k H X) (e : B.chain = A) (π' : ∀ a, B ⟶ A' a),
      ∀ a, RootedChainPoint.Hom.chain (π' a) = eqToHom e ≫ π a := by
  classical
  have hbij : ∀ a, Function.Bijective (ChainPoint.Hom.map (π a)).hom.toRingHom := fun a =>
    ConcreteCategory.bijective_of_isIso (ChainPoint.Hom.map (π a))
  -- a line for every input, carried onto the root of the part
  have hline : ∀ b, ∃ N : ModuleCat.{u} A.algebra, Module.Invertible A.algebra N ∧
      ∀ (hb : b ∈ heckeInputs A.operation) (E : RootSet (A' ⟨b, hb⟩).chain.operation),
        ∃ q : N →ₛₗ[(ChainPoint.Hom.map (π ⟨b, hb⟩)).hom.toRingHom] (A' ⟨b, hb⟩).root E,
          Function.Bijective q := fun b => by
    by_cases hb : b ∈ heckeInputs A.operation
    swap
    · exact ⟨ModuleCat.of A.algebra A.algebra, inferInstanceAs (Module.Invertible _ A.algebra),
        fun h => absurd h hb⟩
    obtain ⟨D, hD⟩ := exists_rootSet hρ (Set.singleton_subset_iff.2 hb) (Set.singleton_nonempty b)
    obtain ⟨E₀, -⟩ := (hπ ⟨b, hb⟩).exists_isComap hD
    have := (A' ⟨b, hb⟩).invertible E₀
    let ψ := ChainPoint.Hom.map (π ⟨b, hb⟩)
    obtain ⟨N, i, hN, hi'⟩ := exists_baseChange_line (inv ψ).hom.toRingHom ((A' ⟨b, hb⟩).root E₀)
    have hib := bijective_of_span (ConcreteCategory.bijective_of_isIso (inv ψ)) hi'
    obtain ⟨q, hq⟩ := exists_semilinear_lift (σ := ψ.hom.toRingHom) (ν := RingHom.id A.algebra)
      (fun c => by
        change c = (ψ ≫ inv ψ).hom c
        rw [IsIso.hom_inv_id]
        rfl) hib (LinearMap.id : N →ₗ[A.algebra] N)
    refine ⟨N, hN, fun _ E => ?_⟩
    obtain rfl := (hπ ⟨b, hb⟩).eq_of_rootSet E E₀
    exact ⟨q, Function.LeftInverse.injective (g := i) hq,
      fun z => ⟨i z, hib.1 (hq (i z))⟩⟩
  choose L hL q hq using hline
  let N : RootSet A.operation → ModuleCat.{u} A.algebra := fun D =>
    ModuleCat.of A.algebra (tensorOver A.algebra (fun b => L b) D.carrier)
  have hN : ∀ D, Module.Invertible A.algebra (N D) :=
    invertible_tensorOver (fun b => L b) hρ fun b _ => hL b
  -- the maps of the roots of the parts
  have hr : ∀ a (D : RootSet A.operation) (E : RootSet (A' a).chain.operation),
      RootSet.IsComap (ChainPoint.Hom.operation (π a)) D E →
        ∃ r : N D →ₛₗ[(ChainPoint.Hom.map (π a)).hom.toRingHom] (A' a).root E,
          Function.Bijective r := fun a D E h => by
    have hD := (hπ a).carrier_eq_of_isComap h
    have : Subsingleton D.carrier := (hD ▸ Set.subsingleton_singleton :
      D.carrier.Subsingleton).coe_sort
    let e := PiTensorProduct.subsingletonEquiv (R := A.algebra)
      (s := fun c : D.carrier => L c.1) ⟨a.1, hD.ge rfl⟩
    exact ⟨(q a.1 a.2 E).comp e.toLinearMap, (hq a.1 a.2 E).comp e.bijective⟩
  choose r hr using hr
  choose p hp_span hp_iff using fun a (D : RootSet A.operation)
      (E : RootSet (A' a).chain.operation)
      (h : RootSet.IsComap (ChainPoint.Hom.operation (π a)) D E) => hpush (π a) h
  -- the squares on the runs of one input
  have hs₀ : ∀ D : RootSet A.operation, D.carrier.Subsingleton →
      ∃ s : N D ⊗[A.algebra] N D →ₗ[A.algebra] A.RunDet D, Function.Surjective s ∧
        ∀ a E (h : RootSet.IsComap (ChainPoint.Hom.operation (π a)) D E) x y,
          p a D E h (s (x ⊗ₜ y)) = (A' a).square E (r a D E h x ⊗ₜ r a D E h y) := fun D hD => by
    obtain ⟨a, ha⟩ := exists_carrier_eq_singleton hD
    obtain ⟨E, hE⟩ := (hπ a).exists_isComap ha
    have := hinv A D
    have := hinv (A' a).chain E
    have hpb := bijective_of_span (hbij a) (hp_span a D E hE)
    obtain ⟨s, hs⟩ := exists_semilinear_lift (σ := RingHom.id A.algebra) (fun _ => rfl) hpb
      (((A' a).square E).comp (TensorProduct.map (r a D E hE) (r a D E hE)))
    refine ⟨s, fun z => ?_, fun b E' h x y => ?_⟩
    · obtain ⟨t, ht⟩ := ((A' a).square_bijective E).2 (p a D E hE z)
      obtain ⟨t', rfl⟩ := surjective_map_self (hr a D E hE).2 t
      exact ⟨t', hpb.1 ((hs t').trans ht)⟩
    · obtain rfl : b = a := Subtype.ext (Set.singleton_eq_singleton_iff.1
        (((hπ b).carrier_eq_of_isComap h).symm.trans ha))
      obtain rfl := (hπ b).eq_of_rootSet E' E
      exact (hs (x ⊗ₜ y)).trans
        (congrArg ((A' b).square E') (TensorProduct.map_tmul _ _ _ _))
  choose s₀ hs₀surj hs₀ using hs₀
  choose c hcb hc using fun {D₁ D₂ D₃ : RootSet A.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃) => hmul A h
  let μ : ∀ {D₁ D₂ D₃ : RootSet A.operation}, RootSet.IsSplit D₁ D₂ D₃ →
      N D₁ ⊗[A.algebra] N D₂ →ₗ[A.algebra] N D₃ := fun h =>
    (mulTensor (R := A.algebra) (fun b => L b) h.union_eq h.disjoint).toLinearMap
  have hμ : IsRootProduct (M := fun D => N D) @μ := isRootProduct_mulTensor fun b => L b
  have hν : IsRootProduct (M := fun D => A.RunDet D) fun h => c h :=
    ⟨fun h₁₂ h h₂₃ h' x y z => (hc h' _ _ _).1
        (hassoc A h₁₂ h h₂₃ h' ((hc h₁₂ _ _ _).2 rfl) ((hc h _ _ _).2 rfl)
          ((hc h₂₃ _ _ _).2 rfl)),
      fun h h' x y => ((hc h' _ _ _).1 (hswap A h h' ((hc h _ _ _).2 rfl))).symm⟩
  obtain ⟨s, ⟨hs₁, hsμ⟩, -⟩ := existsUnique_rootMaps (σ := RingHom.id A.algebra) hρ hμ.square
    (fun h => bijective_squareProduct h (LinearEquiv.bijective _)) hν s₀
  have hsb : ∀ D, Function.Bijective (s D) := fun D => by
    suffices key : Function.Surjective (s D) by
      have := hN D
      have := hinv A D
      exact Module.Invertible.bijective_of_surjective key
    induction D using rootSet_induction hρ with
    | h₁ D hD => rw [hs₁ D hD]; exact hs₀surj D hD
    | @h₂ D₁ D₂ D₃ h e₁ e₂ =>
      intro z
      obtain ⟨t, rfl⟩ := (hcb h).2 z
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
      | add a b ha hb =>
        obtain ⟨a', ha⟩ := ha
        obtain ⟨b', hb⟩ := hb
        exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
      | tmul z₁ z₂ =>
        obtain ⟨t₁, rfl⟩ := e₁ z₁
        obtain ⟨t₂, rfl⟩ := e₂ z₂
        exact ⟨_, hsμ h t₁ t₂⟩
  let B : RootedChainPoint.{u, w} k H X :=
    { chain := A
      root := N
      invertible := hN
      square := s
      square_bijective := hsb
      mul := fun h => μ h
      mul_bijective := fun h => (mulTensor (fun b => L b) h.union_eq h.disjoint).bijective
      square_mul := fun h x₁ y₁ x₂ y₂ =>
        (hc h _ _ _).2 (hsμ h (x₁ ⊗ₜ y₁) (x₂ ⊗ₜ y₂))
      mul_mul := fun h₁₂ h h₂₃ h' => hμ.assoc h₁₂ h h₂₃ h'
      mul_swap := fun h h' => hμ.swap h h' }
  let π' : ∀ a, B ⟶ A' a := fun a =>
    { chain := π a
      root := fun {D E} h => r a D E h
      span_root := fun {D E} h => by
        rw [Set.range_eq_univ.2 (hr a D E h).2, Submodule.span_univ]
      root_square := fun {D E} h x y => by
        have hD : D.carrier.Subsingleton :=
          (hπ a).carrier_eq_of_isComap h ▸ Set.subsingleton_singleton
        refine (hp_iff a D E h _ _).2 ?_
        change _ = p a D E h (s D (x ⊗ₜ y))
        rw [hs₁ D hD, hs₀ D hD a E h]
      root_mul := fun {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y => by
        have e := ((hπ a).eq_of_rootSet E₁ E₂)
        exact absurd h' (LanglandsTheory.RootSplit.not_isSplit_of_mem E₁.nonempty.some_mem
          (e ▸ E₁.nonempty.some_mem)) }
  exact ⟨B, rfl, π', fun a => (Category.id_comp (π a)).symm⟩

end SatakeTheory.Factorisation
