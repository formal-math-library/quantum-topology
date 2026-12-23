/-
Extending algebra homomorphisms to the integral form of a quantum group with a larger Cartan part.
-/
import Canon.QuantumGroup.FullForm
import Canon.Lemmas.QuantumGroup.IntegralFree.Triangular
import Canon.Lemmas.QuantumGroup.TriangularDecomposition

/-!
# Homomorphisms out of integral forms with a larger Cartan part
-/

open scoped TensorProduct

namespace TensorProduct

/-- Let `K` be the field of fractions of `A`.  The tensor product over `A` of two injective
linear maps into `K`-vector spaces stays injective as a map to the tensor product over `K`, if
one of the sources is flat. -/
theorem map_injective_of_fractionRing {A K M₁ M₂ V₁ V₂ : Type*} [CommRing A] [Field K]
    [Algebra A K] [IsFractionRing A K] [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂]
    [Module A M₂] [AddCommGroup V₁] [Module K V₁] [Module A V₁] [IsScalarTower A K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module A V₂] [IsScalarTower A K V₂] [Module.Flat A M₁]
    {j₁ : M₁ →ₗ[A] V₁} {j₂ : M₂ →ₗ[A] V₂} (h₁ : Function.Injective j₁)
    (h₂ : Function.Injective j₂) :
    Function.Injective (mapOfCompatibleSMul K A A V₁ V₂ ∘ₗ map j₁ j₂) := by
  have : Module.Flat A V₂ := Subalgebra.flat_of_module_fractionRing (K := K) V₂
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (Subalgebra.mapOfCompatibleSMul_injective_of_fractionRing V₁ V₂).comp
    ((Module.Flat.rTensor_preserves_injective_linearMap _ h₁).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ h₂))

/-- The linear map `x ⊗ h ⊗ y ↦ a x * b h * c y` attached to three linear maps into an
algebra. -/
noncomputable def mulThree {A M₁ M₂ M₃ S : Type*} [CommRing A] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃] [Ring S] [Algebra A S]
    (a : M₁ →ₗ[A] S) (b : M₂ →ₗ[A] S) (c : M₃ →ₗ[A] S) : (M₁ ⊗[A] M₂) ⊗[A] M₃ →ₗ[A] S :=
  LinearMap.mul' A S ∘ₗ map (LinearMap.mul' A S ∘ₗ map a b) c

theorem mulThree_tmul {A M₁ M₂ M₃ S : Type*} [CommRing A] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃] [Ring S] [Algebra A S]
    (a : M₁ →ₗ[A] S) (b : M₂ →ₗ[A] S) (c : M₃ →ₗ[A] S) (x : M₁) (h : M₂) (y : M₃) :
    mulThree a b c ((x ⊗ₜ h) ⊗ₜ y) = a x * b h * c y :=
  rfl

/-- Let `K` be the field of fractions of a Dedekind domain `A`, let `U` be a `K`-algebra and
suppose that the multiplication `N ⊗ H ⊗ P → U` of three subspaces of `U` is injective.  Then
so is the multiplication over `A` of submodules that embed in the three subspaces. -/
theorem mulThree_injective {A K U : Type*} [CommRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] [IsDedekindDomain A] [Ring U] [Algebra K U] [Algebra A U]
    [IsScalarTower A K U] {N H P : Submodule K U}
    (hφ : Function.Injective (mulThree N.subtype H.subtype P.subtype))
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃] [Module.Flat A M₁] [Module.Flat A M₂] (a : M₁ →ₗ[A] U)
    (b : M₂ →ₗ[A] U) (c : M₃ →ₗ[A] U) (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (haN : ∀ x, a x ∈ N) (hbH : ∀ x, b x ∈ H) (hcP : ∀ x, c x ∈ P) :
    Function.Injective (mulThree a b c) := by
  let j₁ : M₁ →ₗ[A] N := a.codRestrict (N.restrictScalars A) haN
  let j₂ : M₂ →ₗ[A] H := b.codRestrict (H.restrictScalars A) hbH
  let j₃ : M₃ →ₗ[A] P := c.codRestrict (P.restrictScalars A) hcP
  have h₁ : Function.Injective j₁ := fun x y h => ha (congrArg Subtype.val h)
  have h₂ : Function.Injective j₂ := fun x y h => hb (congrArg Subtype.val h)
  have h₃ : Function.Injective j₃ := fun x y h => hc (congrArg Subtype.val h)
  have key := hφ.comp (map_injective_of_fractionRing (K := K)
    (map_injective_of_fractionRing (K := K) h₁ h₂) h₃)
  convert key using 1
  have : mulThree a b c = (mulThree N.subtype H.subtype P.subtype).restrictScalars A ∘ₗ
      (mapOfCompatibleSMul K A A (N ⊗[K] H) P ∘ₗ
        map (mapOfCompatibleSMul K A A N H ∘ₗ map j₁ j₂) j₃) := by
    ext x y z
    rfl
  rw [this]
  rfl

end TensorProduct

open Subalgebra TensorProduct

namespace Algebra

variable {A U B N T P : Type*} [CommRing A] [Ring U] [Algebra A U] [Ring B] [Algebra A B]
  [Ring N] [Algebra A N] [Ring T] [Algebra A T] [Ring P] [Algebra A P]

/-- The product of the ranges of three algebra maps consists of the values of the multiplication
map. -/
theorem exists_mulThree_eq {a : N →ₐ[A] U} {b : T →ₐ[A] U} {c : P →ₐ[A] U} {z : U}
    (hz : z ∈ toSubmodule a.range * toSubmodule b.range * toSubmodule c.range) :
    ∃ w, mulThree a.toLinearMap b.toLinearMap c.toLinearMap w = z := by
  refine Submodule.mul_induction_on hz (fun m hm n hn => ?_) (fun x y hx hy => ?_)
  · obtain ⟨p, rfl⟩ := hn
    refine Submodule.mul_induction_on hm (fun x hx t ht => ?_) (fun x y hx hy => ?_)
    · obtain ⟨x, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := ht
      exact ⟨(x ⊗ₜ t) ⊗ₜ p, rfl⟩
    · obtain ⟨w, hw⟩ := hx
      obtain ⟨w', hw'⟩ := hy
      exact ⟨w + w', by rw [map_add, hw, hw', add_mul]⟩
  · obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', rfl⟩ := hy
    exact ⟨w + w', map_add _ _ _⟩

/-- **Homomorphisms out of a triangular product.**  Let `U` be generated by the images of three
algebras `N`, `T`, `P` for which the multiplication `N ⊗ T ⊗ P → U` is injective, and let `B` be
an algebra to which the three algebras map as well.  If the commutation rules by which products
of generators are brought into triangular order in `U` hold in `B` too, the three maps to `B` come
from one homomorphism of algebras. -/
theorem exists_algHom_of_mulThree_injective (a : N →ₐ[A] U) (b : T →ₐ[A] U) (c : P →ₐ[A] U)
    (a' : N →ₐ[A] B) (b' : T →ₐ[A] B) (c' : P →ₐ[A] B)
    (hinj : Function.Injective (mulThree a.toLinearMap b.toLinearMap c.toLinearMap))
    {Sm : Set N} {S0 : Set T} {Sp : Set P} (hSm : adjoin A Sm = ⊤) (hS0 : adjoin A S0 = ⊤)
    (hSp : adjoin A Sp = ⊤)
    (h1 : ∀ g ∈ S0, ∀ f ∈ Sm, ∃ g', b g * a f = a f * b g' ∧ b' g * a' f = a' f * b' g')
    (h2 : ∀ e ∈ Sp, ∀ g ∈ S0, ∃ g', c e * b g = b g' * c e ∧ c' e * b' g = b' g' * c' e)
    (h3 : ∀ e ∈ Sp, ∀ f ∈ Sm, (c e * a f, c' e * a' f) ∈
      toSubmodule (a.prod a').range * toSubmodule (b.prod b').range *
        Submodule.span A (c.prod c' '' Sp)) {L : Subalgebra A U}
    (hL : L = adjoin A (a '' Sm ∪ b '' S0 ∪ c '' Sp)) :
    ∃ Φ : L →ₐ[A] B, (∀ x (hx : a x ∈ L), Φ ⟨a x, hx⟩ = a' x) ∧
      (∀ t (ht : b t ∈ L), Φ ⟨b t, ht⟩ = b' t) ∧ ∀ y (hy : c y ∈ L), Φ ⟨c y, hy⟩ = c' y := by
  have hm : adjoin A (a.prod a' '' Sm) = (a.prod a').range := by
    rw [← AlgHom.map_adjoin, hSm, Algebra.map_top]
  have h0 : adjoin A (b.prod b' '' S0) = (b.prod b').range := by
    rw [← AlgHom.map_adjoin, hS0, Algebra.map_top]
  have hp : adjoin A (c.prod c' '' Sp) = (c.prod c').range := by
    rw [← AlgHom.map_adjoin, hSp, Algebra.map_top]
  have key := adjoin_union_eq_mul_mul (A := A) (Gm := a.prod a' '' Sm) (G0 := b.prod b' '' S0)
    (Gp := c.prod c' '' Sp) ?_ ?_ ?_
  · set Γ := adjoin A (a.prod a' '' Sm ∪ b.prod b' '' S0 ∪ c.prod c' '' Sp) with hΓ
    rw [hm, h0, hp] at key
    let π : Γ →ₐ[A] U := (AlgHom.fst A U B).comp Γ.val
    have hπ : Function.Injective π := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨z, hz⟩ hz0
      have hz' : z ∈ toSubmodule Γ := hz
      rw [key] at hz'
      obtain ⟨w, hw⟩ := exists_mulThree_eq hz'
      have hw0 : mulThree a.toLinearMap b.toLinearMap c.toLinearMap w = 0 := by
        rw [← show z.1 = 0 from hz0, ← hw]
        clear hw hz0 hz' hz
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, Prod.fst_add, hx, hy]
        | tmul x y =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x x' hx hx' => rw [TensorProduct.add_tmul, map_add, map_add, Prod.fst_add, hx, hx']
          | tmul x t => rfl
      have hw1 : w = 0 := hinj (hw0.trans (map_zero _).symm)
      refine Subtype.ext (?_ : z = 0)
      rw [← hw, hw1, map_zero]
    have hrange : π.range = L := by
      rw [AlgHom.range_comp, Subalgebra.range_val, hΓ, AlgHom.map_adjoin, hL, Set.image_union,
        Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
      rfl
    let Φ : π.range →ₐ[A] B :=
      ((AlgHom.snd A U B).comp Γ.val).comp (AlgEquiv.ofInjective π hπ).symm.toAlgHom
    have hΦ : ∀ (z : U × B) (_ : z ∈ Γ) (hz1 : z.1 ∈ π.range), Φ ⟨z.1, hz1⟩ = z.2 := by
      intro z hz hz1
      have : (AlgEquiv.ofInjective π hπ).symm ⟨z.1, hz1⟩ = ⟨z, hz⟩ := by
        rw [AlgEquiv.symm_apply_eq]
        rfl
      change (((AlgEquiv.ofInjective π hπ).symm ⟨z.1, hz1⟩ : Γ) : U × B).2 = z.2
      rw [this]
    have hΓm : (a.prod a').range ≤ Γ := hm ▸ adjoin_mono (Set.subset_union_left.trans
      Set.subset_union_left)
    have hΓ0 : (b.prod b').range ≤ Γ := h0 ▸ adjoin_mono (Set.subset_union_right.trans
      Set.subset_union_left)
    have hΓp : (c.prod c').range ≤ Γ := hp ▸ adjoin_mono Set.subset_union_right
    subst hrange
    exact ⟨Φ, fun x hx => hΦ (a x, a' x) (hΓm ⟨x, rfl⟩) hx,
      fun t ht => hΦ (b t, b' t) (hΓ0 ⟨t, rfl⟩) ht,
      fun y hy => hΦ (c y, c' y) (hΓp ⟨y, rfl⟩) hy⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨f, hf, rfl⟩
    obtain ⟨g', hU, hB⟩ := h1 g hg f hf
    exact ⟨(b g', b' g'), h0 ▸ ⟨g', rfl⟩, Prod.ext hU hB⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨g, hg, rfl⟩
    obtain ⟨g', hU, hB⟩ := h2 e he g hg
    exact ⟨(b g', b' g'), h0 ▸ ⟨g', rfl⟩, Prod.ext hU hB⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    rw [hm, h0]
    exact h3 e he f hf

end Algebra

namespace QuantumGroup.Uq

open AddMonoidAlgebra KBinomial

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] (A : Type*) [CommRing A] {k : Type*} [Field k]
  [Algebra A k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The group-algebra model of the Cartan part of the full form. -/
noncomputable abbrev torusForm : Subalgebra A (AddMonoidAlgebra k Λ) :=
  cartanForm A (Sum.elim R.root id) (Sum.elim (fun i => q ^ C.d i) fun _ => q)

/-- An element of the subalgebra over `A` generated by divided powers of elements `x i` lies in
the subalgebra over the field `k` generated by the `x i`. -/
theorem mem_adjoin_of_mem_adjoin_dividedPower {x : I → Uq k q R} {z : Uq k q R}
    (hz : z ∈ Algebra.adjoin A {z | ∃ (i : I) (n : ℕ), z = dividedPowerB (q ^ C.d i) (x i) n}) :
    z ∈ Algebra.adjoin k (Set.range x) := by
  have : IsScalarTower A k (Uq k q R) := isScalarTower A q R
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, n, rfl⟩ := hz
    exact Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) n) _
  | algebraMap a =>
    rw [IsScalarTower.algebraMap_apply A k (Uq k q R)]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

/-- The image of the group algebra of `Λ` lies in the subalgebra generated by the `K_μ`. -/
theorem cartanHom_mem_adjoin_K (t : AddMonoidAlgebra k Λ) :
    cartanHom k q R t ∈ Algebra.adjoin k (Set.range (K k q R)) := by
  rw [cartanHom_eq_linearCombination]
  exact Subalgebra.sum_mem _ fun μ _ =>
    Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self μ)) _

/-- The multiplication map from the tensor product over `A` of the integral forms of the negative
part, of a subalgebra `T` of the group algebra of `Λ`, and of the integral form of the positive part
is injective, when `A` is a Dedekind domain with field of fractions `k`. -/
theorem mulThree_lusztigForm_injective [IsFractionRing A k] [IsDedekindDomain A]
    (T : Subalgebra A (AddMonoidAlgebra k Λ)) :
    Function.Injective (mulThree (lusztigFormNegOver A q R).val.toLinearMap
      (((cartanHom k q R).restrictScalars A).comp T.val).toLinearMap
      (lusztigFormPosOver A q R).val.toLinearMap) := by
  have : IsScalarTower A k (Uq k q R) := isScalarTower A q R
  have h1 : Module.Flat A (lusztigFormNegOver A q R) :=
    Subalgebra.flat_of_isDedekindDomain k (lusztigFormNegOver A q R)
  have h2 : Module.Flat A T := Subalgebra.flat_of_isDedekindDomain k T
  obtain ⟨φ, hφ⟩ := exists_triangular_equiv k q R
  have hφ' : Function.Injective (mulThree
      (toSubmodule (Algebra.adjoin k (Set.range (F k q R)))).subtype
      (toSubmodule (Algebra.adjoin k (Set.range (K k q R)))).subtype
      (toSubmodule (Algebra.adjoin k (Set.range (E k q R)))).subtype) := by
    have h : mulThree (toSubmodule (Algebra.adjoin k (Set.range (F k q R)))).subtype
        (toSubmodule (Algebra.adjoin k (Set.range (K k q R)))).subtype
        (toSubmodule (Algebra.adjoin k (Set.range (E k q R)))).subtype = φ.toLinearMap :=
      TensorProduct.ext_threefold fun x y z => (hφ x y z).symm
    rw [h]
    exact φ.injective
  refine TensorProduct.mulThree_injective hφ' _ _ _ Subtype.val_injective ?_ Subtype.val_injective
    (fun x => mem_adjoin_of_mem_adjoin_dividedPower A q R x.2)
    (fun t => cartanHom_mem_adjoin_K q R t.1)
    (fun x => mem_adjoin_of_mem_adjoin_dividedPower A q R x.2)
  exact (cartanHom_injective k q R).comp Subtype.val_injective

variable {A q R}

namespace torusForm

variable (A q R) in
/-- The element `K_μ` of the Cartan part of the full form. -/
noncomputable def K (μ : Λ) : torusForm A q R :=
  ⟨single μ 1, single_mem_cartanForm _ _ μ⟩

variable (A q R) in
/-- The element `[K_μ; c choose t]` of the Cartan part of the full form. -/
noncomputable def binom (μ : Λ) (c : ℤ) (t : ℕ) : torusForm A q R :=
  ⟨kBinom q (single μ 1) (single (-μ) 1) c t,
    Algebra.subset_adjoin (Or.inr ⟨Sum.inr μ, c, t, rfl⟩)⟩

variable (A q R) in
/-- The element `[K_i; c choose t]`, at `q_i = q ^ d i`, of the Cartan part of the full form. -/
noncomputable def rootBinom (i : I) (c : ℤ) (t : ℕ) : torusForm A q R :=
  ⟨kBinom (q ^ C.d i) (single (R.root i) 1) (single (-R.root i) 1) c t,
    Algebra.subset_adjoin (Or.inr ⟨Sum.inl i, c, t, rfl⟩)⟩

variable (A q R) in
/-- The elements `K_μ`, `[K_μ; c choose t]` and `[K_i; c choose t]`. -/
def generators : Set (torusForm A q R) :=
  Set.range (K A q R) ∪ {x | ∃ μ c t, x = binom A q R μ c t} ∪
    {x | ∃ i c t, x = rootBinom A q R i c t}

theorem adjoin_generators : Algebra.adjoin A (generators A q R) = ⊤ := by
  refine (congrArg (Algebra.adjoin A) ?_).trans (Algebra.adjoin_adjoin_coe_preimage (R := A)
    (s := Set.range (fun μ : Λ => (single μ 1 : AddMonoidAlgebra k Λ)) ∪
      {x | ∃ (i : I ⊕ Λ) (c : ℤ) (t : ℕ), x = kBinom (Sum.elim (fun i => q ^ C.d i) (fun _ => q) i)
        (single (Sum.elim R.root id i) 1) (single (-Sum.elim R.root id i) 1) c t}))
  ext x
  constructor
  · rintro ((⟨μ, rfl⟩ | ⟨μ, c, t, rfl⟩) | ⟨i, c, t, rfl⟩)
    · exact Or.inl ⟨μ, rfl⟩
    · exact Or.inr ⟨Sum.inr μ, c, t, rfl⟩
    · exact Or.inr ⟨Sum.inl i, c, t, rfl⟩
  · rintro (⟨μ, h⟩ | ⟨i | μ, c, t, h⟩)
    · exact Or.inl (Or.inl ⟨μ, Subtype.ext h⟩)
    · exact Or.inr ⟨i, c, t, Subtype.ext h⟩
    · exact Or.inl (Or.inr ⟨μ, c, t, Subtype.ext h⟩)

end torusForm

/-- The binomial element `[K_μ; c choose t]` moves to the right of a divided power of `F_i` at the
cost of lowering `c` by `n ⟨μ, α_i⟩`. -/
theorem kBinom_K_mul_dividedPower_F (μ : Λ) (i : I) (v : kˣ) (n : ℕ) (c : ℤ) (t : ℕ) :
    kBinom q (K k q R μ) (K k q R (-μ)) c t * dividedPowerB v (F k q R i) n =
      dividedPowerB v (F k q R i) n *
        kBinom q (K k q R μ) (K k q R (-μ)) (c + -(R.pairing i μ * n)) t := by
  refine kBinom_mul_of_mul_eq_smul _ ?_ ?_ c t
  · rw [K_mul_dividedPower_F, Units.val_zpow_eq_zpow_val]
  · rw [K_mul_dividedPower_F, map_neg, Units.val_zpow_eq_zpow_val, neg_mul, neg_neg]

/-- The binomial element `[K_μ; c choose t]` moves to the right of a divided power of `E_i` at the
cost of raising `c` by `n ⟨μ, α_i⟩`. -/
theorem kBinom_K_mul_dividedPower_E (μ : Λ) (i : I) (v : kˣ) (n : ℕ) (c : ℤ) (t : ℕ) :
    kBinom q (K k q R μ) (K k q R (-μ)) c t * dividedPowerB v (E k q R i) n =
      dividedPowerB v (E k q R i) n *
        kBinom q (K k q R μ) (K k q R (-μ)) (c + R.pairing i μ * n) t := by
  refine kBinom_mul_of_mul_eq_smul _ ?_ ?_ c t
  · rw [K_mul_dividedPower_E, Units.val_zpow_eq_zpow_val]
  · rw [K_mul_dividedPower_E, map_neg, Units.val_zpow_eq_zpow_val, neg_mul]

/-- The full form contains the binomial elements `[K_μ; c choose t]` for every `c`. -/
theorem kBinom_K_mem_fullFormOver (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hqA : (q : k) ∈ (algebraMap A k).range)
    (hqA' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (μ : Λ) (c : ℤ) (t : ℕ) :
    kBinom q (K k q R μ) (K k q R (-μ)) c t ∈ fullFormOver A q R := by
  have h1 := kBinom_mem_binomSpan (A := A) (K := (single μ 1 : AddMonoidAlgebra k Λ))
    (K' := single (-μ) 1) hq hqA hqA' (by rw [single_mul_single, add_neg_cancel, one_mul, one_def])
    c t
  have h2 : binomSpan A q (single μ 1 : AddMonoidAlgebra k Λ) (single (-μ) 1) ≤
      (toSubmodule (fullFormOver A q R)).comap
        ((cartanHom k q R).restrictScalars A).toLinearMap := by
    have h0 : ∀ t, cartanHom k q R (kBinom q (single μ 1) (single (-μ) 1) 0 t) ∈
        fullFormOver A q R := fun t => by
      rw [map_kBinom, cartanHom_single, cartanHom_single, one_smul, one_smul]
      exact le_sup_right (a := lusztigFormOver A q R) (Algebra.subset_adjoin ⟨μ, t, rfl⟩)
    refine binomSpan_le h0 fun t => ?_
    change cartanHom k q R _ ∈ fullFormOver A q R
    rw [map_mul, cartanHom_single, one_smul]
    exact mul_mem (le_sup_left (a := lusztigFormOver A q R) (K_mem_lusztigForm μ)) (h0 t)
  have h3 := h2 h1
  change cartanHom k q R _ ∈ fullFormOver A q R at h3
  rwa [map_kBinom, cartanHom_single, cartanHom_single, one_smul, one_smul] at h3

variable (A q R) in
/-- The algebra map from the Cartan part of the full form to the quantum group. -/
noncomputable def torusToUq : torusForm A q R →ₐ[A] Uq k q R :=
  ((cartanHom k q R).restrictScalars A).comp (torusForm A q R).val

theorem torusToUq_K (μ : Λ) : torusToUq A q R (torusForm.K A q R μ) = K k q R μ := by
  change cartanHom k q R (single μ 1) = _
  rw [cartanHom_single, one_smul]

theorem torusToUq_binom (μ : Λ) (c : ℤ) (t : ℕ) :
    torusToUq A q R (torusForm.binom A q R μ c t) = kBinom q (K k q R μ) (K k q R (-μ)) c t := by
  change cartanHom k q R (kBinom q (single μ 1) (single (-μ) 1) c t) = _
  rw [map_kBinom, cartanHom_single, cartanHom_single, one_smul, one_smul]

theorem torusToUq_rootBinom (i : I) (c : ℤ) (t : ℕ) :
    torusToUq A q R (torusForm.rootBinom A q R i c t) =
      kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) c t := by
  change cartanHom k q R (kBinom _ (single (R.root i) 1) (single (-R.root i) 1) c t) = _
  rw [map_kBinom, cartanHom_single, cartanHom_single, one_smul, one_smul]

variable (A q R) in
/-- The divided powers of the `F_i` in the integral form of the negative part. -/
def negGenerators : Set (lusztigFormNegOver A q R) :=
  Subtype.val ⁻¹' {x | ∃ (i : I) (n : ℕ), x = dividedPowerB (q ^ C.d i) (F k q R i) n}

variable (A q R) in
/-- The divided powers of the `E_i` in the integral form of the positive part. -/
def posGenerators : Set (lusztigFormPosOver A q R) :=
  Subtype.val ⁻¹' {x | ∃ (i : I) (n : ℕ), x = dividedPowerB (q ^ C.d i) (E k q R i) n}

/-- The full form is generated by the divided powers, the `K_μ` and all the binomial elements. -/
theorem fullFormOver_eq_adjoin (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hqA : (q : k) ∈ (algebraMap A k).range)
    (hqA' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) :
    fullFormOver A q R = Algebra.adjoin A
      ((lusztigFormNegOver A q R).val '' negGenerators A q R ∪
        torusToUq A q R '' torusForm.generators A q R ∪
        (lusztigFormPosOver A q R).val '' posGenerators A q R) := by
  refine le_antisymm (sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)) (Algebra.adjoin_le ?_)
  · rintro x ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
    · exact Algebra.subset_adjoin
        (Or.inr ⟨⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩, ⟨i, n, rfl⟩, rfl⟩)
    · exact Algebra.subset_adjoin
        (Or.inl (Or.inl ⟨⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩, ⟨i, n, rfl⟩, rfl⟩))
    · exact Algebra.subset_adjoin
        (Or.inl (Or.inr ⟨torusForm.K A q R μ, Or.inl (Or.inl ⟨μ, rfl⟩), torusToUq_K μ⟩))
  · rintro x ⟨μ, n, rfl⟩
    exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨torusForm.binom A q R μ 0 n,
      Or.inl (Or.inr ⟨μ, 0, n, rfl⟩), torusToUq_binom μ 0 n⟩))
  · rintro x ((⟨y, ⟨i, n, hy⟩, rfl⟩ | ⟨y, (⟨μ, rfl⟩ | ⟨μ, c, t, rfl⟩) | ⟨i, c, t, rfl⟩, rfl⟩) |
      ⟨y, ⟨i, n, hy⟩, rfl⟩)
    · change (y : Uq k q R) ∈ fullFormOver A q R
      rw [hy]
      exact le_sup_left (a := lusztigFormOver A q R) (dividedPower_F_mem_lusztigForm i n)
    · rw [torusToUq_K]
      exact le_sup_left (a := lusztigFormOver A q R) (K_mem_lusztigForm μ)
    · rw [torusToUq_binom]
      exact kBinom_K_mem_fullFormOver hq hqA hqA' μ c t
    · rw [torusToUq_rootBinom]
      refine le_sup_left (a := lusztigFormOver A q R) (kBinom_mem_lusztigForm q R A hqA
        (by rwa [← Units.val_inv_eq_inv_val]) i (fun n hn => ?_) c t)
      rw [← pow_mul]
      exact hq _ (Nat.mul_ne_zero (C.d_pos i).ne' hn)
    · change (y : Uq k q R) ∈ fullFormOver A q R
      rw [hy]
      exact le_sup_left (a := lusztigFormOver A q R) (dividedPower_E_mem_lusztigForm i n)

/-- **Homomorphisms out of the full form.**  Let `A` be a Dedekind domain with field of fractions
`k` containing `q` and `q⁻¹`, with `q` not a root of unity.  A homomorphism `f` from the restricted
integral form to an `A`-algebra `B` and a homomorphism `f₀` from the Cartan part of the full form to
`B`, which agree where both are defined and for which the binomial elements move past the divided
powers as in the quantum group, come from one homomorphism from the full form to `B`. -/
theorem exists_algHom_fullFormOver [IsFractionRing A k] [IsDedekindDomain A]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hqA : (q : k) ∈ (algebraMap A k).range)
    (hqA' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) {B : Type*} [Ring B] [Algebra A B]
    (f : lusztigFormOver A q R →ₐ[A] B) (f₀ : torusForm A q R →ₐ[A] B)
    (hK : ∀ μ, f ⟨K k q R μ, K_mem_lusztigForm μ⟩ = f₀ (torusForm.K A q R μ))
    (hbin : ∀ i c t h, f ⟨kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) c t, h⟩ =
      f₀ (torusForm.rootBinom A q R i c t))
    (hE : ∀ i n μ c t, f₀ (torusForm.binom A q R μ c t) *
        f ⟨dividedPowerB (q ^ C.d i) (E k q R i) n, dividedPower_E_mem_lusztigForm i n⟩ =
      f ⟨dividedPowerB (q ^ C.d i) (E k q R i) n, dividedPower_E_mem_lusztigForm i n⟩ *
        f₀ (torusForm.binom A q R μ (c + R.pairing i μ * n) t))
    (hF : ∀ i n μ c t, f₀ (torusForm.binom A q R μ c t) *
        f ⟨dividedPowerB (q ^ C.d i) (F k q R i) n, dividedPower_F_mem_lusztigForm i n⟩ =
      f ⟨dividedPowerB (q ^ C.d i) (F k q R i) n, dividedPower_F_mem_lusztigForm i n⟩ *
        f₀ (torusForm.binom A q R μ (c + -(R.pairing i μ * n)) t)) :
    ∃ Φ : fullFormOver A q R →ₐ[A] B,
      (∀ x (hx : x ∈ lusztigFormOver A q R) (hx' : x ∈ fullFormOver A q R),
        Φ ⟨x, hx'⟩ = f ⟨x, hx⟩) ∧
        ∀ t (ht : torusToUq A q R t ∈ fullFormOver A q R), Φ ⟨torusToUq A q R t, ht⟩ = f₀ t := by
  have : IsScalarTower A k (Uq k q R) := isScalarTower A q R
  have hv : ∀ i : I, ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1 := fun i n hn => by
    rw [← pow_mul]
    exact hq _ (Nat.mul_ne_zero (C.d_pos i).ne' hn)
  have hN : lusztigFormNegOver A q R ≤ lusztigFormOver A q R :=
    Algebra.adjoin_mono fun x hx => Or.inl (Or.inr hx)
  have hP : lusztigFormPosOver A q R ≤ lusztigFormOver A q R :=
    Algebra.adjoin_mono fun x hx => Or.inl (Or.inl hx)
  -- multiplication by a scalar that comes from `A`
  have hsmul : ∀ (e : ℤ), ∃ a : A, ∀ x : Uq k q R, ((q ^ e : kˣ) : k) • x = a • x := fun e => by
    obtain ⟨a, ha⟩ := zpow_mem_range_algebraMap hqA hqA' e
    exact ⟨a, fun x => by rw [← ha, algebraMap_smul]⟩
  have hmem : ∀ (j : I) (c : ℤ) (t : ℕ),
      kBinom (q ^ C.d j) (K k q R (R.root j)) (K k q R (-R.root j)) c t ∈ lusztigFormOver A q R :=
    fun j c t => kBinom_mem_lusztigForm q R A hqA (by rwa [← Units.val_inv_eq_inv_val]) j (hv j) c t
  have H1 : ∀ g ∈ torusForm.generators A q R, ∀ x ∈ negGenerators A q R, ∃ g',
      torusToUq A q R g * (lusztigFormNegOver A q R).val x =
          (lusztigFormNegOver A q R).val x * torusToUq A q R g' ∧
        f₀ g * f.comp (Subalgebra.inclusion hN) x = f.comp (Subalgebra.inclusion hN) x * f₀ g' := by
    rintro g hg ⟨x, hx'⟩ ⟨i, n, rfl : x = _⟩
    change ∃ g', _ * dividedPowerB (q ^ C.d i) (F k q R i) n =
      dividedPowerB (q ^ C.d i) (F k q R i) n * _ ∧
      _ * f ⟨dividedPowerB (q ^ C.d i) (F k q R i) n, dividedPower_F_mem_lusztigForm i n⟩ =
      f ⟨dividedPowerB (q ^ C.d i) (F k q R i) n, dividedPower_F_mem_lusztigForm i n⟩ * _
    obtain ((⟨μ, rfl⟩ | ⟨μ, c, t, rfl⟩) | ⟨j, c, t, rfl⟩) := hg
    · obtain ⟨a, ha⟩ := hsmul (-(R.pairing i μ * n))
      refine ⟨a • torusForm.K A q R μ, ?_, ?_⟩
      · rw [map_smul, torusToUq_K, K_mul_dividedPower_F, ha, mul_smul_comm]
      · rw [map_smul, ← hK, ← map_mul, ← map_smul, ← map_mul]
        congr 1
        refine Subtype.ext ?_
        change K k q R μ * dividedPowerB (q ^ C.d i) (F k q R i) n =
          dividedPowerB (q ^ C.d i) (F k q R i) n * (a • K k q R μ)
        rw [K_mul_dividedPower_F, ha, mul_smul_comm]
    · exact ⟨torusForm.binom A q R μ (c + -(R.pairing i μ * n)) t,
        by rw [torusToUq_binom, torusToUq_binom, kBinom_K_mul_dividedPower_F], hF i n μ c t⟩
    · refine ⟨torusForm.rootBinom A q R j (c + -(C.cartan j i * n)) t, ?_, ?_⟩
      · rw [torusToUq_rootBinom, torusToUq_rootBinom, kBinom_mul_dividedPower_F]
      · rw [← hbin j _ t (hmem j _ t), ← hbin j _ t (hmem j _ t), ← map_mul, ← map_mul]
        exact congrArg f (Subtype.ext (kBinom_mul_dividedPower_F q R j i _ n c t))
  have H2 : ∀ e ∈ posGenerators A q R, ∀ g ∈ torusForm.generators A q R, ∃ g',
      (lusztigFormPosOver A q R).val e * torusToUq A q R g =
          torusToUq A q R g' * (lusztigFormPosOver A q R).val e ∧
        f.comp (Subalgebra.inclusion hP) e * f₀ g =
          f₀ g' * f.comp (Subalgebra.inclusion hP) e := by
    rintro ⟨x, hx'⟩ ⟨i, n, rfl : x = _⟩ g hg
    change ∃ g', dividedPowerB (q ^ C.d i) (E k q R i) n * _ =
      _ * dividedPowerB (q ^ C.d i) (E k q R i) n ∧
      f ⟨dividedPowerB (q ^ C.d i) (E k q R i) n, dividedPower_E_mem_lusztigForm i n⟩ * _ =
      _ * f ⟨dividedPowerB (q ^ C.d i) (E k q R i) n, dividedPower_E_mem_lusztigForm i n⟩
    obtain ((⟨μ, rfl⟩ | ⟨μ, c, t, rfl⟩) | ⟨j, c, t, rfl⟩) := hg
    · obtain ⟨a, ha⟩ := hsmul (-(R.pairing i μ * n))
      have key : dividedPowerB (q ^ C.d i) (E k q R i) n * K k q R μ =
          (a • K k q R μ) * dividedPowerB (q ^ C.d i) (E k q R i) n := by
        rw [← ha, smul_mul_assoc, K_mul_dividedPower_E, smul_smul, ← Units.val_mul, ← zpow_add,
          neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      refine ⟨a • torusForm.K A q R μ, ?_, ?_⟩
      · rw [map_smul, torusToUq_K, key]
      · rw [map_smul, ← hK, ← map_mul, ← map_smul, ← map_mul]
        exact congrArg f (Subtype.ext key)
    · refine ⟨torusForm.binom A q R μ (c - R.pairing i μ * n) t, ?_, ?_⟩
      · rw [torusToUq_binom, torusToUq_binom, kBinom_K_mul_dividedPower_E, sub_add_cancel]
      · rw [hE, sub_add_cancel]
    · refine ⟨torusForm.rootBinom A q R j (c - C.cartan j i * n) t, ?_, ?_⟩
      · rw [torusToUq_rootBinom, torusToUq_rootBinom, kBinom_mul_dividedPower_E, sub_add_cancel]
      · rw [← hbin j _ t (hmem j _ t), ← hbin j _ t (hmem j _ t), ← map_mul, ← map_mul]
        refine congrArg f (Subtype.ext ?_)
        have h := kBinom_mul_dividedPower_E q R j i (q ^ C.d i) n (c - C.cartan j i * n) t
        rw [sub_add_cancel] at h
        exact h.symm
  have H3 : ∀ e ∈ posGenerators A q R, ∀ x ∈ negGenerators A q R,
      ((lusztigFormPosOver A q R).val e * (lusztigFormNegOver A q R).val x,
          f.comp (Subalgebra.inclusion hP) e * f.comp (Subalgebra.inclusion hN) x) ∈
        toSubmodule ((lusztigFormNegOver A q R).val.prod (f.comp (Subalgebra.inclusion hN))).range *
            toSubmodule ((torusToUq A q R).prod f₀).range *
          Submodule.span A (((lusztigFormPosOver A q R).val.prod
            (f.comp (Subalgebra.inclusion hP))) '' posGenerators A q R) := by
    have hFm : ∀ i n, (dividedPowerB (q ^ C.d i) (F k q R i) n,
        f ⟨dividedPowerB (q ^ C.d i) (F k q R i) n, dividedPower_F_mem_lusztigForm i n⟩) ∈
        toSubmodule ((lusztigFormNegOver A q R).val.prod
          (f.comp (Subalgebra.inclusion hN))).range := fun i n =>
      ⟨⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩, rfl⟩
    have hEp : ∀ i n, (dividedPowerB (q ^ C.d i) (E k q R i) n,
        f ⟨dividedPowerB (q ^ C.d i) (E k q R i) n, dividedPower_E_mem_lusztigForm i n⟩) ∈
        Submodule.span A (((lusztigFormPosOver A q R).val.prod
          (f.comp (Subalgebra.inclusion hP))) '' posGenerators A q R) := fun i n =>
      Submodule.subset_span ⟨⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩, ⟨i, n, rfl⟩, rfl⟩
    rintro ⟨x, hx'⟩ ⟨i, r, rfl : x = _⟩ ⟨y, hy'⟩ ⟨j, s, rfl : y = _⟩
    change (dividedPowerB (q ^ C.d i) (E k q R i) r * dividedPowerB (q ^ C.d j) (F k q R j) s,
      f ⟨dividedPowerB (q ^ C.d i) (E k q R i) r, dividedPower_E_mem_lusztigForm i r⟩ *
        f ⟨dividedPowerB (q ^ C.d j) (F k q R j) s, dividedPower_F_mem_lusztigForm j s⟩) ∈ _
    by_cases hij : i = j
    · subst hij
      have hsum : (
          dividedPowerB (q ^ C.d i) (E k q R i) r * dividedPowerB (q ^ C.d i) (F k q R i) s,
          f ⟨dividedPowerB (q ^ C.d i) (E k q R i) r, dividedPower_E_mem_lusztigForm i r⟩ *
            f ⟨dividedPowerB (q ^ C.d i) (F k q R i) s, dividedPower_F_mem_lusztigForm i s⟩) =
          ∑ t ∈ Finset.range (min r s + 1), (dividedPowerB (q ^ C.d i) (F k q R i) (s - t),
              f ⟨dividedPowerB (q ^ C.d i) (F k q R i) (s - t),
                dividedPower_F_mem_lusztigForm i (s - t)⟩) *
            (torusToUq A q R (torusForm.rootBinom A q R i (2 * t - r - s) t),
              f₀ (torusForm.rootBinom A q R i (2 * t - r - s) t)) *
            (dividedPowerB (q ^ C.d i) (E k q R i) (r - t),
              f ⟨dividedPowerB (q ^ C.d i) (E k q R i) (r - t),
                dividedPower_E_mem_lusztigForm i (r - t)⟩) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          simp only [Prod.fst_mul, torusToUq_rootBinom]
          exact dividedPower_E_mul_dividedPower_F q R i (hv i) r s
        · rw [Prod.snd_sum]
          simp only [Prod.snd_mul, ← hbin i _ _ (hmem i _ _), ← map_mul, ← map_sum]
          refine congrArg f (Subtype.ext ?_)
          rw [AddSubmonoidClass.coe_finsetSum]
          exact dividedPower_E_mul_dividedPower_F q R i (hv i) r s
      rw [hsum]
      exact sum_mem fun t _ => Submodule.mul_mem_mul (Submodule.mul_mem_mul (hFm i _) ⟨_, rfl⟩)
        (hEp i _)
    · have hc : dividedPowerB (q ^ C.d i) (E k q R i) r * dividedPowerB (q ^ C.d j) (F k q R j) s =
          dividedPowerB (q ^ C.d j) (F k q R j) s * dividedPowerB (q ^ C.d i) (E k q R i) r := by
        unfold dividedPowerB
        exact (((show Commute (E k q R i) (F k q R j) from E_mul_F_comm hij).pow_pow r
          s).smul_left _).smul_right _
      have hsum : (
          dividedPowerB (q ^ C.d i) (E k q R i) r * dividedPowerB (q ^ C.d j) (F k q R j) s,
          f ⟨dividedPowerB (q ^ C.d i) (E k q R i) r, dividedPower_E_mem_lusztigForm i r⟩ *
            f ⟨dividedPowerB (q ^ C.d j) (F k q R j) s, dividedPower_F_mem_lusztigForm j s⟩) =
          (dividedPowerB (q ^ C.d j) (F k q R j) s,
            f ⟨dividedPowerB (q ^ C.d j) (F k q R j) s, dividedPower_F_mem_lusztigForm j s⟩) * 1 *
          (dividedPowerB (q ^ C.d i) (E k q R i) r,
            f ⟨dividedPowerB (q ^ C.d i) (E k q R i) r, dividedPower_E_mem_lusztigForm i r⟩) := by
        rw [mul_one]
        refine Prod.ext hc ?_
        change f _ * f _ = f _ * f _
        rw [← map_mul, ← map_mul]
        exact congrArg f (Subtype.ext hc)
      rw [hsum]
      exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (hFm j s) (Subalgebra.one_mem _)) (hEp i r)
  obtain ⟨Φ, h1, h2, h3⟩ := Algebra.exists_algHom_of_mulThree_injective
    (lusztigFormNegOver A q R).val (torusToUq A q R) (lusztigFormPosOver A q R).val
    (f.comp (Subalgebra.inclusion hN)) f₀ (f.comp (Subalgebra.inclusion hP))
    (mulThree_lusztigForm_injective A q R (torusForm A q R)) (Sm := negGenerators A q R)
    (S0 := torusForm.generators A q R) (Sp := posGenerators A q R)
    Algebra.adjoin_adjoin_coe_preimage torusForm.adjoin_generators
    Algebra.adjoin_adjoin_coe_preimage H1 H2 H3 (fullFormOver_eq_adjoin hq hqA hqA')
  refine ⟨Φ, fun x hx hx' => ?_, fun t ht => h2 t ht⟩
  have hL : lusztigFormOver A q R ≤ fullFormOver A q R := le_sup_left
  have key : Φ.comp (Subalgebra.inclusion hL) = f := by
    refine AlgHom.ext_of_eq_adjoin rfl ?_
    rintro x ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
    · exact h3 ⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩ _
    · exact h1 ⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩ _
    · refine Eq.trans ?_ ((h2 (torusForm.K A q R μ) (by
        rw [torusToUq_K]
        exact hL (K_mem_lusztigForm μ))).trans (hK μ).symm)
      exact congrArg Φ (Subtype.ext (torusToUq_K μ).symm)
  exact congrArg (fun g => g ⟨x, hx⟩) key

end QuantumGroup.Uq
