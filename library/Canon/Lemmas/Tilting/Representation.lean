/-
Representations as modules, weight spaces under homomorphisms, and the root lattice in the
weight lattice.
-/
import Canon.Hopf.FDRep
import Canon.Lemmas.Hopf.Representation
import Canon.QuantumGroup.RestrictedWeight
import Canon.RootSystem.Basic
import Canon.Lemmas.RootSystem.FiniteType

/-!
# Lemmas on representations of the restricted quantum group

* `Hopf.IsRepHom.toLinearEquiv`: a linear equivalence that intertwines two representations of an
  algebra `A` is an isomorphism of `A`-modules.
* `QuantumGroup.RestrictedUq.map_weightSpace_le`, `QuantumGroup.RestrictedUq.IsTypeOne.of_surjective`:
  homomorphisms of representations of the restricted quantum group preserve weights, and a
  quotient of a representation of type 1 is of type 1.
* `Hopf.FDRep.prod`: the direct sum of two finite-dimensional representations; it is of type 1
  when both summands are (`QuantumGroup.RestrictedUq.IsTypeOne.prod`).
* `QuantumGroup.CartanDatum.eq_zero_of_toWeight_eq_zero`: for a Cartan datum of finite type the
  root lattice embeds in the weight lattice.
* `QuantumGroup.CartanDatum.mem_closure_range_simpleRoot_iff`: the sums of simple roots are the
  weights of the elements of the root lattice with nonnegative coefficients.
-/

namespace Hopf

variable {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A linear equivalence that intertwines two representations `ρ` and `σ` of an algebra `A` is
an isomorphism between the `A`-modules that the representations define. -/
def IsRepHom.toLinearEquiv {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
    (e : V ≃ₗ[k] W) (h : IsRepHom ρ σ e.toLinearMap) :
    @LinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _ V W _ _
      (Module.compHom V ρ.toRingHom) (Module.compHom W σ.toRingHom) :=
  letI : Module A V := Module.compHom V ρ.toRingHom
  letI : Module A W := Module.compHom W σ.toRingHom
  { e.toAddEquiv with
    map_smul' := fun a v => h.apply a v }

/-- The `A`-linear equivalence of an intertwining linear equivalence has the same values. -/
@[simp]
theorem IsRepHom.toLinearEquiv_apply {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
    (e : V ≃ₗ[k] W) (h : IsRepHom ρ σ e.toLinearMap) (v : V) :
    letI : Module A V := Module.compHom V ρ.toRingHom
    letI : Module A W := Module.compHom W σ.toRingHom
    h.toLinearEquiv e v = e v := rfl

end Hopf

namespace Hopf.FDRep

open CategoryTheory

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The linear equivalence of the underlying spaces of two isomorphic representations. -/
def linearEquivOfIso {M N : FDRep k A} (e : M ≅ N) : M.V ≃ₗ[k] N.V :=
  LinearEquiv.ofLinearMap e.hom.1 e.inv.1
    (by rw [← comp_val, e.inv_hom_id, id_val])
    (by rw [← comp_val, e.hom_inv_id, id_val])

/-- The linear equivalence of an isomorphism of representations intertwines them. -/
theorem isRepHom_linearEquivOfIso {M N : FDRep k A} (e : M ≅ N) :
    IsRepHom M.ρ N.ρ (linearEquivOfIso e).toLinearMap :=
  e.hom.2

end Hopf.FDRep

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
  {σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W}

/-- A homomorphism of representations of the restricted quantum group sends vectors of weight
`x` to vectors of weight `x`. -/
theorem map_weightSpace_le {f : V →ₗ[B] W} (hf : Hopf.IsRepHom ρ σ f) (x : I → ℤ) :
    (weightSpace ρ x).map f ≤ weightSpace σ x := by
  rintro _ ⟨v, hv, rfl⟩ i
  refine ⟨?_, fun t => ?_⟩
  · rw [← hf.apply, (hv i).1, map_smul]
  · rw [← hf.apply, (hv i).2 t, map_smul]

/-- The image of a representation of type 1 under a surjective homomorphism of representations
is of type 1. -/
theorem IsTypeOne.of_surjective {f : V →ₗ[B] W} (hf : Hopf.IsRepHom ρ σ f)
    (hs : Function.Surjective f) (h : IsTypeOne ρ) : IsTypeOne σ := by
  unfold IsTypeOne at h ⊢
  refine top_unique ?_
  calc (⊤ : Submodule B W) = (⊤ : Submodule B V).map f := by
        rw [Submodule.map_top, LinearMap.range_eq_top.2 hs]
    _ = ⨆ x : I → ℤ, (weightSpace ρ x).map f := by rw [← h, Submodule.map_iSup]
    _ ≤ ⨆ x : I → ℤ, weightSpace σ x := iSup_mono fun x => map_weightSpace_le hf x

/-- An injective homomorphism of representations of the restricted quantum group detects
weights: a vector is of weight `x` as soon as its image is. -/
theorem mem_weightSpace_of_injective {f : V →ₗ[B] W} (hf : Hopf.IsRepHom ρ σ f)
    (hi : Function.Injective f) {x : I → ℤ} {v : V} (hv : f v ∈ weightSpace σ x) :
    v ∈ weightSpace ρ x := by
  intro i
  refine ⟨hi ?_, fun t => hi ?_⟩
  · rw [hf.apply, (hv i).1, map_smul]
  · rw [hf.apply, (hv i).2 t, map_smul]

end QuantumGroup.RestrictedUq

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- For a Cartan datum of finite type, only the zero element of the root lattice has weight
zero. -/
theorem eq_zero_of_toWeight_eq_zero (hC : C.IsFiniteType) {β : I → ℤ} (h : C.toWeight β = 0) :
    β = 0 := by
  by_contra hβ
  have := hC β hβ
  rw [rootNorm, h] at this
  simp [form] at this

/-- For a Cartan datum of finite type, two elements of the root lattice with nonnegative
coefficients whose weights add up to zero are both zero. -/
theorem eq_zero_of_toWeight_add_eq_zero (hC : C.IsFiniteType) {β γ : I → ℤ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (h : C.toWeight β + C.toWeight γ = 0) : β = 0 ∧ γ = 0 := by
  rw [← toWeight_add] at h
  have h0 := C.eq_zero_of_toWeight_eq_zero hC h
  have key : ∀ i, β i = 0 ∧ γ i = 0 := fun i => by
    have h1 := congrFun h0 i
    have h2 := hβ i
    have h3 := hγ i
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3
    omega
  exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩

/-- A weight is a sum of simple roots exactly when it is the weight of an element of the root
lattice with nonnegative coefficients. -/
theorem mem_closure_range_simpleRoot_iff {x : I → ℤ} :
    x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ↔
      ∃ β : I → ℤ, 0 ≤ β ∧ x = C.toWeight β := by
  classical
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
      · by_cases h : j = i <;> simp [h]
      · simp [toWeight, Pi.single_apply, ite_smul]
    | zero => exact ⟨0, le_rfl, C.toWeight_zero.symm⟩
    | add y z _ _ hy hz =>
      obtain ⟨β, hβ, rfl⟩ := hy
      obtain ⟨γ, hγ, rfl⟩ := hz
      exact ⟨β + γ, add_nonneg hβ hγ, (C.toWeight_add β γ).symm⟩
  · rintro ⟨β, hβ, rfl⟩
    refine sum_mem fun i _ => ?_
    have h : β i • C.simpleRoot i = (β i).toNat • C.simpleRoot i := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (hβ i)]
    rw [h]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

end QuantumGroup.CartanDatum

namespace Hopf

variable {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The module of the direct sum of two representations is the product of their modules: the
identity of `V × W`, as an isomorphism of `A`-modules. -/
def prodRepLinearEquiv (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    letI : Module A V := Module.compHom V ρ.toRingHom
    letI : Module A W := Module.compHom W σ.toRingHom
    @LinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _ (V × W) (V × W) _ _
      Prod.instModule (Module.compHom (V × W) (prodRep ρ σ).toRingHom) :=
  letI : Module A V := Module.compHom V ρ.toRingHom
  letI : Module A W := Module.compHom W σ.toRingHom
  letI : Module A (V × W) := Module.compHom (V × W) (prodRep ρ σ).toRingHom
  { AddEquiv.refl (V × W) with
    map_smul' := fun _ _ => rfl }

end Hopf

namespace Hopf.FDRep

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The direct sum of two finite-dimensional representations: the product of the underlying
spaces with the componentwise action. -/
def prod (M N : FDRep k A) : FDRep k A where
  V := M.V × N.V
  ρ := prodRep M.ρ N.ρ

/-- The endomorphism of the direct sum `M ⊕ N` that projects onto the first summand. -/
def prodFst (M N : FDRep k A) : prod M N ⟶ prod M N :=
  ⟨LinearMap.inl k M.V N.V ∘ₗ LinearMap.fst k M.V N.V,
    (isRepHom_inl M.ρ N.ρ).comp (isRepHom_fst M.ρ N.ρ)⟩

end Hopf.FDRep

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
  {σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W}

/-- The direct sum of two representations of type 1 is of type 1. -/
theorem IsTypeOne.prod (h : IsTypeOne ρ) (h' : IsTypeOne σ) : IsTypeOne (Hopf.prodRep ρ σ) := by
  unfold IsTypeOne at h h' ⊢
  refine top_unique ?_
  calc (⊤ : Submodule B (V × W))
      = (⊤ : Submodule B V).map (LinearMap.inl B V W) ⊔
          (⊤ : Submodule B W).map (LinearMap.inr B V W) := by
        rw [Submodule.map_top, Submodule.map_top, LinearMap.sup_range_inl_inr]
    _ = (⨆ x : I → ℤ, (weightSpace ρ x).map (LinearMap.inl B V W)) ⊔
          ⨆ x : I → ℤ, (weightSpace σ x).map (LinearMap.inr B V W) := by
        rw [← h, ← h', Submodule.map_iSup, Submodule.map_iSup]
    _ ≤ ⨆ x : I → ℤ, weightSpace (Hopf.prodRep ρ σ) x :=
        sup_le (iSup_mono fun x => map_weightSpace_le (Hopf.isRepHom_inl ρ σ) x)
          (iSup_mono fun x => map_weightSpace_le (Hopf.isRepHom_inr ρ σ) x)

end QuantumGroup.RestrictedUq
