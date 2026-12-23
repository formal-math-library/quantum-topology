/-
Descent of identities between linear maps along surjections of modules.
-/
import Canon.Lemmas.Hopf.Representation
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.FiniteType

/-!
# Descent along surjections

A family of linear maps that is natural for homomorphisms of modules, such as the braiding or
the twist of the modules of a quantum group, is known on a module `U` as soon as it is known on
a module `P` that maps onto `U`: the square of naturality for the surjection `f : P → U`
determines the map of `U`.  This file states, for linear maps given with such squares, what
passes from the covering modules to their quotients:

* `Hopf.IsRepHom.of_comp_eq_comp`: being a homomorphism of representations;
* `Hopf.IsRepHom.transpose`: the transpose of a homomorphism of representations is a
  homomorphism of the dual representations;
* `LinearMap.bijective_of_comp_map_eq_map_comp`: being bijective, for a map `U ⊗ V → V ⊗ U` of
  finitely generated modules;
* `TensorProduct.hexagon_left_of_surjective`, `TensorProduct.hexagon_right_of_surjective`: the
  two hexagon identities;
* `Module.Dual.eq_transpose_of_surjective`: the identity "the map of the dual is the transpose
  of the map", along the injection of the duals.
-/

open TensorProduct

namespace Hopf

variable {k A P Q U V : Type*} [CommSemiring k] [Semiring A]
  [AddCommMonoid P] [Module k P] [AddCommMonoid Q] [Module k Q]
  [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V]

/-- A linear map `c : U → V` between representations is a homomorphism as soon as it is covered
by a homomorphism `c' : P → Q`, along a surjective homomorphism `f : P → U` and a homomorphism
`g : Q → V`. -/
theorem IsRepHom.of_comp_eq_comp [Algebra k A] {π : A →ₐ[k] Module.End k P}
    {π' : A →ₐ[k] Module.End k Q} {ρ : A →ₐ[k] Module.End k U} {σ : A →ₐ[k] Module.End k V}
    {f : P →ₗ[k] U} {g : Q →ₗ[k] V} {c' : P →ₗ[k] Q} {c : U →ₗ[k] V} (hf : IsRepHom π ρ f)
    (hfs : Function.Surjective f) (hg : IsRepHom π' σ g) (hc' : IsRepHom π π' c')
    (h : c ∘ₗ f = g ∘ₗ c') : IsRepHom ρ σ c := by
  have h' : ∀ p, c (f p) = g (c' p) := fun p => LinearMap.congr_fun h p
  intro a
  refine (LinearMap.cancel_right hfs).1 (LinearMap.ext fun p => ?_)
  simp only [LinearMap.comp_apply]
  rw [← hf.apply, h', hc'.apply, hg.apply, h']

/-- The transpose of a homomorphism of representations of a Hopf algebra is a homomorphism of
the dual representations. -/
theorem IsRepHom.transpose [HopfAlgebra k A] {ρ : A →ₐ[k] Module.End k U}
    {σ : A →ₐ[k] Module.End k V} {f : U →ₗ[k] V} (hf : IsRepHom ρ σ f) :
    IsRepHom (dualRep σ) (dualRep ρ) (Module.Dual.transpose (R := k) f) := fun _ =>
  LinearMap.ext fun φ => LinearMap.ext fun u => congrArg φ (hf.apply _ u).symm

end Hopf

section Bijective

variable {k P Q U V : Type*} [CommRing k] [AddCommGroup P] [Module k P] [AddCommGroup Q]
  [Module k Q] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

/-- A linear map `c : U ⊗ V → V ⊗ U` of finitely generated modules is bijective as soon as it is
covered by a surjective map `c' : P ⊗ Q → Q ⊗ P`, along surjections `f : P → U` and
`g : Q → V`. -/
theorem LinearMap.bijective_of_comp_map_eq_map_comp [Module.Finite k U] [Module.Finite k V]
    {f : P →ₗ[k] U} {g : Q →ₗ[k] V} (hf : Function.Surjective f) (hg : Function.Surjective g)
    {c : U ⊗[k] V →ₗ[k] V ⊗[k] U} {c' : P ⊗[k] Q →ₗ[k] Q ⊗[k] P}
    (h : c ∘ₗ TensorProduct.map f g = TensorProduct.map g f ∘ₗ c')
    (hc' : Function.Surjective c') : Function.Bijective c := by
  have hs : Function.Surjective c := by
    refine Function.Surjective.of_comp (g := TensorProduct.map f g) ?_
    rw [← LinearMap.coe_comp, h]
    exact (TensorProduct.map_surjective hg hf).comp hc'
  refine ⟨?_, hs⟩
  have hi := OrzechProperty.injective_of_surjective_endomorphism
    (c ∘ₗ (TensorProduct.comm k V U).toLinearMap)
    (hs.comp (TensorProduct.comm k V U).surjective)
  intro x y hxy
  apply (TensorProduct.comm k V U).symm.injective
  apply hi
  simpa using hxy

end Bijective

namespace TensorProduct

variable {k P Q N U V W : Type*} [CommSemiring k] [AddCommMonoid P] [Module k P]
  [AddCommMonoid Q] [Module k Q] [AddCommMonoid N] [Module k N] [AddCommMonoid U] [Module k U]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  {f : P →ₗ[k] U} {g : Q →ₗ[k] V} {h : N →ₗ[k] W}

/-- Descent of the first hexagon identity: if maps `c₁₂ : (U ⊗ V) ⊗ W → W ⊗ (U ⊗ V)`,
`c₁ : U ⊗ W → W ⊗ U` and `c₂ : V ⊗ W → W ⊗ V` are covered, along surjections `f : P → U`,
`g : Q → V`, `h : N → W`, by maps `c₁₂'`, `c₁'`, `c₂'` of `P`, `Q`, `N` that satisfy the
hexagon identity, then they satisfy it. -/
theorem hexagon_left_of_surjective (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hh : Function.Surjective h) {c₁₂ : (U ⊗[k] V) ⊗[k] W →ₗ[k] W ⊗[k] (U ⊗[k] V)}
    {c₁ : U ⊗[k] W →ₗ[k] W ⊗[k] U} {c₂ : V ⊗[k] W →ₗ[k] W ⊗[k] V}
    {c₁₂' : (P ⊗[k] Q) ⊗[k] N →ₗ[k] N ⊗[k] (P ⊗[k] Q)} {c₁' : P ⊗[k] N →ₗ[k] N ⊗[k] P}
    {c₂' : Q ⊗[k] N →ₗ[k] N ⊗[k] Q}
    (h₁₂ : c₁₂ ∘ₗ map (map f g) h = map h (map f g) ∘ₗ c₁₂')
    (h₁ : c₁ ∘ₗ map f h = map h f ∘ₗ c₁') (h₂ : c₂ ∘ₗ map g h = map h g ∘ₗ c₂')
    (hex : c₁₂' = (TensorProduct.assoc k N P Q).toLinearMap ∘ₗ c₁'.rTensor Q ∘ₗ
      (TensorProduct.assoc k P N Q).symm.toLinearMap ∘ₗ c₂'.lTensor P ∘ₗ
      (TensorProduct.assoc k P Q N).toLinearMap) :
    c₁₂ = (TensorProduct.assoc k W U V).toLinearMap ∘ₗ c₁.rTensor V ∘ₗ
      (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ c₂.lTensor U ∘ₗ
      (TensorProduct.assoc k U V W).toLinearMap := by
  refine (LinearMap.cancel_right (map_surjective (map_surjective hf hg) hh)).1 ?_
  rw [h₁₂, hex]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← map_map_assoc, LinearMap.lTensor_map, h₂, ← LinearMap.map_lTensor,
    ← map_map_assoc_symm, LinearMap.rTensor_map, h₁, ← LinearMap.map_rTensor, map_map_assoc]

/-- Descent of the second hexagon identity: if maps `c₁₂ : U ⊗ (V ⊗ W) → (V ⊗ W) ⊗ U`,
`c₁ : U ⊗ V → V ⊗ U` and `c₂ : U ⊗ W → W ⊗ U` are covered, along surjections `f : P → U`,
`g : Q → V`, `h : N → W`, by maps `c₁₂'`, `c₁'`, `c₂'` of `P`, `Q`, `N` that satisfy the
hexagon identity, then they satisfy it. -/
theorem hexagon_right_of_surjective (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hh : Function.Surjective h) {c₁₂ : U ⊗[k] (V ⊗[k] W) →ₗ[k] (V ⊗[k] W) ⊗[k] U}
    {c₁ : U ⊗[k] V →ₗ[k] V ⊗[k] U} {c₂ : U ⊗[k] W →ₗ[k] W ⊗[k] U}
    {c₁₂' : P ⊗[k] (Q ⊗[k] N) →ₗ[k] (Q ⊗[k] N) ⊗[k] P} {c₁' : P ⊗[k] Q →ₗ[k] Q ⊗[k] P}
    {c₂' : P ⊗[k] N →ₗ[k] N ⊗[k] P}
    (h₁₂ : c₁₂ ∘ₗ map f (map g h) = map (map g h) f ∘ₗ c₁₂')
    (h₁ : c₁ ∘ₗ map f g = map g f ∘ₗ c₁') (h₂ : c₂ ∘ₗ map f h = map h f ∘ₗ c₂')
    (hex : c₁₂' = (TensorProduct.assoc k Q N P).symm.toLinearMap ∘ₗ c₂'.lTensor Q ∘ₗ
      (TensorProduct.assoc k Q P N).toLinearMap ∘ₗ c₁'.rTensor N ∘ₗ
      (TensorProduct.assoc k P Q N).symm.toLinearMap) :
    c₁₂ = (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ c₂.lTensor V ∘ₗ
      (TensorProduct.assoc k V U W).toLinearMap ∘ₗ c₁.rTensor W ∘ₗ
      (TensorProduct.assoc k U V W).symm.toLinearMap := by
  refine (LinearMap.cancel_right (map_surjective hf (map_surjective hg hh))).1 ?_
  rw [h₁₂, hex]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← map_map_assoc_symm, LinearMap.rTensor_map, h₁, ← LinearMap.map_rTensor,
    ← map_map_assoc, LinearMap.lTensor_map, h₂, ← LinearMap.map_lTensor, map_map_assoc_symm]

end TensorProduct

namespace Module.Dual

variable {k P U : Type*} [CommSemiring k] [AddCommMonoid P] [Module k P] [AddCommMonoid U]
  [Module k U]

/-- Descent of the identity `θ' = θᵀ` between an endomorphism `θ` of a module and an
endomorphism `θ'` of its dual: if `θ` is covered by `η` along a surjection `f : P → U`, `η'`
restricts to `θ'` along the transpose of `f`, and `η'` is the transpose of `η`, then `θ'` is the
transpose of `θ`. -/
theorem eq_transpose_of_surjective {f : P →ₗ[k] U} (hf : Function.Surjective f)
    {θ : Module.End k U} {θ' : Module.End k (Module.Dual k U)} {η : Module.End k P}
    {η' : Module.End k (Module.Dual k P)} (h : θ ∘ₗ f = f ∘ₗ η)
    (h' : η' ∘ₗ transpose (R := k) f = transpose (R := k) f ∘ₗ θ')
    (hη : η' = transpose (R := k) η) : θ' = transpose (R := k) θ := by
  refine (LinearMap.cancel_left (LinearMap.dualMap_injective_of_surjective hf)).1 ?_
  rw [LinearMap.dualMap_def, ← h', hη, ← transpose_comp, ← h, transpose_comp]

end Module.Dual
