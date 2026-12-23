/-
Recognising the companion of an isomorphism of algebras among the bimodules.
-/
import Mathlib.LinearAlgebra.Prod
import Canon.Morita.Companion
import Canon.Morita.Monoidal

/-!
# Companions of isomorphisms of algebras: recognition and rigidity

Let `e : A ≃ₐ[k] B` be an isomorphism of algebras and `companion e : A ⟶ B` its companion in the
Morita bicategory: the algebra `A` on which `B` acts on the right through `e⁻¹`.

* `Morita.Alg2.nonempty_iso_companion_iff`: an `(A, B)`-bimodule `M` is isomorphic to
  `companion e` if and only if it is free of rank one over `A` on a generator `g` with
  `g · e x = x · g`.
* `Morita.Alg2.idIsoCompanionRefl`: the identity 1-cell is the companion of the identity.
* `Morita.Alg2.eq_of_iso_companion`: for a commutative algebra `A`, the companions of two
  distinct isomorphisms are not isomorphic.
* `Morita.Alg2.comm_prod_ne_refl`: the exchange of the two factors of `(k × k) ⊗ (k × k)` is not
  the identity.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct

namespace Morita

namespace Alg2

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- A bimodule isomorphic to the companion of `e` has a generator `g`, free over `A`, on which
the right action of `e x` is the left action of `x`. -/
theorem exists_generator_of_iso_companion (e : A.carrier ≃ₐ[k] B.carrier) {M : A ⟶ B}
    (φ : M ≅ companion e) :
    ∃ g : M.carrier, (∀ m : M.carrier, ∃! x : A.carrier, M.str.lsmul x g = m) ∧
      ∀ x : A.carrier, M.str.rsmul (op (e x)) g = M.str.lsmul x g := by
  have hl : ∀ x : A.carrier, M.str.lsmul x (φ.inv (1 : A.carrier)) = φ.inv x := fun x =>
    (map_lsmul φ.inv x (1 : A.carrier)).symm.trans (congrArg φ.inv (mul_one x))
  refine ⟨φ.inv (1 : A.carrier), fun m => ⟨φ.hom m, ?_, fun x hx => ?_⟩, fun x => ?_⟩
  · exact (hl (φ.hom m)).trans (hom_inv_apply φ m)
  · have h : φ.inv x = m := (hl x).symm.trans hx
    exact (inv_hom_apply φ x).symm.trans (congrArg φ.hom h)
  · refine ((map_rsmul φ.inv (op (e x)) (1 : A.carrier)).symm.trans (congrArg φ.inv ?_)).trans
      (hl x).symm
    show (1 : A.carrier) * e.symm (e x) = x
    rw [one_mul, AlgEquiv.symm_apply_apply]

/-- A bimodule with a generator `g`, free over `A`, on which the right action of `e x` is the
left action of `x`, is isomorphic to the companion of `e` by an isomorphism sending `g` to
`1`. -/
theorem exists_iso_companion_of_generator (e : A.carrier ≃ₐ[k] B.carrier) {M : A ⟶ B}
    (g : M.carrier) (hg : ∀ m : M.carrier, ∃! x : A.carrier, M.str.lsmul x g = m)
    (he : ∀ x : A.carrier, M.str.rsmul (op (e x)) g = M.str.lsmul x g) :
    ∃ φ : M ≅ companion e, φ.hom g = (1 : A.carrier) := by
  have hbij : Function.Bijective (M.str.lsmul.toLinearMap.flip g) :=
    ⟨fun x y hxy => (hg _).unique hxy rfl, fun m => (hg m).exists⟩
  have hψ : ∃ ψ : companion e ≅ M, ψ.hom (1 : A.carrier) = g := by
    refine ⟨BimoduleCat.isoMk (M := companion e) (N := M)
      (LinearEquiv.ofBijective (M.str.lsmul.toLinearMap.flip g) hbij)
      ⟨fun (a : A.carrier) (x : A.carrier) => ?_, fun b (x : A.carrier) => ?_⟩, ?_⟩
    · show M.str.lsmul (a * x) g = M.str.lsmul a (M.str.lsmul x g)
      rw [map_mul]
      rfl
    · show M.str.lsmul (x * e.symm b.unop) g = M.str.rsmul b (M.str.lsmul x g)
      rw [map_mul, ← M.str.lsmul_rsmul x b g]
      have h := he (e.symm b.unop)
      rw [AlgEquiv.apply_symm_apply] at h
      show M.str.lsmul x (M.str.lsmul (e.symm b.unop) g) = _
      rw [← h]
      rfl
    · show M.str.lsmul (1 : A.carrier) g = g
      rw [map_one]
      rfl
  obtain ⟨ψ, h1⟩ := hψ
  exact ⟨ψ.symm, (congrArg ψ.inv h1.symm).trans (hom_inv_apply ψ (1 : A.carrier))⟩

/-- A bimodule with a generator `g`, free over `A`, on which the right action of `e x` is the
left action of `x`, is isomorphic to the companion of `e`. -/
theorem nonempty_iso_companion_of_generator (e : A.carrier ≃ₐ[k] B.carrier) {M : A ⟶ B}
    (g : M.carrier) (hg : ∀ m : M.carrier, ∃! x : A.carrier, M.str.lsmul x g = m)
    (he : ∀ x : A.carrier, M.str.rsmul (op (e x)) g = M.str.lsmul x g) :
    Nonempty (M ≅ companion e) :=
  (exists_iso_companion_of_generator e g hg he).elim fun φ _ => ⟨φ⟩

/-- A bimodule is isomorphic to the companion of `e` exactly when it is free of rank one over
`A` on a generator `g` with `g · e x = x · g`. -/
theorem nonempty_iso_companion_iff (e : A.carrier ≃ₐ[k] B.carrier) (M : A ⟶ B) :
    Nonempty (M ≅ companion e) ↔
      ∃ g : M.carrier, (∀ m : M.carrier, ∃! x : A.carrier, M.str.lsmul x g = m) ∧
        ∀ x : A.carrier, M.str.rsmul (op (e x)) g = M.str.lsmul x g :=
  ⟨fun ⟨φ⟩ => exists_generator_of_iso_companion e φ,
    fun ⟨g, hg, he⟩ => nonempty_iso_companion_of_generator e g hg he⟩

/-- The identity 1-cell of `A` is the companion of the identity of the algebra `A`. -/
def idIsoCompanionRefl (A : Alg2.{u} k) :
    𝟙 A ≅ companion (AlgEquiv.refl : A.carrier ≃ₐ[k] A.carrier) :=
  BimoduleCat.isoMk (M := 𝟙 A) (N := companion (AlgEquiv.refl : A.carrier ≃ₐ[k] A.carrier))
    (LinearEquiv.refl k A.carrier) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Rigidity: over a commutative algebra `A`, two isomorphisms of algebras with isomorphic
companions are equal. -/
theorem eq_of_iso_companion (hA : ∀ x y : A.carrier, x * y = y * x)
    {e e' : A.carrier ≃ₐ[k] B.carrier} (φ : companion e ≅ companion e') : e = e' := by
  obtain ⟨f, hf⟩ : ∃ f : A.carrier → A.carrier, ∀ x, f x = φ.hom x :=
    ⟨fun x => φ.hom x, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : A.carrier, v = φ.inv (1 : A.carrier) := ⟨_, rfl⟩
  have hl : ∀ x : A.carrier, f x = x * f 1 := fun x => by
    rw [hf, hf]
    exact (congrArg φ.hom (mul_one x).symm).trans (map_lsmul φ.hom x (1 : A.carrier))
  have hr : ∀ b : B.carrier, e.symm b * f 1 = f 1 * e'.symm b := fun b => by
    rw [← hl, hf, hf]
    exact (congrArg φ.hom (one_mul (e.symm b)).symm).trans
      (map_rsmul φ.hom (op b) (1 : A.carrier))
  have hvu : v * f 1 = 1 := by
    rw [← hl, hf, hv]
    exact inv_hom_apply φ (1 : A.carrier)
  have hs : ∀ b : B.carrier, e.symm b = e'.symm b := fun b => by
    calc e.symm b = e.symm b * (v * f 1) := by rw [hvu, mul_one]
      _ = v * (e.symm b * f 1) := by rw [← mul_assoc, hA (e.symm b), mul_assoc]
      _ = e'.symm b := by rw [hr, ← mul_assoc, hvu, one_mul]
  refine AlgEquiv.ext fun x => ?_
  have h := hs (e x)
  rw [AlgEquiv.symm_apply_apply] at h
  exact (e'.apply_symm_apply (e x)).symm.trans (congrArg e' h.symm)

/-- The exchange of the two factors of `(k × k) ⊗ (k × k)` is not the identity, unless `k` is
the zero ring. -/
theorem comm_prod_ne_refl [Nontrivial k] :
    Algebra.TensorProduct.comm k (k × k) (k × k) ≠ AlgEquiv.refl := by
  intro h
  have h₁ := congrArg (fun f : (k × k) ⊗[k] (k × k) ≃ₐ[k] (k × k) ⊗[k] (k × k) =>
    TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (LinearMap.fst k k k) (LinearMap.snd k k k))
      (f (((1 : k), (0 : k)) ⊗ₜ[k] ((1 : k), (1 : k))))) h
  simp at h₁

end Alg2

end Morita
