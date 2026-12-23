import Canon.Lemmas.Tilting.Linkage.CentralOperator
import Canon.Tilting.WeylModuleAtRoot

/-!
# The two forms of a Weyl module at a power of a unit

The Weyl module of a dominant weight at the parameter `q = s ^ L` is a module over the restricted
quantum group, `QuantumGroup.RestrictedUq.WeylModuleAtRoot`.  In the category of finite-dimensional
representations it is the object `Tilting.weylObj`, whose parameter is `s ^ D` for the determinant
`D` of the Cartan matrix.  For `L = D` the two are the same representation.

## Main results

* `SharedLemmasB.exists_equiv_weylObj`: the object is the Weyl module, with the same action of the
  generators.
-/

open QuantumGroup

universe u

namespace SharedLemmasB

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (s : kˣ)

/-- **The two forms of a Weyl module agree.**  For `L = D` the object `Tilting.weylObj` is the Weyl
module `WeylModuleAtRoot` at `s ^ L`: a linear equivalence commutes with the actions of the divided
powers `E_i^(n)` and `F_i^(n)` and of the elements `K_a`. -/
theorem exists_equiv_weylObj (hC : C.IsFiniteType) {ν : I → ℤ} (hν : C.IsDominant ν) (L : ℕ)
    (hL : (L : ℤ) = C.index) :
    ∃ (φ : RestrictedUq (RootDatum.rootLattice C) k (RestrictedUq.WeylModuleAtRoot.parameter L s)
        ≃ₐ[k] RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
      (e : RestrictedUq.WeylModuleAtRoot C L k s ν ≃ₗ[k] (Tilting.weylObj C s hC hν).V),
      (∀ i n, φ (RestrictedUq.E _ k _ i n) = RestrictedUq.E _ k _ i n) ∧
      (∀ i n, φ (RestrictedUq.F _ k _ i n) = RestrictedUq.F _ k _ i n) ∧
      (∀ a, φ (RestrictedUq.K _ k _ a) = RestrictedUq.K _ k _ a) ∧
      ∀ a x, e (a • x) = (Tilting.weylObj C s hC hν).ρ (φ a) (e x) := by
  have key : ∀ q : kˣ, q = s ^ C.index →
      ∃ (φ : RestrictedUq (RootDatum.rootLattice C) k q
          ≃ₐ[k] RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
        (e : Tilting.WeylModule C k q ν ≃ₗ[k] (Tilting.weylObj C s hC hν).V),
        (∀ i n, φ (RestrictedUq.E _ k _ i n) = RestrictedUq.E _ k _ i n) ∧
        (∀ i n, φ (RestrictedUq.F _ k _ i n) = RestrictedUq.F _ k _ i n) ∧
        (∀ a, φ (RestrictedUq.K _ k _ a) = RestrictedUq.K _ k _ a) ∧
        ∀ a x, e (a • x) = (Tilting.weylObj C s hC hν).ρ (φ a) (e x) := by
    rintro _ rfl
    exact ⟨AlgEquiv.refl, Tilting.weylObjEquiv C s hC hν, fun _ _ => rfl, fun _ _ => rfl,
      fun _ => rfl, fun a x => LinearMap.congr_fun (Tilting.isRepHom_weylObjEquiv C s hC hν a) x⟩
  exact key _ (by rw [← hL, zpow_natCast]; rfl)

end SharedLemmasB
