/-
Tests: a bimodule as a 1-morphism of the Morita bicategory.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Canon.Morita.HomBimodule
import Canon.Morita.OfBimodule

/-!
# Tests: a bimodule as a 1-morphism of the Morita bicategory

The 1-morphism of an `A`-`B`-bimodule `M` runs from `A` to `B`: its left action is that of `A`
and its right action that of `B`. The bimodule `A` over itself is the identity 1-morphism of
`A`; the composite of the 1-morphisms of `ₐM_B` and `_BN_C` is the tensor product `M ⊗_B N`, in
which `(x · b) ⊗ y = x ⊗ (b · y)`; the 2-morphisms between two such 1-morphisms are the
intertwiners; every 1-morphism of the Morita bicategory is the 1-morphism of a bimodule. When
`A` acts on `B` from the right through a homomorphism `h : A → B`, the 1-morphism of the
bimodule `B` is the bimodule of `h`.

Example: two copies `ℚ × ℚ` of the rationals, a bimodule over `ℚ` of dimension `2`; it is a
1-morphism from `ℚ` to `ℚ` which is not isomorphic to the identity.
-/

namespace Morita.OfBimoduleSanity

open CategoryTheory Bicategory MulOpposite Bimodule BimoduleCat Alg2

/-- The two actions of the 1-morphism of a bimodule `M` are the left action of `A` and the right
action of `B` on `M`, and they commute. -/
theorem ofBimodule_lsmul_rsmul (k A B M : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] (a : A) (b : B)
    (x : M) :
    (ofBimodule k A B M).str.lsmul a x = a • x ∧
      (ofBimodule k A B M).str.rsmul (op b) x = op b • x ∧
      (ofBimodule k A B M).str.lsmul a ((ofBimodule k A B M).str.rsmul (op b) x) =
        (ofBimodule k A B M).str.rsmul (op b) ((ofBimodule k A B M).str.lsmul a x) :=
  ⟨rfl, rfl, smul_comm a (op b) x⟩

/-- The identity 1-morphism of `A` is the bimodule `A`, acting on itself by multiplication on
the two sides. -/
theorem ofBimodule_self (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    ofBimodule k A A A = 𝟙 (Alg2.of k A) :=
  rfl

/-- The composite of the 1-morphisms of `ₐM_B` and `_BN_C` is the tensor product `M ⊗_B N`: the
right action of `B` on `M` and its left action on `N` agree in it, `A` acts on the left factor
and `C` on the right factor. -/
theorem ofBimodule_comp_tmul (k A B C M N : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] [AddCommGroup M] [Module k M] [Module A M]
    [Module Bᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module B N] [Module Cᵐᵒᵖ N] [IsScalarTower k B N]
    [IsScalarTower k Cᵐᵒᵖ N] [SMulCommClass B Cᵐᵒᵖ N] (a : A) (b : B) (c : C) (x : M) (y : N) :
    tmul (ofBimodule k A B M).str (ofBimodule k B C N).str (op b • x) y =
        tmul (ofBimodule k A B M).str (ofBimodule k B C N).str x (b • y) ∧
      (ofBimodule k A B M ≫ ofBimodule k B C N).str.lsmul a
          (tmul (ofBimodule k A B M).str (ofBimodule k B C N).str x y) =
        tmul (ofBimodule k A B M).str (ofBimodule k B C N).str (a • x) y ∧
      (ofBimodule k A B M ≫ ofBimodule k B C N).str.rsmul (op c)
          (tmul (ofBimodule k A B M).str (ofBimodule k B C N).str x y) =
        tmul (ofBimodule k A B M).str (ofBimodule k B C N).str x (op c • y) :=
  ⟨tmul_rsmul (s := (ofBimodule k A B M).str) (t := (ofBimodule k B C N).str) b x y,
    tensor_lsmul_tmul _ _ a x y, tensor_rsmul_tmul _ _ (op c) x y⟩

/-- Composing the 1-morphism of `ₐM_B` with the bimodule `B` over itself gives back `M`, up to
an isomorphism of 1-morphisms. -/
theorem nonempty_iso_ofBimodule_comp_self (k A B M : Type) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    Nonempty (ofBimodule k A B M ≫ ofBimodule k B B B ≅ ofBimodule k A B M) :=
  ⟨ρ_ (ofBimodule k A B M)⟩

/-- The 2-morphisms between the 1-morphisms of two bimodules are the intertwiners: a `k`-linear
map underlies a 2-morphism exactly when it commutes with the left actions of `A` and with the
right actions of `B`. -/
theorem exists_hom_iff (k A B M N : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [AddCommGroup N]
    [Module k N] [Module A N] [Module Bᵐᵒᵖ N] [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N]
    [SMulCommClass A Bᵐᵒᵖ N] (f : M →ₗ[k] N) :
    (∃ φ : ofBimodule k A B M ⟶ ofBimodule k A B N, ∀ x : M, φ x = f x) ↔
      (∀ (a : A) (x : M), f (a • x) = a • f x) ∧ ∀ (b : B) (x : M), f (op b • x) = op b • f x := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun a x => ?_, fun b x => ?_⟩
    · rw [← hφ, ← hφ]
      exact φ.map_lsmul a x
    · rw [← hφ, ← hφ]
      exact φ.map_rsmul (op b) x
  · rintro ⟨h₁, h₂⟩
    exact ⟨Hom.mk' f ⟨h₁, fun b x => h₂ b.unop x⟩, fun _ => rfl⟩

/-- Every 1-morphism from `A` to `B` of the Morita bicategory is the 1-morphism of a bimodule:
its underlying module carries a left action of `A` and a right action of `B` of which it is the
1-morphism. -/
theorem exists_ofBimodule_eq (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (X : Alg2.of k A ⟶ Alg2.of k B) :
    ∃ (_ : Module A X.carrier) (_ : Module Bᵐᵒᵖ X.carrier) (_ : IsScalarTower k A X.carrier)
      (_ : IsScalarTower k Bᵐᵒᵖ X.carrier) (_ : SMulCommClass A Bᵐᵒᵖ X.carrier),
      ofBimodule k A B X.carrier = X := by
  let iA : Module A X.carrier := Module.compHom X.carrier X.str.lsmul.toRingHom
  let iB : Module Bᵐᵒᵖ X.carrier := Module.compHom X.carrier X.str.rsmul.toRingHom
  have hA : IsScalarTower k A X.carrier :=
    ⟨fun r a x => by
      change X.str.lsmul (r • a) x = r • X.str.lsmul a x
      rw [map_smul, LinearMap.smul_apply]⟩
  have hB : IsScalarTower k Bᵐᵒᵖ X.carrier :=
    ⟨fun r b x => by
      change X.str.rsmul (r • b) x = r • X.str.rsmul b x
      rw [map_smul, LinearMap.smul_apply]⟩
  have hAB : SMulCommClass A Bᵐᵒᵖ X.carrier := ⟨fun a b x => X.str.lsmul_rsmul a b x⟩
  exact ⟨iA, iB, hA, hB, hAB, rfl⟩

/-- When `A` acts on `B` from the right through a homomorphism `h : A → B` of algebras, the
1-morphism of the bimodule `B`, from `B` to `A`, is the bimodule of `h`. -/
theorem ofBimodule_eq_ofAlgHom (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (h : A →ₐ[k] B) [Module Aᵐᵒᵖ B] [IsScalarTower k Aᵐᵒᵖ B]
    [SMulCommClass B Aᵐᵒᵖ B] (hsmul : ∀ (a : A) (x : B), op a • x = x * h a) :
    ofBimodule k B A B = BimoduleCat.ofAlgHom h := by
  have e : (Algebra.lsmul k k B : Aᵐᵒᵖ →ₐ[k] Module.End k B) =
      (Algebra.lsmul k k B).comp (AlgHom.op h) :=
    AlgHom.ext fun a => LinearMap.ext fun x => hsmul a.unop x
  simp only [ofBimodule, BimoduleCat.ofAlgHom, e]

/-- In the 1-morphism of the bimodule `ℚ × ℚ` over the rationals, `2` acts on `(1, 3)` from the
left as `(2, 6)`, and `5` acts on it from the right as `(5, 15)`. -/
theorem ofBimodule_prod_smul :
    (ofBimodule ℚ ℚ ℚ (ℚ × ℚ)).str.lsmul 2 (1, 3) = (2, 6) ∧
      (ofBimodule ℚ ℚ ℚ (ℚ × ℚ)).str.rsmul (op 5) (1, 3) = (5, 15) := by
  constructor
  · change ((2 : ℚ) • (1 : ℚ), (2 : ℚ) • (3 : ℚ)) = _
    norm_num
  · change (op (5 : ℚ) • (1 : ℚ), op (5 : ℚ) • (3 : ℚ)) = _
    simp only [op_smul_eq_mul]
    norm_num

/-- The module underlying the 1-morphism of the bimodule `ℚ × ℚ` has dimension `2`. -/
theorem finrank_ofBimodule_prod : Module.finrank ℚ (ofBimodule ℚ ℚ ℚ (ℚ × ℚ)).carrier = 2 := by
  change Module.finrank ℚ (ℚ × ℚ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- The 1-morphism of the bimodule `ℚ × ℚ` is not isomorphic to the identity 1-morphism of
`ℚ`: the underlying modules have dimensions `2` and `1`. -/
theorem not_nonempty_iso_ofBimodule_prod :
    ¬ Nonempty (ofBimodule ℚ ℚ ℚ (ℚ × ℚ) ≅ 𝟙 (Alg2.of ℚ ℚ)) := by
  rintro ⟨e⟩
  have h : Module.finrank ℚ (ℚ × ℚ) = Module.finrank ℚ ℚ :=
    LinearEquiv.finrank_eq
      { toFun := fun x => e.hom x
        map_add' := fun x y => map_add e.hom x y
        map_smul' := fun r x => map_smul e.hom r x
        invFun := fun x => e.inv x
        left_inv := fun x => congrArg (fun f : ofBimodule ℚ ℚ ℚ (ℚ × ℚ) ⟶ _ => f x) e.hom_inv_id
        right_inv := fun x => congrArg (fun f : 𝟙 (Alg2.of ℚ ℚ) ⟶ _ => f x) e.inv_hom_id }
  rw [Module.finrank_prod, Module.finrank_self] at h
  exact absurd h (by decide)

end Morita.OfBimoduleSanity
