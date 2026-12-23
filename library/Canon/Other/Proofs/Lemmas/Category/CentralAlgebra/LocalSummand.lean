import Canon.Other.Proofs.Category.SeparableAlgebra
import Canon.Other.Proofs.Lemmas.Category.Center.Semisimple
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalIdempotent
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalTrace
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Separable
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing

/-!
# The summands of a local module

If a simple object `Z` has a non-zero Hopf link with a self-dual separable commutative algebra `A`
of trivial twist, a non-zero idempotent of the free module on `Z` absorbs the double braiding with
`A`. All summands of such a local module have the twist of `Z`, and isomorphic free modules act
on it by isomorphic tensor products.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Canon.FreeModule

universe w v u

open CentralAlgebra

section Iso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Center C} [MonObj A]
  [IsCommMonObj A]

/-- Objects with isomorphic free modules have isomorphic products with the image of any
idempotent of a free module. -/
theorem nonempty_tensor_iso_of_iso {a c : C} (θ : (⟨a⟩ : FreeModule A) ≅ ⟨c⟩)
    {Z : FreeModule A} (e : Z ⟶ Z) {U : C} (i : U ⟶ Z.of ⊗ A.1) (r : Z.of ⊗ A.1 ⟶ U)
    (hir : i ≫ r = 𝟙 U) (hri : r ≫ i = e.map) : Nonempty (a ⊗ U ≅ c ⊗ U) := by
  let φ : ∀ {x y : C}, ((⟨x⟩ : FreeModule A) ⟶ ⟨y⟩) → (x ⊗ U ⟶ y ⊗ U) := fun {x y} f =>
    x ◁ i ≫ (α_ x Z.of A.1).inv ≫ (f ▷ Z).map ≫ (α_ y Z.of A.1).hom ≫ y ◁ r
  have key : ∀ {x y : C} (f : (⟨x⟩ : FreeModule A) ⟶ ⟨y⟩) (g : (⟨y⟩ : FreeModule A) ⟶ ⟨x⟩),
      f ≫ g = 𝟙 _ → φ f ≫ φ g = 𝟙 (x ⊗ U) := fun {x y} f g hfg => by
    have he : ∀ z : C, (α_ z Z.of A.1).hom ≫ z ◁ r ≫ z ◁ i ≫ (α_ z Z.of A.1).inv =
        ((⟨z⟩ : FreeModule A) ◁ e).map := fun z => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hri, whiskerLeft_map]
    have hx : (f ▷ Z).map ≫ ((⟨y⟩ : FreeModule A) ◁ e).map ≫ (g ▷ Z).map =
        ((⟨x⟩ : FreeModule A) ◁ e).map := by
      rw [← comp_map, ← comp_map]
      congr 1
      rw [← whisker_exchange_assoc, ← comp_whiskerRight, hfg]
      simp
    calc φ f ≫ φ g = x ◁ i ≫ (α_ x Z.of A.1).inv ≫ ((f ▷ Z).map ≫
          ((α_ y Z.of A.1).hom ≫ y ◁ r ≫ y ◁ i ≫ (α_ y Z.of A.1).inv) ≫ (g ▷ Z).map) ≫
            (α_ x Z.of A.1).hom ≫ x ◁ r := by
          simp only [φ, Category.assoc]
      _ = x ◁ i ≫ (α_ x Z.of A.1).inv ≫ ((α_ x Z.of A.1).hom ≫ x ◁ r ≫ x ◁ i ≫
            (α_ x Z.of A.1).inv) ≫ (α_ x Z.of A.1).hom ≫ x ◁ r := by
          rw [he, he, hx]
      _ = 𝟙 _ := by
          simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
            hir]
  exact ⟨⟨φ θ.hom, φ θ.inv, key _ _ θ.hom_inv_id, key _ _ θ.inv_hom_id⟩⟩

end Iso

variable {k : Type w} [Field k] {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear k Q]
  [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear k Q] [RightRigidCategory Q]
  [BraidedCategory Q] [RibbonCategory Q] {A : Q} [MonObj A] [IsCommMonObj A]

omit [IsCommMonObj A] in
/-- A simple object not killed by a map absorbing the double braiding with an algebra of trivial
twist has the twist of the generator. -/
theorem AbsorbsMonodromy.twistScalar_eq (hA : (RibbonCategory.twist A).hom = 𝟙 A)
    {Z W : FreeModule (centralOf A)} [HasScalarEnd_o k Z.of] {e : Z ⟶ W} (he : AbsorbsMonodromy e)
    {S : Q} [HasScalarEnd_o k S] (a : S ⟶ Z.of ⊗ A) (h : a ≫ e.map ≠ 0) :
    twistScalar k S = twistScalar k Z.of := by
  have h1 : (RibbonCategory.twist (Z.of ⊗ A)).hom ≫ e.map = twistScalar k Z.of • e.map := by
    rw [RibbonCategory.twist_tensor, hA, twist_eq_smul (k := k) Z.of, tensorHom_id,
      MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul, Linear.comp_smul,
      Category.comp_id, Linear.smul_comp]
    exact congrArg _ he
  have h2 := congrArg (· ≫ e.map) (RibbonCategory.twist_naturality a)
  simp only [Category.assoc, h1, twist_eq_smul (k := k) S, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp] at h2
  exact (smul_left_injective k h h2).symm

/-- An object with non-zero Hopf link with a self-dual separable commutative algebra of trivial
twist generates a free module with a non-zero idempotent absorbing the double braiding. -/
theorem exists_local_idempotent [IsSemisimpleCategory Q] [HasScalarEnd_o k (𝟙_ Q)]
    (hA : (RibbonCategory.twist A).hom = 𝟙 A) (hsep : IsSeparableAlgebraObject A)
    [p : ExactPairing A A] {t : A ⟶ 𝟙_ Q} (hp : ε_ A A = μ[A] ≫ t) {Z : Q}
    (h : hopfLinkScalar k Z A ≠ 0) :
    ∃ e : (⟨Z⟩ : FreeModule (centralOf A)) ⟶ ⟨Z⟩,
      e ≫ e = e ∧ AbsorbsMonodromy e ∧ e.map ≠ 0 := by
  obtain ⟨Δ, hΔ, hl, hr⟩ := exists_bimodule_map (A := A) (by simp [hp, MonObj.mul_assoc_assoc])
  have hd : η[A] ≫ Δ = η_ A A := by
    rw [hΔ, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_one]
    monoidal
  have hne : (localProjection Δ hr Z).map ≠ 0 := fun h0 =>
    h (hopfLinkScalar_eq_zero_of_localProjection_eq_zero p hA hp Δ hr hd Z h0)
  obtain ⟨g, hg⟩ := exists_generalisedInverse (localProjection Δ hr Z).map
  obtain ⟨s, hs, hsl, hsr⟩ := hsep
  obtain ⟨e, he, hea, hef⟩ := (absorbsMonodromy_localProjection Δ hl hr Z).exists_idempotent
    (exists_comp_comp_eq_self (A := centralOf A) (Δ := s) hsl hsr hs (localProjection Δ hr Z) g hg)
  refine ⟨e, he, hea, fun h0 => hne ?_⟩
  rw [← hef, comp_map, h0, Limits.zero_comp]

end Canon.FreeModule
