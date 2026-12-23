import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Free local modules: twists and module maps to simple modules

Let `A` be a commutative algebra in a braided monoidal category `C` with coequalizers preserved
by the tensor product.

* Let `r : X ⟶ A` be a morphism with `(r ⊗ r) ≫ μ = φ ≫ η` for an isomorphism
  `φ : X ⊗ X ≅ 𝟙`, as the inclusion of `X` in an algebra `𝟙 ⊕ X`.  A morphism `g : S ⟶ N` to a
  module gives `(g ⊗ r) ≫ act : S ⊗ X ⟶ N`; doing this twice gives back `g`
  (`TensorCat.LocalMod.twist_twist`), so the new morphism is non-zero when `g` is.  On a local
  module it is fixed by the double braiding of `S` with `X`
  (`TensorCat.LocalMod.doubleBraiding_twist`), so a scalar double braiding of `S` with `X` is
  `1` (`TensorCat.LocalMod.eq_one_of_doubleBraiding_eq_smul`).
* A non-zero morphism from `S` to a simple local module `N` makes the free module on `S`
  isomorphic to `N` when the free module is simple (`TensorCat.LocalMod.nonempty_free_iso`).
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

section Twist

/-- The morphism `S ⊗ X ⟶ N` obtained from a morphism `g : S ⟶ N` to a module and a morphism
`r : X ⟶ A` to the algebra: `g ⊗ r` followed by the action. -/
def twist (N : LocalMod A) {S X : C} (r : X ⟶ A) (g : S ⟶ N.X) : S ⊗ X ⟶ N.X :=
  (g ⊗ₘ r) ≫ N.act

/-- Twisting twice by a morphism `r : X ⟶ A` with `(r ⊗ r) ≫ μ = φ ≫ η` gives back the
morphism, up to the isomorphism `(S ⊗ X) ⊗ X ≅ S` given by `φ`. -/
theorem twist_twist (N : LocalMod A) {S X : C} (r : X ⟶ A) (φ : X ⊗ X ⟶ 𝟙_ C)
    (hφ : (r ⊗ₘ r) ≫ μ[A] = φ ≫ η[A]) (g : S ⟶ N.X) :
    N.twist r (N.twist r g) = (α_ S X X).hom ≫ S ◁ φ ≫ (ρ_ S).hom ≫ g := by
  have h1 : N.act ▷ A ≫ N.act = (α_ N.X A A).hom ≫ N.X ◁ μ[A] ≫ N.act := by
    rw [N.act_mul, Iso.hom_inv_id_assoc]
  have e1 : ((g ⊗ₘ r) ≫ N.act) ⊗ₘ r = ((g ⊗ₘ r) ⊗ₘ r) ≫ N.act ▷ A := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : (g ⊗ₘ (r ⊗ₘ r)) ≫ N.X ◁ μ[A] = S ◁ φ ≫ g ▷ 𝟙_ C ≫ N.X ◁ η[A] := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hφ, ← tensorHom_id,
      ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.id_comp]
  unfold twist
  rw [e1, Category.assoc, h1, associator_naturality_assoc, reassoc_of% e2, N.act_one,
    rightUnitor_naturality]

/-- Twisting by `r : X ⟶ A` with `(r ⊗ r) ≫ μ = φ ≫ η`, `φ` an isomorphism, is injective. -/
theorem twist_injective (N : LocalMod A) {S X : C} (r : X ⟶ A) (φ : X ⊗ X ≅ 𝟙_ C)
    (hφ : (r ⊗ₘ r) ≫ μ[A] = φ.hom ≫ η[A]) {g g' : S ⟶ N.X} (h : N.twist r g = N.twist r g') :
    g = g' := by
  have h1 := N.twist_twist r φ.hom hφ g
  rw [h, N.twist_twist r φ.hom hφ g'] at h1
  have h2 : ((α_ S X X).hom ≫ S ◁ φ.hom ≫ (ρ_ S).hom) ≫ g' =
      ((α_ S X X).hom ≫ S ◁ φ.hom ≫ (ρ_ S).hom) ≫ g := by
    simpa only [Category.assoc] using h1
  exact ((cancel_epi _).1 h2).symm

/-- The twist of a morphism to a local module is fixed by the double braiding of its source
with `X`. -/
theorem doubleBraiding_twist (N : LocalMod A) {S X : C} (r : X ⟶ A) (g : S ⟶ N.X) :
    (β_ S X).hom ≫ (β_ X S).hom ≫ N.twist r g = N.twist r g := by
  rw [twist, ← braiding_naturality_assoc, ← braiding_naturality_assoc, N.act_local]

end Twist

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The twist of a non-zero morphism by `r : X ⟶ A` with `(r ⊗ r) ≫ μ = φ ≫ η`, `φ` an
isomorphism, is non-zero. -/
theorem twist_ne_zero (N : LocalMod A) {S X : C} (r : X ⟶ A) (φ : X ⊗ X ≅ 𝟙_ C)
    (hφ : (r ⊗ₘ r) ≫ μ[A] = φ.hom ≫ η[A]) {g : S ⟶ N.X} (hg : g ≠ 0) : N.twist r g ≠ 0 := by
  intro h0
  apply hg
  apply N.twist_injective r φ hφ
  rw [h0, twist, MonoidalPreadditive.zero_tensor, zero_comp]

/-- If the double braiding of `S` with `X` is a scalar and some non-zero morphism goes from
`S` to a local module, the scalar is `1`; here `r : X ⟶ A` satisfies `(r ⊗ r) ≫ μ = φ ≫ η`
for an isomorphism `φ`. -/
theorem eq_one_of_doubleBraiding_eq_smul {k : Type w} [Field k] [Linear k C] (N : LocalMod A)
    {S X : C} (r : X ⟶ A) (φ : X ⊗ X ≅ 𝟙_ C) (hφ : (r ⊗ₘ r) ≫ μ[A] = φ.hom ≫ η[A])
    {g : S ⟶ N.X} (hg : g ≠ 0) {c : k}
    (hc : (β_ S X).hom ≫ (β_ X S).hom = c • 𝟙 (S ⊗ X)) : c = 1 := by
  have h1 := N.doubleBraiding_twist r g
  rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp] at h1
  have h2 : (c - 1) • N.twist r g = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (N.twist_ne_zero r φ hφ hg)

end Preadditive

section Schur

variable [IsCommMonObj A] [Preadditive C] [MonoidalPreadditive C] [HasKernels (LocalMod A)]

/-- A non-zero morphism from `S` to the underlying object of a simple local module `N` makes
the free module on `S` isomorphic to `N`, when the free module is simple. -/
theorem nonempty_free_iso {S : C} (h : Centralize S A) (N : LocalMod A) [Simple (free A S h)]
    [Simple N] {g : S ⟶ N.X} (hg : g ≠ 0) : Nonempty (free A S h ≅ N) := by
  have hne : freeDesc h N g ≠ 0 := by
    intro h0
    apply hg
    have h1 := freeGen_freeDesc h N g
    rw [h0] at h1
    exact h1.symm.trans comp_zero
  have := isIso_of_hom_simple hne
  exact ⟨asIso (freeDesc h N g)⟩

end Schur

end LocalMod

end TensorCat
