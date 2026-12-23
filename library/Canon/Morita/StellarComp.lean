/-
Identities, composites and inverses of 1-morphisms and 2-morphisms of stellar algebras.
-/
import Canon.Lemmas.Morita.StellarLaws
import Canon.Morita.StellarHom

/-!
# Identities and composites of 1-morphisms and 2-morphisms of stellar algebras

## Main definitions

* `Morita.Stellar.Hom.id S`: the identity 1-morphism of a stellar algebra `(A, s, σ)`, the
  identity Morita context of `A` with the canonical isomorphism `(1_A)_*s ≅ s`.
* `Morita.Stellar.Hom.comp F G`: the composite of two 1-morphisms `(f, φ)` and `(g, ψ)` of
  stellar algebras, the composite of the Morita contexts `f` and `g` with the isomorphism
  `(f ∘ g)_*s_A ≅ g_*(f_*s_A) ≅ g_*s_B ≅ s_C`.
* `Morita.Stellar.Hom₂.id`, `Morita.Stellar.Hom₂.comp`, `Morita.Stellar.Hom₂.symm`: the
  identity 2-morphism, the composite of two 2-morphisms and the inverse of a 2-morphism of
  stellar algebras.
-/

universe u

open CategoryTheory

namespace Morita

namespace Stellar

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k}

/-- The identity 1-morphism of a stellar algebra `(A, s, σ)`: the identity Morita context of
`A` with the canonical isomorphism `(1_A)_*s ≅ s`. -/
def Hom.id (S : Stellar A) : Hom S S where
  f := Context.refl A
  φ := Context.transferRefl S.s
  φ_comp_σ := Context.transferRefl_comp_conj S.σ.hom

/-- The composite of two 1-morphisms `(f, φ) : (A, s_A, σ_A) → (B, s_B, σ_B)` and
`(g, ψ) : (B, s_B, σ_B) → (C, s_C, σ_C)` of stellar algebras: the composite of the Morita
contexts `f` and `g` with the isomorphism `(f ∘ g)_*s_A ≅ g_*(f_*s_A) ≅ g_*s_B ≅ s_C` made of the
canonical isomorphism, the transfer of `φ` along `g`, and `ψ`. -/
def Hom.comp {S : Stellar A} {T : Stellar B} {U : Stellar C} (F : Hom S T) (G : Hom T U) :
    Hom S U where
  f := F.f.comp G.f
  φ := Context.transferComp F.f G.f S.s ≪≫ Context.transferIso G.f F.φ ≪≫ G.φ
  φ_comp_σ := Context.transferComp_comp_conj S.σ.hom T.σ.hom U.σ.hom F.f G.f F.φ.hom G.φ.hom
    F.φ_comp_σ G.φ_comp_σ

namespace Hom₂

variable {S : Stellar A} {T : Stellar B}

/-- The identity 2-morphism of a 1-morphism of stellar algebras. -/
def id (F : Hom S T) : Hom₂ F F where
  α := Iso.refl F.f
  map_comp_φ :=
    (congrArg (fun p : Context.transfer F.f S.s ⟶ Context.transfer F.f S.s => p ≫ F.φ.hom)
      (Context.transferMapLeft_id F.f S.s)).trans (Category.id_comp F.φ.hom)

/-- The composite of two 2-morphisms of stellar algebras. -/
def comp {F G H : Hom S T} (a : Hom₂ F G) (b : Hom₂ G H) : Hom₂ F H where
  α := a.α ≪≫ b.α
  map_comp_φ :=
    (congrArg (fun p : Context.transfer F.f S.s ⟶ Context.transfer H.f S.s => p ≫ H.φ.hom)
      (Context.transferMapLeft_comp a.α.hom b.α.hom S.s)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun p : Context.transfer G.f S.s ⟶ T.s =>
          Context.transferMapLeft a.α.hom S.s ≫ p) b.map_comp_φ).trans a.map_comp_φ))

/-- The inverse of a 2-morphism of stellar algebras. -/
def symm {F G : Hom S T} (a : Hom₂ F G) : Hom₂ G F where
  α := a.α.symm
  map_comp_φ := Context.transferMapLeft_inv_comp a.α a.map_comp_φ

end Hom₂

end Stellar

end Morita
