/-
1-morphisms of stellar algebras whose isomorphism is twisted by a unit of the ground ring.
-/
import Canon.Lemmas.Morita.Involution
import Canon.Morita.FrobStar

/-!
# 1-morphisms of stellar algebras twisted by a scalar

For a unit `u` of the ground ring and a 1-morphism `(f, φ)` of stellar algebras, the pair
`(f, φ ∘ (u, u⁻¹))` is again a 1-morphism of stellar algebras, the *twist* of `(f, φ)`
(`Morita.Stellar.Hom.twist`); the twist of a 1-morphism of `Frob*` is again one
(`Morita.FrobStar.Hom.twist`).
-/

universe u

open CategoryTheory

namespace Morita

namespace Stellar

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k} {S : Stellar A} {T : Stellar B}

/-- The twist of a 1-morphism `(f, φ)` of stellar algebras by a unit `u` of the ground ring:
the 1-morphism `(f, φ ∘ (u, u⁻¹))`. -/
def Hom.twist (u : kˣ) (F : Hom S T) : Hom S T where
  f := F.f
  φ := Context.smulIso u _ ≪≫ F.φ
  φ_comp_σ := by
    rw [Iso.trans_hom, Category.assoc, F.φ_comp_σ, Context.conjMap_comp,
      Context.conjMap_smulIso_hom, ← Category.assoc, ← Category.assoc,
      Context.smulIso_hom_comp]

end Stellar

namespace FrobStar

variable {k : Type u} [CommRing k] {X Y : FrobStar k}

/-- The twist of a 1-morphism `(f, φ)` of `Frob*` by a unit `u` of the ground ring: the
1-morphism `(f, φ ∘ (u, u⁻¹))`, with the same Morita context. -/
def Hom.twist (u : kˣ) (F : Hom X Y) : Hom X Y :=
  { F.toHom.twist u with compatible := F.compatible }

end FrobStar

end Morita
