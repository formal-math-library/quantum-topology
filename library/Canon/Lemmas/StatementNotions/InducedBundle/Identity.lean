import Canon.Lemmas.StatementNotions.InducedBundle.BunIso
import Canon.StatementNotions.InducedBundle

/-!
# Extension of the structure group along the identity

The identity of a group induces a map of stacks of bundles isomorphic to the identity.

## Main results

* `StatementNotions.exists_iso_inducedBundle_id`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open SchemeTorsor LanglandsTheory.BunPicard

namespace StatementNotions

variable {B : Scheme.{u}} {C G : Over B} [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- The identity of the group induces a functor isomorphic to the identity over the test schemes. -/
theorem exists_iso_inducedBundle_id :
    ∃ e : 𝟭 (Bun C G) ≅ inducedBundle C (𝟙 G), ∀ a, Bun.Hom.base (e.hom.app a) = 𝟙 a.base := by
  let m (a : Bun C G) : MapOver (C ◁ 𝟙 a.base) a.torsor (inducedAlong (𝟙 G) a.torsor) :=
    have h : _ = lift (fst _ _ ≫ toInducedAlong (𝟙 G) a.torsor) (snd _ _) ≫ _ := by
      simpa using act_toInducedAlong (𝟙 G) a.torsor
    ⟨toInducedAlong (𝟙 G) a.torsor, isPullback_of_equivariant _ (by simp) h, h⟩
  let t (a : Bun C G) : a ⟶ (inducedBundle C (𝟙 G)).obj a := ⟨𝟙 a.base, m a⟩
  have (a : Bun C G) : IsIso (t a) := isIso_of_isIso_base _ (inferInstanceAs (IsIso (𝟙 a.base)))
  let e (a : Bun C G) : a ≅ (inducedBundle C (𝟙 G)).obj a := asIso (t a)
  exact ⟨NatIso.ofComponents e fun {a b} f => Bun.Hom.ext'
    ((Category.comp_id f.base).trans (Category.id_comp f.base).symm)
    (toInducedAlong_inducedMapOver f.map).symm, fun a => rfl⟩

end StatementNotions
