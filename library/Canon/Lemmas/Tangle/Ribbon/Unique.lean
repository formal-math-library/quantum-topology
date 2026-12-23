import Canon.Lemmas.Tangle.Ribbon.Twist
import Canon.Lemmas.Tangle.Ribbon.Uniqueness

/-!
# Ribbon functors on the presented ribbon category with the same value at the generating object

Two braided monoidal functors from the ribbon category presented by crossings, cups and caps to
a ribbon category which preserve the twist and have the same value at the strand `[true]` are
isomorphic by exactly one monoidal natural isomorphism whose component at this strand is the
identity. This is the uniqueness half of the universal property of the category of framed
tangles.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TangleB

namespace RibbonCat

/-- Two braided monoidal functors `F`, `G` from the presented ribbon category to a ribbon
category which preserve the twist and send the strand `[true]` to the same object `X` are
isomorphic by exactly one monoidal natural isomorphism whose component at the strand `[true]` is
the identity of `X`. -/
theorem existsUnique_monoidal_iso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] (θC : 𝟭 C ≅ 𝟭 C) (_hθ : TensorCat.IsRibbon θC) {X : C}
    (F G : RibbonCat ⥤ C) [F.Braided] [G.Braided] (hF : F.obj (pt true) = X)
    (hG : G.obj (pt true) = X) (rF : TensorCat.PreservesTwist F twist θC)
    (rG : TensorCat.PreservesTwist G twist θC) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧
      α.hom.app (pt true) = eqToHom (hF.trans hG.symm) := by
  have h : twist.hom.app (pt true) = proj.map (Diag.curlR true true) := by
    rw [twist_hom_app, twistApp_pt]
    rfl
  refine existsUnique_monoidal_natIso_of_map_curl θC F G (hF.trans hG.symm) ?_ ?_
  · rw [← h]
    exact rF (pt true)
  · rw [← h]
    exact rG (pt true)

end RibbonCat

end TangleB
