import Canon.Other.Proofs.Category.DeligneProduct

/-!
# The order of the factors of a Deligne product

A bifunctor is a Deligne product exactly when the flipped bifunctor is one.
-/

universe v u

namespace Canon

open CategoryTheory Limits

variable {k : Type v} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]

/-- The product does not depend on the order of the factors. -/
theorem IsDeligneProduct.flip {B : C ⥤ D ⥤ P} (h : IsDeligneProduct k B) :
    IsDeligneProduct k B.flip := {
  isRightExactBilinear :=
    ⟨h.isRightExactBilinear.rightExactLinear_right, h.isRightExactBilinear.rightExactLinear_left⟩
  exists_iso A _ _ _ F hF := by
    obtain ⟨G, hG, ⟨α⟩⟩ := h.exists_iso A F.flip
      ⟨hF.rightExactLinear_right, hF.rightExactLinear_left⟩
    exact ⟨G, hG, ⟨NatIso.ofComponents (fun Y => NatIso.ofComponents
      (fun X => (α.app X).app Y) fun f => congr_app (α.hom.naturality f) Y)
      fun g => NatTrans.ext (funext fun X => (α.hom.app X).naturality g)⟩⟩
  map_bijective A _ _ _ G G' hG hG' := by
    refine ⟨fun η η' he => (h.map_bijective A G G' hG hG').1
      (NatTrans.ext (funext fun X => NatTrans.ext (funext fun Y =>
        congr_app (congr_app he Y) X))), fun θ => ?_⟩
    obtain ⟨η, hη⟩ := (h.map_bijective A G G' hG hG').2
      { app := fun X =>
          { app := fun Y => (θ.app Y).app X
            naturality := fun _ _ g => congr_app (θ.naturality g) X }
        naturality := fun _ _ f => NatTrans.ext (funext fun Y => (θ.app Y).naturality f) }
    exact ⟨η, NatTrans.ext (funext fun Y => NatTrans.ext (funext fun X =>
      congr_app (congr_app hη X) Y))⟩ }

end Canon
