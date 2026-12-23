import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear

/-!
# Deligne–Kelly products and isomorphisms of bifunctors

A bifunctor isomorphic to a Deligne–Kelly product is one.
-/

open CategoryTheory Limits

namespace Canon

universe w v u₁ u₂ u u'

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {B B' : C ⥤ D ⥤ P}

/-- A bifunctor isomorphic to one cocontinuous in each variable is cocontinuous in each
variable. -/
theorem IsCocontinuousBilinear.of_iso (h : IsCocontinuousBilinear k B) (e : B ≅ B') :
    IsCocontinuousBilinear k B' where
  cocontinuousLinear_left X := (h.cocontinuousLinear_left X).of_iso (e.app X)
  cocontinuousLinear_right Y :=
    (h.cocontinuousLinear_right Y).of_iso (((flipFunctor C D P).mapIso e).app Y)

/-- Composition with isomorphic bifunctors gives isomorphic functors. -/
def IsCocontinuousBilinear.postcompIso (h : IsCocontinuousBilinear k B) (e : B ≅ B')
    (L : Type u') [Category.{v} L] [Preadditive L] [Linear k L] :
    h.postcomp k L ≅ (h.of_iso e).postcomp k L :=
  NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk _
      (Functor.isoWhiskerRight e ((Functor.whiskeringRight D P L).obj G.obj)))
    (fun {G G'} f ↦ by
      ext X Y
      exact (f.hom.naturality ((e.hom.app X).app Y)).symm)

/-- A bifunctor isomorphic to a Deligne–Kelly product is one. -/
theorem IsDeligneKellyProduct.of_iso (h : IsDeligneKellyProduct k B) (e : B ≅ B') :
    IsDeligneKellyProduct k B' where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear := h.isCocontinuousBilinear.of_iso e
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    let φ := h.isCocontinuousBilinear.postcompIso e L
    exact Functor.isEquivalence_of_iso (NatIso.ofComponents
      (fun G ↦ Groupoid.isoEquivHom _ _ |>.symm ⟨φ.app G.of⟩)
      (fun {G G'} f ↦ CoreHom.ext (Iso.ext (φ.hom.naturality f.iso.hom))) :
        (h.isCocontinuousBilinear.postcomp k L).core ≅
          ((h.isCocontinuousBilinear.of_iso e).postcomp k L).core)

end Canon
