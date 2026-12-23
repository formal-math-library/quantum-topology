/-
Colimits in a product of two categories, and the product of a locally presentable category with
itself.
-/
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.PrTensor.Family

/-!
# Colimits in a product of two categories

* `Published3.Links.ProductColimits.isColimit`: a cocone in `C × D` is a colimit when its two
  projections are.
* `Published3.Links.ProductColimits.isColimitPairCocone`: two colimits in the factors give one in
  `C × D`.
* `Published3.Links.ProductColimits.isColimitBiprod`: the biproduct of two colimits is the colimit
  of the biproducts.
* `Published3.Links.ProductColimits.isLocallyPresentable`: if `C` is locally presentable,
  so is `C × C`.
-/

universe w v v' v'' u u' u''

namespace Published3.Links.ProductColimits

open CategoryTheory Limits Opposite

variable {J : Type u''} [Category.{v''} J] {C : Type u} [Category.{v} C] {D : Type u'}
  [Category.{v'} D]

/-- A cocone in a product of two categories is a colimit when its two projections are. -/
def isColimit {K : J ⥤ C × D} {c : Cocone K}
    (h : IsColimit ((CategoryTheory.Prod.fst C D).mapCocone c))
    (h' : IsColimit ((CategoryTheory.Prod.snd C D).mapCocone c)) : IsColimit c where
  desc s := (h.desc ((CategoryTheory.Prod.fst C D).mapCocone s),
    h'.desc ((CategoryTheory.Prod.snd C D).mapCocone s))
  fac s j := Prod.ext (h.fac ((CategoryTheory.Prod.fst C D).mapCocone s) j)
    (h'.fac ((CategoryTheory.Prod.snd C D).mapCocone s) j)
  uniq s m hm := Prod.ext
    (h.uniq ((CategoryTheory.Prod.fst C D).mapCocone s) m.1 fun j => congrArg Prod.fst (hm j))
    (h'.uniq ((CategoryTheory.Prod.snd C D).mapCocone s) m.2 fun j => congrArg Prod.snd (hm j))

/-- The cocone in a product of two categories given by cocones in the two factors. -/
abbrev pairCocone {K : J ⥤ C × D} (c : Cocone (K ⋙ CategoryTheory.Prod.fst C D))
    (c' : Cocone (K ⋙ CategoryTheory.Prod.snd C D)) : Cocone K where
  pt := (c.pt, c'.pt)
  ι :=
    { app := fun j => (c.ι.app j, c'.ι.app j)
      naturality := fun _ _ f => Prod.ext (c.ι.naturality f) (c'.ι.naturality f) }

/-- Colimits in a product of two categories are taken in each factor. -/
def isColimitPairCocone {K : J ⥤ C × D} {c : Cocone (K ⋙ CategoryTheory.Prod.fst C D)}
    {c' : Cocone (K ⋙ CategoryTheory.Prod.snd C D)} (h : IsColimit c) (h' : IsColimit c') :
    IsColimit (pairCocone c c') :=
  isColimit h h'

section Biproduct

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The biproduct of two diagrams. -/
noncomputable abbrev biprodFunctor (K K' : J ⥤ C) : J ⥤ C where
  obj j := K.obj j ⊞ K'.obj j
  map f := biprod.map (K.map f) (K'.map f)

/-- The biproduct of two cocones. -/
noncomputable abbrev biprodCocone {K K' : J ⥤ C} (c : Cocone K) (c' : Cocone K') :
    Cocone (biprodFunctor K K') where
  pt := c.pt ⊞ c'.pt
  ι :=
    { app := fun j => biprod.map (c.ι.app j) (c'.ι.app j)
      naturality := fun i j f => biprod.hom_ext' _ _ (by simp) (by simp) }

/-- The first summand of a cocone on a biproduct of diagrams. -/
noncomputable abbrev inlCocone {K K' : J ⥤ C} (s : Cocone (biprodFunctor K K')) : Cocone K where
  pt := s.pt
  ι :=
    { app := fun j => biprod.inl ≫ s.ι.app j
      naturality := fun i j f => by simp [← s.w f] }

/-- The second summand of a cocone on a biproduct of diagrams. -/
noncomputable abbrev inrCocone {K K' : J ⥤ C} (s : Cocone (biprodFunctor K K')) : Cocone K' where
  pt := s.pt
  ι :=
    { app := fun j => biprod.inr ≫ s.ι.app j
      naturality := fun i j f => by simp [← s.w f] }

/-- The biproduct of two colimits is a colimit. -/
noncomputable def isColimitBiprod {K K' : J ⥤ C} {c : Cocone K} {c' : Cocone K'} (h : IsColimit c)
    (h' : IsColimit c') : IsColimit (biprodCocone c c') where
  desc s := biprod.desc (h.desc (inlCocone s)) (h'.desc (inrCocone s))
  fac s j := biprod.hom_ext' _ _ (by simp) (by simp)
  uniq s m hm := biprod.hom_ext' _ _
    (h.hom_ext fun j => by simp [← hm]) (h'.hom_ext fun j => by simp [← hm])

end Biproduct

/-- A locally presentable category has pullbacks. -/
theorem hasPullbacks (C : Type u) [Category.{w} C] [IsLocallyPresentable.{w} C] :
    HasPullbacks C :=
  hasLimitsOfShape_iff_isLeftAdjoint_const.2
    (Functor.const WalkingCospan : C ⥤ _).isLeftAdjoint_of_isLocallyPresentable

/-- The product of a locally presentable category with itself is locally presentable. -/
theorem isLocallyPresentable (C : Type u) [Category.{w} C] [IsLocallyPresentable.{w} C] :
    IsLocallyPresentable.{w} (C × C) := by
  have := hasPullbacks C
  have := PrTensorLemmas.isLocallyPresentable_discrete_functor (ULift.{w} Bool) C
  let F : (Discrete (ULift.{w} Bool) ⥤ C) ⥤ C × C :=
    Functor.prod' ((evaluation _ C).obj ⟨⟨true⟩⟩) ((evaluation _ C).obj ⟨⟨false⟩⟩)
  have : F.Faithful := ⟨fun {K K'} f g h => by
    ext ⟨⟨b⟩⟩
    cases b
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h⟩
  have : F.Full := ⟨fun {K K'} f =>
    ⟨Discrete.natTrans fun ⟨⟨b⟩⟩ => by
      cases b
      · exact f.2
      · exact f.1, rfl⟩⟩
  have : F.EssSurj := ⟨fun X =>
    ⟨Discrete.functor fun b => bif b.down then X.1 else X.2, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := {}
  exact F.asEquivalence.isLocallyPresentable

end Published3.Links.ProductColimits
