import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.RestrictedPoints
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.NerveElementsPullback
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.PointCategory
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.Rigidification

/-!
# The points of a chart in its de Rham prestack

The points of finite type of the de Rham prestack of a functor of points with a coordinate are the
nerve of the category of points of the line, up to an equivalence over the discrete algebras. So
left fibrations that are local along the points over algebras of finite type are local along the
points of the line.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] (T : C ⥤ D)
  (F : D ⥤ Type u)

/-- Elements of a composite, as elements. -/
def elementsPre : (T ⋙ F).Elements ⥤ F.Elements where
  obj a := ⟨T.obj a.1, a.2⟩
  map f := CategoryOfElements.homMk ⟨_, _⟩ ⟨_, _⟩ (T.map f.1) f.2
  map_id _ := Subtype.ext (T.map_id _)
  map_comp _ _ := Subtype.ext (T.map_comp _ _)

/-- The square of elements of a composite commutes. -/
theorem nerveMap_elementsPre_π :
    nerveMap (elementsPre T F) ≫ nerveMap (CategoryOfElements.π F) =
      nerveMap (CategoryOfElements.π (T ⋙ F)) ≫ nerveMap T :=
  rfl

/-- A chain of elements of a composite is determined by its two chains. -/
theorem chain_elementsPre_ext {n : ℕ} {a b : ComposableArrows (T ⋙ F).Elements n}
    (h₁ : a ⋙ elementsPre T F = b ⋙ elementsPre T F)
    (h₂ : a ⋙ CategoryOfElements.π (T ⋙ F) = b ⋙ CategoryOfElements.π (T ⋙ F)) : a = b := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun i j g ↦
    (CategoryOfElements.π (T ⋙ F)).map_injective ?_
  · have e₁ := CategoryTheory.Functor.congr_obj h₁ i
    have e₂ := CategoryTheory.Functor.congr_obj h₂ i
    change (⟨T.obj (a.obj i).1, (a.obj i).2⟩ : F.Elements) = ⟨T.obj (b.obj i).1, (b.obj i).2⟩ at e₁
    change (a.obj i).1 = (b.obj i).1 at e₂
    generalize a.obj i = x, b.obj i = y at e₁ e₂
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    obtain rfl : x₁ = y₁ := e₂
    exact congrArg (Sigma.mk x₁) (eq_of_heq (Sigma.mk.inj_iff.1 e₁).2)
  · rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact CategoryTheory.Functor.congr_hom h₂ g

/-- An element moved along an equality of its object. -/
theorem elements_ext_of_eqToHom (x : F.Elements) {d : D} (h : x.1 = d) :
    (⟨d, F.map (eqToHom h) x.2⟩ : F.Elements) = x := by
  subst h
  exact congrArg (Sigma.mk x.1) (by simp)

/-- The map to elements of the composite of a pair gives the chain of elements back. -/
theorem chainOfPair_elementsPre {n : ℕ} (a : ComposableArrows C n)
    (b : ComposableArrows F.Elements n) (h : a ⋙ T = b ⋙ CategoryOfElements.π F) :
    chainOfPair T a b h ⋙ elementsPre T F = b :=
  LanglandsStatement.elements_functor_ext
    (fun i ↦ elements_ext_of_eqToHom F (b.obj i) (Functor.congr_obj h i).symm) h

/-- **Elements of a composite are a pullback.** -/
theorem isPullback_nerveMap_elementsPre :
    IsPullback (nerveMap (elementsPre T F)) (nerveMap (CategoryOfElements.π (T ⋙ F)))
      (nerveMap (CategoryOfElements.π F)) (nerveMap T) := by
  refine ⟨⟨nerveMap_elementsPre_π T F⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ nerveElementsOfPair T s.snd s.fst s.condition.symm) (fun s ↦ ?_) (fun s ↦ ?_)
    fun s m h₁ h₂ ↦ ?_⟩⟩
  · ext n x
    exact chainOfPair_elementsPre T F (s.snd.app n x) (s.fst.app n x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition.symm n) x)
  · exact nerveElementsOfPair_π T s.snd s.fst s.condition.symm
  · ext n x
    refine chain_elementsPre_ext T F ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x).trans
        (chainOfPair_elementsPre T F (s.snd.app n x) (s.fst.app n x)
          (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition.symm n) x)).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) x).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (nerveElementsOfPair_π T s.snd s.fst s.condition.symm) n) x).symm

/-- An isomorphism of functors gives an equivalence of categories of elements. -/
theorem isEquivalence_elementsMap {G G' : D ⥤ Type u} (α : G ⟶ G') [IsIso α] :
    (CategoryOfElements.map α).IsEquivalence where
  faithful := ⟨fun h ↦ Subtype.ext (congrArg (fun g ↦ g.1) h)⟩
  full := ⟨fun {a b} g ↦ ⟨⟨g.1, (isIso_iff_bijective (α.app b.1)).1 inferInstance |>.1
    ((NatTrans.naturality_apply α g.1 a.2).trans g.2)⟩, Subtype.ext rfl⟩⟩
  essSurj := ⟨fun b ↦ by
    obtain ⟨x, hx⟩ := ((isIso_iff_bijective (α.app b.1)).1 inferInstance).2 b.2
    exact ⟨⟨b.1, x⟩, ⟨eqToIso (congrArg (Sigma.mk b.1) hx)⟩⟩⟩

end SatakeTheory.RankOne.InfinityCat

end
