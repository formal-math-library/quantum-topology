import Canon.Lemmas.ClassicalLanglands.ConstantPicardMap
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.InitialPoint
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Degree.PointGenerated

/-!
# Line bundles over the ground field as points of the Picard stack

A point of the Picard stack over `Spec k` has a class of line bundles on the curve, and two maps
of `Spec k` to the Picard stack with one class at the ground field are isomorphic.

## Main results

* `LanglandsStatement.RankOne.nonempty_natTrans_of_pointBundleClass_eq`.
* `LanglandsStatement.RankOne.exists_pointBundleClass_eq`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open DerivedGeometry ClassicalLanglands
open AlgebraicGeometry.Scheme.LineClass (along)

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The ground ring as a point of `Spec k`. -/
def groundObject (k : Type u) [CommRing k] :
    (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj :=
  Functor.elementsMk _ (CommAlgCat.of k k) (Over.mkIdTerminal.from _)

/-- The ground ring is the initial point of `Spec k`. -/
def isInitialGroundObject (k : Type u) [CommRing k] : IsInitial (groundObject k) :=
  IsInitial.ofUniqueHom
    (fun _ => CategoryOfElements.homMk _ _ (ConstantPicardMap.fromGround _)
      (Over.mkIdTerminal.hom_ext _ _))
    fun _ f => CategoryOfElements.ext _ _ _ ((Category.id_comp f.1).symm.trans ((congrArg (· ≫ f.1)
      (show 𝟙 (CommAlgCat.of k k) = ConstantPicardMap.fromGround _ from
        CommAlgCat.hom_ext (Subsingleton.elim _ _))).trans
          (ConstantPicardMap.fromGround_comp f.1)))

/-- The class of line bundles on `X` of a point of the Picard stack over the ground ring. -/
def pointBundleClass (b : (picardPrestack X).obj)
    (h : (picardPrestack X).p.obj b = CommAlgCat.of k k) :
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.LineClass :=
  along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom h).op)
    (Scheme.LineClass.mk (bundleAt b)
      (b : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property)

theorem pointBundleClass_mk (c : (picardPoints X).obj ⟨CommAlgCat.of k k⟩) :
    pointBundleClass (X := X) (⟨CommAlgCat.of k k, c⟩ : Pseudofunctor.Grothendieck (picardPoints X))
      rfl = Scheme.LineClass.mk c.of.obj c.of.property := by
  refine (congrArg (fun g => Scheme.LineClass.pullback g (Scheme.LineClass.mk c.of.obj
    c.of.property)) (?_ : _ = 𝟙 _)).trans (Scheme.LineClass.pullback_id _)
  exact congrArg (fun g => (X ◁ g).left) ((algSpec (CommRingCat.of k)).map_id _) |>.trans
    (congrArg CommaMorphism.left (MonoidalCategory.whiskerLeft_id X _))

/-- Points with one class are related by a morphism over the identity. -/
theorem exists_isHomLift_of_pointBundleClass_eq {b b' : (picardPrestack X).obj}
    (h : (picardPrestack X).p.obj b = CommAlgCat.of k k)
    (h' : (picardPrestack X).p.obj b' = CommAlgCat.of k k)
    (e : pointBundleClass b h = pointBundleClass b' h') :
    ∃ α : b ⟶ b', (picardPrestack X).p.IsHomLift (𝟙 (CommAlgCat.of k k)) α := by
  obtain ⟨R, c⟩ := b
  obtain ⟨R', c'⟩ := b'
  obtain rfl : R = CommAlgCat.of k k := h
  obtain rfl : R' = CommAlgCat.of k k := h'
  rw [pointBundleClass_mk, pointBundleClass_mk] at e
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1 e
  let θ : ((picardPoints X).map (𝟙 (CommAlgCat.of k k)).toLoc).toFunctor.obj c ⟶ c' :=
    ((picardPoints X).mapId ⟨CommAlgCat.of k k⟩).hom.toNatTrans.app c ≫
      { iso := InducedCategory.isoMk i }
  let α : (⟨CommAlgCat.of k k, c⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ⟶
      ⟨CommAlgCat.of k k, c'⟩ := ⟨𝟙 _, θ⟩
  exact ⟨α, IsHomLift.map (Pseudofunctor.Grothendieck.forget (picardPoints X)) α⟩

/-- **Maps of `Spec k` with one class at the ground ring are isomorphic.** -/
theorem nonempty_natTrans_of_pointBundleClass_eq
    (F G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    (e : pointBundleClass (F.obj (groundObject k)) (F.w_obj _) =
      pointBundleClass (G.obj (groundObject k)) (G.w_obj _)) : Nonempty (F ⟶ G) := by
  obtain ⟨α, hα⟩ := exists_isHomLift_of_pointBundleClass_eq _ _ e
  have : (picardPrestack X).p.IsHomLift
      (𝟙 ((schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).p.obj (groundObject k))) α := hα
  exact ClassicalPrestack.nonempty_natTrans_of_isInitial (isInitialGroundObject k) F G α

/-- Every class of line bundles over the ground ring is that of a map of `Spec k`. -/
theorem exists_pointBundleClass_eq
    (c : (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.LineClass) :
    ∃ F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
        (picardPrestack X).toBasedCategory,
      pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = c := by
  obtain ⟨L, hL, rfl⟩ := Scheme.LineClass.mk_surjective c
  let x : (picardPoints X).obj ⟨CommAlgCat.of k k⟩ := ⟨⟨L, hL⟩⟩
  let F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory :=
    { toFunctor := CategoryOfElements.π _ ⋙
        ConstantPicardMap.pushedFunctor (picardPoints X) (isGroupoid_picardPoints X) x
      w := by
        change (CategoryOfElements.π _ ⋙ ConstantPicardMap.pushedFunctor _ _ _) ⋙
          Pseudofunctor.Grothendieck.forget (picardPoints X) = CategoryOfElements.π _
        rw [Functor.assoc, ConstantPicardMap.pushedFunctor_base, Functor.comp_id] }
  refine ⟨F, (pointBundleClass_mk _).trans ?_⟩
  have h : ConstantPicardMap.fromGround (CommAlgCat.of k k) = 𝟙 _ :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  refine Eq.trans ?_ (Scheme.LineClass.pullback_id _)
  exact congrArg (fun g => Scheme.LineClass.pullback g (Scheme.LineClass.mk L hL))
    ((congrArg (fun g : CommAlgCat.of k k ⟶ CommAlgCat.of k k =>
      (X ◁ (algSpec (CommRingCat.of k)).map g.op).left) h).trans
      ((congrArg (fun g => (X ◁ g).left) ((algSpec (CommRingCat.of k)).map_id _)).trans
        (congrArg CommaMorphism.left (MonoidalCategory.whiskerLeft_id X _))))

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
