import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.UnitDifference
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.BidegreePieces

/-!
# The rigidified universal bundle as an atlas of one degree of the Picard stack

If `W` represents the degree `d` part of the rigidified Picard functor of `(X, x)`, the universal
bundle trivial along `x` gives a morphism from the points of `W` to the Picard stack.  A bundle of
degree `d` with trivial restriction along `x` receives an isomorphism from the value at one point,
the point of its class.

## Main definitions and results

* `LanglandsSpectral.RK1.familyAtlas L`: the morphism of a bundle on `X × W`.
* `LanglandsSpectral.RK1.IsUniversal`, `exists_isUniversal`.
* `LanglandsSpectral.RK1.IsUniversal.exists_hom`, `IsUniversal.eq_of_hom`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry ClassicalLanglands
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

section Family

variable {k : CommRingCat.{u}} {X W : Over (Spec k)}

/-- The morphism to the Picard stack of a line bundle on `X × W`. -/
def familyAtlas (L : (X ⊗ W).left.LineBundle) :
    (schemePrestack W).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  ClassicalPrestack.ofElementsMap (P := (Scheme.schemePoints k).obj W) (algSpec k).rightOp
    (picardStack X) (isGroupoid_picardPoints X) (d₀ := op W) ⟨⟨L.1, L.2⟩⟩
    (fun p => Quiver.Hom.op p.2) fun φ => congrArg Quiver.Hom.op φ.2

/-- The bundle at a point is the inverse image of the family. -/
theorem familyAtlas_bundle (L : (X ⊗ W).left.LineBundle) (z : (schemePrestack W).obj) :
    Nonempty (((familyAtlas L).obj z).fiber.of.obj ≅
      (Scheme.Modules.pullback (X ◁ z.2).left).obj L.1) :=
  ⟨Iso.refl _⟩

/-- The values of a family of degree `d` have degree `d`. -/
theorem hasDegree_familyAtlas {L : (X ⊗ W).left.LineBundle} {d : ℤ} (hL : HasFibreDegree L.1 d)
    (z : (schemePrestack W).obj) :
    HasFibreDegree (X := X) (S := (algSpec k).obj (op ((familyAtlas L).obj z).base))
      ((familyAtlas L).obj z).fiber.of.obj d :=
  (hL.pullback z.2).of_iso (familyAtlas_bundle L z).some.symm

variable (x : 𝟙_ (Over (Spec k)) ⟶ X)

/-- The value at `x` of a point is trivial if its bundle is trivial along `x`. -/
theorem isTrivialised_evaluationAt_iff (b : (picardPrestack X).obj) :
    IsTrivialised ((evaluationAt x).obj b) ↔
      Nonempty ((Scheme.Modules.pullback
        (sectionAlong x ((algSpec k).obj (op b.base))).left).obj b.fiber.of.obj ≅
          SheafOfModules.unit _) := by
  cases b
  exact Iff.rfl

/-- A family trivial along `x` has trivial values along `x`. -/
theorem isTrivialised_familyAtlas {L : (X ⊗ W).left.LineBundle}
    (e : (Scheme.Modules.pullback (sectionAlong x W).left).obj L.1 ≅ SheafOfModules.unit _)
    (z : (schemePrestack W).obj) :
    IsTrivialised ((evaluationAt x).obj ((familyAtlas L).obj z)) := by
  refine (isTrivialised_evaluationAt_iff x _).2 ⟨(Scheme.Modules.pullback _).mapIso
    (familyAtlas_bundle L z).some ≪≫ (Scheme.Modules.pullbackComp _ _).app _ ≪≫
      (Scheme.Modules.pullbackCongr (sectionAlong_naturality x z.2)).app _ ≪≫
        ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
          (Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _⟩

end Family

section Universal

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {d : ℤ}
  {W : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor x d).RepresentableBy W)

/-- A universal bundle trivial along `x`. -/
structure IsUniversal (L : (X ⊗ W).left.LineBundle) : Prop where
  /-- Its class is the universal one. -/
  classOf_eq : AlgebraicGeometry.classOf x (surjective_app_snd_left x) L = (r.homEquiv (𝟙 W)).1
  /-- It is trivial along `x`. -/
  trivial_along : Nonempty ((Scheme.Modules.pullback (sectionAlong x W).left).obj L.1 ≅
    SheafOfModules.unit _)
  /-- It has degree `d` on the fibres. -/
  hasFibreDegree : HasFibreDegree L.1 d

/-- A universal bundle trivial along `x` exists. -/
theorem exists_isUniversal : ∃ L : (X ⊗ W).left.LineBundle, IsUniversal r L := by
  obtain ⟨L, hL, he⟩ := exists_lineBundle_classOf_eq x (surjective_app_snd_left x)
    (r.homEquiv (𝟙 W)).1 ⟨_, (Scheme.LineBundle.trivial W.left).2⟩
  exact ⟨L, hL, he, (exists_hasFibreDegree_classOf_iff x (surjective_app_snd_left x) L d).1
    (hL.symm ▸ (r.homEquiv (𝟙 W)).2)⟩

/-- A point of degree `d` of the Picard stack as one of the stack of that degree. -/
abbrev degreeStackPoint (b : (picardPrestack X).obj) (hb : HasDegree d b) :
    (picardDegreeStack X d).obj ⟨op ((algSpec (CommRingCat.of k)).obj (op b.base))⟩ :=
  ⟨b.fiber, hb⟩

variable {r}

/-- The point of the class of the value at a point is the point. -/
theorem IsUniversal.classPoint_value {L : (X ⊗ W).left.LineBundle} (hL : IsUniversal r L)
    (z : (schemePrestack W).obj) :
    degreeClassPoint x (surjective_app_snd_left x) r _
        (degreeStackPoint ((familyAtlas L).obj z) (hasDegree_familyAtlas hL.hasFibreDegree z)) =
      z.2 := by
  let c : (picardDegreeStack X d).obj ⟨op W⟩ := ⟨⟨⟨L.1, L.2⟩⟩, hL.hasFibreDegree⟩
  have h : degreeClassPoint x (surjective_app_snd_left x) r (op W) c = 𝟙 W :=
    (congrArg r.homEquiv.symm (Subtype.ext hL.classOf_eq)).trans
      (r.homEquiv.symm_apply_apply _)
  refine Eq.trans ?_ ((degreeClassPoint_map x (surjective_app_snd_left x) r
    (Quiver.Hom.op z.2) c).trans ((congrArg _ h).trans (Category.comp_id z.2)))
  rfl

/-- **A point of degree `d` trivial along `x` receives an isomorphism from a point of `W`.** -/
theorem IsUniversal.exists_hom {L : (X ⊗ W).left.LineBundle} (hL : IsUniversal r L)
    (b : (picardPrestack X).obj) (hb : HasDegree d b)
    (ht : IsTrivialised ((evaluationAt x).obj b)) :
    ∃ (p : (algSpec (CommRingCat.of k)).obj (op b.base) ⟶ W)
      (m : (familyAtlas L).obj ⟨b.base, p⟩ ⟶ b), m.base = 𝟙 b.base := by
  let hS := surjective_app_snd_left x
  let p := degreeClassPoint x hS r _ (degreeStackPoint b hb)
  let z : (schemePrestack W).obj := ⟨b.base, p⟩
  let a := (familyAtlas L).obj z
  have hc : AlgebraicGeometry.classOf x hS a.fiber.of = AlgebraicGeometry.classOf x hS b.fiber.of :=
    congrArg Subtype.val (r.homEquiv.symm.injective (hL.classPoint_value z))
  obtain ⟨e₁⟩ := (isTrivialised_evaluationAt_iff x a).1
    (isTrivialised_familyAtlas x hL.trivial_along.some z)
  obtain ⟨e₂⟩ := (isTrivialised_evaluationAt_iff x b).1 ht
  obtain ⟨e, -⟩ := exists_iso_map_eq x hS a.fiber.of.2 b.fiber.of.2
    ((classOf_eq_classOf_iff x hS a.fiber.of b.fiber.of).1 hc) (e₁ ≪≫ e₂.symm)
  let t : a.fiber ⟶ b.fiber := ⟨ObjectProperty.isoMk _ e⟩
  exact ⟨p, (Pseudofunctor.Grothendieck.fibreInclusion (picardPoints X) b.base).map t, rfl⟩

/-- **Points with a morphism between their values are matched by the map of algebras.** -/
theorem IsUniversal.eq_of_hom {L : (X ⊗ W).left.LineBundle} (hL : IsUniversal r L)
    {z w : (schemePrestack W).obj} (m : (familyAtlas L).obj z ⟶ (familyAtlas L).obj w) :
    (algSpec (CommRingCat.of k)).map m.base.op ≫ z.2 = w.2 := by
  let hS := surjective_app_snd_left x
  let a := degreeStackPoint ((familyAtlas L).obj z) (hasDegree_familyAtlas hL.hasFibreDegree z)
  let b := degreeStackPoint ((familyAtlas L).obj w) (hasDegree_familyAtlas hL.hasFibreDegree w)
  let f := ((algSpec (CommRingCat.of k)).map m.base.op).op
  let t : ((picardDegreeStack X d).map f.toLoc).toFunctor.obj a ⟶ b :=
    ObjectProperty.homMk m.fiber
  have h := (degreeClassPoint_eq_of_hom x hS r _ t).trans (hL.classPoint_value w)
  rw [degreeClassPoint_map, hL.classPoint_value z] at h
  exact h

end Universal

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
