import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SimplicialAlgebra.ConstantAlgebras
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.TorsorFamilies

/-!
# The points of the stack of local systems over fields

A map from the bundles with connection over fields to the stack of local systems, over animated
algebras, that is a weak equivalence on the fibre over every field is, after the passage to
constant simplicial algebras, an equivalence over the category of fields onto the points over
fields.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands

namespace SatakeTheory.RankOne.LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- The bundles with connection over fields. -/
abbrev fieldBundles (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    ObjectProperty (LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k)))) :=
  fun A => IsField A.toBunPoint.algebra

/-- The algebras that are fields. -/
abbrev fieldAlgebras (k : Type u) [Field k] : ObjectProperty (CommAlgCat.{u} k) :=
  fun K => IsField K

/-- The field under a bundle with connection over a field. -/
abbrev toField (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    (fieldBundles X H).FullSubcategory ⥤ (fieldAlgebras k).FullSubcategory :=
  (fieldAlgebras k).lift ((fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) fun A => A.2

/-- Bundles with connection over fields are cofibred in groupoids over fields. -/
theorem leftFibrations_toField : SSet.leftFibrations (nerveMap (toField X H)) := by
  refine leftFibrations_nerveMap_of_existsUnique _ (fun a S f => ?_) fun {a b} φ c g w h => ?_
  · let f' : a.1.toBunPoint.algebra ⟶ S.obj := f.hom
    obtain ⟨C, m, hm⟩ := a.1.exists_lift f'
    have hC : C.toBunPoint.algebra = S.obj :=
      IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) f' m
    let b : (fieldBundles X H).FullSubcategory := ⟨C, by
      change IsField C.toBunPoint.algebra
      rw [hC]
      exact S.2⟩
    let φ : a ⟶ b := ObjectProperty.homMk m
    have hb : (toField X H).obj b = S := ObjectProperty.FullSubcategory.ext hC
    refine ⟨b, φ, IsHomLift.of_fac' _ _ _ rfl hb (ObjectProperty.hom_ext _ ?_)⟩
    refine (IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) f' m).trans ?_
    simp [ObjectProperty.eqToHom_hom]
    rfl
  · obtain ⟨χ, ⟨hχ, hc⟩, huniq⟩ :=
      LocalSystemPoint.existsUnique_factor φ.hom g.hom w.hom
        (congrArg (·.hom) h)
    refine ⟨ObjectProperty.homMk χ, ⟨ObjectProperty.hom_ext _ hχ, ObjectProperty.hom_ext _ hc⟩,
      fun χ' h' => ObjectProperty.hom_ext _ (huniq χ'.hom ⟨?_, ?_⟩)⟩
    · exact congrArg (·.hom) h'.1
    · exact congrArg (·.hom) h'.2

/-- Passing from the bundles over a field to those of its fibre. -/
theorem exists_fibreEquivalence (R : (fieldAlgebras k).FullSubcategory) :
    ∃ Φ : (toField X H).Fiber R ⥤ ((fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).Fiber R.obj,
      Φ.IsEquivalence ∧ Φ ⋙ Functor.Fiber.fiberInclusion = Functor.Fiber.fiberInclusion := by
  have h : Functor.Fiber.fiberInclusion ⋙ (fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) =
        (Functor.const ((toField X H).Fiber R)).obj R.obj :=
    congrArg (fun F => F ⋙ (fieldAlgebras k).ι)
      (Functor.Fiber.fiberInclusion_comp_eq_const (p := toField X H) (S := R))
  let Φ := Functor.Fiber.inducedFunctor h
  have : Φ.EssSurj := ⟨fun A => by
    let a : (toField X H).Fiber R := ⟨A.1, ObjectProperty.FullSubcategory.ext A.2⟩
    exact ⟨a, ⟨eqToIso (Subtype.ext rfl)⟩⟩⟩
  have : Φ.Faithful := ⟨fun {a b} f g e => Functor.Fiber.hom_ext
    (congrArg (fun z : Φ.obj a ⟶ Φ.obj b => Functor.Fiber.fiberInclusion.map z) e)⟩
  have : Φ.Full := ⟨fun {a b} f => by
    let φ : a.1 ⟶ b.1 := f.1
    have := f.2
    have hφ : (toField X H).IsHomLift (𝟙 R) φ := IsHomLift.of_fac' _ _ _ a.2 b.2
      (ObjectProperty.hom_ext _ (by
        refine (IsHomLift.fac' ((fieldBundles X H).ι ⋙ LocalSystemPoint.toAlgebra X
          ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) (𝟙 R.obj) f.1).trans ?_
        simp [ObjectProperty.eqToHom_hom]
        rfl))
    exact ⟨⟨φ, hφ⟩, Subtype.ext rfl⟩⟩
  exact ⟨Φ, { }, rfl⟩

end SatakeTheory.RankOne.LanglandsStatement

end
