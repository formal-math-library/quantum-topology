import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsorsSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.FamilyTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.TorsorFamilies
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The bundles with connection over an algebra are the sections of their torsors

The bundles with connection over an algebra `R` and the maps over the identity of `R` are the
sections, along the tensor products of `R` with the algebras of the classical points, of the
torsors: maps are determined by and glue from those of the torsors at the classical points, and
every section comes from a bundle.

## Main results

* `DerivedGeometry.TorsorValues.isEquivalence_curried`
* `LanglandsStatement.isEquivalence_curried_connectionTorsors`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands DeRhamCrystal
open scoped TensorProduct

namespace SatakeTheory.RankOne.DerivedGeometry.TorsorValues

open _root_.DerivedGeometry.ClassicalPrestack _root_.InfinityCat

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {K C : Type (u + 1)} [Category.{u} K] [Category.{u} C] {D : K ⥤ CommAlgCat.{u} k}
  {G : K × C ⥤ LocallyTrivialTorsor k H}
  (hG : G ⋙ LocallyTrivialTorsor.forget k H = CategoryTheory.Prod.fst K C ⋙ D)

/-- **A family of sections is an equivalence** if it is fully faithful and essentially surjective
among the functors of torsors over the diagram. -/
theorem isEquivalence_curried
    (hfaith : ∀ {c c' : C} (g g' : c ⟶ c'),
      (∀ z, ((slices G).map g).app z = ((slices G).map g').app z) → g = g')
    (hfull : ∀ {c c' : C} (θ : (slices G).obj c ⟶ (slices G).obj c'),
      (∀ z, (LocallyTrivialTorsor.forget k H).map (θ.app z) =
        eqToHom ((Functor.congr_obj (slices_obj_forget hG c) z).trans
          (Functor.congr_obj (slices_obj_forget hG c') z).symm)) →
      ∃ g, (slices G).map g = θ)
    (hess : ∀ (S : K ⥤ LocallyTrivialTorsor k H) (hS : S ⋙ LocallyTrivialTorsor.forget k H = D),
      ∃ (c : C) (η : (slices G).obj c ≅ S), ∀ z,
        (LocallyTrivialTorsor.forget k H).map (η.hom.app z) =
        eqToHom ((Functor.congr_obj (slices_obj_forget hG c) z).trans
          (Functor.congr_obj hS z).symm)) :
    (curried hG).IsEquivalence where
  faithful := ⟨fun {c c'} g g' h => by
    refine ULift.ext g g' (hfaith _ _ fun z => ?_)
    exact congrArg (fun m => downSmall.{u}.map (m.app.app (upSmall.{u}.obj z))) h⟩
  full := ⟨fun {c c'} h => by
    let θ : (slices G).obj (downSmall.{u}.obj c) ⟶ (slices G).obj (downSmall.{u}.obj c') :=
      { app := fun z => downSmall.{u}.map (h.app.app (upSmall.{u}.obj z))
        naturality := fun z w f =>
          congrArg downSmall.{u}.map (h.app.naturality (upSmall.{u}.map f)) }
    obtain ⟨g, hg⟩ := hfull θ fun z => (congrArg downSmall.{u}.map (h.w (upSmall.{u}.obj z))).trans
      (eqToHom_map _ _)
    refine ⟨upSmall.{u}.map g, SectionCat.Hom.ext (NatTrans.ext (funext fun z => ?_))⟩
    exact congrArg upSmall.{u}.map (congr_app hg (downSmall.{u}.obj z))⟩
  essSurj := ⟨fun s => by
    obtain ⟨c, η, hη⟩ := hess (upSmall.{u} ⋙ s.toFunctor ⋙ downSmall.{u})
      (congrArg (fun T => upSmall.{u} ⋙ T ⋙ downSmall.{u}) s.comp_eq)
    let α := Functor.whiskerLeft downSmall.{u} (Functor.whiskerRight η.hom upSmall.{u})
    let β := Functor.whiskerLeft downSmall.{u} (Functor.whiskerRight η.inv upSmall.{u})
    have hη' : ∀ z, (LocallyTrivialTorsor.forget k H).map (η.inv.app z) =
        eqToHom (((Functor.congr_obj (slices_obj_forget hG c) z).trans (Functor.congr_obj
          (congrArg (fun T => upSmall.{u} ⋙ T ⋙ downSmall.{u}) s.comp_eq) z).symm).symm) :=
      fun z =>
        have h : (LocallyTrivialTorsor.forget k H).mapIso (η.app z) =
            eqToIso ((Functor.congr_obj (slices_obj_forget hG c) z).trans (Functor.congr_obj
              (congrArg (fun T => upSmall.{u} ⋙ T ⋙ downSmall.{u}) s.comp_eq) z).symm) :=
          Iso.ext (hη z)
        congrArg Iso.inv h
    refine ⟨upSmall.{u}.obj c,
      ⟨{ hom := ⟨α, fun z => ?_⟩
         inv := ⟨β, fun z => ?_⟩
         hom_inv_id := SectionCat.Hom.ext (NatTrans.ext (funext fun z =>
           congrArg upSmall.{u}.map (η.hom_inv_id_app (downSmall.{u}.obj z))))
         inv_hom_id := SectionCat.Hom.ext (NatTrans.ext (funext fun z =>
           congrArg upSmall.{u}.map (η.inv_hom_id_app (downSmall.{u}.obj z)))) }⟩⟩
    · exact (congrArg upSmall.{u}.map (hη _)).trans (eqToHom_map _ _)
    · exact (congrArg upSmall.{u}.map (hη' _)).trans (eqToHom_map _ _)⟩

end SatakeTheory.RankOne.DerivedGeometry.TorsorValues

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))))

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- Tensor products with equal algebras, as a map of tensor products. -/
theorem eqToHom_tensor_right {A A' : CommAlgCat.{u} k} (e : A = A') (S : CommAlgCat.{u} k)
    (h : CommAlgCat.of k (A ⊗[k] S) = CommAlgCat.of k (A' ⊗[k] S)) :
    eqToHom h = CommAlgCat.ofHom (Algebra.TensorProduct.map (eqToHom e).hom (AlgHom.id k S)) := by
  subst e
  exact CommAlgCat.hom_ext Algebra.TensorProduct.map_id.symm

/-- The torsors of the bundles of a property. -/
abbrev propertyTorsors :
    P.FullSubcategory × ReductionPoint X ⥤ LocallyTrivialTorsor k H :=
  P.ι.prod (𝟭 (ReductionPoint X)) ⋙ connectionTorsors k H X

/-- The algebras of the bundles of a property. -/
abbrev propertyAlgebras : P.FullSubcategory ⥤ CommAlgCat.{u} k :=
  P.ι ⋙ LocalSystemPoint.toAlgebra X _

/-- They lie over the tensor products. -/
theorem propertyTorsors_forget :
    propertyTorsors P ⋙ LocallyTrivialTorsor.forget k H =
      (propertyAlgebras P).prod (ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k) :=
  rfl

/-- **The bundles over an algebra are the sections of their torsors.** -/
theorem isEquivalence_curried_connectionTorsors (R : CommAlgCat.{u} k)
    (hP : ∀ A, A.toBunPoint.algebra = R → P A) :
    (TorsorValues.curried (torsorsAt_forget (propertyAlgebras P) (ReductionPoint.forget X)
      (propertyTorsors_forget P) R (Functor.Fiber.fiberInclusion (p := propertyAlgebras P) (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const)).IsEquivalence := by
  refine TorsorValues.isEquivalence_curried _ (fun {c c'} g g' h => ?_) (fun {c c'} θ hθ => ?_)
    fun S hS => ?_
  · have hmap : g.1.hom.toBunHom.map = g'.1.hom.toBunHom.map := by
      have e := fun f : c ⟶ c' =>
        have := f.2
        IsHomLift.fac' (propertyAlgebras P) (𝟙 R) f.1
      exact (e g).trans (e g').symm
    refine Functor.Fiber.hom_ext (ObjectProperty.hom_ext _ (connectionTorsors_hom_ext hmap
      fun z => ?_))
    exact congrArg (fun φ => φ.map.toAlgHom) (h z)
  · let A := c.1.obj
    let A' := c'.1.obj
    have eA : A.toBunPoint.algebra = A'.toBunPoint.algebra := c.2.trans c'.2.symm
    have hbase : ∀ z : ReductionPoint X, (θ.app z).base =
        CommAlgCat.ofHom (Algebra.TensorProduct.map (eqToHom eA).hom (AlgHom.id k z.1.obj)) :=
      fun z => (hθ z).trans (eqToHom_tensor_right eA z.1.obj _)
    let φ : ∀ z : ReductionPoint X, HopfAlgebra.AffineTorsor.Hom
        (Algebra.TensorProduct.map (eqToHom eA).hom (AlgHom.id k z.1.obj))
        (pointRestriction A z).torsor (pointRestriction A' z).torsor := fun z =>
      ⟨(θ.app z).map.toAlgHom, (θ.app z).map.isEquivariant, fun b =>
        ((θ.app z).map.map_algebraMap b).trans (congrArg
          (fun ψ : pointValues z A.toBunPoint.algebra ⟶ pointValues z A'.toBunPoint.algebra =>
            algebraMap (pointValues z A'.toBunPoint.algebra) (pointRestriction A' z).torsor.A
              (ψ.hom b)) (hbase z))⟩
    have hφ : IsNaturalFamily (eqToHom eA) φ := fun z z' f =>
      congrArg (fun ψ => ψ.map.toAlgHom) (θ.naturality f)
    obtain ⟨m, hm, hmθ⟩ := hφ.exists_hom
    have hlift : Functor.IsHomLift (propertyAlgebras P) (𝟙 R) (ObjectProperty.homMk (P := P) m :
        c.1 ⟶ c'.1) := by
      refine IsHomLift.of_fac _ _ _ c.2 c'.2 ?_
      change 𝟙 R = eqToHom c.2.symm ≫ m.toBunHom.map ≫ eqToHom c'.2
      exact ((congrArg (fun e => eqToHom c.2.symm ≫ e ≫ eqToHom c'.2) hm).trans
        ((congrArg (eqToHom c.2.symm ≫ ·) (eqToHom_trans eA c'.2)).trans
          ((eqToHom_trans c.2.symm (eA.trans c'.2)).trans (eqToHom_refl R _)))).symm
    refine ⟨⟨ObjectProperty.homMk (P := P) m, hlift⟩, NatTrans.ext (funext fun z => ?_)⟩
    refine LocallyTrivialTorsor.Hom.ext ?_ (hmθ z)
    exact (congrArg (fun e : A.toBunPoint.algebra ⟶ A'.toBunPoint.algebra =>
      CommAlgCat.ofHom (Algebra.TensorProduct.map e.hom (AlgHom.id k z.1.obj))) hm).trans
        (hbase z).symm
  · obtain ⟨A, hA, η, hη⟩ := exists_connectionTorsors_iso R S hS
    exact ⟨Functor.Fiber.mk (p := propertyAlgebras P) (S := R) (a := ⟨A, hP A hA⟩) hA,
      NatIso.ofComponents (fun z => η.app z) (fun f => η.hom.naturality f), fun z => hη z⟩

end SatakeTheory.RankOne.LanglandsStatement

end
