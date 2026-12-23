import Canon.Bridge.Proofs.InfinityCat.Presheaves.PrecomposedEdgeUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UnderObjectsFibre
import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameFunctors
import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.DerivedGeometry.MappingPrestack.PointValues
import Canon.Lemmas.FusionFieldTheory.Powers.HoPullbackFibration
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.UnitalLifts.Invertible

/-!
# Points of the affine line and maps from the ground ring to the unit family

The animated algebra of the semifree algebra `k[x]` is the discrete animated algebra of `k[x]`.
So, when dg algebras model animated algebras, the affine line pulled back to dg algebras and the
maps from `k` to the unit family are left fibrations corepresented by the same dg algebra, and
hence equivalent over dg algebras.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SimplicialCategory SSet InfinityCat
open CategoryTheory.CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace SatakeTheory.RankOne

/-- An equivalence of a quasicategory between objects of a full subcategory is one there. -/
theorem InfinityCat.exists_invStruct_of_edge {X : SSet.{u}} [Quasicategory X] {P : Set (X _⦋0⦌)}
    {x y : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌} {x' y' : X _⦋0⦌} (hx : x.1 = x')
    (hy : y.1 = y')
    (a : Edge x' y') (ha : X.IsInvertibleEdge a.edge) : ∃ e : Edge x y, Nonempty e.InvStruct := by
  subst hx hy
  have := InfinityCat.quasicategory_fullSubcomplex P
  let e : Edge x y := Edge.mk ⟨a.edge, mem_fullSubcomplex_of_edge a
    ((vertex_mem_fullSubcomplex_iff _).1 x.2) ((vertex_mem_fullSubcomplex_iff _).1 y.2)⟩
    (Subtype.ext a.src_eq) (Subtype.ext a.tgt_eq)
  exact ⟨e, ((isInvertibleEdge_iff_edge e).2
    (isInvertibleEdge_restrict (e := e.edge) ha)).nonempty_invStruct⟩

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- Isomorphic functors to Kan complexes give naturally equivalent maps to spaces. -/
theorem areNaturallyEquivalent_spacesOfFunctor {C : Type} [Category.{u} C]
    {F G : Cᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y}
    (e : F ≅ G) : AreNaturallyEquivalent (spacesOfFunctor F) (spacesOfFunctor G) := by
  let D : nerve (ULiftHom.{u + 1}
      (ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y)) ⟶
      SSet.infinityCategoryOfSpaces.{u} :=
    { app := fun d => ↾fun x : ComposableArrows (ULiftHom.{u + 1}
          (ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y)) d.unop.len =>
        CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙ x ⋙ ULiftHom.down)
      naturality := fun d d' g => by
        ext x
        exact CoherentNerve.ofOrderFunctor_comp g.unop.toOrderHom.uliftMap
          (CoherentNerve.down.{u} _ ⋙ x ⋙ ULiftHom.down) }
  exact (CoherentNerve.areNaturallyEquivalent_nerveMap (Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (AsSmall.down (C := Cᵒᵖ)) e) ULiftHom.up)).comp_right D

end SatakeTheory.RankOne.DerivedGeometry

end
