import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ExteriorExact
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationPushforward
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.SlicePushforward
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelObjects
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelProjectionFormula
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Proofs.SchemeStackFunctors
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Proofs.FreeResolution

/-!
# Pushforward of sheaves along an affine morphism, on stacks

Let sheaves on the stacks of a family of schemes be their derived categories, compatibly with
pullback.  Pushforward along the stack map of an affine morphism is then conservative, as derived
direct image is.  Between perfect Artin stacks it also preserves small colimits, so every sheaf on
the source is a colimit of pullbacks.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10 and 4.7.

## Main results

* `DerivedGeometry.Prestack.exists_rightAdjoint_schemes`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

section Schemes

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)] {S : Scheme.{u}}
  {E : SSet.{u + 1}} {q : E ⟶ Scheme.operatorBase (Scheme.quasicompactSeparated S)}
  {L : nerve (Scheme.KFlatTuple (Scheme.quasicompactSeparated S)) ⟶ E}

/-- Over equivalences `u` compatible with pullback, a right adjoint of derived pullback goes to any
right adjoint of pullback on stacks. -/
theorem exists_rightAdjoint_schemes (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over S ⥤ Prestack k)
    (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated S) L q)
    {X Y : (Scheme.quasicompactSeparated S).FullSubcategory} (f : Y ⟶ X)
    {uX : (Scheme.familyValue q X : SSet.{u + 1}) ⟶ (QCoh (F.obj X.obj) : SSet.{u + 1})}
    {uY : (Scheme.familyValue q Y : SSet.{u + 1}) ⟶ (QCoh (F.obj Y.obj) : SSet.{u + 1})}
    (hX : InfinityCat.IsEquivalence uX) (hY : InfinityCat.IsEquivalence uY)
    {F₁ : (⟨_, h.quasicategory_derivedQCoh X⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨_, h.quasicategory_derivedQCoh Y⟩}
    (hp : AreNaturallyEquivalent (F₁.hom ≫ uY) (uX ≫ underlyingPullback (F.map f.hom)))
    {G : underlyingQCat (qcohMonoidal hM (F.obj Y.obj)) ⟶
      underlyingQCat (qcohMonoidal hM (F.obj X.obj))}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback (F.map f.hom))) G) :
    ∃ R, Nonempty (InfinityCat.Adjunction F₁ R) ∧
      AreNaturallyEquivalent (R.hom ≫ uX) (uY ≫ G.hom) := by
  have := fun Z : Prestack k => (underlyingQCat (qcohMonoidal hM Z)).property
  exact exists_rightAdjoint_square
    (C := ⟨(Scheme.familyValue q X : SSet.{u + 1}), _⟩)
    (D := ⟨(Scheme.familyValue q Y : SSet.{u + 1}), _⟩)
    F₁ adj (ΦC := ObjectProperty.homMk uX) (ΦD := ObjectProperty.homMk uY) hX hY hp

end Schemes

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
