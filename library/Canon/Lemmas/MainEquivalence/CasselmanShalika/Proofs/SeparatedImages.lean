import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointDegrees
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SeparatedPieces
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Colimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps

/-!
# Cohomology of crystals on finitely many separated pieces

Let finitely many pieces of a prestack enter a chain of closed sets one after the other.  The
cohomology of a crystal that vanishes off these pieces is built from that of its parts.

## Main results

* `SatakeTheory.MainEquivalence.isFilteredBy_pointDegrees`: this statement.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated DerivedGeometry LanglandsTheory LanglandsSpectral
  InfinityCat.Operators SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh IsUniversallyLeftAdjointable)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- Restrictions of crystals as sheaves. -/
theorem nonempty_iso_of_crystalRestriction {E : ClassicalPrestack k}
    (g : E.toBasedCategory ⥤ᵇ X.toBasedCategory)
    {M M' : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (e : (crystalRestriction g).obj M' ≅ (crystalRestriction g).obj M) :
    Nonempty ((colourPullback (deRhamMap g)).obj ((toSheafColours X.deRham).obj M') ≅
      (colourPullback (deRhamMap g)).obj ((toSheafColours X.deRham).obj M)) := by
  let s := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap g))
  exact ⟨(s.app M').symm ≪≫ (toSheafColours E.deRham).mapIso e ≪≫ s.app M⟩

attribute [local instance] smooth_base pointShifts

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hX : IsUniversallyLeftAdjointable (deRhamMap X.toFinal))

include hX in
/-- **The cohomology of a crystal** is a homological functor. -/
theorem exists_isHomological_cohomology :
    ∃ (G : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
        ModuleCat.{u} (differentialOperators k k)) (_ : G.ShiftSequence ℤ), G.IsHomological ∧
      ∀ {M₀ M} (_ : (toSheafColours X.deRham).obj M₀ ≅ M) {V}
        {u : M ⟶ (colourPullback (deRhamMap X.toFinal)).obj V},
        (colourPullback (deRhamMap X.toFinal)).IsUniversalArrowTo u →
          pointDegrees V = degrees G M₀ := by
  obtain ⟨L, hL, η, hη⟩ := exists_directImage hX
  let F := StableHomotopy.map (isStableCategory_qcoh X.deRham)
    (isStableCategory_qcoh (ClassicalPrestack.base k).deRham) L
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (ClassicalPrestack.base k).deRham) hL
  have : (pointModule (k := k)).IsHomological :=
    CoarseFunctor.Joint.isHomological_chartModule (X := ClassicalPrestack.base k)
      (CommAlgCat.of k k)
  refine ⟨F ⋙ pointModule, Functor.ShiftSequence.tautological _ ℤ, inferInstance,
    fun {M₀ M} i {V u} hu => ?_⟩
  obtain ⟨e⟩ := CoarseFunctor.nonempty_iso_of_isUniversalArrowTo i (hη M₀) hu
  refine (pointDegrees_congr e.symm).trans ((pointDegrees_obj (F.obj M₀)).trans (Set.ext fun n =>
    not_congr (Iso.isZero_iff ((pointModule (k := k)).mapIso ?_))))
  exact ((F.commShiftIso n).app M₀).symm

variable {J : Type*} {E : J → ClassicalPrestack k}
  (g : ∀ j, (E j).toBasedCategory ⥤ᵇ X.toBasedCategory) (o : J → ℤ) {Z : ℤ → Set X.obj}
  (hZ : ∀ n, CutOut X (Z n) (avoiding X (Z n)))
  (hZ' : ∀ n {a b : X.obj}, (a ⟶ b) → a ∈ Z n → b ∈ Z n)

include hX hZ hZ' in
/-- **Filtration of the cohomology.** -/
theorem isFilteredBy_pointDegrees (N : Finset J) (ho : Set.InjOn o N)
    (hg : ∀ j ∈ N, ∀ P ∈ reached (g j), Nontrivial (X.p.obj P) → ∀ n, P ∈ Z n ↔ o j ≤ n)
    {M : sheafColours X.deRham} (hM : zeroColours (avoiding X (⋃ j ∈ N, reached (g j))) M)
    {D : J → Set ℤ}
    (hD : ∀ j ∈ N, ∀ M', zeroColours (avoiding X (reached (g j))) M' →
      Nonempty ((colourPullback (deRhamMap (g j))).obj M' ≅
        (colourPullback (deRhamMap (g j))).obj M) →
      ∃ V, pointDegrees V = D j ∧ ∃ u : M' ⟶ (colourPullback (deRhamMap X.toFinal)).obj V,
        (colourPullback (deRhamMap X.toFinal)).IsUniversalArrowTo u)
    (hD' : ∀ j ∉ N, D j = ∅) {V : sheafColours (ClassicalPrestack.base k).deRham}
    {u : M ⟶ (colourPullback (deRhamMap X.toFinal)).obj V}
    (hu : (colourPullback (deRhamMap X.toFinal)).IsUniversalArrowTo u) :
    IsFilteredBy (pointDegrees V) D := by
  obtain ⟨G, _, _, hG⟩ := exists_isHomological_cohomology hX
  have : (toSheafColours X.deRham).IsEquivalence := isEquivalence_underlyingToColours _
  let i := (toSheafColours X.deRham).objObjPreimageIso M
  rw [hG i hu]
  refine isFilteredBy_of_separated g o hZ hZ' G N ho hg (zeroOver_of_zeroColours i hM)
    (fun j hj M' hM' ⟨e⟩ => ?_) hD'
  obtain ⟨r⟩ := nonempty_iso_of_crystalRestriction (g j) e
  obtain ⟨V', hV', u', hu'⟩ := hD j hj ((toSheafColours X.deRham).obj M') ⟨M', hM', ⟨Iso.refl _⟩⟩
    ⟨r ≪≫ (colourPullback (deRhamMap (g j))).mapIso i⟩
  rw [← hV', hG (Iso.refl _) hu']

end SatakeTheory.MainEquivalence

end
