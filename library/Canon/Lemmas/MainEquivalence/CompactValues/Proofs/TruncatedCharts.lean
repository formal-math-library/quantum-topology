import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SmoothOperators
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.Charts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.BunHomology

/-!
# Truncations of compact half-twisted crystals

On a smooth chart of the stack of bundles the operators are noetherian, and finitely generated
modules over them are compact.  So a compact half-twisted crystal and all its truncations from below
restrict to compact crystals there.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_chartRestriction`: compact half-twisted crystals.
* `SatakeTheory.MainEquivalence.factorsFiniteSums_chartRestriction_truncGE`: their truncations.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Triangulated ClassicalLanglands DerivedGeometry
  LanglandsStatement
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (isCocomplete_qcoh)
open DerivedGeometry.ClassicalPrestack (pointSpec)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

section Chart

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)]

/-- A crystal is compact on a smooth chart if its modules there are zero or those of a crystal that
is compact there. -/
theorem factorsFiniteSums_of_chartModule
    {F T : StableHomotopy (Prestack.isStableCategory_qcoh X.deRham)}
    (hF : factorsFiniteSums.{u} _ ((chartRestriction w).obj F))
    (h : ∀ n : ℤ, IsZero ((chartModule w).obj (T⟦n⟧)) ∨
      Nonempty ((chartModule w).obj (F⟦n⟧) ≅ (chartModule w).obj (T⟦n⟧))) :
    factorsFiniteSums.{u} _ ((chartRestriction w).obj T) := by
  have : HasCoproducts.{u} (StableHomotopy (Prestack.isStableCategory_qcoh
      (schemeDeRham (pointSpec w)))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  let E := (toComplex w).asEquivalence
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : E.symm.inverse.Additive := Functor.additive_of_preserves_binary_products (toComplex w)
  have h₀ : factorsFiniteSums.{u} _ ((chartComplex w).obj F) :=
    factorsFiniteSums_obj E.toAdjunction hF
  have h₁ : factorsFiniteSums.{u} _ ((chartComplex w).obj T) :=
    factorsFiniteSums_of_homology h₀ fun n => by
      obtain ⟨e⟩ := nonempty_chartModule_shift_iso w T n
      obtain ⟨e'⟩ := nonempty_chartModule_shift_iso w F n
      exact (h n).imp (fun h => h.of_iso e.symm) fun ⟨i⟩ => ⟨e'.symm ≪≫ i ≪≫ e⟩
  exact (factorsFiniteSums.{u} _).prop_of_iso (E.unitIso.app _).symm
    (factorsFiniteSums_obj E.symm.toAdjunction h₁)

end Chart

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hG : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  (w : Chart (squareRootGerbe L)) {K : StableHomotopy (isStableCategory_halfTwisted L)}
  (hK : factorsFiniteSums.{u} _ K)

include hG hK

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- **A compact half-twisted crystal** restricts to a compact crystal on every smooth chart. -/
theorem factorsFiniteSums_chartRestriction :
    factorsFiniteSums.{u} _ ((chartRestriction w.1).obj ((ofHalfTwisted L).obj K)) := by
  obtain ⟨Λ, t, h, ht⟩ := Vanishing.exists_coordinateAtlas hG L
  have := w.2.1
  refine (Vanishing.factorsFiniteSums_iff_isCardinalCompact (isCocomplete_qcoh _) _).2
    (Vanishing.isCardinalCompact_pointRestriction _ t w.1 (fun i => ?_) (fun x _ p => ?_)
      (isCardinalCompact_of_halfTwisted ((Vanishing.factorsFiniteSums_iff_isCardinalCompact
        (isCocomplete_halfTwisted L) K).1 hK)))
  · have := (h i).2.1
    obtain ⟨c, n, m, hu, hm, -⟩ := exists_smooth_coproduct_squareRootGerbe_bunStack L w.2.2 (t i)
    exact ⟨c, m, n, hm, fun f g => by simpa only [and_comm] using hu g f⟩
  · obtain ⟨b, m, hm, hp, l, hl⟩ := ht x p
    exact ⟨l, b, m, hl, hm, hp⟩

/-- **The truncations of a compact half-twisted crystal** from below restrict to compact crystals on
every smooth chart. -/
theorem factorsFiniteSums_chartRestriction_truncGE
    {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (ht : IsReadOn t fun w => ofHalfTwisted L ⋙ chartHomology w) (b : ℤ) :
    factorsFiniteSums.{u} _
      ((chartRestriction w.1).obj ((ofHalfTwisted L).obj ((t.truncGE b).obj K))) := by
  have := w.2.1
  let J := ofHalfTwisted L
  refine factorsFiniteSums_of_chartModule w.1 (factorsFiniteSums_chartRestriction hG w hK)
    fun n => ?_
  let c (F : StableHomotopy (isStableCategory_halfTwisted L)) :
      (chartModule w.1).obj (J.obj (F⟦n⟧)) ≅ (chartModule w.1).obj ((J.obj F)⟦n⟧) :=
    (chartModule w.1).mapIso ((J.commShiftIso n).app F)
  rcases lt_or_ge n b with hn | hn
  · have hz := (ht.ge_iff b _).1 (t.isGE_truncGE_obj K _ _ le_rfl).ge w n hn
    exact .inl (((isZero_chartHomology_iff w.1 w.2.2 _).1 hz).of_iso (c _).symm)
  · let f := (chartModule w.1).map (J.map (((t.truncGEπ b).app K)⟦n⟧' ))
    have : IsIso ((forget₂ _ AddCommGrpCat).map f) := ht.isIso_map_truncGEπ K hn w
    have : IsIso f := isIso_of_reflects_iso f (forget₂ _ AddCommGrpCat)
    exact .inr ⟨(c K).symm ≪≫ asIso f ≪≫ c _⟩

end SatakeTheory.MainEquivalence
