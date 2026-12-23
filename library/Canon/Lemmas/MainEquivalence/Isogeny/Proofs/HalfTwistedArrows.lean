import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals
import Canon.Lemmas.MainEquivalence.Isogeny.RestrictedFunctors
import Canon.Lemmas.SatakeTheory.Existence.Values.NegatedPart

/-!
# Universal arrows of half-twisted crystals

A map of half-twisted crystals that is universal to pullback along a morphism of prestacks with an
isomorphism of lines is universal among all crystals on the gerbes of square roots, because every
crystal there is the sum of a half-twisted one and one on which the involution is trivial.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalArrowTo_ofHalfTwisted`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (hoPull)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k} {L : StackLine X}

/-- **Universal arrows of half-twisted crystals** are universal among all crystals. -/
theorem isUniversalArrowTo_ofHalfTwisted (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    {M : StackLine Y} (e : StackLine.Iso M (L.pullback F))
    {A : StableHomotopy (isStableCategory_halfTwisted M)}
    {N : StableHomotopy (isStableCategory_halfTwisted L)} {v : A ⟶ (pullHalfTwisted F e).obj N}
    (hv : (pullHalfTwisted F e).IsUniversalArrowTo v) :
    (hoPull (ClassicalPrestack.deRhamMap (squareRootGerbeMap F e))).IsUniversalArrowTo
      ((ofHalfTwisted M).map v ≫ (eqToIso (pullHalfTwisted_comp_ofHalfTwisted F e)).hom.app N) := by
  have hX := isStableCategory_qcoh (squareRootGerbe L).deRham
  have hY := isStableCategory_qcoh (squareRootGerbe M).deRham
  have := hX.quasicategory
  have := hY.quasicategory
  let : Preadditive (SSet.hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham :
    SSet.{u + 1})) := inferInstanceAs (Preadditive (StableHomotopy hX))
  let : Preadditive (SSet.hoFunctor.obj (Prestack.QCoh (squareRootGerbe M).deRham :
    SSet.{u + 1})) := inferInstanceAs (Preadditive (StableHomotopy hY))
  have : IsIdempotentComplete (StableHomotopy hX) :=
    InfinityCat.isIdempotentComplete_of_stable.{u, u + 1} hX (Prestack.isCocomplete_qcoh _)
  let s := crystalAction (squareRootGerbe M) (gerbeCentre M)
  let t := crystalAction (squareRootGerbe L) (gerbeCentre L)
  have ht (B : StableHomotopy hX) : t.app B ≫ t.app B = 𝟙 B := involutionClass_comp_self L B.as.as
  have hj (B : StableHomotopy (isStableCategory_halfTwisted L)) :
      t.app ((ofHalfTwisted L).obj B) = -𝟙 _ :=
    (mem_halfTwisted_iff_eq_neg L ((ofHalfTwisted L).obj B)).1 B.as.as.2
  refine isUniversalArrowTo_of_negated (C := StableHomotopy hY) (D := StableHomotopy hX)
    (eqToIso (pullHalfTwisted_comp_ofHalfTwisted F e)) (Prestack.isIso_id_add_id _) (s := s.app)
    (fun f => s.naturality f)
    (fun B => (mem_halfTwisted_iff_eq_neg M ((ofHalfTwisted M).obj B)).1 B.as.as.2) (t := t.app) ht
    (LanglandsTheory.sheafPullback_map_hoCentre_app (squareRootGerbeMap F e) (gerbeCentre M)
      (gerbeCentre L) (squareRootGerbeMap_negHom F e)) (fun {B Z} f => ?_) (fun Z => ?_) hv
  · exact (t.naturality f).trans ((congrArg (· ≫ f) (hj B)).trans
      ((Preadditive.neg_comp _ f).trans (congrArg _ (Category.id_comp f))))
  · obtain ⟨G, i, r, -, hG, h⟩ := exists_negatedPart (C := StableHomotopy hX)
      (t := t.app) (fun f => t.naturality f) ht (Prestack.isIso_id_add_id _) Z
    exact ⟨SSet.hoObj ⟨G.as.as, (mem_halfTwisted_iff_eq_neg L G).2 hG⟩, i, r, h⟩

end SatakeTheory.MainEquivalence

end
