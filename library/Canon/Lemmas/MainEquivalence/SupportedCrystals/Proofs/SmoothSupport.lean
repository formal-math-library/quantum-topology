/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.DetectedUniversal
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.DiagonalPoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SmoothDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing

/-!
# Crystals which are seen on a part of a prestack

Maps out of a crystal are determined by their restrictions to a part of the prestack if the crystal
is zero at all smooth connected families that do not meet this part.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_smoothPoints`: a crystal is zero if it is so at smooth
  connected families.
* `SatakeTheory.MainEquivalence.isUniversalArrowTo_id_of_smoothPoints`: maps out of a crystal with
  support in a part.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable sheafPullback)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (CutOut)
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace CategoryTheory.Functor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D'] {G : D ⥤ C}
  {G' : D' ⥤ C'} {K : C ⥤ C'} {U : D ⥤ D'} [K.IsEquivalence] (e : G ⋙ K ≅ U ⋙ G') {N : D} {N' : D'}
  (i : U.obj N ≅ N')

include e i

/-- Whether maps out of an object are seen by a functor does not change under equivalences. -/
theorem isUniversalArrowTo_id_iff [U.IsEquivalence] :
    G'.IsUniversalArrowTo (𝟙 (G'.obj N')) ↔ G.IsUniversalArrowTo (𝟙 (G.obj N)) := by
  have h : 𝟙 (G'.obj N') = (G'.map i.inv ≫ e.inv.app N) ≫
      (K.map (𝟙 (G.obj N)) ≫ e.hom.app N) ≫ G'.map i.hom := by
    simp [← G'.map_comp]
  rw [h, IsUniversalArrowTo.precomp_iff, IsUniversalArrowTo.postcomp_iff,
    IsUniversalArrowTo.map_equivalence_iff]

/-- Whether a functor takes an object to zero does not change under equivalences. -/
theorem isZero_obj_of_iso (h : IsZero (G'.obj N')) : IsZero (G.obj N) :=
  (h.of_iso (e.app N ≪≫ G'.mapIso i)).of_full_of_faithful_of_isZero K _

end CategoryTheory.Functor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W T : ClassicalPrestack k}

/-- A crystal that is zero along a morphism is zero at the points which it reaches. -/
theorem isZero_pointsTo_of_reached {F : T.toBasedCategory ⥤ᵇ W.toBasedCategory} {C : Crystals W}
    (hC : IsZero ((crystalPullback F).obj C)) {b : W.obj} (hb : Tori.reached F b) :
    IsZero ((crystalPullback (pointsTo b)).obj C) := by
  obtain ⟨t, ⟨m⟩⟩ := hb
  refine (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun y n i => ?_
  refine (homologyVanishes_crystalPullback_iff (pointsTo b) C y n).2 (zeroOver_reached hC _ ?_ n) i
  rw [LanglandsTheory.classicalPointAt_dgPointsMap]
  exact ⟨t, ⟨m ≫ pointLiftHom b _⟩⟩

/-- **A crystal is zero** if it is so at an extension of every smooth connected family. -/
theorem isZero_of_smoothPoints
    (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
      ∃ x : W.obj, Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a)) {C : Crystals W}
    (hC : ∀ a, Algebra.Smooth k (W.p.obj a) → IsDomain (W.p.obj a) →
      ∃ (b : W.obj) (m : a ⟶ b), Nontrivial (W.p.obj b) ∧ Function.Injective (W.p.map m).hom ∧
        IsZero ((crystalPullback (pointsTo b)).obj C)) : IsZero C := by
  have h : CutOut W Set.univ {b | Subsingleton (W.p.obj b)} := fun a _ =>
    ⟨∅, fun b φ _ => ⟨by simp, by
      simp [Ideal.eq_top_iff_one, subsingleton_iff_zero_eq_one, eq_comm]⟩⟩
  have h' : CutOut W {b | Subsingleton (W.p.obj b)} Set.univ := fun a _ =>
    ⟨{1}, fun b φ _ => ⟨by simp [subsingleton_iff_zero_eq_one, eq_comm], by simp⟩⟩
  exact (LanglandsTheory.isZero_iff_forall_homologyVanishes C).2 fun y =>
    zeroOver_of_smoothPoints hW h h' (fun a _ => hC a) y ⟨trivial, trivial⟩

/-- **Maps out of a crystal are seen on a part** of a prestack if the crystal is zero at all smooth
connected families that do not meet the part. -/
theorem isUniversalArrowTo_id_of_smoothPoints
    (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
      ∃ x : W.obj, Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a))
    {F : T.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (hF : ∀ a b, Function.Bijective (F.map : (a ⟶ b) → _))
    (hF' : IsUniversallyLeftAdjointable (deRhamMap F)) {R : sheafColours W.deRham}
    (hR : ∀ a : W.obj, Algebra.Smooth k (W.p.obj a) → IsDomain (W.p.obj a) →
      ∃ (b : W.obj) (m : a ⟶ b), Nontrivial (W.p.obj b) ∧ Function.Injective (W.p.map m).hom ∧
        (Tori.reached F b ∨ IsZero ((colourPullback (deRhamMap (pointsTo b))).obj R))) :
    (colourPullback (deRhamMap F)).IsUniversalArrowTo
      (𝟙 ((colourPullback (deRhamMap F)).obj R)) := by
  have := isEquivalence_underlyingToColours (sheafTensor W.deRham)
  have := isEquivalence_underlyingToColours (sheafTensor T.deRham)
  let i := (underlyingToColours (sheafTensor W.deRham)).objObjPreimageIso R
  refine (Functor.isUniversalArrowTo_id_iff (underlyingToColoursIso
    (isSymmetricMonoidalFunctor_pullback (deRhamMap F))).symm i).2 ?_
  refine isUniversalArrowTo_id_of_detects hF'
    (MainEquivalence.isPointwiseEquivalence_diagonal fun a b _ => hF a b) fun C hC hC' =>
      isZero_of_smoothPoints hW fun a ha hd => ?_
  obtain ⟨b, m, hb, hm, hz⟩ := hR a ha hd
  refine ⟨b, m, hb, hm, hz.elim (isZero_pointsTo_of_reached hC) fun hz => hC' _ ?_⟩
  have := isEquivalence_underlyingToColours (sheafTensor
    (ClassicalPrestack.ofFunctor (coyoneda.obj (op (W.p.obj b)))).deRham)
  exact Functor.isZero_obj_of_iso (underlyingToColoursIso
    (isSymmetricMonoidalFunctor_pullback (deRhamMap (pointsTo b)))).symm i hz

end SatakeTheory.MainEquivalence

end
