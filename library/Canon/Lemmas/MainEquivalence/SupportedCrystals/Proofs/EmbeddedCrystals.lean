import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.DetectedUniversal
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.DiagonalPoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FieldDetection
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints

/-!
# Maps out of crystals without values off an embedding

Let a morphism of prestacks in groupoids be fully faithful on points over reduced algebras, and let
it be universally left adjointable.  Maps out of a crystal that vanishes at the points that do not
lift along the morphism are the maps of its pullback.

## Main results

* `MainEquivalence.IsSeenAtFields.isZero_of_pointsOff`: detection of zero crystals.
* `MainEquivalence.bijective_hoPullback_map_of_pointsOff`: maps of pullbacks.
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsStatement LanglandsTheory
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap restrictPointsι)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Kashiwara (zeroCrystals)
open SatakeTheory (HoCrystals)
open SatakeTheory.OneLabel (crystalPullback homologyVanishes_crystalPullback_iff mem_zeroCrystals_iff
  zeroOver_reached)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- Points under points that do not lift do not lift. -/
theorem mem_pointsOff_of_hom {a b : P.obj} (f : a ⟶ b) (ha : a ∈ pointsOff Φ) :
    b ∈ pointsOff Φ :=
  fun c hc => ⟨fun g => (ha c hc).false (f ≫ g)⟩

variable [CharZero k]

/-- A crystal is zero if its pullback along a morphism is, and it vanishes at the points that do not
lift along it. -/
theorem IsSeenAtFields.isZero_of_pointsOff (hP : IsSeenAtFields P) {C : HoCrystals P}
    (hC : IsZero ((crystalPullback Φ).obj C)) (hC' : C.as.as ∈ zeroCrystals P (pointsOff Φ)) :
    IsZero C := by
  refine hP C fun a ha => ?_
  by_cases h : a ∈ pointsOff Φ
  · exact ⟨a, ha, ⟨𝟙 a⟩, mem_zeroCrystals_iff.2 fun y ⟨f⟩ =>
      mem_zeroCrystals_iff.1 hC' y (mem_pointsOff_of_hom f h)⟩
  · simp only [pointsOff, Set.mem_ofPred_eq, not_forall, not_isEmpty_iff] at h
    obtain ⟨b, hb, f⟩ := h
    exact ⟨Φ.obj b, (Φ.w_obj b).symm ▸ hb, f, mem_zeroCrystals_iff.2 fun y hy =>
      zeroOver_reached hC y ⟨b, hy⟩⟩

/-- **Maps out of a crystal without values off an embedding** are the maps of its pullback. -/
theorem bijective_hoPullback_map_of_pointsOff
    (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))
    (hΦ : IsUniversallyLeftAdjointable (deRhamMap Φ)) (hP : IsSeenAtFields P)
    {M N : HoCrystals P} (hM : M.as.as ∈ zeroCrystals P (pointsOff Φ)) :
    Function.Bijective ((hoPullback Φ).map : (M ⟶ N) → _) := by
  let ι := restrictPointsι P (fun a => a ∈ pointsOff Φ) mem_pointsOff_of_hom
  have hι : IsZero ((crystalPullback ι).obj M) :=
    (isZero_iff_forall_homologyVanishes _).2 fun y n =>
      (homologyVanishes_crystalPullback_iff ι M y n).2 (mem_zeroCrystals_iff.1 hM _ (by
        rw [classicalPointAt_dgPointsMap]
        exact (classicalPointAt y).2) n)
  have h := SatakeTheory.isUniversalArrowTo_id_of_detects hΦ (isPointwiseEquivalence_diagonal hff)
    (F := M) (fun C hC hC' => hP.isZero_of_pointsOff hC (mem_zeroCrystals_iff.2 fun y hy =>
      zeroOver_reached (hC' _ hι) y ⟨⟨_, hy⟩, ⟨𝟙 _⟩⟩)) N
  have e : ((hoPullback Φ).map : (M ⟶ N) → _) = fun φ => 𝟙 _ ≫ (hoPullback Φ).map φ :=
    funext fun φ => (Category.id_comp ((hoPullback Φ).map φ)).symm
  exact e ▸ h

end MainEquivalence

end
