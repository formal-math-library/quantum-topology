import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedCrystals
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedExtension

/-!
# Crystals that vanish at fields off an embedding

Let a morphism of prestacks in groupoids be an embedding on reduced points.  A crystal vanishes at
the points that do not lift along it as soon as it does so at the points over fields, after
extensions.

## Main definitions

* `MainEquivalence.IsZeroAtFields O M`: the crystal vanishes at extensions of the points of `O` over
  fields.

## Main results

* `MainEquivalence.mem_zeroCrystals_pointsOff_of_fields`
-/

universe u

open CategoryTheory Limits Simplicial SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap restrictPointsι)
open LanglandsTheory.Kashiwara (zeroCrystals)
open SatakeTheory (HoCrystals)
open SatakeTheory.OneLabel (crystalPullback homologyVanishes_crystalPullback_iff mem_zeroCrystals_iff
  zeroOver_reached)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}

/-- A crystal **vanishes at the points of a set over fields** if each of them has an extension over
a field under which it vanishes. -/
def IsZeroAtFields (O : Set P.obj) (M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ a ∈ O, IsField (P.p.obj a) → ∃ b, IsField (P.p.obj b) ∧ Nonempty (a ⟶ b) ∧
    M ∈ zeroCrystals P {c | Nonempty (b ⟶ c)}

variable {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- A crystal is zero if its pullback along a morphism is, and it vanishes where another crystal
does that vanishes at the points over fields that do not lift. -/
theorem IsSeenAtFields.isZero_of_isZeroAtFields (hP : IsSeenAtFields P) {N C : HoCrystals P}
    (hN : IsZeroAtFields (pointsOff Φ) N.as.as) (hC : IsZero ((crystalPullback Φ).obj C))
    (hC' : ∀ ⦃U : Prestack k⦄ (o : U ⟶ P.deRham), IsZero ((sheafPullback o).obj N) →
      IsZero ((sheafPullback o).obj C)) : IsZero C := by
  refine hP C fun a ha => ?_
  by_cases h : a ∈ pointsOff Φ
  · obtain ⟨b, hb, f, hb'⟩ := hN a h ha
    let ι := restrictPointsι P (fun c => Nonempty (b ⟶ c)) fun g ⟨i⟩ => ⟨i ≫ g⟩
    have hι : IsZero ((crystalPullback ι).obj N) :=
      (isZero_iff_forall_homologyVanishes _).2 fun y n =>
        (homologyVanishes_crystalPullback_iff ι N y n).2 (mem_zeroCrystals_iff.1 hb' _ (by
          rw [classicalPointAt_dgPointsMap]
          exact (classicalPointAt y).2) n)
    exact ⟨b, hb, f, mem_zeroCrystals_iff.2 fun y hy =>
      zeroOver_reached (hC' _ hι) y ⟨⟨_, hy⟩, ⟨𝟙 _⟩⟩⟩
  · simp only [pointsOff, Set.mem_ofPred_eq, not_forall, not_isEmpty_iff] at h
    obtain ⟨b, hb, f⟩ := h
    exact ⟨Φ.obj b, (Φ.w_obj b).symm ▸ hb, f, mem_zeroCrystals_iff.2 fun y hy =>
      zeroOver_reached hC y ⟨b, hy⟩⟩

/-- **Points over fields are enough** for crystals off an embedding. -/
theorem mem_zeroCrystals_pointsOff_of_fields
    (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))
    (hΦ : IsUniversallyLeftAdjointable (deRhamMap Φ)) (hP : IsSeenAtFields P)
    {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hM : IsZeroAtFields (pointsOff Φ) M) :
    M ∈ zeroCrystals P (pointsOff Φ) :=
  mem_zeroCrystals_pointsOff_of_isUniversalArrowTo (N := hoObj M) hΦ
    (SatakeTheory.isUniversalArrowTo_id_of_detects hΦ (isPointwiseEquivalence_diagonal hff)
      fun _ => hP.isZero_of_isZeroAtFields hM)

end MainEquivalence

end
