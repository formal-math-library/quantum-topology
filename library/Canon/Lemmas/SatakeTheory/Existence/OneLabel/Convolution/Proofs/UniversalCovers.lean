import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClassCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.UniversalLifts

/-!
# Universal arrows of crystals on covers of loci

Crystals supported in a locus of a prestack that finitely many equations cut out have the maps of
their pullbacks to a cover of the locus.  Hence universal arrows out of supported crystals pass from
one prestack to another when the loci have a common cover.

## Main definitions and results

* `SatakeTheory.IsLocusCover`: covers of cut-out loci.
* `SatakeTheory.exists_isUniversalArrowTo_of_covers`: universal arrows.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open LanglandsTheory.Kashiwara (CutOut)

namespace SatakeTheory

open OneLabel

variable {k : Type u} [Field k] [CharZero k]

/-- **A cover of a cut-out locus**, with given complement, by a prestack with the same maps. -/
structure IsLocusCover {S P : ClassicalPrestack k} (Φ : S.toBasedCategory ⥤ᵇ P.toBasedCategory)
    (O : Set P.obj) : Prop where
  exists_coversLocus : ∃ Z, CutOut P Z O ∧ CoversLocus Φ Z
  bijective_map (a b : S.obj) : Function.Bijective (Φ.map : (a ⟶ b) → _)

namespace IsLocusCover

variable {S P : ClassicalPrestack k} {Φ : S.toBasedCategory ⥤ᵇ P.toBasedCategory} {O : Set P.obj}
  (hΦ : IsLocusCover Φ O)

include hΦ

/-- Maps out of supported crystals are seen on the cover. -/
theorem bijective_crystalPullback_map {M : Crystals P} (hM : ZeroOver O M) (N : Crystals P) :
    Function.Bijective ((crystalPullback Φ).map : (M ⟶ N) → _) := by
  obtain ⟨Z, hZ, h⟩ := hΦ.exists_coversLocus
  exact h.bijective_hoPullback_map (fun a b _ => hΦ.bijective_map a b) hZ
    (mem_zeroCrystals_iff.2 hM)

/-- Every crystal on the cover comes from a supported one. -/
theorem exists_crystalPullback_iso (K : Crystals S) :
    ∃ M : Crystals P, ZeroOver O M ∧ Nonempty ((crystalPullback Φ).obj M ≅ K) := by
  obtain ⟨Z, hZ, h⟩ := hΦ.exists_coversLocus
  obtain ⟨M, hM, e⟩ := h.exists_hoPullback_iso (fun a b _ => hΦ.bijective_map a b) hZ K
  exact ⟨M, mem_zeroCrystals_iff.1 hM, e⟩

end IsLocusCover

variable {S S' P P' Q Q' : ClassicalPrestack k} {t : S'.toBasedCategory ⥤ᵇ S.toBasedCategory}
  {f : P'.toBasedCategory ⥤ᵇ P.toBasedCategory} {g : Q'.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  {p : S.toBasedCategory ⥤ᵇ P.toBasedCategory} {p' : S'.toBasedCategory ⥤ᵇ P'.toBasedCategory}
  {q : S.toBasedCategory ⥤ᵇ Q.toBasedCategory} {q' : S'.toBasedCategory ⥤ᵇ Q'.toBasedCategory}
  {O : Set P.obj} {O' : Set P'.obj} {U : Set Q.obj} {U' : Set Q'.obj}

/-- **Universal arrows of supported crystals are seen on covers of the loci.** -/
theorem exists_isUniversalArrowTo_of_covers (hf : p'.comp f = t.comp p) (hg : q'.comp g = t.comp q)
    (hp : IsLocusCover p O) (hp' : IsLocusCover p' O') (hq : IsLocusCover q U)
    (hq' : IsLocusCover q' U') {M : Crystals P'} {N : Crystals P} {M₀ : Crystals Q'}
    {N₀ : Crystals Q} (hM : ZeroOver O' M) (hN : ZeroOver O N) (hM₀ : ZeroOver U' M₀)
    (hN₀ : ZeroOver U N₀)
    (i : Nonempty ((crystalPullback p').obj M ≅ (crystalPullback q').obj M₀))
    (j : Nonempty ((crystalPullback p).obj N ≅ (crystalPullback q).obj N₀))
    {η₀ : M₀ ⟶ (crystalPullback g).obj N₀} (hη₀ : (crystalPullback g).IsUniversalArrowTo η₀) :
    ∃ η : M ⟶ (crystalPullback f).obj N, (crystalPullback f).IsUniversalArrowTo η := by
  have hf' : crystalPullback f ⋙ crystalPullback p' = crystalPullback p ⋙ crystalPullback t := by
    rw [← crystalPullback_comp, ← crystalPullback_comp, hf]
  have hg' : crystalPullback g ⋙ crystalPullback q' = crystalPullback q ⋙ crystalPullback t := by
    rw [← crystalPullback_comp, ← crystalPullback_comp, hg]
  exact exists_isUniversalArrowTo_of_squares (eqToIso hg') hη₀
    (fun W => hq'.bijective_crystalPullback_map hM₀ _)
    (fun W => hq.bijective_crystalPullback_map hN₀ W)
    (fun W => (hq.exists_crystalPullback_iso W).imp fun _ h => h.2) (eqToIso hf')
    (fun W => hp'.bijective_crystalPullback_map hM _)
    (fun W => hp.bijective_crystalPullback_map hN W) i.some j.some

end SatakeTheory

end
