import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedSquares
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.RestrictedArrows

/-!
# Universal arrows over an embedded part of the base

Let `b : W → V` be a morphism of prestacks in groupoids along which crystals have images, and let
`E` be an embedded part of its base change `P` along a morphism `Y → V`.  Over an embedded part of
`Y` an arrow universal to pullback along `b` restricts to one universal to pullback along `E → Y`,
if its source vanishes at the points over fields of `P` that lie over this part and off `E`.

## Main results

* `MainEquivalence.exists_embeddedArrow`: restricted universal arrows.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence
  SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst fiberProductSnd)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {E P V W U Y Y' : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {c : P.toBasedCategory ⥤ᵇ W.toBasedCategory} {p : P.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
  {y : Y'.toBasedCategory ⥤ᵇ V.toBasedCategory} {θ : c.comp b ⟶ p.comp y}
  {f : E.toBasedCategory ⥤ᵇ Y.toBasedCategory} {q : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
  {t : U.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- **Universal arrows restrict** to an embedded part of a base change, over an embedded part of the
base where their source vanishes off it. -/
theorem exists_embeddedArrow (hθ : IsPointEquivalence (pairLift c p θ))
    (hb : Prestack.IsUniversallyLeftAdjointable (deRhamMap b)) (hΦ : IsEmbeddedPart Φ)
    (hq : IsPointEquivalence q) (ε : Φ.comp p ⟶ f.comp q) (hP : IsSeenAtFields P)
    (ht : IsEmbeddedPart t) :
    ∃ e : colourPullback (deRhamMap b) ⋙
          colourPullback (deRhamMap ((fiberProductFst f t).comp (Φ.comp c))) ≅
        colourPullback (deRhamMap ((t.comp q).comp y)) ⋙
          colourPullback (deRhamMap (fiberProductSnd f t)),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap b)).obj N),
        (colourPullback (deRhamMap b)).IsUniversalArrowTo u →
        (∀ a ∈ pointsOff Φ, IsField (P.p.obj a) → ∀ z, (p.obj a ≅ q.obj (t.obj z)) →
          VanishesAt (toSkeleton M) (c.obj a)) →
            (colourPullback (deRhamMap (fiberProductSnd f t))).IsUniversalArrowTo
              ((colourPullback (deRhamMap ((fiberProductFst f t).comp (Φ.comp c)))).map u ≫
                e.hom.app N) := by
  have h₁ : IsEmbeddedPart (fiberProductFst p (t.comp q)) :=
    (ht.comp (isEmbeddedPart_of_isPointEquivalence hq)).of_square
      (isPointEquivalence_pairLift_whiskerRight p (t.comp q) (q := BasedFunctor.id _)
        fun _ _ => Function.bijective_id)
  obtain ⟨e, he⟩ := (hΦ.baseChange ε t hq.1).exists_restrictedArrow (hP.of_bijective_map h₁.1 h₁.2)
    (isPointEquivalence_pairOverMap (t.comp q) hθ) hb
  exact ⟨e, fun u hu hM => he u hu fun x hx hx' =>
    hM x.fst (fst_mem_pointsOff hq.1 hx) hx' x.snd x.iso⟩

end MainEquivalence

end
