import Canon.Lemmas.FurtherTheory.ProductTensor.TwoFactors
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColourTransport

/-!
# Colimits over colours beside a module

Where colours and transport along an operation identify a fibre of a family with a product, a map of
families that keeps colours and transport preserves small colimits on this fibre if it does so over
the target of the operation.

## Main results

* `SatakeTheory.preservesSmallColimits_fst`, `SatakeTheory.preservesSmallColimits_snd`: the projections
  of a product preserve all small colimits.
* `SatakeTheory.preservesSmallColimits_fibreMap_of_pairs`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  LanglandsTheory

namespace SatakeTheory

variable {K C D : SSet.{u}}

/-- The first component of a colimit cocone in a product is a colimit cocone. -/
theorem isColimitCocone_comp_fst {a : K ⊗ Δ[1] ⟶ C ⊗ D} {z : (C ⊗ D : SSet.{u}) _⦋0⦌}
    (h : IsColimitCocone a z) : IsColimitCocone (a ≫ fst C D) z.1 := by
  obtain ⟨hz, h⟩ := h
  have h₁ : ι₁ ≫ a ≫ fst C D = SSet.const z.1 := by
    rw [reassoc_of% hz]
    rfl
  refine ⟨h₁, fun n σ hσ => ?_⟩
  obtain ⟨G, v, g₀, g₁, rfl⟩ := altSlice.exists_lift_eq σ
  have e₀ : ι₀ ≫ lift G ((fst K _ ▷ Δ[1]) ≫ a ≫ snd C D) = fst K _ ≫ ι₀ ≫ a := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, g₀]
      simp only [Category.assoc]
    · rw [Category.assoc, lift_snd, ι₀_comp_assoc]
      simp only [Category.assoc]
  have e₁ : ι₁ ≫ lift G ((fst K _ ▷ Δ[1]) ≫ a ≫ snd C D) =
      snd K _ ≫ lift v (SSet.const z.2) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, g₁, Category.assoc, lift_fst]
    · rw [Category.assoc, lift_snd, ι₁_comp_assoc, reassoc_of% hz, Category.assoc, lift_snd]
      rfl
  have e₂ : (altSlice.lift _ _ e₀ e₁).app _ (boundaryVertex n 0) =
      altSlice.coconeVertex a z hz :=
    altSlice.obj_ext
      (CartesianMonoidalCategory.hom_ext _ _
        (congrArg (fun t : (altSlice (ι₀ ≫ a ≫ fst C D)) _⦋0⦌ => t.1.1) hσ) rfl)
      (CartesianMonoidalCategory.hom_ext _ _
        (congrArg (fun t : (altSlice (ι₀ ≫ a ≫ fst C D)) _⦋0⦌ => t.1.2) hσ) rfl)
  obtain ⟨τ, hτ⟩ := h n (altSlice.lift _ _ e₀ e₁) e₂
  refine ⟨τ ≫ altSlice.postcomp (fst C D) (Category.assoc _ _ _), ?_⟩
  rw [reassoc_of% hτ, altSlice.lift_postcomp]
  congr 1

variable [Quasicategory C] [Quasicategory D]

/-- The first projection of a product preserves small colimits. -/
theorem preservesSmallColimits_fst : SSet.PreservesSmallColimits.{w} (fst C D) := by
  have := quasicategory_tensorObj C D
  exact (preservesSmallColimits_iff _).2 fun K _ a z h => isColimitCocone_comp_fst h

/-- The second projection of a product preserves small colimits. -/
theorem preservesSmallColimits_snd : SSet.PreservesSmallColimits.{w} (snd C D) := by
  have := quasicategory_tensorObj C D
  have := quasicategory_tensorObj D C
  have : IsIso (lift (snd C D) (fst C D)) := ⟨lift (snd D C) (fst D C), by simp, by simp⟩
  have h := PresentableObj.preservesSmallColimits_comp.{w}
    (IsEquivalence.preservesSmallColimits.{w} (isEquivalence_of_isIso (lift (snd C D) (fst C D))))
    (preservesSmallColimits_fst.{w} (C := D) (D := C))
  rwa [lift_fst] at h

section Pairs

variable {E₁ E₂ R S T : SSet.{u}} {q₁ : E₁ ⟶ S} {q₂ : E₂ ⟶ S} {r : R ⟶ T} {π : S ⟶ T}
  {c₁ : E₁ ⟶ R} {c₂ : E₂ ⟶ R} (hc₁ : c₁ ≫ r = q₁ ≫ π) (hc₂ : c₂ ≫ r = q₂ ≫ π)

include hc₁ hc₂ in
/-- A map over the base that keeps colours up to equivalence keeps those of a fibre. -/
theorem areNaturallyEquivalent_fibreMap_colourMap {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (h : AreNaturallyEquivalentOver r (Φ ≫ c₂) c₁) (s : S _⦋0⦌) :
    AreNaturallyEquivalent (fibreMap Φ hΦ s ≫ colourMap hc₂ s) (colourMap hc₁ s) := by
  let j : (fibre q₁ s : SSet.{u}) ⟶ fibre (q₁ ≫ π) (π.app _ s) :=
    Subcomplex.lift (fibre q₁ s).ι (range_le_fibre _ _ _ (by
      rw [← Category.assoc, fibre_ι_comp, const_comp]))
  have hj : j ≫ (fibre (q₁ ≫ π) (π.app _ s)).ι = (fibre q₁ s).ι := Subcomplex.lift_ι _ _
  have h' := (h.fibreMap (hF := by rw [Category.assoc, hc₂, reassoc_of% hΦ]) (hG := hc₁)
    (π.app _ s)).comp_left j
  have e₁ : j ≫ fibreMap c₁ hc₁ (π.app _ s) = colourMap hc₁ s := by
    rw [← cancel_mono (fibre r _).ι, Category.assoc, Straightening.fibreMap_ι, reassoc_of% hj,
      colourMap_ι]
  have e₂ : j ≫ fibreMap (Φ ≫ c₂) (by rw [Category.assoc, hc₂, reassoc_of% hΦ]) (π.app _ s) =
      fibreMap Φ hΦ s ≫ colourMap hc₂ s := by
    rw [← cancel_mono (fibre r _).ι, Category.assoc, Straightening.fibreMap_ι, reassoc_of% hj,
      Category.assoc, colourMap_ι, Straightening.fibreMap_ι_assoc]
  rwa [e₁, e₂] at h'

/-- **Colimits over colours beside a module.** -/
theorem preservesSmallColimits_fibreMap_of_pairs [InnerFibration q₁] [InnerFibration r]
    (hq₂ : IsCoCartesianFibration q₂) {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (hcc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (hcol : AreNaturallyEquivalentOver r (Φ ≫ c₂) c₁) {s t : S _⦋0⦌} {f : Edge s t}
    (h₁ : ∃ F : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t, IsAssociatedFunctor q₁ f F ∧
      InfinityCat.IsEquivalence (lift (colourMap hc₁ s) F))
    (h₂ : ∃ F : (fibre q₂ s : SSet.{u}) ⟶ fibre q₂ t, IsAssociatedFunctor q₂ f F ∧
      InfinityCat.IsEquivalence (lift (colourMap hc₂ s) F))
    (ht : SSet.PreservesSmallColimits.{w} (fibreMap Φ hΦ t)) :
    SSet.PreservesSmallColimits.{w} (fibreMap Φ hΦ s) := by
  have := hq₂.1
  have := quasicategory_fibre q₁ s
  have := quasicategory_fibre q₁ t
  have := quasicategory_fibre q₂ s
  have := quasicategory_fibre q₂ t
  have := quasicategory_fibre r (π.app _ s)
  have := quasicategory_tensorObj (fibre r (π.app _ s) : SSet.{u}) (fibre q₁ t)
  obtain ⟨F₁, hF₁, e₁⟩ := h₁
  obtain ⟨F₂, hF₂, e₂⟩ := h₂
  have he := IsEquivalence.preservesSmallColimits.{w} e₁
  have hc := PresentableObj.preservesSmallColimits_comp he (preservesSmallColimits_fst.{w})
  have hv := PresentableObj.preservesSmallColimits_comp he (preservesSmallColimits_snd.{w})
  rw [lift_fst] at hc
  rw [lift_snd] at hv
  exact FurtherTheory.preservesSmallColimits_of_lift e₂
    ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (areNaturallyEquivalent_fibreMap_colourMap hc₁ hc₂ hΦ hcol s)).2 hc)
    ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (hF₁.areNaturallyEquivalent_comp_fibreMap hq₂ Φ hΦ hcc hF₂)).1
        (PresentableObj.preservesSmallColimits_comp hv ht))

end Pairs

end SatakeTheory
