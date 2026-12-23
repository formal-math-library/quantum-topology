import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.LanglandsTheory.Tori.CorrespondenceHomotopy
import Canon.Lemmas.LanglandsSpectral.CF.SectionsPullback
import Canon.Lemmas.SatakeTheory.GivenTransport.PullbackHomotopy

/-!
# Sections along homotopic maps of spaces

Pullbacks of sections along homotopic maps are naturally equivalent.  So are two ways to give
sheaves on the spaces over operations in the fibre over a tuple with one position, when the spaces
over its identity map to homotopic points.

## Main results

* `MainEquivalence.areNaturallyEquivalentOver_sectionsPullback`
* `MainEquivalence.areNaturallyEquivalent_sectionsToFibre`
-/

noncomputable section

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet Limits
  InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

variable {B E K K' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B}
  {f₀ f₁ : K ⟶ K'} (r : K ⊗ (Δ[1] : SSet.{w}) ⟶ K') (hr : r ≫ a' = fst _ _ ≫ a)
  (h₀ : ι₀ ≫ r = f₀) (h₁ : ι₁ ≫ r = f₁) (hf₀ : f₀ ≫ a' = a) (hf₁ : f₁ ≫ a' = a)

include hr h₀ h₁ in
/-- Pullbacks of sections along homotopic maps are naturally equivalent over the pointed sets. -/
theorem areNaturallyEquivalentOver_sectionsPullback [Quasicategory B] (hp : InnerFibration p) :
    AreNaturallyEquivalentOver (coCartesianSectionsProj p (a ▷ NFin.{w}))
      (sectionsPullback p f₀ hf₀) (sectionsPullback p f₁ hf₁) := by
  obtain ⟨α, α₀, α₁, hα, hi⟩ := SatakeTheory.exists_pullbackHomotopy r hr h₀ h₁ hf₀ hf₁ hp
  have := quasicategory_tensor_NFin B
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have := innerFibration_familiesProj (g := a ▷ NFin.{w}) hp
  refine areNaturallyEquivalentOver_of_transformation α α₀ α₁ ?_ fun y => ?_
  · rw [hα, sectionsPullback_proj]
  · have : Quasicategory E := quasicategory_of_innerFibration p
    have := quasicategory_coCartesianSections_of_innerFibration p (a ▷ NFin.{w})
    exact isInvertibleEdge_of_edge_eq (f := MapEdge.component α α₀ α₁ y) rfl
      ((isInvertibleEdge_iff_isIso_class _).2 (hi y))

/-- The values of a pullback of sections in a fibre. -/
theorem fibreMap_sectionsPullback_ι (f : K ⟶ K') (hf : f ≫ a' = a) :
    fibreMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) (NFin.pt 1) ≫
        (underlying (coCartesianSectionsProj p (a ▷ NFin.{w}))).ι ≫
          (coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _ =
      (underlying (coCartesianSectionsProj p (a' ▷ NFin.{w}))).ι ≫
        (coCartesianSections p (a' ▷ NFin.{w})).ι ≫ fst _ _ ≫ (MonoidalClosed.pre f).app E := by
  have h₁ := Straightening.fibreMap_ι (sectionsPullback p f hf) (sectionsPullback_proj p f hf)
    (NFin.pt 1)
  have h₂ := sectionsPullback_ι p f hf
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc (sectionsPullback p f hf), h₂,
    Category.assoc, whiskerRight_fst]

section Fibre

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {X : O} {s : Fin (π.obj X).card}
  (hs : ∀ t, t = s) {W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} (g : W' ⟶ W) (hω : g ≫ ω = ω')
  (hβ : g ≫ β = β')

variable (X s) in
/-- The map of the points over the identity of a tuple. -/
def identityPointsMap : pullback (SSet.const (nerveEquiv.symm (Operation.identity X s)) :
      Δ[0] ⟶ nerve (Operation π)) ω' ⟶
    pullback (SSet.const (nerveEquiv.symm (Operation.identity X s)) :
      Δ[0] ⟶ nerve (Operation π)) ω :=
  pullback.map _ ω' _ ω (𝟙 _) g (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, hω])

/-- **Sections in the fibre over a tuple, pulled back**, are sections along the composite map. -/
theorem ofSections_comp_pullback (j : pullback (SSet.const (nerveEquiv.symm
      (Operation.identity X s)) : Δ[0] ⟶ nerve (Operation π)) ω ⟶ K')
    (hj : j ≫ a' = pullback.snd _ _ ≫ β) {f : pullback (SSet.const (nerveEquiv.symm
      (Operation.identity X s)) : Δ[0] ⟶ nerve (Operation π)) ω' ⟶ K'}
    (h : identityPointsMap X s g hω ≫ j = f) (hf : f ≫ a' = pullback.snd _ _ ≫ β') :
    correspondenceFamily.ofSections hs ω β p a' j hj ≫ correspondenceFamily.pullback p g hω hβ =
      fibreMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) _ ≫
        correspondenceFamily.ofSections hs ω' β' p (pullback.snd _ _ ≫ β') (𝟙 _)
          (Category.id_comp _) :=
  ofSections_pullback (ρ := f) hs p g hω hβ
    (fibreMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) _)
    (fibreMap_sectionsPullback_ι f hf) j hj (𝟙 _)
    (Category.id_comp _) (h.trans (Category.id_comp _).symm)

include hω in
/-- The same in the fibre. -/
theorem sectionsToFibre_comp_pullback (j : pullback (SSet.const (nerveEquiv.symm
      (Operation.identity X s)) : Δ[0] ⟶ nerve (Operation π)) ω ⟶ K')
    (hj : j ≫ a' = pullback.snd _ _ ≫ β) {f : pullback (SSet.const (nerveEquiv.symm
      (Operation.identity X s)) : Δ[0] ⟶ nerve (Operation π)) ω' ⟶ K'}
    (h : identityPointsMap X s g hω ≫ j = f) (hf : f ≫ a' = pullback.snd _ _ ≫ β') :
    correspondenceFamily.sectionsToFibre hs ω β p a' j hj ≫
        fibreMap (correspondenceFamily.pullback p g hω hβ)
          (correspondenceFamily.pullback_proj p g hω hβ) _ =
      fibreMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) _ ≫
        correspondenceFamily.sectionsToFibre hs ω' β' p (pullback.snd _ _ ≫ β') (𝟙 _)
          (Category.id_comp _) :=
  (cancel_mono (fibre (correspondenceFamily.proj ω' β' p) _).ι).1
    (ofSections_comp_pullback hs g hω hβ j hj h hf)

/-- Sections in the fibre along a map of spaces are those along the identity, pulled back. -/
theorem sectionsToFibre_eq (j : pullback (SSet.const (nerveEquiv.symm
      (Operation.identity X s)) : Δ[0] ⟶ nerve (Operation π)) ω ⟶ K')
    (hj : j ≫ a' = pullback.snd _ _ ≫ β) :
    correspondenceFamily.sectionsToFibre hs ω β p a' j hj =
      fibreMap (sectionsPullback p j hj) (sectionsPullback_proj p j hj) _ ≫
        correspondenceFamily.sectionsToFibre hs ω β p (pullback.snd _ _ ≫ β) (𝟙 _)
          (Category.id_comp _) := by
  refine (cancel_mono (fibre (correspondenceFamily.proj ω β p) _).ι).1 ?_
  have h := ofSections_comp_pullback (p := p) hs (𝟙 W) (Category.id_comp ω) (Category.id_comp β) j
    hj (f := j) ((congrArg (· ≫ j) pullback.map_id).trans (Category.id_comp _)) hj
  rw [LanglandsTheory.correspondencePullback_id] at h
  exact (Category.comp_id _).symm.trans h

variable {K₁ : SSet.{w}} {a₁ : K₁ ⟶ B} {ρ : K₁ ⟶ K'} (hρ : ρ ≫ a' = a₁)
  {j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X s)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K'} (hj : j ≫ a' = pullback.snd _ _ ≫ β)
  {j' : pullback (SSet.const (nerveEquiv.symm (Operation.identity X s)) :
    Δ[0] ⟶ nerve (Operation π)) ω' ⟶ K₁} (hj' : j' ≫ a₁ = pullback.snd _ _ ≫ β')
  (R : pullback (SSet.const (nerveEquiv.symm (Operation.identity X s)) :
    Δ[0] ⟶ nerve (Operation π)) ω' ⊗ (Δ[1] : SSet.{w}) ⟶ K')
  (hR : R ≫ a' = fst _ _ ≫ pullback.snd _ _ ≫ β')
  (hR₀ : ι₀ ≫ R = j' ≫ ρ) (hR₁ : ι₁ ≫ R = identityPointsMap X s g hω ≫ j)

include hR hR₀ hR₁ in
/-- **Sections in the fibre over a tuple along homotopic maps of spaces.** -/
theorem areNaturallyEquivalent_sectionsToFibre [Quasicategory B] (hp : InnerFibration p) :
    AreNaturallyEquivalent (fibreMap (sectionsPullback p ρ hρ) (sectionsPullback_proj p ρ hρ) _ ≫
        correspondenceFamily.sectionsToFibre hs ω' β' p a₁ j' hj')
      (correspondenceFamily.sectionsToFibre hs ω β p a' j hj ≫
        fibreMap (correspondenceFamily.pullback p g hω hβ)
          (correspondenceFamily.pullback_proj p g hω hβ) _) := by
  have hf₀ : (j' ≫ ρ) ≫ a' = pullback.snd _ _ ≫ β' := by
    rw [← hR₀, Category.assoc, hR, SSet.ι₀_fst_assoc]
  have hf₁ : (identityPointsMap X s g hω ≫ j) ≫ a' = pullback.snd _ _ ≫ β' := by
    rw [← hR₁, Category.assoc, hR, SSet.ι₁_fst_assoc]
  have h := (areNaturallyEquivalentOver_sectionsPullback R hR hR₀ hR₁ hf₀ hf₁ hp).fibreMap
    (hF := sectionsPullback_proj p _ hf₀) (hG := sectionsPullback_proj p _ hf₁) (NFin.pt 1)
  rw [sectionsToFibre_comp_pullback hs g hω hβ j hj rfl hf₁, sectionsToFibre_eq hs j' hj',
    ← Category.assoc]
  have e : fibreMap (sectionsPullback p ρ hρ) (sectionsPullback_proj p ρ hρ) (NFin.pt 1) ≫
      fibreMap (sectionsPullback p j' hj') (sectionsPullback_proj p j' hj') (NFin.pt 1) =
        fibreMap (sectionsPullback p (j' ≫ ρ) hf₀) (sectionsPullback_proj p (j' ≫ ρ) hf₀)
          (NFin.pt 1) := by
    rw [← cancel_mono (fibre _ (NFin.pt 1)).ι, Category.assoc, Straightening.fibreMap_ι,
      Straightening.fibreMap_ι, Straightening.fibreMap_ι_assoc, sectionsPullback_comp]
  rw [e]
  exact h.comp_right _

end Fibre

end MainEquivalence
