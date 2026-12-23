import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursFibration
import Canon.Lemmas.SatakeTheory.ChangedSheaf.Section

/-!
# Equivalent sections are equivalent objects of families on correspondences

An object of a family on correspondences over a tuple is a section over the points of the parts of
the tuple.  Sections that are naturally equivalent over the base give equivalent objects.

## Main results

* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_of_sections`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {E S K : SSet.{w}} [Quasicategory S] {q : E ⟶ S} [InnerFibration q] {v : K ⟶ S}

/-- Sections with naturally equivalent values are equivalent. -/
theorem areNaturallyEquivalent_const_of_sectionValues {s s' : (sectionsOver q v : SSet.{w}) _⦋0⦌}
    (h : AreNaturallyEquivalentOver q (sectionValues s) (sectionValues s')) :
    AreNaturallyEquivalent (SSet.const s : Δ[0] ⟶ _) (SSet.const s') := by
  have : Quasicategory (Δ[0] : SSet.{w}) := HomInitial.quasicategory_point.{w}
  let pt : (Δ[0] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g : K ⊗ (Δ[0] : SSet.{w}) ⟶ S := fst _ _ ≫ v
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g) pt
  have key : ∀ s : (sectionsOver q v : SSet.{w}) _⦋0⦌,
      K ◁ (SSet.const s : (Δ[0] : SSet.{w}) ⟶ _) ≫ familyOver q v = fst _ _ ≫ sectionValues s := by
    intro s
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
    refine congrArg (· ≫ familyOver q v) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [whiskerLeft_snd, lift_snd, SSet.comp_const]
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_left (fst K (Δ[0] : SSet.{w})) h
  rw [← key, ← key, ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left]
    at h'
  have he := areNaturallyEquivalentOver_of_familyOf
    (f := (SSet.const s : (Δ[0] : SSet.{w}) ⟶ _) ≫ (sectionsAt q g pt).ι)
    (f' := (SSet.const s' : (Δ[0] : SSet.{w}) ⟶ _) ≫ (sectionsAt q g pt).ι)
    (by simp only [Category.assoc, fibre_ι_comp, SSet.comp_const]) h'
  have hc := he.areNaturallyEquivalent.comp_right (inv (sectionsAt q g pt).ι)
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using hc

end

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (InfinityCat.Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  [Quasicategory (B ⊗ NFin.{w})] [InnerFibration p]
  [InnerFibration (correspondenceFamily.proj ω β p)] {σ : ComposableArrows O 0}

/-- **Naturally equivalent sections over a tuple are equivalent objects** of the family. -/
theorem areNaturallyEquivalentOver_of_sections {s s' : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s) (hs' : IsCorrespondenceSection ω β p σ s')
    (h : AreNaturallyEquivalentOver p s s') :
    AreNaturallyEquivalentOver (correspondenceFamily.proj ω β p)
      (SSet.const (⟨σ, s, hs⟩ : (correspondenceFamily ω β p) _⦋0⦌) : Δ[0] ⟶ _)
      (SSet.const ⟨σ, s', hs'⟩) := by
  obtain ⟨σ₀, rfl⟩ : ∃ σ₀ : ComposableArrows O 0, constantChain σ₀ 0 = σ :=
    ⟨σ, ComposableArrows.ext₀ rfl⟩
  have hval : ∀ {s : partPoints ω (constantChain σ₀ 0) ⟶ E}
      (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s),
      ∃ v : (vertexSections ω β p σ₀) _⦋0⦌, sectionValues v = s ∧
        (SSet.const v ≫ toFibre ω β p σ₀) ≫ (fibre (correspondenceFamily.proj ω β p) σ₀).ι =
          (SSet.const (⟨constantChain σ₀ 0, s, hs⟩ : (correspondenceFamily ω β p) _⦋0⦌) :
            Δ[0] ⟶ _) := fun {s} hs => by
    obtain ⟨v, hv⟩ := exists_toFibre_eq (sectionSimplex hs)
    have hv' := congrArg Subtype.val hv
    refine ⟨v, (toFibre_app_vertex v).symm.trans
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 hv').2)), ?_⟩
    rw [SSet.const_comp, hv]
    exact SSet.const_comp _ _
  obtain ⟨v, rfl, hv⟩ := hval hs
  obtain ⟨v', rfl, hv'⟩ := hval hs'
  rw [← hv, ← hv']
  exact ((areNaturallyEquivalent_const_of_sectionValues h).comp_right _).comp_fibre_ι

end SatakeTheory.MainEquivalence
