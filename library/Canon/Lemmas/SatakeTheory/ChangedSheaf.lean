import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursFibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.SatakeTheory.ChangedSheaf.EquivalentModule
import Canon.Lemmas.SatakeTheory.ChangedSheaf.Section

/-!
# Changing an object of a family on correspondences at one point

In a set of objects closed under equivalences, such as that of the half-twisted sheaves, an object
over a tuple can be changed at one point of the spaces over the tuple.  For sheaves of modules it
can always be changed to a different one, so restriction to a set of points without this one forgets
something.

## Main results

* `LanglandsTheory.IsClosedUnderEquivalences.exists_changed`
* `LanglandsTheory.IsClosedUnderEquivalences.exists_ne`
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat InfinityCat.MarkedPair
open LanglandsSpectral (constantChain vertexSections toFamily sectionSimplex)

noncomputable section

namespace LanglandsTheory

section Change

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (InfinityCat.Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {P : Set ((correspondenceFamily ω β p) _⦋0⦌)} {σ : ComposableArrows O 0}

/-- **An object can be changed at one point** along an equivalence of its value there, and kept on a
set of points without that one. -/
theorem IsClosedUnderEquivalences.exists_changed (hP : IsClosedUnderEquivalences P)
    [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p) {s : partPoints ω σ ⟶ E}
    {hs : IsCorrespondenceSection ω β p σ s}
    (h : (⟨σ, s, hs⟩ : (correspondenceFamily ω β p) _⦋0⦌) ∈ P)
    {A : (partPoints ω σ).Subcomplex} {v : (partPoints ω σ) _⦋0⦌} (hv : v ∉ A.obj (op ⦋0⦌))
    {e : E _⦋1⦌} (he : IsCoCartesianEdge p e)
    (hb : p.app _ e = (B ⊗ NFin.{w} : SSet.{w}).σ 0 (p.app _ (s.app _ v)))
    (h₀ : E.δ 1 e = s.app _ v) :
    ∃ (t : partPoints ω σ ⟶ E) (ht : IsCorrespondenceSection ω β p σ t),
      (⟨σ, t, ht⟩ : (correspondenceFamily ω β p) _⦋0⦌) ∈ P ∧ A.ι ≫ t = A.ι ≫ s ∧
        t.app _ v = E.δ 0 e ∧ AreNaturallyEquivalentOver p s t := by
  obtain ⟨σ₀, rfl⟩ : ∃ σ₀ : ComposableArrows O 0, constantChain σ₀ 0 = σ :=
    ⟨σ, ComposableArrows.ext₀ rfl⟩
  have hval : ∀ b : (vertexSections ω β p σ₀) _⦋0⦌, ∃ hb, (toFamily ω β p σ₀).app _ b =
      (⟨constantChain σ₀ 0, sectionValues (q := p) b, hb⟩ :
        (correspondenceFamily ω β p) _⦋0⦌) := fun b =>
    ⟨(congrArg (IsCorrespondenceSection ω β p (constantChain σ₀ 0))
      (LanglandsSpectral.toFibre_app_vertex b)).mp ((toFamily ω β p σ₀).app _ b).2.2,
      congrArg (Sigma.mk _) (Subtype.ext (LanglandsSpectral.toFibre_app_vertex b))⟩
  obtain ⟨a, ha⟩ := LanglandsSpectral.exists_toFibre_eq (sectionSimplex hs)
  obtain ⟨ha', hva⟩ := hval a
  obtain rfl : sectionValues (q := p) a = s :=
    congrArg Subtype.val
      (eq_of_heq (Sigma.mk.inj_iff.1 (hva.symm.trans (congrArg Subtype.val ha))).2)
  obtain ⟨b, g, hg, hA, hbv⟩ := exists_changed_section hp hv a he
    (hb.trans (congrArg ((B ⊗ NFin.{w} : SSet.{w}).σ 0) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (sectionValues_comp a) (op ⦋0⦌)) v))) h₀
  obtain ⟨hb', hvb⟩ := hval b
  exact ⟨_, hb', hvb ▸ hP σ₀ a b g hg (hva ▸ h), hA, hbv,
    areNaturallyEquivalentOver_sectionValues hp g hg⟩

end Change

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (InfinityCat.Operation π)}
  {β : W ⟶ DGAlgebra k} {P : Set ((correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌)}
  {σ : ComposableArrows O 0}

/-- **A sheaf is not determined by its restriction** to a set of points without one point. -/
theorem IsClosedUnderEquivalences.exists_ne (hP : IsClosedUnderEquivalences P)
    {s : partPoints ω σ ⟶ moduleFamily k}
    {hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s}
    (h : (⟨σ, s, hs⟩ : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌) ∈ P)
    {A : (partPoints ω σ).Subcomplex} {v : (partPoints ω σ) _⦋0⦌} (hv : v ∉ A.obj (op ⦋0⦌)) :
    ∃ (t : partPoints ω σ ⟶ moduleFamily k)
      (ht : IsCorrespondenceSection ω β (moduleFamilyProj k) σ t),
      (⟨σ, t, ht⟩ : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌) ∈ P ∧
        A.ι ≫ t = A.ι ≫ s ∧ t.app _ v ≠ s.app _ v ∧
          AreNaturallyEquivalentOver (moduleFamilyProj k) s t := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hpt : (moduleFamilyToNFin k).app _ (s.app _ v) = NFin.pt.{u + 1} 1 := by
    obtain ⟨σ₀, rfl⟩ : ∃ σ₀ : ComposableArrows O 0, constantChain σ₀ 0 = σ :=
      ⟨σ, ComposableArrows.ext₀ rfl⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (· ≫ snd (DGAlgebra k) NFin.{u + 1}) hs.1) (op ⦋0⦌)) v).trans ?_
    exact ComposableArrows.ext₀ (congrArg FinPtd.of
      (LanglandsSpectral.card_leaves_constantChain _))
  obtain ⟨e, he, hb, h₁, h₀⟩ := exists_isCoCartesianEdge_ne (s.app _ v) hpt
  obtain ⟨t, ht, hm, hA, htv, hst⟩ :=
    hP.exists_changed (isCoCartesianFibration_moduleFamilyProj k) h hv he hb h₁
  exact ⟨t, ht, hm, hA, fun e => h₀ (htv.symm.trans e), hst⟩

end LanglandsTheory
