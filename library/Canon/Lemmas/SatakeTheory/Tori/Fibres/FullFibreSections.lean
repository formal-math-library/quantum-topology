import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres

/-!
# Families in the fibre of a full subfamily that come from sections

## Main results

* `LanglandsTheory.exists_toFullFibre_eq`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (vertexSections toFamily)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- **Families in the fibre of a full subfamily** that come from sections are given by sections with
values in its objects. -/
theorem exists_toFullFibre_eq {P : Set ((correspondenceFamily ω β p) _⦋0⦌)}
    {σ₀ : ComposableArrows O 0} {F : K ⟶ vertexSections ω β p σ₀}
    {c : K ⟶ fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) σ₀}
    (h : F ≫ toFamily ω β p σ₀ = c ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι) :
    ∃ C : K ⟶ sectionsInto P σ₀, C ≫ (sectionsInto P σ₀).ι = F ∧ C ≫ toFullFibre P σ₀ = c := by
  have hc (v : K _⦋0⦌) : (toFamily ω β p σ₀).app _ (F.app _ v) ∈ P := by
    have m : (c.app _ v).1.1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 (c.app _ v).1.2
    rw [← NatTrans.comp_app_apply, h]
    exact m
  have hF : Subcomplex.range F ≤ sectionsInto P σ₀ := range_le_fullSubcomplex F fun v => hc v
  refine ⟨Subcomplex.lift F hF, rfl, ?_⟩
  exact (cancel_mono (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β p) σ₀).ι).1
        ((cancel_mono (InfinityCat.fullSubcomplex _ P).ι).1 h)

end LanglandsTheory

end
