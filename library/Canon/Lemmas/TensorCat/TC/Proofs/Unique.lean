import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.UniverseDescent
import Canon.Lemmas.HigherCat.Proofs.CompletionCospan
import Canon.Lemmas.TensorCat.TC.Witnesses.Unique

/-!
# The 3-category of finite tensor categories is unique

Two completions of one diagram of fold Segal spaces have levelwise weak homotopy equivalences to a
third diagram.  So two functors on Segal's category `Γ` that are the 3-category of finite tensor
categories are the ends of a span of such equivalences.

## Main results

* `ComparisonTheorems.TCPresentation.IsTC.exists_span`
-/

universe w

open CategoryTheory HigherCat

namespace ComparisonTheorems.TCPresentation

/-- **The 3-category of finite tensor categories is unique.** Two functors on Segal's category `Γ`
that are the 3-category of finite tensor categories are the ends of a span of levelwise weak
homotopy equivalences. -/
theorem IsTC.exists_span {k : Type w} [Field k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (h : IsTC k A) (h' : IsTC k A') :
    ∃ (E : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (a : E ⟶ A) (b : E ⟶ A'),
      (∀ m K, SSet.KanComplex ((E.obj m).obj K)) ∧
        (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
          ∀ m K, IsWeakEquivalence ((b.app m).app K) := by
  obtain ⟨W, C, C', f, f', c, c', hf, hc⟩ := h.exists_completions h'
  obtain ⟨U, g, g', kU, hg, hg', -⟩ := exists_cospan_of_isCompletion f f' (fun m => (hf m).1)
    fun m => (hf m).2
  obtain ⟨E, a, b, hE, ha, hb, -⟩ := exists_gammaSpan_of_cospan.{w, w + 2} h.1 h'.1 kU (c ≫ g)
    (c' ≫ g') (fun m K => (hc m K).1.comp (hg m K)) fun m K => (hc m K).2.comp (hg' m K)
  exact ⟨E, a, b, hE, ha, hb⟩

end ComparisonTheorems.TCPresentation
