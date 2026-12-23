import Canon.Lemmas.SharedLemmasB.SegalPresentations
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ArrowComponents

/-!
# Condensations in a homotopy 2-category

A Segal space is presented by its homotopy category, and a complete 2-fold Segal space by its
homotopy 2-category.  So a condensation in the latter is one in a bicategory: two 1-morphisms and a
retraction of their composite onto the identity.

## Main results

* `SharedLemmasB.presents_firstHoCat`, `SharedLemmasB.presents_homotopyBicategory`: the presentations.
* `SharedLemmasB.condenses_iff_condensation_homotopyBicategory`: the condensations.
-/

universe t u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
  CobordismLurie

namespace SharedLemmasB

/-- **A Segal space is presented by its homotopy category.** -/
theorem presents_firstHoCat {Y : NUpleSimplicialSpace.{u} 1} (h : IsSegalSpace Y.zeroSlice) :
    Presents (PreNCategory.ofCategory.{t} (FirstHoCat Y h)) Y fun a => a.down.obj := by
  have key (x y : Y.Obj) := exists_representatives
    (K := (Y.homSpace x y).obj (op (zeroIndex 0))) (s := {e | ∃ h : x = y, h ▸ Y.idHom x = e})
    fun e he e' he' => he.choose_spec.symm.trans he'.choose_spec
  choose F hF hs using key
  have hb (x y : Y.Obj) : Function.Bijective fun c => SSet.π₀.mk (F x y c) := by
    rw [funext (hF x y)]
    exact Function.bijective_id
  refine (presents_succ_iff (n := 0)).2 ⟨fun x => ⟨⟨⟨x⟩⟩, rfl⟩,
    fun a b f => F a.down.obj b.down.obj f.down, fun a b => ?_, fun a => ?_, fun a b c f g => ?_⟩
  · exact (hb a.down.obj b.down.obj).comp Equiv.ulift.bijective
  · refine Eq.trans ?_ (hs a.down.obj a.down.obj _ ⟨rfl, rfl⟩)
    exact congrArg (F a.down.obj a.down.obj) (FirstHoCat.id_eq a.down)
  · have e := FirstHoCat.isComposite_comp (h := h) (a := a.down) (b := b.down) (c := c.down)
      f.down g.down
    obtain ⟨t, h₁, h₂, h₃⟩ := e
    exact ⟨t, h₁.trans (hF a.down.obj b.down.obj f.down).symm,
      h₂.trans (hF b.down.obj c.down.obj g.down).symm,
      h₃.trans (hF a.down.obj c.down.obj (f.down ≫ g.down)).symm⟩

/-- **A complete 2-fold Segal space is presented by its homotopy 2-category.** -/
theorem presents_homotopyBicategory {X : NUpleSimplicialSpace.{u} 2} (hc : IsCompleteNFoldSegal X) :
    Presents (PreNCategory.ofBicategory (HomotopyBicategory X hc.1)) X fun a => a.down.obj := by
  refine (presents_succ_iff (n := 1)).2 ⟨fun x => ⟨⟨⟨x⟩⟩, rfl⟩,
    fun a b f => HomotopyBicategory.Hom.arrow f.down, fun a b => ?_, fun a => ?_,
    fun a b c f g => ?_⟩
  · exact presents_firstHoCat _
  · exact HomotopyBicategory.arrow_id a.down
  · have h := hc.1.isSegalSpace_curry_comp_evaluation (op (zeroIndex 1))
    obtain ⟨t, h₁, h₂, h₃⟩ := FirstHoCat.isComposite_comp (Y := X) (h := h) (a := ⟨a.down.obj⟩)
      (b := ⟨b.down.obj⟩) (c := ⟨c.down.obj⟩)
      (FieldTheoryResults.component (HomotopyBicategory.Hom.arrow f.down))
      (FieldTheoryResults.component (HomotopyBicategory.Hom.arrow g.down))
    exact ⟨t, h₁, h₂, h₃.trans (FieldTheoryResults.component_arrow_comp hc f.down g.down).symm⟩

/-- **Condensations in a complete 2-fold Segal space are those in its homotopy 2-category.** -/
theorem condenses_iff_condensation_homotopyBicategory {X : NUpleSimplicialSpace.{u} 2}
    (hc : IsCompleteNFoldSegal X) (x y : X.Obj) :
    Condenses X x y ↔ Nonempty (PreNCategory.Condensation
      (PreNCategory.ofBicategory (HomotopyBicategory X hc.1)) ⟨⟨x⟩⟩ ⟨⟨y⟩⟩) :=
  (presents_homotopyBicategory hc).condenses_iff hc.1 (fun K => hc.2.1 K.unop) ⟨⟨x⟩⟩ ⟨⟨y⟩⟩

end SharedLemmasB
