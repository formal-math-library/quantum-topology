/-
Morphisms of 2-cells of a dicategory object and horizontal composition.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Stacks
import Canon.Lemmas.StatementNotions.Dicategory.Whiskers

/-!
# Morphisms of 2-cells, side by side

A morphism of 2-cells of a dicategory object and a morphism of 1-cells on its right or left make a
morphism of whiskers. The structure isomorphisms of whiskers are natural for these morphisms.

## Main definitions

* `StatementNotions.HomBicategory.sideR`, `StatementNotions.HomBicategory.sideL`: a morphism of 2-cells
  with a morphism of 1-cells on its right or left.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

open CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}
  {D E G D' E' G' : HomBicategory C a b} {F H I F' H' I' : HomBicategory C b c}

/-- A morphism of 2-cells with a morphism of 1-cells on its right. -/
def sideR {f : D ⟶ E} {f' : D' ⟶ E'} (p : f.1 ⟶ f'.1) (θ : F.1 ⟶ F'.1)
    (w : IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map p)) (C.s₀.toFunctor.map θ)) :
    (whiskerR f F).1 ⟶ (whiskerR f' F').1 :=
  C.whiskerR.toFunctor.map (X := ⟨f.1, F.1, (C.tgt₀_tgt₁ f.1).trans (composableR f F)⟩)
    (Y := ⟨f'.1, F'.1, (C.tgt₀_tgt₁ f'.1).trans (composableR f' F')⟩) ⟨p, θ, w.comm _ _⟩

/-- A morphism of 2-cells with a morphism of 1-cells on its left. -/
def sideL {g : F ⟶ H} {g' : F' ⟶ H'} (φ : D.1 ⟶ D'.1) (q : g.1 ⟶ g'.1)
    (w : IsEqUpTo (C.t₀.toFunctor.map φ) (C.s₀.toFunctor.map (C.s₁.toFunctor.map q))) :
    (whiskerL D g).1 ⟶ (whiskerL D' g').1 :=
  C.whiskerL.toFunctor.map (X := ⟨D.1, g.1, composableL D g⟩) (Y := ⟨D'.1, g'.1, composableL D' g'⟩)
    ⟨φ, q, w.comm _ _⟩

section

variable {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'} {p : f.1 ⟶ f'.1} {q : g.1 ⟶ g'.1}
  {φ : D.1 ⟶ D'.1} {ψ : E.1 ⟶ E'.1} {θ : F.1 ⟶ F'.1} {χ : H.1 ⟶ H'.1}

/-- The expansion of an identity with a 1-morphism on its right is natural. -/
theorem sideR_expandR (w w') :
    sideR (f := 𝟙 D) (f' := 𝟙 D') (C.id₂.toFunctor.map φ) θ w ≫ (expandR D' F').hom.1 =
      (expandR D F).hom.1 ≫ C.id₂.toFunctor.map (mapH φ θ w') :=
  eq_of_isEqUpTo ((isEqUpTo_comp (isEqUpTo_refl _) (isEqUpTo_expandR D' F' rfl rfl)).trans
    ((isEqUpTo_of_eq (naturality_of_isTwoIso C.expandR_isTwoIso (x := ⟨D.1, F.1, w'.left⟩)
      (y := ⟨D'.1, F'.1, w'.right⟩) ⟨φ, θ, w'.comm _ _⟩)).trans
        (isEqUpTo_comp (isEqUpTo_expandR D F rfl rfl) (isEqUpTo_refl _)).symm))

/-- The expansion of an identity with a 1-morphism on its left is natural. -/
theorem sideL_expandL (w w') :
    sideL (g := 𝟙 F) (g' := 𝟙 F') φ (C.id₂.toFunctor.map θ) w ≫ (expandL D' F').hom.1 =
      (expandL D F).hom.1 ≫ C.id₂.toFunctor.map (mapH φ θ w') :=
  eq_of_isEqUpTo ((isEqUpTo_comp (isEqUpTo_refl _) (isEqUpTo_expandL D' F' rfl rfl)).trans
    ((isEqUpTo_of_eq (naturality_of_isTwoIso C.expandL_isTwoIso (x := ⟨D.1, F.1, w'.left⟩)
      (y := ⟨D'.1, F'.1, w'.right⟩) ⟨φ, θ, w'.comm _ _⟩)).trans
        (isEqUpTo_comp (isEqUpTo_expandL D F rfl rfl) (isEqUpTo_refl _)).symm))

/-- The distribution over a 1-morphism on the right is natural. -/
theorem sideR_dewhiskerR {k : E ⟶ G} {k' : E' ⟶ G'} {r : k.1 ⟶ k'.1} (w w₁ w₂ w₃ w₄) :
    sideR (stack p r w) θ w₁ ≫ (dewhiskerR f' k' F').hom.1 =
      (dewhiskerR f k F).hom.1 ≫ stack (sideR p θ w₂) (sideR r θ w₃) w₄ := by
  have := naturality_of_isTwoIso C.dewhiskerR_isTwoIso
    (x := ⟨⟨f.1, k.1, f.2.2.trans k.2.1.symm⟩, F.1, Operations.tgt_left (composableR k F)⟩)
    (y := ⟨⟨f'.1, k'.1, f'.2.2.trans k'.2.1.symm⟩, F'.1,
      Operations.tgt_left (composableR k' F')⟩)
    { fst := { fst := p, snd := r, w := w.comm _ _ }
      snd := θ
      w := w₃.comm _ _ }
  exact eq_of_isEqUpTo ((isEqUpTo_comp (isEqUpTo_refl _)
    (isEqUpTo_dewhiskerR f' k' F' rfl rfl rfl)).trans ((isEqUpTo_of_eq this).trans
      (isEqUpTo_comp (isEqUpTo_dewhiskerR f k F rfl rfl rfl) (isEqUpTo_refl _)).symm))

/-- The distribution over a 1-morphism on the left is natural. -/
theorem sideL_dewhiskerL {k : H ⟶ I} {k' : H' ⟶ I'} {r : k.1 ⟶ k'.1} (w w₁ w₂ w₃ w₄) :
    sideL φ (stack q r w) w₁ ≫ (dewhiskerL D' g' k').hom.1 =
      (dewhiskerL D g k).hom.1 ≫ stack (sideL φ q w₂) (sideL φ r w₃) w₄ := by
  have := naturality_of_isTwoIso C.dewhiskerL_isTwoIso
    (x := ⟨⟨D.1, g.1, composableL D g⟩, k.1, g.2.2.trans k.2.1.symm⟩)
    (y := ⟨⟨D'.1, g'.1, composableL D' g'⟩, k'.1, g'.2.2.trans k'.2.1.symm⟩)
    { fst := { fst := φ, snd := q, w := w₂.comm _ _ }
      snd := r
      w := w.comm _ _ }
  exact eq_of_isEqUpTo ((isEqUpTo_comp (isEqUpTo_refl _)
    (isEqUpTo_dewhiskerL D' g' k' rfl rfl rfl)).trans ((isEqUpTo_of_eq this).trans
      (isEqUpTo_comp (isEqUpTo_dewhiskerL D g k rfl rfl rfl) (isEqUpTo_refl _)).symm))

/-- The interchange is natural. -/
theorem stack_switch (hp : IsOver φ ψ p) (hq : IsOver θ χ q) (w w₁ w₂ w₃ w₄ w₅) :
    stack (sideR p θ w) (sideL ψ q w₁) w₂ ≫ (switch f' g').hom.1 =
      (switch f g).hom.1 ≫ stack (sideL φ q w₃) (sideR p χ w₄) w₅ := by
  have := naturality_of_isTwoIso C.switch_isTwoIso
    (x := ⟨f.1, g.1, (C.tgt₀_tgt₁ _).trans
      ((composableR f F).trans (congrArg C.src₀ g.2.1.symm))⟩)
    (y := ⟨f'.1, g'.1, (C.tgt₀_tgt₁ _).trans
      ((composableR f' F').trans (congrArg C.src₀ g'.2.1.symm))⟩)
    { fst := p
      snd := q
      w := (w.trans (hq.1.map C.s₀.toFunctor).symm).comm _ _ }
  refine eq_of_isEqUpTo (.trans (isEqUpTo_comp ?_ (isEqUpTo_switch f' g' rfl rfl))
    ((isEqUpTo_of_eq this).trans (isEqUpTo_comp (isEqUpTo_switch f g rfl rfl) ?_).symm))
  · exact (isEqUpTo_strictPullback (F := C.t₁.toFunctor) (G := C.s₁.toFunctor)
      ((isEqUpTo_strictPullback (F := (C.t₁ ≫ C.t₀).toFunctor) (G := C.s₀.toFunctor)
        (isEqUpTo_refl p) hq.1.symm).map C.whiskerR.toFunctor)
      ((isEqUpTo_strictPullback (F := C.t₀.toFunctor) (G := (C.s₁ ≫ C.s₀).toFunctor)
        hp.2.symm (isEqUpTo_refl q)).map C.whiskerL.toFunctor)).map C.vcomp.toFunctor
  · exact (isEqUpTo_strictPullback (F := C.t₁.toFunctor) (G := C.s₁.toFunctor)
      ((isEqUpTo_strictPullback (F := C.t₀.toFunctor) (G := (C.s₁ ≫ C.s₀).toFunctor)
        hp.1.symm (isEqUpTo_refl q)).map C.whiskerL.toFunctor)
      ((isEqUpTo_strictPullback (F := (C.t₁ ≫ C.t₀).toFunctor) (G := C.s₀.toFunctor)
        (isEqUpTo_refl p) hq.2.symm).map C.whiskerR.toFunctor)).map C.vcomp.toFunctor

end

end StatementNotions.HomBicategory
