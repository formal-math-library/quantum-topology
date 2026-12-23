import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingColour
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Modules pulled back to new labels

Let a family be embedded in the sections of colours.  The embedding pulls modules back to new
labels.  For a module without labels the result is carried from it along the map of labels, and it
may be viewed as a module whose labels are the new ones.

See more: Lurie, *Higher topos theory*, Section 2.4.1.

## Main results

* `SatakeTheory.CoarseFunctor.index_restrict`: the operator over which the pullback lies.
* `SatakeTheory.CoarseFunctor.exists_carries_restrict`: the pullback of a module without labels.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

open LabelledOperator ModuleFibre

instance (X : LabelledOperator.{w}) :
    LabelledOperator.proj.IsStronglyCartesian (LabelledOperator.proj.map X.toLabelled)
      X.toLabelled := by
  let Y := labelled X.operator.points X.card
  let g : X.operator ⟶ LabelledOperator.proj.obj Y := toRelabel.app X
  have h : LabelledOperator.proj.IsStronglyCartesian g (Y.restrictMap g) := inferInstance
  exact h

namespace CoarseFunctor

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col)

/-- Objects with new labels are objects over the operator with these labels. -/
theorem exists_relabelled_fst (S : LabelledOperator.{w})
    (e : (fibre q (nerveEquiv.symm (relabel.obj S)) : SSet.{w}) _⦋0⦌) :
    ∃ x : (fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌,
      (pullback.fst q (nerveMap relabel)).app _ x.1 = e.1 := by
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback q (nerveMap relabel))
    (s := nerveEquiv.symm S) (v := nerveEquiv.symm (relabel.obj S)) (ComposableArrows.ext₀ rfl)
  have h := congrArg (fun f => f.app _ (i.inv.app _ e)) hi
  have h' : i.hom.app _ (i.inv.app _ e) = e := congrArg (fun f => f.app _ e) i.inv_hom_id
  exact ⟨i.inv.app _ e, h.symm.trans (congrArg Subtype.val h')⟩

variable {z : (matchedPairs q (nerveMap LabelledOperator.proj) : SSet.{w}) _⦋0⦌}

/-- The operator over which the pullback of an object to new labels lies. -/
theorem index_restrict {S : LabelledOperator.{w}}
    {x : (fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌}
    (hx : x.1 = Y.restrict.app _ z) {X : PlainOperator.{w}}
    {y : (fibre q (nerveEquiv.symm X) : SSet.{w}) _⦋0⦌} (hy : y.1 = z.1.1) :
    z.1.2 = nerveEquiv.symm S ∧ S.operator = X := by
  have h₁ : (pullback.snd q (nerveMap relabel)).app _ (Y.restrict.app _ z) = z.1.2 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app Y.restrict_comp (op ⦋0⦌)) z
  have h₂ : z.1.2 = nerveEquiv.symm S := h₁.symm.trans
    ((congrArg ((pullback.snd q (nerveMap relabel)).app _) hx.symm).trans
      ((vertex_mem_fibre_iff _ _ _).1 x.2))
  have h₃ : (nerveMap LabelledOperator.proj).app (op ⦋0⦌) (nerveEquiv.symm S) =
    nerveEquiv.symm S.operator := ComposableArrows.ext₀ rfl
  exact ⟨h₂, nerveEquiv.symm.injective (h₃.symm.trans ((congrArg _ h₂.symm).trans
    (z.2.symm.trans ((congrArg (q.app _) hy.symm).trans ((vertex_mem_fibre_iff _ _ _).1 y.2)))))⟩

/-- **The pullback of a module without labels** is carried from it, and is a module whose labels
are the new ones. -/
theorem exists_carries_restrict {m : ℕ} {l : Fin 0 → Fin (m + 1)}
    (hz : z.1.2 = nerveEquiv.symm (⟨PlainOperator.moduleObject 0, m, l⟩ : LabelledOperator.{w}))
    {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
    (hy : y.1 = z.1.1) :
    ∃ x : (fibre (pullback.snd q (nerveMap relabel))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{w}) _⦋0⦌,
      (pullback.fst q (nerveMap relabel)).app _ (Y.restrict.app _ z) =
          (pullback.fst q (nerveMap relabel)).app _ x.1 ∧
        ∃ x' : Δ[0] ⟶ (fibre q (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) : SSet.{w}),
          Carries q (x := PlainOperator.moduleObject 0) (y := PlainOperator.moduleObject (m + 1))
            (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{w})
              (Fin.elim0 : Fin 0 → Fin (m + 1))) (SSet.const y) x' ∧
          SSet.const x ≫ (fibre _ _).ι ≫ pullback.fst _ _ = x' ≫ (fibre _ _).ι := by
  obtain rfl : l = Fin.elim0 := funext fun i => i.elim0
  let S : LabelledOperator.{w} := ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩
  have h := Y.isTransportOf_restrict.comp_left (SSet.const z : Δ[0] ⟶ _)
  have hv₀ : (pullback.snd q (nerveMap relabel)).app _ (Y.restrict.app _ z) = z.1.2 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app Y.restrict_comp (op ⦋0⦌)) z
  have hn : (nerveMap relabel).app (op ⦋0⦌) (nerveEquiv.symm S) =
    nerveEquiv.symm (PlainOperator.moduleObject (m + 1)) := ComposableArrows.ext₀ rfl
  have hv : q.app _ ((pullback.fst _ (nerveMap relabel)).app _ (Y.restrict.app _ z)) =
      nerveEquiv.symm (PlainOperator.moduleObject (m + 1)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := q)) (op ⦋0⦌))
      (Y.restrict.app _ z)).trans
        ((congrArg ((nerveMap relabel).app _) (hv₀.trans hz)).trans hn)
  let e : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) : SSet.{w}) _⦋0⦌ :=
    ⟨_, (vertex_mem_fibre_iff _ _ _).2 hv⟩
  obtain ⟨x, hx⟩ := exists_relabelled_fst (labelled.{w} ⟨FinPtd.of 0, Fin.elim0⟩ m) e
  have h' : Carries q (toRelabel.app S) (SSet.const y : Δ[0] ⟶ _) (SSet.const e) :=
    IsTransportOf.carries (h.of_eq ((const_comp _ _).trans (congrArg SSet.const hz))
      ((const_comp _ _).trans ((congrArg SSet.const hy.symm).trans
        (const_comp y (fibre q _).ι).symm))
        ((const_comp _ _).trans (const_comp e (fibre q _).ι).symm))
  exact ⟨x, hx.symm, SSet.const e, h', (const_comp _ _).trans
    ((congrArg SSet.const hx).trans (const_comp e (fibre q _).ι).symm)⟩

end CoarseFunctor

end SatakeTheory

end
