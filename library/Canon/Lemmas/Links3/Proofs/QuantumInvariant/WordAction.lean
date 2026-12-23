import Canon.Lemmas.Links3.Proofs.QuantumGroup.Encircle
import Canon.Lemmas.Links3.Proofs.Tangle.BraidDiagram
import Canon.Lemmas.Links3.Proofs.Tangle.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TypicalWordValue
import Canon.Published3.Braid.ShiftWord

/-!
# The action of a braid word with coloured strands

A braid word whose strands carry objects of a ribbon category acts on the tensor product of these
objects.  This is the value of the official diagram of the word.  The weighted trace of a word that
acts on weight modules of an unrolled quantum group is the trace of the official partial trace of
its action, which closes up all strands but the first.

## Main results

* `Published3.Links.WordAction.shiftUp_eq`: the word with a further strand in front.
* `Published3.Links.WordAction.wordActs_iff`: the action of a word is the value of its diagram.
* `Published3.Links.WordAction.closedTrace_eq`: the weighted trace is a trace of a partial trace.
-/

open CategoryTheory MonoidalCategory Braid Canon.BraidWord

universe u v w w'

namespace Published3.Links.WordAction

/-- **A further strand in front.**  The word on the strands after a further first one is the word
with one straight strand added in front. -/
theorem shiftUp_eq {n : ℕ} (w : Canon.BraidWord (n + 1)) :
    Canon.BraidWord.shiftUp w = shiftWord 1 (by omega : 1 + (n + 1) ≤ n + 2) w := by
  refine List.map_congr_left fun a _ => Prod.ext (Fin.ext ?_) rfl
  exact add_comm _ _

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- Diagrams with the same simple tangles and the same ends have the same value. -/
theorem evaluation_congr {I : Type w} {K : Type w'} {bot top : K → List (TangleEnd I)}
    (θ : 𝟭 C ≅ 𝟭 C) (F : I → C) (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k))
    {s s' t t' : List (TangleEnd I)} (T : SlicedTangle bot top s t)
    (T' : SlicedTangle bot top s' t') (hs : s = s') (ht : t = t') (h : T.1 = T'.1) :
    T.evaluation θ F G = eqToHom (congrArg (endsObject F) hs) ≫ T'.evaluation θ F G ≫
      eqToHom (congrArg (endsObject F) ht.symm) := by
  subst hs ht
  obtain rfl : T = T' := Subtype.ext h
  simp

variable [Canon.RibbonCategory C]

/-- The colours of the coupons, as morphisms of the official objects of the rows of ends. -/
abbrev couponValue (k : CouponName (Canon.CouponColour C)) :
    endsObject (id : C → C) k.1 ⟶ endsObject (id : C → C) k.2.1 :=
  eqToHom (Evaluation.endsObject_eq id k.1).symm ≫ k.2.2 ≫
    eqToHom (Evaluation.endsObject_eq id k.2.1)

/-- **The action of a word.**  A word takes the colours `c` to the colours `d` and acts by `f`
exactly when `f` is the value of the official diagram of the word on upward strands with the colours
`c`, whose upper ends have the colours `d`. -/
theorem wordActs_iff {n : ℕ} (c d : Fin (n + 1) → C) (w : Canon.BraidWord (n + 1))
    (f : Canon.SlicedTangle.lineObj c ⟶ Canon.SlicedTangle.lineObj d) :
    Canon.SlicedTangle.WordActs c d w f ↔
      ∃ h : upEnds d = List.ofFn
          (braidEnds (BraidGroup.mk (n + 1) (FreeGroup.mk w)) fun i => (c i, true)),
        f = eqToHom ((Evaluation.endsObject_eq id (upEnds c)).trans
              (congrArg (endsObject id) (upEnds_eq_ofFn c))) ≫
            (braidDiagram (n := n + 1) (fun k : CouponName (Canon.CouponColour C) => k.1)
              (fun k => k.2.1) w fun i => (c i, true)).evaluation (TensorCat.otherTwist C) id
                couponValue ≫
            eqToHom ((Evaluation.endsObject_eq id (upEnds d)).trans
              (congrArg (endsObject id) h)).symm := by
  have key : ∀ h : Canon.SlicedTangle.IsPath (upEnds c)
      (wordSlices (Coupon := Canon.CouponColour C) c w) (upEnds d),
      ∃ h' : upEnds d = List.ofFn
          (braidEnds (BraidGroup.mk (n + 1) (FreeGroup.mk w)) fun i => (c i, true)),
        Canon.SlicedTangle.evalPath (id : C → C) Canon.RenormalizedInvariant.couponColour _ h =
          eqToHom ((Evaluation.endsObject_eq id (upEnds c)).trans
              (congrArg (endsObject id) (upEnds_eq_ofFn c))) ≫
            (braidDiagram (n := n + 1) (fun k : CouponName (Canon.CouponColour C) => k.1)
              (fun k => k.2.1) w fun i => (c i, true)).evaluation (TensorCat.otherTwist C) id
                couponValue ≫
            eqToHom ((Evaluation.endsObject_eq id (upEnds d)).trans
              (congrArg (endsObject id) h')).symm := by
    intro h
    have h' := (h.tgt_unique (isPath_wordSlices c w)).trans (BraidDiagram.upEnds_topColours c w)
    refine ⟨h', ?_⟩
    let T : Canon.SlicedTangle C (Canon.CouponColour C) (upEnds c) (upEnds d) := ⟨_, h⟩
    refine (Evaluation.eval_eq id Canon.RenormalizedInvariant.couponColour T).trans ?_
    rw [evaluation_congr (TensorCat.otherTwist C) id couponValue (slicedTangleEquiv T)
      (braidDiagram (n := n + 1) (fun k : CouponName (Canon.CouponColour C) => k.1)
        (fun k => k.2.1) w fun i => (c i, true)) (upEnds_eq_ofFn c) h'
      (BraidDiagram.map_simpleEquiv_wordSlices c w)]
    simp
  constructor
  · rintro ⟨h, rfl⟩
    exact key h
  · rintro ⟨h', rfl⟩
    have h : Canon.SlicedTangle.IsPath (upEnds c)
        (wordSlices (Coupon := Canon.CouponColour C) c w) (upEnds d) := by
      rw [h', ← BraidDiagram.upEnds_topColours c w]
      exact isPath_wordSlices c w
    obtain ⟨_, e⟩ := key h
    exact ⟨h, e⟩

/-- A word that gives the colours of its lower ends back acts by exactly one morphism. -/
theorem existsUnique_wordActs {n : ℕ} (c : Fin (n + 1) → C) (w : Canon.BraidWord (n + 1))
    (h : topColours c w = c) : ∃! f, Canon.SlicedTangle.WordActs c c w f := by
  have p := isPath_wordSlices (Coupon := Canon.CouponColour C) c w
  rw [h] at p
  exact ⟨_, ⟨p, rfl⟩, fun _ ⟨_, e⟩ => e.symm⟩

end Ribbon

section Unrolled

open Canon.UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {κ : Type}

/-- **The weighted trace of a word.**  A word whose strands carry weight modules acts by a morphism
`F`; the weighted trace is the trace of the official right partial trace of `F` that closes up all
strands but the first. -/
theorem closedTrace_eq (V : κ → Canon.UnrolledWeightModule r) {n : ℕ} (w : Canon.BraidWord (n + 1))
    (c : Fin (n + 1) → κ) (hw : topColours c w = c)
    {F : V (c 0) ⊗ Canon.SlicedTangle.lineObj (V ∘ Fin.tail c) ⟶
      V (c 0) ⊗ Canon.SlicedTangle.lineObj (V ∘ Fin.tail c)}
    (hF : Canon.SlicedTangle.WordActs (V ∘ c) (V ∘ c) w F) :
    closedTrace V w c hw = LinearMap.trace ℂ (V (c 0)).obj
      (linearMap (ModifiedTrace.rightPartialTrace
        (TensorCat.otherTwist (Canon.UnrolledWeightModule r))
          (Canon.SlicedTangle.lineObj (V ∘ Fin.tail c)) F)) := by
  rw [← Encircle.rightPartialTrace_eq]
  refine Eq.trans ?_ (trace_rightPartialTrace (X := V (c 0))
    (R := Canon.SlicedTangle.lineObj (V ∘ Fin.tail c)) F).symm
  obtain ⟨p, rfl⟩ := hF
  refine congrArg _ (congrArg₂ (· ∘ₗ ·) (linearMap_evalPath_wordSlices V w c
    (congrArg upEnds (congrArg (V ∘ ·) hw)) p).symm ?_)
  exact congrArg (TensorProduct.map LinearMap.id) (lineMap_pivotMap V (Fin.tail c))

end Unrolled

end Published3.Links.WordAction
