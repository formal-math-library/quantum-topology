import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Tensor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn
import Canon.Lyubashenko.Proofs.Contraction.Absorb

/-!
# Parallel strands as one strand of the product

Crossings, nested minima and nested maxima of parallel strands, merged, are those of one strand
coloured by the product.

## Main results

* `Lyubashenko.Contraction.evalEq_coupons_crossing`, `Lyubashenko.Contraction.evalEq_merge_cup`,
  `Lyubashenko.Contraction.evalEq_merge_cap`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- Coupons on two bundles pass through their crossing. -/
theorem evalEq_coupons_crossing {s t : List (TangleEnd C)} {a b : TangleEnd C} (φ : Box C s [a])
    (ψ : Box C t [b]) (o : Bool) :
    Same (braidWord o s t ++ [⟨[], .coupon ψ, s⟩, ⟨[b], .coupon φ, []⟩])
      [⟨[], .coupon φ, t⟩, ⟨[a], .coupon ψ, []⟩, ⟨[], .crossing a b o, []⟩] := by
  let dφ : SlicedTangle C (Box C) s [a] :=
    ⟨[⟨[], .coupon φ, []⟩], (couponDiagram φ).isPath⟩
  let dψ : SlicedTangle C (Box C) t [b] :=
    ⟨[⟨[], .coupon ψ, []⟩], (couponDiagram ψ).isPath⟩
  let X (p q : List (TangleEnd C)) : SlicedTangle C (Box C) (p ++ q) (q ++ p) :=
    ⟨braidWord o p q, isPath_braidWord o p q⟩
  let d := (X s t).comp ((dψ.whiskerRight s).comp (dφ.whiskerLeft [b]))
  let d' := (dφ.whiskerRight t).comp ((dψ.whiskerLeft [a]).comp (X [a] [b]))
  have hd : d.slices = braidWord o s t ++ [⟨[], .coupon ψ, s⟩, ⟨[b], .coupon φ, []⟩] := by
    simp [d, X, dφ, dψ, Slice.whisker]
  have hd' : d'.slices =
      [⟨[], .coupon φ, t⟩, ⟨[a], .coupon ψ, []⟩, ⟨[], .crossing a b o, []⟩] := by
    simp [d', X, dφ, dψ, Slice.whisker, braidWord, passRight]
  refine ⟨s ++ t, [b] ++ [a], hd ▸ d.isPath, hd' ▸ d'.isPath, ?_⟩
  rw [evalPath_heq_eq id boxMap hd d.isPath, evalPath_heq_eq id boxMap hd' d'.isPath]
  change d.eval id boxMap = d'.eval id boxMap
  have hX : ∀ p q, (X p q).eval id boxMap = _ := fun p q =>
    eval_crossingDiagram id boxMap o p q
  have hφ : dφ.eval id boxMap = φ := eval_couponDiagram id boxMap φ
  have hψ : dψ.eval id boxMap = ψ := eval_couponDiagram id boxMap ψ
  simp only [d, d', eval_comp, eval_whiskerLeft, eval_whiskerRight, hX, hφ, hψ, padLeft, padRight,
    Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg ((tensorListAppendIso _ s t).hom ≫ ·) ?_
  have k : ∀ {S S' T T' : C} (f : S ⟶ S') (g : T ⟶ T') {Z : C} (z : T' ⊗ S' ⟶ Z),
      overUnder S T o ≫ g ▷ S ≫ T' ◁ f ≫ z = f ▷ T ≫ S' ◁ g ≫ overUnder S' T' o ≫ z := by
    intro S S' T T' f g Z z
    cases o <;> simp [overUnder, BraidedCategory.braiding_inv_naturality_left_assoc,
      BraidedCategory.braiding_inv_naturality_right_assoc, whisker_exchange_assoc]
  exact k φ ψ _

/-- Merged nested minima are one minimum. -/
theorem evalEq_merge_cup (A U : C) :
    Same (cupsWord [(A, true), (U, true)] ++ mergeW [] [] A U)
      [⟨[], .cup (A ⊗ U, true), []⟩] := by
  refine ⟨[], [(A ⊗ U, true), (A ⊗ U, false)], ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (A, true), []⟩ ≫
      𝟙 (endsObject id [(A, true), (A, false)]) ≫
      Slice.eval id boxMap ⟨[(A, true)], .cup (U, true), [(A, false)]⟩ ≫
      𝟙 (endsObject id [(A, true), (U, true), (U, false), (A, false)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (mergeUp A U), [(U, false), (A, false)]⟩ ≫
      𝟙 (endsObject id [(A ⊗ U, true), (U, false), (A, false)]) ≫
      Slice.eval id boxMap ⟨[(A ⊗ U, true)], .coupon (mergeDown A U), []⟩ ≫
      𝟙 (endsObject id [(A ⊗ U, true), (A ⊗ U, false)]) =
    𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (A ⊗ U, true), []⟩ ≫
      𝟙 (endsObject id [(A ⊗ U, true), (A ⊗ U, false)])
  simp only [mergeUp, mergeDown, boxMap, Slice.eval, padEnds, Generator.eval, cupMap,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject, TangleEnd.flip]
  have key : @ExactPairing.coevaluation C _ _ (A ⊗ U) ((Uᘁ : C) ⊗ (Aᘁ : C))
      ExactPairing.tensor ≫ (A ⊗ U) ◁ (rightDualTensorIso A U).inv =
        η_ (A ⊗ U) ((A ⊗ U : C)ᘁ : C) := by
    rw [← coevaluation_comp_rightDualTensorIso, Category.assoc, ← whiskerLeft_comp,
      Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  rw [← key, ExactPairing.tensor_coevaluation]
  monoidal

/-- Merged nested maxima are one maximum. -/
theorem evalEq_merge_cap (A U : C) :
    Same (mergeW [] [] A U ++ [⟨[], .cap (A ⊗ U, true), []⟩])
      (capsWord [(A, true), (U, true)]) := by
  refine ⟨[(A, true), (U, true), (U, false), (A, false)], [], ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩, ?_⟩
  let X : DiagramCategory C (NoCoupon C) := ⟨[(A, true), (U, true)]⟩
  let f : lineObj X.ends ≅ A ⊗ U := whiskerLeftIso A (ρ_ U)
  let g : (Uᘁ : C) ⊗ ((Aᘁ : C) ⊗ 𝟙_ C) ⟶ ((A ⊗ U : C)ᘁ : C) :=
    (Uᘁ : C) ◁ (ρ_ (Aᘁ : C)).hom ≫ (rightDualTensorIso A U).inv
  have he₀ : g ▷ (A ⊗ U) ≫ ε_ (A ⊗ U) ((A ⊗ U : C)ᘁ : C) =
      ((Uᘁ : C) ⊗ ((Aᘁ : C) ⊗ 𝟙_ C)) ◁ (A ◁ (ρ_ U).inv) ≫
        (tensorListAppendIso (endObject id) [(U, false), (A, false)]
          [(A, true), (U, true)]).inv ≫
        (𝟙 (endsObject id [(U, false), (A, false), (A, true), (U, true)]) ≫
          Slice.eval id (noCouponMap id) ⟨[(U, false)], .cap (A, false), [(U, true)]⟩ ≫
          𝟙 (endsObject id [(U, false), (U, true)]) ≫
          Slice.eval id (noCouponMap id) ⟨[], .cap (U, false), []⟩ ≫
          𝟙 (endsObject id [])) := by
    simp only [g, comp_whiskerRight, Category.assoc]
    rw [rightDualTensorIso_inv_comp_evaluation, ExactPairing.tensor_evaluation]
    simp only [Slice.eval, padEnds, Generator.eval, capMap,
      Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    monoidal
  have he : g ▷ (A ⊗ U) ≫ ε_ (A ⊗ U) ((A ⊗ U : C)ᘁ : C) =
      endsObject id (dualEnds X.ends) ◁ f.inv ≫ lineEvaluation id X := he₀
  have hn : f.inv ▷ endsObject id (dualEnds X.ends) ≫ twistedPairing (lineEvaluation id X) =
      (A ⊗ U) ◁ g ≫ leftEvaluation (A ⊗ U) :=
    twistedPairing_naturality f.inv g he
  have k : ∀ {P Q R S : C} (e : P ≅ Q) (a : P ⊗ S ⟶ R) (b : Q ⊗ S ⟶ R),
      e.inv ▷ S ≫ a = b → a = e.hom ▷ S ≫ b := by
    intro P Q R S e a b h
    rw [← h, hom_inv_whiskerRight_assoc]
  have hl := (Iso.inv_comp_eq _).1 ((lineEvaluation_twisted id X).trans (k f _ _ hn))
  change 𝟙 (endsObject id [(A, true), (U, true), (U, false), (A, false)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (mergeUp A U), [(U, false), (A, false)]⟩ ≫
      𝟙 (endsObject id [(A ⊗ U, true), (U, false), (A, false)]) ≫
      Slice.eval id boxMap ⟨[(A ⊗ U, true)], .coupon (mergeDown A U), []⟩ ≫
      𝟙 (endsObject id [(A ⊗ U, true), (A ⊗ U, false)]) ≫
      Slice.eval id boxMap ⟨[], .cap (A ⊗ U, true), []⟩ ≫ 𝟙 (endsObject id []) =
    SlicedTangle.eval id (noCouponMap id)
      (⟨capsWord X.ends, isPath_capsWord X.ends⟩ : SlicedTangle C (NoCoupon C) _ _)
  have hl' : SlicedTangle.eval id (noCouponMap id)
      (⟨capsWord X.ends, isPath_capsWord X.ends⟩ : SlicedTangle C (NoCoupon C) _ _) =
      (tensorListAppendIso (endObject id) [(A, true), (U, true)] [(U, false), (A, false)]).hom ≫
        (A ◁ (ρ_ U).hom) ▷ ((Uᘁ : C) ⊗ ((Aᘁ : C) ⊗ 𝟙_ C)) ≫
          (A ⊗ U) ◁ ((Uᘁ : C) ◁ (ρ_ (Aᘁ : C)).hom ≫ (rightDualTensorIso A U).inv) ≫
            leftEvaluation (A ⊗ U) := hl
  rw [hl']
  simp only [mergeUp, mergeDown, boxMap, Slice.eval, padEnds, Generator.eval, capMap,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject, TangleEnd.flip]
  monoidal

end Lyubashenko.Contraction
