/-
The bichrome value of two coupons on one another.
-/
import Canon.Lyubashenko.Proofs.Bichrome.CouponLinear
import Canon.Lyubashenko.Proofs.Bichrome.PathCoupon

/-!
# The value of two coupons on one another

A coupon into a blue row and a coupon out of it, one on the other, have as value the trace of the
composite through the row.

## Main results

* `Lyubashenko.Bichrome.value_coupon_pair`
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Generator

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]
  {I : ObjectProperty C}

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- A line with a part in an ideal is in the ideal. -/
theorem prop_lineObj_append_left (hI : ModifiedTrace.IsIdeal I) {L : List (TangleEnd C)}
    (h : I (lineObj L)) (M : List (TangleEnd C)) : I (lineObj (L ++ M)) :=
  have := hI.1
  I.prop_of_retract (Retract.ofIso (tensorListAppendIso (endObject id) L M)) (hI.2 _ _ h).1

variable [HasZeroMorphisms C] {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}
  {red : C → Prop}

/-- A coupon to no points above a blue line, read from its normal form. -/
theorem pullW_nf_coupon {s : List (TangleEnd C)} (hsb : ∀ a ∈ s, ¬ red a.1) (f : Box C s []) :
    pullW ((nf red [(⟨[], .coupon f, []⟩ : Sl C)]).vec.map (Slice.whisker · s []))
      (zv j α (evs (nf red [(⟨[], .coupon f, []⟩ : Sl C)]).word)) s = f := by
  let x : Sl C := ⟨[], .coupon f, []⟩
  have p : IsPath s [x] [] := by
    simp [x, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have e := pullW_nf (j := j) (α := α) red [] p
    (isSeparated_coupon f (by simpa using hsb)) (fun y hy a => by
      obtain rfl := List.mem_singleton.1 hy
      simp [x, keep]) []
  simp only [List.append_nil, map_whisker_nil] at e
  refine (eq_of_line_eq (List.append_nil s).symm e).trans ?_
  rw [pullW_of_isPath p, evalPath_coupon f p]
  exact (congrArg (f ≫ ·) (single_self [] (𝟙 (𝟙_ C)))).trans (Category.comp_id _)

variable {k : Type w} [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
variable {k : Type w} [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  (hI : ModifiedTrace.IsIdeal I)
  (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f))

include hI ht in
/-- **The value of two coupons on one another** is the trace of the composite. -/
theorem value_coupon_pair {s : List (TangleEnd C)} (hsb : ∀ a ∈ s, ¬ red a.1)
    (hs : I (lineObj s)) (x : Box C [] s) (v : Box C s []) :
    value j α red t [(⟨[], .coupon x, []⟩ : Sl C), ⟨[], .coupon v, []⟩] =
      t ⟨lineObj s, hs⟩ (v ≫ x) := by
  let X : Sl C := ⟨[], .coupon x, []⟩
  let V : Sl C := ⟨[], .coupon v, []⟩
  have px : IsPath [] [X] s := by
    simp [X, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pv : IsPath s [V] [] := by
    simp [V, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hX : nf red [X] = ⟨s, [X], []⟩ := by
    simp [nf_singleton, X, low_of_keep_none (red := red) (x := (⟨[], .coupon x, []⟩ : Sl C)) rfl,
      block, blockWord, carryWord, dualEnds, cupsWord, capsWord, braidWord, Generator.src,
      Generator.tgt]
  have sX : IsSeparated red [X] := isSeparated_coupon x (by simpa using hsb)
  have sV : IsSeparated red [V] := isSeparated_coupon v (by simpa using hsb)
  have s0 : IsSeparated red ([] : List (Sl C)) := fun _ h => absurd h List.not_mem_nil
  have h₀ : I (lineObj ((nf red [X]).ends ++ (nf red ([] : List (Sl C))).ends)) := by
    rw [hX]; exact prop_lineObj_append_left hI hs _
  have h₁ : I (lineObj ((nf red [X]).ends ++ (nf red ([V] ++ [])).ends)) := by
    rw [hX]; exact prop_lineObj_append_left hI hs _
  refine (value_append_eq ht px pv (a := []) rfl sX sV s0 h₀ h₁).trans ?_
  have gen : ∀ (E : List (TangleEnd C)) (W : List (Sl C)) (K : Val C) (p : IsPath [] W E)
      (q : I (lineObj E)), E = s → W = [X] → K s = v →
      t ⟨lineObj E, q⟩ (K E ≫ evalPath id boxMap W p) = t ⟨lineObj s, hs⟩ (v ≫ x) := by
    rintro _ _ K p q rfl rfl hK
    rw [hK, evalPath_coupon x p]
    rfl
  have hnil : nf red ([] : List (Sl C)) = ⟨[], [], []⟩ := rfl
  refine gen _ _ _ _ _ (by simp [hX, hnil]) (by simp [hX, hnil]) ?_
  simpa [hX, hnil, Function.comp_def] using
    pullW_nf_coupon (j := j) (α := α) hsb v

end Lyubashenko.Bichrome
