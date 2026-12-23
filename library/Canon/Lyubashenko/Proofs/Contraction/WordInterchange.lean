import Canon.Lyubashenko.Proofs.Contraction.Commute

/-!
# Words beside each other

Words of slices on separate parts of a line commute, and a family pulled back along words beside
the place where an arc is closed is closed there to the closing pulled back.

## Main results

* `Lyubashenko.Contraction.pullW_exchange`, `Lyubashenko.Contraction.closeV_words`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- Words beside each other commute. -/
theorem evalEq_exchange {s t s' t' : List (TangleEnd C)} {u v : List (Sl C)} (hu : IsPath s u t)
    (hv : IsPath s' v t') :
    Same (u.map (Slice.whisker · [] s') ++ v.map (Slice.whisker · t []))
      (v.map (Slice.whisker · s []) ++ u.map (Slice.whisker · [] t')) := by
  let du : SlicedTangle C (Box C) s t := ⟨u, hu⟩
  let dv : SlicedTangle C (Box C) s' t' := ⟨v, hv⟩
  let d := (du.whiskerRight s').comp (dv.whiskerLeft t)
  let d' := (dv.whiskerLeft s).comp (du.whiskerRight t')
  have hd : d.slices = u.map (Slice.whisker · [] s') ++ v.map (Slice.whisker · t []) := rfl
  have hd' : d'.slices = v.map (Slice.whisker · s []) ++ u.map (Slice.whisker · [] t') := rfl
  refine ⟨s ++ s', t ++ t', d.isPath, d'.isPath, ?_⟩
  change d.eval id boxMap = d'.eval id boxMap
  simp only [d, d', eval_comp, eval_whiskerLeft, eval_whiskerRight, padLeft, padRight,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc]

variable [HasZeroMorphisms C]

/-- Pulled back along words beside each other in either order. -/
theorem pullW_exchange {s t s' t' : List (TangleEnd C)} {u v : List (Sl C)} (hu : IsPath s u t)
    (hv : IsPath s' v t') (l r : List (TangleEnd C)) (K : Val C) :
    pullW (u.map (Slice.whisker · l (s' ++ r))) (pullW (v.map (Slice.whisker · (l ++ t) r)) K)
        (l ++ (s ++ (s' ++ r))) =
      pullW (v.map (Slice.whisker · (l ++ s) r)) (pullW (u.map (Slice.whisker · l (t' ++ r))) K)
        (l ++ (s ++ (s' ++ r))) := by
  have e₁ : (u.map (Slice.whisker · [] s') ++ v.map (Slice.whisker · t [])).map
      (Slice.whisker · l r) =
      u.map (Slice.whisker · l (s' ++ r)) ++ v.map (Slice.whisker · (l ++ t) r) := by
    simp [Function.comp_def, Slice.whisker]
  have e₂ : (v.map (Slice.whisker · s []) ++ u.map (Slice.whisker · [] t')).map
      (Slice.whisker · l r) =
      v.map (Slice.whisker · (l ++ s) r) ++ u.map (Slice.whisker · l (t' ++ r)) := by
    simp [Function.comp_def, Slice.whisker]
  have p₁ : IsPath (l ++ (s ++ (s' ++ r))) ((u.map (Slice.whisker · [] s') ++
      v.map (Slice.whisker · t [])).map (Slice.whisker · l r)) (l ++ (t ++ (t' ++ r))) := by
    rw [e₁]
    refine (hu.whisker l (s' ++ r)).append ?_
    simpa using hv.whisker (l ++ t) r
  have p₂ : IsPath (l ++ (s ++ (s' ++ r))) ((v.map (Slice.whisker · s []) ++
      u.map (Slice.whisker · [] t')).map (Slice.whisker · l r)) (l ++ (t ++ (t' ++ r))) := by
    rw [e₂]
    refine IsPath.append (t := l ++ (s ++ (t' ++ r))) ?_ (hu.whisker l (t' ++ r))
    simpa using hv.whisker (l ++ s) r
  have e := pullW_eq_of_evalEq (evalEq_exchange hu hv) l r p₁ p₂ K
  rw [e₁, e₂, pullW_append, pullW_append] at e
  exact e

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A family that is pulled back along words on the two sides of a pair closes to the closing
pulled back along them. -/
theorem closeV_words (hj : IsRightDualCoend F j) {l l' r r' : List (TangleEnd C)}
    {u v : List (Sl C)} (hu : IsPath l u l') (hv : IsPath r v r') (d : Bool) {K K₀ H : Val C}
    (hH : IsLift j l' r' d K H)
    (hK : ∀ X : C, K₀ (l ++ (pairLine d X X ++ r)) =
      pullW (u.map (Slice.whisker · [] (pairLine d X X ++ r)))
        (pullW (v.map (Slice.whisker · (l' ++ pairLine d X X) [])) K)
        (l ++ (pairLine d X X ++ r))) :
    closeV j α l.length d K₀ (l ++ r) =
      pullW (u.map (Slice.whisker · [] r)) (pullW (v.map (Slice.whisker · l' []))
        (closeV j α l'.length d K)) (l ++ r) := by
  let W : Val C := pullW (v.map (Slice.whisker · (l' ++ [(F, true)]) [])) H
  have key : ∀ {s : List (TangleEnd C)} (f : Box C s [(F, true)]),
      pullW [⟨l, .coupon f, r⟩] (pullW (u.map (Slice.whisker · [] ((F, true) :: r))) W)
          (l ++ (s ++ r)) =
        pullW (u.map (Slice.whisker · [] (s ++ r))) (pullW (v.map (Slice.whisker · (l' ++ s) []))
          (pullW [⟨l', .coupon f, r'⟩] H)) (l ++ (s ++ r)) := by
    intro s f
    have hc : IsPath s [(⟨[], .coupon f, []⟩ : Sl C)] [(F, true)] :=
      ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
    have e₁ := pullW_exchange hu hc [] r W
    simp only [List.nil_append, List.map_singleton, Slice.whisker, List.append_nil,
      List.singleton_append] at e₁
    refine e₁.symm.trans (pullW_congr (hu.whisker [] (s ++ r)) ?_)
    have e₂ := pullW_exchange hc hv l' [] H
    simp only [List.map_singleton, Slice.whisker, List.append_nil] at e₂
    refine eq_of_line_eq (show l' ++ (s ++ r) = l' ++ (s ++ (r ++ [])) by simp) ?_
    simpa [W, Slice.whisker] using e₂
  have hlift : IsLift j l r d K₀ (pullW (u.map (Slice.whisker · [] ((F, true) :: r))) W) := by
    intro X
    refine ((key (legBox j d X)).trans (pullW_congr (hu.whisker [] (pairLine d X X ++ r)) ?_)).trans
      (hK X).symm
    have p := hv.whisker (l' ++ pairLine d X X) []
    simp only [List.append_nil, List.append_assoc] at p
    exact pullW_congr p (hH X)
  rw [closeV_eq hj hlift]
  refine (key (s := []) (α ≫ (ρ_ F).inv)).trans (pullW_congr (hu.whisker [] r) ?_)
  have p := hv.whisker l' []
  simp only [List.append_nil] at p
  simp only [List.append_nil, List.nil_append]
  exact pullW_congr p (closeV_eq hj hH).symm

end Lyubashenko.Contraction
