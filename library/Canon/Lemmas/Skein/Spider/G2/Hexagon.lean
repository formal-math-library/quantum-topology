/-
The hexagon is a non-elliptic G2 web.
-/
import Canon.Lemmas.WebCategory.Vanishing
import Canon.Skein.Spider.G2Web
import Mathlib.Data.ZMod.Basic

/-!
# The G2 hexagon is non-elliptic

A strand carries an orientation and a number modulo three, which grows by one round a face.
Over `ℤ/3` the loop and all faces with at most five sides have state sum zero and the hexagon
does not.
-/

open PresentedBicategory

namespace Skein.G2.Hexagon

open PlanarWebSignature

/-- The six states of a vertex. -/
def corners : List (List (Fin 6)) :=
  [[0, 1, 2], [1, 2, 0], [2, 0, 1], [3, 4, 5], [4, 5, 3], [5, 3, 4]]

/-- Labels with an orientation and a number modulo three, which grows round a face. -/
def stepValue : singleSignature.Piece → List (Fin 6) → List (ZMod 3 × List (Fin 6))
  | .cup _, _ => (List.finRange 6).map fun a => (1, [a, a + 3])
  | .cap _, [a, b] => if b = a + 3 then [(1, [])] else []
  | .cap _, _ => []
  | .vertex _, _ => corners.map fun l => (1, l)

/-- The strand model of the steps. -/
noncomputable def stepModel :
    StrandModel (ZMod 3) Piece.dom (Piece.cod (S := singleSignature)) (Fin 6) where
  ok _ _ := True
  loc := StateSum.locOf stepValue
  loc_mem p t _ := by
    have key : ∀ q ∈ stepValue p t, q.2.length = p.cod.length := by
      intro q hq
      rcases p with c | c | e
      · simp only [stepValue, List.mem_map] at hq
        obtain ⟨a, -, rfl⟩ := hq
        rfl
      · match t, hq with
        | [a, b], hq =>
          simp only [stepValue] at hq
          split_ifs at hq with hab
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            subst hq
            rfl
          · simp at hq
        | [], hq => simp [stepValue] at hq
        | [_], hq => simp [stepValue] at hq
        | _ :: _ :: _ :: _, hq => simp [stepValue] at hq
      · simp only [stepValue, List.mem_map] at hq
        obtain ⟨l, hl, rfl⟩ := hq
        cases e
        revert l
        decide
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported (ZMod 3) _
      (List.forall₂_iff_get.2 ⟨(key q hq).symm, fun _ _ _ => trivial⟩)

/-- The steps respect isotopy. -/
theorem step_vanishes {x y : List singleSignature.Colour} {ρ : singleSignature.Diagram (ZMod 3)}
    (hρ : ρ ∈ singleSignature.isotopyRelations (ZMod 3) x y)
    {s : List (Fin 6)} (hs : s ∈ stepModel.states x) :
    stateOp stepModel.loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := (List.Forall₂.length_eq hs).symm
  obtain ⟨u, w, hm, rfl⟩ := hρ
  cases hm with
  | exchange a p b p' c =>
    refine stepModel.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (y := a ++ p.cod ++ b ++ p'.cod ++ c)
      ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
        by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
        by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
        by simp [isDiag_nil_iff]⟩, ?_⟩ hs
    simp [layerProd]
  | zigzagLeft c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms stepValue
      [(1, [([], .cup c, [c]), ([c], .cap c, [])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    cases c
    fin_cases i <;> decide
  | zigzagRight c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms stepValue
      [(1, [([c], .cup c, []), ([], .cap c, [c])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    cases c
    fin_cases i <;> decide
  | turn e c t h =>
    obtain rfl := List.length_eq_zero_iff.1 hs'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm
    refine StateSum.stateOp_eq_zero_of_evalTerms stepValue
      [(1, [([], .cup (), []), ([()], .vertex e, [()]), ([], .cap (), [(), (), ()])]),
        (-1, [([], .vertex e, [])])] []
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    cases e
    decide +kernel

/-- The hexagon is a web. -/
theorem hexagon_isWeb : singleSignature.IsWeb [] (strands 6) (polygonLayers 4) := by
  repeat' constructor

/-- The hexagon is non-elliptic. -/
theorem hexagon_isNonElliptic :
    IsNonElliptic (Quot.mk _ (⟨_, hexagon_isWeb⟩ : singleSignature.Web [] (strands 6))) := by
  intro d hd
  have hi : Isotopic d (⟨_, hexagon_isWeb⟩ : singleSignature.Web [] (strands 6)) :=
      Quot.eqvGen_exact hd
  have hiso : ∀ x y ρ, ρ ∈ singleSignature.isotopyRelations (ZMod 3) x y →
      ρ ∈ webSpan (ZMod 3) x y →
      ∀ s ∈ stepModel.states x, stateOp stepModel.loc ρ (Finsupp.single s 1) = 0 :=
    fun x y ρ hρ _ s hs => step_vanishes hρ hs
  have hne : stateOp stepModel.loc (layerProd (ZMod 3) d.1) (Finsupp.single [] 1) ≠ 0 := by
    rw [PlanarWebCategory.stateOp_eq_of_homMk_eq
      (rel := fun _ _ => (∅ : Set (singleSignature.Diagram (ZMod 3)))) stepModel
      (fun x y ρ hρ hc τ hτ => hρ.elim (fun h => hiso x y ρ h hc τ hτ) False.elim)
      (PlanarWebCategory.homMk_eq_of_isotopic (K := ZMod 3)
        (s := (⟨[]⟩ : PlanarWebCategory singleSignature fun _ _ =>
            (∅ : Set (singleSignature.Diagram (ZMod 3)))))
        (t := ⟨strands 6⟩) hi) (σ := []) List.Forall₂.nil]
    rw [layerProd, show stepModel.loc = StateSum.locOf stepValue from rfl, StateSum.stateOp_prod]
    intro h
    have h' := DFunLike.congr_fun h [0, 5, 1, 3, 2, 4]
    rw [StateSum.toFinsupp_apply] at h'
    revert h'
    decide +kernel
  have hzero : ∀ (w : List singleSignature.Layer) (σ : List (Fin 6)),
      (∀ o ∈ (StateSum.evalTerms stepValue [((1 : ZMod 3), w)] σ).map Prod.snd,
        StateSum.coeffOf (StateSum.evalTerms stepValue [((1 : ZMod 3), w)] σ) o = 0) →
      stateOp stepModel.loc (layerProd (ZMod 3) w) (Finsupp.single σ 1) = 0 := fun w σ h =>
    StateSum.stateOp_eq_zero_of_evalTerms stepValue [((1 : ZMod 3), w)] σ (by simp [layerProd]) h
  refine ⟨?_, ?_, ?_, fun m => ?_⟩ <;>
    refine not_contains_of_stateOp_eq_zero stepModel hiso (σ := []) List.Forall₂.nil hne
      fun τ hτ => hzero _ _ ?_
  · obtain rfl := List.length_eq_zero_iff.1 (stepModel.length_eq hτ)
    decide +kernel
  · obtain rfl := List.length_eq_zero_iff.1 (stepModel.length_eq hτ)
    decide +kernel
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 (stepModel.length_eq hτ)
    fin_cases i <;> decide +kernel
  · obtain rfl := List.length_eq_zero_iff.1 (stepModel.length_eq hτ)
    fin_cases m <;> decide +kernel

end Skein.G2.Hexagon
