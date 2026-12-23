/-
The hexagon is a non-elliptic A2 web.
-/
import Canon.Lemmas.WebCategory.Vanishing
import Canon.Skein.Spider.A2Web
import Mathlib.Data.ZMod.Basic

/-!
# The A2 hexagon is non-elliptic

A strand carries a number modulo three, which grows by one round a face.  Over `ℤ/3` the loop,
the bigon and the square have state sum zero and the hexagon does not.
-/

open PresentedBicategory

namespace Skein.A2.Hexagon

open PlanarWebSignature

/-- The three states of a vertex. -/
def corners : List (List (Fin 3)) :=
  [[0, 1, 2], [1, 2, 0], [2, 0, 1]]

/-- A number modulo three that grows round a face. -/
def stepValue : signature.Piece → List (Fin 3) → List (ZMod 3 × List (Fin 3))
  | .cup _, _ => (List.finRange 3).map fun a => (1, [a, a])
  | .cap _, [a, b] => if b = a then [(1, [])] else []
  | .cap _, _ => []
  | .vertex _, _ => corners.map fun l => (1, l)

/-- The strand model of the steps. -/
noncomputable def stepModel :
    StrandModel (ZMod 3) Piece.dom (Piece.cod (S := signature)) (Fin 3) where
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
        rcases Int.units_eq_one_or e with rfl | rfl <;> revert l <;> decide
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported (ZMod 3) _
      (List.forall₂_iff_get.2 ⟨(key q hq).symm, fun _ _ _ => trivial⟩)

/-- The steps respect isotopy. -/
theorem step_vanishes {x y : List signature.Colour} {ρ : signature.Diagram (ZMod 3)}
    (hρ : ρ ∈ signature.isotopyRelations (ZMod 3) x y)
    {s : List (Fin 3)} (hs : s ∈ stepModel.states x) :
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
      [(1, [([], .cup c, [c]), ([c], .cap (signature.dual c), [])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    rcases Int.units_eq_one_or c with rfl | rfl <;> fin_cases i <;> decide
  | zigzagRight c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms stepValue
      [(1, [([c], .cup (signature.dual c), []), ([], .cap c, [c])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    rcases Int.units_eq_one_or c with rfl | rfl <;> fin_cases i <;> decide
  | turn e c t h =>
    obtain rfl := List.length_eq_zero_iff.1 hs'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm
    refine StateSum.stateOp_eq_zero_of_evalTerms stepValue
      [(1, [([], .cup (-c), []), ([-c], .vertex c, [c]), ([], .cap (-c), [c, c, c])]),
        (-1, [([], .vertex c, [])])] []
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    rcases Int.units_eq_one_or c with rfl | rfl <;> decide +kernel

/-- A hexagon with six legs of alternating signs. -/
def hexagonLayers (e : ℤˣ) : List signature.Layer :=
  [([], .vertex e, []), ([e, e, e], .vertex (-e), []), ([e, e], .cap e, [-e, -e]),
    ([e, e], .vertex (-e), [-e, -e]), ([e], .cap e, [-e, -e, -e, -e]),
    ([e, -e, -e], .vertex e, [-e, -e]), ([e, -e], .cap (-e), [e, e, -e, -e]),
    ([e, -e, e, e], .vertex (-e), [-e, -e]), ([e, -e, e], .cap e, [-e, -e, -e, -e]),
    ([e, -e, e, -e, -e], .vertex e, [-e, -e]), ([e, -e, e, -e], .cap (-e), [e, e, -e, -e]),
    ([e, -e, e, -e, e], .cap e, [-e])]

/-- The hexagon is a web. -/
theorem hexagon_isWeb (e : ℤˣ) :
    signature.IsWeb [] [e, -e, e, -e, e, -e] (hexagonLayers e) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> (repeat' constructor)

/-- The hexagon is non-elliptic. -/
theorem hexagon_isNonElliptic (e : ℤˣ) :
    IsNonElliptic (Quot.mk _ (⟨_, hexagon_isWeb e⟩ : signature.Web [] [e, -e, e, -e, e, -e])) := by
  intro d hd u
  have hi : Isotopic d (⟨_, hexagon_isWeb e⟩ : signature.Web [] [e, -e, e, -e, e, -e]) :=
    Quot.eqvGen_exact hd
  have hiso : ∀ x y ρ, ρ ∈ signature.isotopyRelations (ZMod 3) x y →
      ρ ∈ webSpan (ZMod 3) x y →
      ∀ s ∈ stepModel.states x, stateOp stepModel.loc ρ (Finsupp.single s 1) = 0 :=
    fun x y ρ hρ _ s hs => step_vanishes hρ hs
  have hne : stateOp stepModel.loc (layerProd (ZMod 3) d.1) (Finsupp.single [] 1) ≠ 0 := by
    rw [PlanarWebCategory.stateOp_eq_of_homMk_eq
      (rel := fun _ _ => (∅ : Set (signature.Diagram (ZMod 3)))) stepModel
      (fun x y ρ hρ hc τ hτ => hρ.elim (fun h => hiso x y ρ h hc τ hτ) False.elim)
      (PlanarWebCategory.homMk_eq_of_isotopic (K := ZMod 3)
        (s := (⟨[]⟩ : PlanarWebCategory signature fun _ _ => (∅ : Set (signature.Diagram (ZMod 3)))))
        (t := ⟨[e, -e, e, -e, e, -e]⟩) hi) (σ := []) List.Forall₂.nil]
    rw [layerProd, show stepModel.loc = StateSum.locOf stepValue from rfl, StateSum.stateOp_prod]
    intro h
    have h' := DFunLike.congr_fun h [0, 2, 1, 0, 2, 1]
    rw [StateSum.toFinsupp_apply] at h'
    rcases Int.units_eq_one_or e with rfl | rfl <;> revert h' <;> decide +kernel
  have hzero : ∀ (w : List signature.Layer) (σ : List (Fin 3)),
      (∀ o ∈ (StateSum.evalTerms stepValue [((1 : ZMod 3), w)] σ).map Prod.snd,
        StateSum.coeffOf (StateSum.evalTerms stepValue [((1 : ZMod 3), w)] σ) o = 0) →
      stateOp stepModel.loc (layerProd (ZMod 3) w) (Finsupp.single σ 1) = 0 := fun w σ h =>
    StateSum.stateOp_eq_zero_of_evalTerms stepValue [((1 : ZMod 3), w)] σ (by simp [layerProd]) h
  refine ⟨?_, ?_, ?_⟩ <;>
    refine not_contains_of_stateOp_eq_zero stepModel hiso (σ := []) List.Forall₂.nil hne
      fun τ hτ => hzero _ _ ?_
  · obtain rfl := List.length_eq_zero_iff.1 (stepModel.length_eq hτ)
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide +kernel
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 (stepModel.length_eq hτ)
    rcases Int.units_eq_one_or u with rfl | rfl <;> fin_cases i <;> decide +kernel
  · obtain rfl := List.length_eq_zero_iff.1 (stepModel.length_eq hτ)
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide +kernel

end Skein.A2.Hexagon
