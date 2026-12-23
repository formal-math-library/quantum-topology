/-
A square of single edges is a B2 basis web.
-/
import Canon.Lemmas.WebCategory.Vanishing
import Canon.Skein.Spider.B2Web
import Mathlib.Data.ZMod.Basic

/-!
# The B2 square of single edges is a basis web

A single strand carries a number modulo four, which grows by one round a face, and a double
strand leaves every vertex in one of two copies of these numbers, which a double cup joins.  Over
`ℤ/2` the loops, the internal double edge and the faces with at most three sides have state sum
zero and the square does not.
-/

open PresentedBicategory

namespace Skein.B2.Square

open PlanarWebSignature Strand

/-- The twelve labels: `0`-`3` of a single strand, `4`-`7` of a double strand leaving a vertex,
`8`-`11` of one that does not. -/
abbrev Step : Type := Fin 12

/-- The other end of a label: itself for a single strand, the other copy for a double one. -/
def bent (a : Step) : Step :=
  if a.1 < 4 then a else if a.1 < 8 then a + 4 else a - 4

/-- The labels of a strand. -/
def allowed : Strand → Step → Prop
  | .single, a => a.1 < 4
  | .double, a => 4 ≤ a.1

instance : DecidableRel allowed := fun c a => by
  cases c <;> unfold allowed <;> infer_instance

/-- The states of a trivalent vertex in its first position. -/
def corners : List (List Step) :=
  [[0, 1, 4], [1, 2, 5], [2, 3, 6], [3, 0, 7]]

/-- A number modulo four that grows round a face, on single strands. -/
def stepValue : extendedSignature.Piece → List Step → List (ZMod 2 × List Step)
  | .cup c, _ => ((List.finRange 12).filter fun a => decide (allowed c a)).map fun a => (1, [a, bent a])
  | .cap c, [a, b] => if allowed c a ∧ b = bent a then [(1, [])] else []
  | .cap _, _ => []
  | .vertex none, _ => []
  | .vertex (some i), _ => corners.map fun l => (1, l.rotate i.val)

/-- The strand model of the steps. -/
noncomputable def stepModel :
    StrandModel (ZMod 2) Piece.dom (Piece.cod (S := extendedSignature)) Step where
  ok := allowed
  loc := StateSum.locOf stepValue
  loc_mem p t ht := by
    have key : ∀ q ∈ stepValue p t, List.Forall₂ allowed p.cod q.2 := by
      intro q hq
      rcases p with c | c | (_ | i)
      · simp only [stepValue, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hq
        obtain ⟨a, ha, rfl⟩ := hq
        refine List.Forall₂.cons ha (List.Forall₂.cons ?_ List.Forall₂.nil)
        revert ha
        cases c <;> revert a <;> decide
      · have hl := List.Forall₂.length_eq ht
        match t, hl, hq with
        | [a, b], _, hq =>
          simp only [stepValue] at hq
          split_ifs at hq with hab
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            subst hq
            exact List.Forall₂.nil
          · simp at hq
      · simp [stepValue] at hq
      · simp only [stepValue, corners, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [Piece.cod, allowed]
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported (ZMod 2) _ (key q hq)

/-- The steps respect isotopy. -/
theorem step_vanishes {x y : List extendedSignature.Colour} {ρ : extendedSignature.Diagram (ZMod 2)}
    (hρ : ρ ∈ extendedSignature.isotopyRelations (ZMod 2) x y)
    {s : List Step} (hs : s ∈ stepModel.states x) :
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
      [(1, [([], .cup c, [c]), ([c], .cap (extendedSignature.dual c), [])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def, -ZMod.neg_eq_self_mod_two]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    have hi : allowed c i := (List.forall₂_cons.1 hs).1
    revert hi
    clear hs hs'
    cases c <;> revert i <;> decide +kernel
  | zigzagRight c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms stepValue
      [(1, [([c], .cup (extendedSignature.dual c), []), ([], .cap c, [c])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def, -ZMod.neg_eq_self_mod_two]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    have hi : allowed c i := (List.forall₂_cons.1 hs).1
    revert hi
    clear hs hs'
    cases c <;> revert i <;> decide +kernel
  | turn e c t h =>
    obtain rfl := List.length_eq_zero_iff.1 hs'
    refine StateSum.stateOp_eq_zero_of_evalTerms stepValue
      [(1, [([], .cup c, []), ([c], .vertex e, [c]), ([], .cap c, t ++ [c])]),
        (-1, [([], .vertex (extendedSignature.turn e), [])])] []
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def, -ZMod.neg_eq_self_mod_two]) ?_
    rcases e with _ | i
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm
      decide +kernel
    · fin_cases i <;> obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm <;> decide +kernel

/-- A square of four single edges with four double legs. -/
def squareLayers : List extendedSignature.Layer :=
  [([], .vertex (some 2), []), ([double, single, single], .vertex (some 0), []),
    ([double, single], .cap single, [single, double]),
    ([double, single], .vertex (some 1), [single, double]),
    ([double], .cap single, [double, single, single, double]),
    ([double, double, single], .vertex (some 1), [single, double]),
    ([double, double], .cap single, [double, single, single, double]),
    ([double, double, double], .cap single, [double])]

/-- The square is a web. -/
theorem square_isWeb :
    extendedSignature.IsWeb [] [double, double, double, double] squareLayers := by
  repeat' constructor

/-- The square is a basis web. -/
theorem square_isNonElliptic :
    IsNonElliptic (Quot.mk _ (⟨_, square_isWeb⟩ :
      extendedSignature.Web [] [double, double, double, double])) := by
  intro d hd
  have hi : Isotopic d (⟨_, square_isWeb⟩ :
      extendedSignature.Web [] [double, double, double, double]) := Quot.eqvGen_exact hd
  have hiso : ∀ x y ρ, ρ ∈ extendedSignature.isotopyRelations (ZMod 2) x y →
      ρ ∈ webSpan (ZMod 2) x y →
      ∀ s ∈ stepModel.states x, stateOp stepModel.loc ρ (Finsupp.single s 1) = 0 :=
    fun x y ρ hρ _ s hs => step_vanishes hρ hs
  have hne : stateOp stepModel.loc (layerProd (ZMod 2) d.1) (Finsupp.single [] 1) ≠ 0 := by
    rw [PlanarWebCategory.stateOp_eq_of_homMk_eq
      (rel := fun _ _ => (∅ : Set (extendedSignature.Diagram (ZMod 2)))) stepModel
      (fun x y ρ hρ hc τ hτ => hρ.elim (fun h => hiso x y ρ h hc τ hτ) False.elim)
      (PlanarWebCategory.homMk_eq_of_isotopic (K := ZMod 2)
        (s := (⟨[]⟩ : PlanarWebCategory extendedSignature
          fun _ _ => (∅ : Set (extendedSignature.Diagram (ZMod 2)))))
        (t := ⟨[double, double, double, double]⟩) hi) (σ := []) List.Forall₂.nil]
    rw [layerProd, show stepModel.loc = StateSum.locOf stepValue from rfl, StateSum.stateOp_prod]
    intro h
    have h' := DFunLike.congr_fun h [4, 7, 6, 5]
    rw [StateSum.toFinsupp_apply] at h'
    revert h'
    decide +kernel
  have hzero : ∀ (w : List extendedSignature.Layer) (σ : List Step),
      (∀ o ∈ (StateSum.evalTerms stepValue [((1 : ZMod 2), w)] σ).map Prod.snd,
        StateSum.coeffOf (StateSum.evalTerms stepValue [((1 : ZMod 2), w)] σ) o = 0) →
      stateOp stepModel.loc (layerProd (ZMod 2) w) (Finsupp.single σ 1) = 0 := fun w σ h =>
    StateSum.stateOp_eq_zero_of_evalTerms stepValue [((1 : ZMod 2), w)] σ (by simp [layerProd]) h
  refine ⟨?_, fun l => ?_, fun a => ?_, fun a b => ?_, fun a b e => ?_⟩ <;>
    refine not_contains_of_stateOp_eq_zero stepModel hiso (σ := []) List.Forall₂.nil hne
      fun τ hτ => hzero _ _ ?_
  all_goals obtain rfl := List.length_eq_zero_iff.1 (stepModel.length_eq hτ)
  · decide +kernel
  · cases l <;> decide +kernel
  · cases a <;> decide +kernel
  · cases a <;> cases b <;> decide +kernel
  · cases a <;> cases b <;> cases e <;> decide +kernel

end Skein.B2.Square
