/-
Orientations of the edges of a trivalent diagram.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Edges
import Mathlib.SetTheory.Cardinal.Order

/-!
# Orientations of the edges of a trivalent diagram

The edges of a trivalent diagram in the lower half plane can be oriented. When each end of an edge
has a sign and each edge has ends of both signs, if it has ends at all, there is one orientation
that begins at the ends with the positive sign.

## Main results

* `Skein.WebDrawing.Numbers.IsTrivalent.exists_orientation`
-/

open Set

namespace Skein.WebDrawing

/-- Steps that can be reversed, and do not turn back, can be given signs that are opposite for a
step and its reverse. -/
theorem exists_sign {D : Type*} {r : D → D} {f : D → Option D} (hr : ∀ d, r (r d) = d)
    (hr' : ∀ d, r d ≠ d) (hf : ∀ d e, f d = some e → f (r e) = some (r d))
    (hf' : ∀ d, f d ≠ some (r d)) :
    ∃ s : D → ℤˣ, (∀ d, s (r d) = -s d) ∧ ∀ d e, f d = some e → s e = s d := by
  let R (d e : D) : Prop := f d = some e
  have hinj {d d' e : D} (h : R d e) (h' : R d' e) : d = d' := by
    have := Option.some_injective _ ((hf d e h).symm.trans (hf d' e h'))
    rw [← hr d, this, hr]
  let F (o : Option D) : Option D := o.bind f
  have key (n : ℕ) : ∀ d, F^[n] (some d) ≠ some (r d) := by
    induction n using Nat.twoStepInduction with
    | zero => exact fun d h => hr' d (Option.some_injective _ h).symm
    | one => exact hf'
    | more n ih _ =>
      intro d h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply'] at h
      obtain ⟨g, hg, hg'⟩ := Option.bind_eq_some_iff.1 h
      rcases hd : f d with _ | e
      · rw [show F (some d) = none from hd, Function.iterate_fixed rfl] at hg
        exact absurd hg (by simp)
      · rw [show F (some d) = some e from hd, hinj hg' (hf d e hd)] at hg
        exact ih e hg
  have hF {d e : D} (h : Relation.ReflTransGen R d e) : ∃ n, F^[n] (some d) = some e := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn]; exact h⟩
  let O (d : D) : Set D := {e | Relation.ReflTransGen R d e ∨ Relation.ReflTransGen R e d}
  have hO {d e : D} (h : R d e) : O d = O e := by
    ext g
    constructor
    · rintro (h' | h')
      · rcases h'.cases_head with rfl | ⟨e', h₁, h₂⟩
        exacts [.inr (.single h), .inl (Option.some_injective _ (h.symm.trans h₁) ▸ h₂)]
      · exact .inr (h'.tail h)
    · rintro (h' | h')
      · exact .inl (h'.head h)
      · rcases h'.cases_tail with rfl | ⟨d', h₁, h₂⟩
        exacts [.inl (.single h), .inr (hinj h h₂ ▸ h₁)]
  have hne (d : D) : O d ≠ O (r d) := fun h => by
    rcases (h.ge (.inl .refl) : r d ∈ O d) with h | h
    · exact (hF h).elim fun n hn => key n d hn
    · exact (hF h).elim fun n hn => key n (r d) (by rw [hn, hr])
  classical
  refine ⟨fun d => if WellOrderingRel (O d) (O (r d)) then 1 else -1, fun d => ?_, fun d e h => ?_⟩
  · beta_reduce
    rw [hr]
    rcases trichotomous_of WellOrderingRel (O d) (O (r d)) with h | h | h
    · rw [if_pos h, if_neg (asymm h)]
    · exact absurd h (hne d)
    · rw [if_pos h, if_neg (asymm h), neg_neg]
  · beta_reduce
    rw [hO h, hO (hf d e h)]

namespace Numbers

variable {W : Numbers}

/-- The strand that is joined to an end of a strand is joined to it there. -/
theorem IsTrivalent.before_before (hW : W.IsTrivalent) {x y : ℕ × ℕ} {ε : ℤˣ} (hx : x.1 ≤ W.length)
    (h : W.before (fun _ _ => ε) x = some y) : y ≠ x ∧ y.1 ≤ W.length ∧
      W.before (fun _ _ => if y.1 = x.1 then ε else -ε) y = some x := by
  obtain ⟨j, i⟩ := x
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [before, if_pos rfl] at h
    obtain - | j := j
    · simp [below] at h
    have := hW j hx
    rw [below] at h
    split_ifs at h with h₁ h₂ h₃ <;> obtain rfl := Option.some_injective _ h <;>
      simp [before, above, below] <;> grind
  · rw [before, if_neg (by decide), above] at h
    split_ifs at h with h₁ h₂ h₃ <;> obtain rfl := Option.some_injective _ h <;>
      have := hW j (not_le.1 h₁) <;> simp [before, above, below] <;> grind

/-- The edges of a trivalent diagram can be oriented. -/
theorem IsTrivalent.exists_isEdgeColouring (hW : W.IsTrivalent) :
    ∃ s : ℕ → ℕ → ℤˣ, W.IsEdgeColouring Neg.neg s := by
  let f (d : (ℕ × ℕ) × ℤˣ) : Option ((ℕ × ℕ) × ℤˣ) := if d.1.1 ≤ W.length then
    (W.before (fun _ _ => -d.2) d.1).map fun y => (y, if y.1 = d.1.1 then -d.2 else d.2) else none
  have hf (d e) (h : f d = some e) : e ≠ (d.1, -d.2) ∧ f (e.1, -e.2) = some (d.1, -d.2) := by
    obtain ⟨hd, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h₁, h₂, h₃⟩ := hW.before_before hd hy
    refine ⟨fun h => h₁ (congrArg Prod.fst h), ?_⟩
    have : - -(if y.1 = d.1.1 then -d.2 else d.2) = if y.1 = d.1.1 then -d.2 else - -d.2 := by
      split_ifs <;> simp
    simp only [f, if_pos h₂, this, h₃, Option.map_some]
    by_cases e : y.1 = d.1.1
    · rw [if_pos e.symm, if_pos e]
    · rw [if_neg (Ne.symm e), if_neg e]
  obtain ⟨s, hs, hs'⟩ := exists_sign (r := fun d => (d.1, -d.2)) (f := f) (fun d => by simp)
    (fun d h => by simpa using congrArg Prod.snd h) (fun d e h => (hf d e h).2)
    fun d h => (hf d _ h).1 rfl
  refine ⟨fun L i => s ((L, i), 1), fun j hj => ⟨fun i hi => ?_, fun i hi => ?_, fun hu => ?_,
    fun hl => ?_⟩⟩
  · exact hs' _ _ (by simp [f, before, above, hj, hj.le, hi])
  · refine hs' ((j, i + W.lower j), 1) ((j + 1, i + W.upper j), 1) ?_
    simp [f, before, above, hj, hj.le, hi, (hi.trans (Nat.le_add_right i _)).not_gt]
  · refine (hs' ((j + 1, W.left j), -1) _ ?_).trans (hs ((j + 1, W.left j), 1))
    simp [f, before, below, hu]
    omega
  · rw [← neg_eq_iff_eq_neg, ← hs]
    refine hs' ((j, W.left j), 1) _ ?_
    simp [f, before, above, hl]
    omega

/-- **Orientations with given ends.** Let the ends of the edges have signs, such that an edge with
an end has an end of the opposite sign. Then the edges can be oriented from the positive to the
negative ends. An end is given by a strand and the sign of the direction in which the strand leaves
it. -/
theorem IsTrivalent.exists_orientation (hW : W.IsTrivalent) {v : ℕ × ℕ → ℤˣ → ℤˣ}
    (hv : ∀ x ∈ W.strandIndex, ∀ δ, W.before (fun _ _ => δ) x = none → ∃ y ∈ W.strandIndex,
      ∃ δ', W.before (fun _ _ => δ') y = none ∧ W.edge y = W.edge x ∧ v y δ' = -v x δ) :
    ∃ s : ℕ → ℕ → ℤˣ, W.IsEdgeColouring Neg.neg s ∧ ∀ x ∈ W.strandIndex, ∀ δ,
      W.before (fun _ _ => δ) x = none → s x.1 x.2 = δ * v x δ := by
  obtain ⟨s, hs⟩ := hW.exists_isEdgeColouring
  have key {x y : ℕ × ℕ} (hx : x ∈ W.strandIndex) (hy : y ∈ W.strandIndex) {δ δ' : ℤˣ}
      (hxδ : W.before (fun _ _ => δ) x = none) (hyδ : W.before (fun _ _ => δ') y = none)
      (he : W.edge y = W.edge x) (h : δ' * s y.1 y.2 = δ * s x.1 x.2) : v y δ' = v x δ := by
    obtain rfl := eq_of_edge_eq hW hs hy hx hyδ hxδ he h
    rw [mul_right_cancel h]
  have hη (E : Set ℂ) : ∃ η : ℤˣ, ∀ x ∈ W.strandIndex, ∀ δ, W.before (fun _ _ => δ) x = none →
      W.edge x = E → η = v x δ * (δ * s x.1 x.2) := by
    by_cases h : ∃ x ∈ W.strandIndex, ∃ δ, W.before (fun _ _ => δ) x = none ∧ W.edge x = E
    · obtain ⟨x, hx, δ, hxδ, rfl⟩ := h
      refine ⟨v x δ * (δ * s x.1 x.2), fun y hy δ' hyδ he => ?_⟩
      by_cases h : δ' * s y.1 y.2 = δ * s x.1 x.2
      · rw [key hx hy hxδ hyδ he h, h]
      obtain ⟨z, hz, ε, hzε, hze, hvz⟩ := hv x hx δ hxδ
      have h' : ε * s z.1 z.2 ≠ δ * s x.1 x.2 := fun h' =>
        units_ne_neg_self _ ((key hx hz hxδ hzε hze h').symm.trans hvz)
      replace h := Int.units_ne_iff_eq_neg.1 h
      replace h' := Int.units_ne_iff_eq_neg.1 h'
      rw [← key hy hz hyδ hzε (hze.trans he.symm) (h'.trans h.symm), hvz, h, neg_mul_neg]
    · exact ⟨1, fun x hx δ hxδ he => absurd ⟨x, hx, δ, hxδ, he⟩ h⟩
  choose η hη using hη
  refine ⟨fun L i => s L i * η (W.edge (L, i)), fun j hj => ?_, fun x hx δ hxδ => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hs j hj
    obtain ⟨e₁, e₂, e₃, e₄⟩ := isEdgeColouring_edge hW j hj
    exact ⟨fun i hi => by simp only [h₁ i hi, e₁ i hi], fun i hi => by simp only [h₂ i hi, e₂ i hi],
      fun hu => by simp only [h₃ hu, e₃ hu, neg_mul, id], fun hl => by
        simp only [h₄ hl, e₄ hl, neg_mul, id]⟩
  · beta_reduce
    rw [hη _ x hx δ hxδ rfl, mul_left_comm, mul_left_comm (s x.1 x.2), Int.units_mul_self, mul_one,
      mul_comm]

end Numbers

end Skein.WebDrawing
