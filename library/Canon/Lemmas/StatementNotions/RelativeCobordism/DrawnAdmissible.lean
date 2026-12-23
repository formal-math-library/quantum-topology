import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnLabels
import Canon.Lemmas.Tangle.Coloured.Naturality

/-!
# The undotted arcs of an admissible Kirby tangle

## Main results

* `StatementNotions.Draws.isAdmissible_iff`: a Kirby tangle is admissible if and only if each of its
  undotted arcs joins two neighbouring ends.
-/

open Function Kirby Set TangleB
open FurtherTheory.KirbyArcs (IsAdmissible Paired arcLabels_replicate)

namespace StatementNotions

/-- Labels are equal on the two ends of each pair if those in the places `2 j` and `2 j + 1` are. -/
private theorem paired_iff_getElem? {α : Type*} {n : ℕ} {x : List α} : Paired n x ↔
    x.length = 2 * n ∧ ∀ j c d, x[2 * j]? = some c → x[2 * j + 1]? = some d → c = d := by
  induction n generalizing x with
  | zero => exact ⟨by rintro rfl; simp, fun h => List.length_eq_zero_iff.1 h.1⟩
  | succ n ih =>
    constructor
    · rintro ⟨x, c, rfl, hx⟩
      obtain ⟨hl, hx⟩ := ih.1 hx
      refine ⟨by simp [hl, mul_add], fun j d d' h h' => ?_⟩
      rw [List.getElem?_append, hl] at h h'
      rcases lt_trichotomy j n with hj | rfl | hj
      · rw [if_pos (by omega)] at h h'
        exact hx j d d' h h'
      · simp_all
      · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega)] at h
        simp at h
    · rintro ⟨hl, hx⟩
      obtain ⟨c, d, h⟩ := List.length_eq_two.1
        (show (x.drop (2 * n)).length = 2 by simp [hl, mul_add])
      obtain ⟨y, rfl⟩ : ∃ y, x = y ++ [c, d] := ⟨_, h ▸ (List.take_append_drop (2 * n) x).symm⟩
      have hl' : y.length = 2 * n := by simpa [mul_add] using hl
      obtain rfl := hx n c d (by simp [hl']) (by simp [← hl'])
      refine ⟨y, c, rfl, ih.2 ⟨hl', fun j d d' h h' => hx j d d' ?_ ?_⟩⟩
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h').1, h']

private theorem apply_true_eq_apply_false {α β : Type*} {f : α × Bool → β} {e e' : α × Bool}
    (h : e.1 = e'.1) (hne : e ≠ e') (hf : f e = f e') : f (e.1, true) = f (e.1, false) := by
  obtain ⟨i, r⟩ := e
  obtain ⟨_, r'⟩ := e'
  obtain rfl : i = _ := h
  cases r <;> cases r'
  exacts [absurd rfl hne, hf.symm, hf, absurd rfl hne]

variable {a c m k l : ℕ} {D : KirbyDiagram k l} {K : KirbyTangle a c m}

/-- **A Kirby tangle is admissible** if and only if it has an even number of ends on the bottom and
on the top, and an undotted arc joins the first end there to the second, one the third to the fourth
and so on. -/
theorem Draws.isAdmissible_iff (h : Draws D K) : IsAdmissible D ↔ Even k ∧ Even l ∧
    ∀ b j e e', (K.faceEnds b)[2 * j]? = some e → (K.faceEnds b)[2 * j + 1]? = some e' →
      e.1 = e'.1 := by
  have hlen (b) : (K.faceEnds b).length = cond b l k := by
    obtain ⟨κ, -, hx, hy⟩ := h.admits_iff.2 (arcLabels_replicate 0 D)
    cases b
    · simpa [ptWord] using congrArg List.length hx
    · simpa [ptWord] using congrArg List.length hy
  constructor
  · rintro ⟨s, t, rfl, rfl, hD⟩
    refine ⟨even_two_mul s, even_two_mul t, fun b j e e' he he' => Fin.ext ?_⟩
    let κ := K.ptCol (fun i => (i : ℕ)) 0
    have hκ (e : Fin a × Bool) : κ (K.endPoint e) = e.1 := K.ptCol_arc _ _ _ (by cases e.2 <;> simp)
    have hw := (hD _ _).1 (h.admits_iff.1 ⟨κ, K.isColouring_ptCol _ _, rfl, rfl⟩)
    have (n) (h : Paired n ((K.ptWord κ b).map Prod.fst)) : (e.1 : ℕ) = e'.1 :=
      (paired_iff_getElem?.1 h).2 j e.1 e'.1 (by simp [ptWord, he, hκ]) (by simp [ptWord, he', hκ])
    cases b
    exacts [this _ hw.1, this _ hw.2]
  rintro ⟨⟨s, rfl⟩, ⟨t, rfl⟩, hK⟩
  refine ⟨s, t, (two_mul s).symm, (two_mul t).symm, fun x y => h.admits_iff.symm.trans ⟨?_, ?_⟩⟩
  · rintro ⟨κ, hκ, rfl, rfl⟩
    have h (e : Fin a × Bool) : κ (K.endPoint e) = κ (K.arc e.1 0) :=
      hκ.1 _ _ (by cases e.2 <;> simp)
    have (b n) (hn : (K.faceEnds b).length = n + n) : Paired n ((K.ptWord κ b).map Prod.fst) := by
      refine paired_iff_getElem?.2 ⟨by simp [ptWord, hn, two_mul], fun j u v hu hv => ?_⟩
      simp only [ptWord, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at hu hv
      obtain ⟨e, he, rfl⟩ := hu
      obtain ⟨e', he', rfl⟩ := hv
      simp [h, hK b j e e' he he']
    exact ⟨this false s (hlen _), this true t (hlen _)⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨hxl, hx⟩ := paired_iff_getElem?.1 hx
    obtain ⟨hyl, hy⟩ := paired_iff_getElem?.1 hy
    -- the labels of the ends
    obtain ⟨f, rfl, rfl⟩ : ∃ f : Fin a × Bool → ℕ,
        (K.faceEnds false).map f = x ∧ (K.faceEnds true).map f = y := by
      have hn : (K.faceEnds false ++ K.faceEnds true).Nodup :=
        (K.nodup_faceEnds _).append (K.nodup_faceEnds _) fun e he he' => Bool.false_ne_true
          (((K.mem_faceEnds _ e).1 he).1 (((K.mem_faceEnds _ e).1 he').2 rfl))
      have hl : (K.faceEnds false ++ K.faceEnds true).length = (x ++ y).length := by
        rw [List.length_append, List.length_append, hlen, hlen, hxl, hyl, two_mul, two_mul]
        rfl
      refine ⟨extend (K.faceEnds false ++ K.faceEnds true).get
        (fun i => (x ++ y).get (i.cast hl)) 0, List.append_inj ?_ ?_⟩
      · rw [← List.map_append]
        refine List.ext_getElem ((List.length_map _).trans hl) fun n h₁ h₂ => ?_
        rw [List.getElem_map]
        exact (List.nodup_iff_injective_get.1 hn).extend_apply _ _ ⟨n, hl ▸ h₂⟩
      · rw [List.length_map, hlen, hxl, two_mul]
        rfl
    have hf (b j e e') (he : (K.faceEnds b)[2 * j]? = some e)
        (he' : (K.faceEnds b)[2 * j + 1]? = some e') : f e = f e' := by
      cases b
      · exact hx j _ _ (by rw [List.getElem?_map, he]; rfl) (by rw [List.getElem?_map, he']; rfl)
      · exact hy j _ _ (by rw [List.getElem?_map, he]; rfl) (by rw [List.getElem?_map, he']; rfl)
    -- the two ends of an arc have the same label
    have hi (i) : f (i, true) = f (i, false) := by
      obtain ⟨b, hb⟩ : ∃ b, (i, false) ∈ K.faceEnds b := ⟨_, K.mem_faceEnds_decide _⟩
      obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hb
      have hj : 2 * (n / 2) + 1 < (K.faceEnds b).length := by
        rw [hlen] at hn ⊢
        cases b <;> simp only [cond_true, cond_false] at hn ⊢ <;> omega
      have h₀ := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hj)
      have h₁ := List.getElem?_eq_getElem hj
      have h₂ := hK b _ _ _ h₀ h₁
      have h := apply_true_eq_apply_false h₂
        (fun e => by have := (K.nodup_faceEnds b).getElem_inj_iff.1 e; omega) (hf b _ _ _ h₀ h₁)
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · simp only [show 2 * (n / 2) = n by omega, he] at h
        exact h
      · simp only [h₂, show 2 * (n / 2) + 1 = n by omega, he] at h
        exact h
    have hc (e : Fin a × Bool) : K.ptCol (fun i => f (i, false)) 0 (K.endPoint e) = f e := by
      refine (K.ptCol_arc _ _ _ (by cases e.2 <;> simp)).trans ?_
      obtain ⟨i, _ | _⟩ := e
      exacts [rfl, (hi i).symm]
    exact ⟨K.ptCol (fun i => f (i, false)) 0, K.isColouring_ptCol _ _, by simp [ptWord, hc],
      by simp [ptWord, hc]⟩

end StatementNotions
