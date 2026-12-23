/-
Extending grown A2 webs by pieces.
-/
import Canon.Lemmas.Skein.Spider.A2.Features
import Canon.Lemmas.Skein.Spider.A2.Leading

/-!
# Extending grown webs

The reductions of paths can be read backwards: a grown web with a cup or a fork on top is a grown
web, and so is one with an H-shaped piece on top of a pair of states that is the source of a
reduction. An H-shaped piece changes no state outside its two ends.

## Main definitions

* `Skein.A2Layers.Good`: reducible or grown up to isotopy and erasing of loops.

## Main results

* `Skein.A2Layers.Grow.extend`: a reduction read backwards.
* `Skein.A2Layers.exists_rule_before`, `Skein.A2Layers.exists_rule_after`: reductions near a
  given end.
* `Skein.A2Layers.Grow.eq_outside_hPiece`: an H-shaped piece keeps the outer states.
-/

noncomputable section

namespace Skein.A2Layers

open Finsupp

/-- A web that becomes reducible or grown by isotopy and erasing of loops. -/
def Good (l : List Layer) : Prop :=
  ∃ l', Erase [] l l' ∧ (Reducible [] l' ∨ ∃ π, Grow π l')

/-- Being good passes back along erasing and isotopy. -/
theorem Good.of_erase {l l' : List Layer} (h : Good l') (hi : Erase [] l l') : Good l :=
  let ⟨l'', h'', hc⟩ := h
  ⟨l'', hi.trans h'', hc⟩

/-- Being good depends only on the isotopy class. -/
theorem Good.of_iso {l l' : List Layer} (h : Good l') (hi : Iso [] l l') : Good l :=
  h.of_erase (.iso hi)

/-- A reducible web is good. -/
theorem Reducible.good {l : List Layer} (h : Reducible [] l) : Good l :=
  ⟨l, .iso (.refl _ _), .inl h⟩

/-- A grown web is good. -/
theorem Grow.good {π : List End} {g : List Layer} (h : Grow π g) : Good g :=
  ⟨g, .iso (.refl _ _), .inr ⟨π, h⟩⟩

/-- A good web is continued by continuing its grown form. -/
theorem Good.append {l : List Layer} (h : Good l) {a d c : List Bool}
    (hl : exec [] l = some (a ++ d ++ c)) {s : List Layer}
    (k : ∀ u σ v g, Grow (u ++ σ ++ v) g → letters u = a → letters σ = d → letters v = c →
      vertices g = vertices l → Erase [] l g → Good (g ++ shift u.length s)) :
    Good (l ++ shift a.length s) := by
  obtain ⟨g, hi, hg | ⟨π, hg⟩⟩ := h
  · exact (Reducible.good (hg.append_right _)).of_erase (hi.append_right _)
  · have hπ : letters π = a ++ d ++ c := by
      have := hg.exec_eq
      rw [← hi.exec_eq, hl] at this
      exact (Option.some.inj this).symm
    obtain ⟨u, σ, v, rfl, hu, hσ, hv⟩ := exists_of_letters_eq hπ
    have := k u σ v g hg hu hσ hv hi.vertices_eq.symm hi
    rw [← hu, List.length_map]
    exact this.of_erase (hi.append_right _)

/-- An isotopy inside a grown web. -/
theorem Grow.iso_local {a σ c : List End} {g : List Layer} (h : Grow (a ++ σ ++ c) g)
    {l l' : List Layer} (hi : Iso (letters σ) l l') :
    Iso [] (g ++ shift a.length l) (g ++ shift a.length l') := by
  have := (hi.shift (letters a) (letters c)).append_left
    (w := []) (p := g) (by simpa [letters] using h.exec_eq)
  simpa [letters] using this

/-- A feature inside a grown web. -/
theorem Grow.reducible_local {a σ c : List End} {g : List Layer} (h : Grow (a ++ σ ++ c) g)
    {l : List Layer} (hr : Reducible (letters σ) l) :
    Reducible [] (g ++ shift a.length l) := by
  have := (hr.shift (letters a) (letters c)).append_left
    (w := []) (p₀ := g) (by simpa [letters] using h.exec_eq)
  simpa [letters] using this

/-- A path with a reduction ends its growth with it. -/
theorem Grow.exists_split {a pre out c : List End} {p g : List Layer}
    (h : Grow (a ++ out ++ c) g) (hr : Rule pre out p) :
    ∃ g₀, Grow (a ++ pre ++ c) g₀ ∧ Iso [] g (g₀ ++ shift a.length p) :=
  h.exists_iso_of_step (Step.mk a c hr)

/-- The unreduced path is a path with the same ends. -/
theorem Rule.fits_up {pre out : List End} {p : List Layer} (h : Rule pre out p) {w t : ℤ × ℤ}
    (hw : 0 ≤ w) (hf : Fits w pre t) : Fits w out t := by
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨t₁, t₂⟩ := t
  cases h with
  | fork x a b c hab hc =>
    cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [Fits, weight, Prod.le_def, Prod.ext_iff] at hab hc hw hf ⊢ <;> omega
  | cup x =>
    cases x <;> simp_all [Fits, weight, Prod.le_def, Prod.ext_iff] <;> omega
  | hPiece x a b a' b' hab ha hb =>
    cases x <;> fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp_all [Fits, weight, Prod.le_def, Prod.ext_iff] <;> omega

/-- A reduction read backwards extends a grown web. -/
theorem Grow.extend {a pre out c : List End} {g p : List Layer}
    (h : Grow (a ++ pre ++ c) g) (hr : Rule pre out p) :
    Grow (a ++ out ++ c) (g ++ A2Layers.shift a.length p) := by
  obtain ⟨m, hm, hc⟩ := fits_append.1 h.fits
  obtain ⟨n, ha, hn⟩ := fits_append.1 hm
  exact h.step (Step.mk a c hr)
    (fits_append.2 ⟨m, fits_append.2 ⟨n, ha, hr.fits_up (ha.nonneg le_rfl) hn⟩, hc⟩)

/-- Every end has a fork. -/
theorem exists_rule_fork (x : Bool) (c : Fin 3) :
    ∃ a b, Rule [(!x, c)] [(x, a), (x, b)] (fork 0 x) := by
  fin_cases c
  · exact ⟨0, 1, Rule.fork x 0 1 0 (by decide) rfl⟩
  · exact ⟨0, 2, Rule.fork x 0 2 1 (by decide) rfl⟩
  · exact ⟨1, 2, Rule.fork x 1 2 2 (by decide) rfl⟩

/-- There is a reduction before a state that is not the highest. -/
theorem exists_rule_before {π : List End} (hf : Fits 0 π 0) :
    ∀ {u : List End} {e : End} {v : List End}, π = u ++ e :: v → e.2 ≠ 0 →
      ∃ a pre out c p, π = a ++ out ++ c ∧ Rule pre out p ∧ a.length < u.length := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    rintro ⟨x, j⟩ v rfl hj
    have h := hf.1
    cases x <;> fin_cases j <;> simp_all [weight, Prod.le_def]
  | append_singleton u e₀ ih =>
    intro e v hπ hj
    by_cases h₀ : e₀.2 = 0
    · obtain ⟨x, a⟩ := e₀
      obtain ⟨y, b⟩ := e
      obtain rfl : a = 0 := h₀
      by_cases hy : y = x
      · subst hy
        refine ⟨u, _, [(y, 0), (y, b)], v, _, by simp [hπ],
          Rule.fork y 0 b ⟨b - 1, by omega⟩ (Fin.pos_iff_ne_zero.2 hj) ?_, by simp⟩
        have := Fin.val_ne_of_ne hj
        simp only [Fin.val_zero] at this ⊢
        omega
      · obtain rfl : y = !x := by cases x <;> cases y <;> simp_all
        fin_cases b
        · exact absurd rfl hj
        · exact ⟨u, _, [(x, 0), (!x, 1)], v, _, by simp [hπ],
            Rule.hPiece x 0 1 1 0 (by simp) rfl rfl, by simp⟩
        · exact ⟨u, _, [(x, 0), (!x, 2)], v, _, by simp [hπ], Rule.cup x, by simp⟩
    · obtain ⟨a, pre, out, c, p, h, hr, hl⟩ := ih (e := e₀) (v := e :: v) (by simp [hπ]) h₀
      exact ⟨a, pre, out, c, p, h, hr, by simp; omega⟩

/-- There is a reduction from a highest state on. -/
theorem exists_rule_after {π u v : List End} (hf : Fits 0 π 0) {x : Bool}
    (hπ : π = u ++ (x, 0) :: v) :
    ∃ a pre out c p, π = a ++ out ++ c ∧ Rule pre out p ∧ u.length ≤ a.length := by
  subst hπ
  obtain ⟨m, hu, hv⟩ := fits_append.1 hf
  obtain ⟨a, c, pre, out, p, h, hr⟩ := exists_rule_cons (hu.nonneg le_rfl) hv
  exact ⟨u ++ a, pre, out, c, p, by simp [h], hr, by simp⟩

/-- Erasing loops scales the state sum with natural weights by a positive number. -/
theorem Erase.exists_amp_eq {w : List Bool} {l l' : List Layer} (h : Erase w l l') {σ : List End}
    (hσ : letters σ = w) :
    ∃ c : ℕ, c ≠ 0 ∧ amp unitWeights l (single σ 1) = c • amp unitWeights l' (single σ 1) := by
  induction h with
  | iso h => exact ⟨1, one_ne_zero, by rw [one_smul, h.amp_eq _ hσ]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c₁, n₁, e₁⟩ := ih₁
    obtain ⟨c₂, n₂, e₂⟩ := ih₂
    exact ⟨c₁ * c₂, Nat.mul_ne_zero n₁ n₂, by rw [e₁, e₂, smul_smul]⟩
  | @erase u v p x q hp =>
    refine ⟨3, by decide, ?_⟩
    rw [amp_append, amp_append, amp_append, ← map_nsmul]
    congr 1
    rw [amp_eq_sum, ← Finsupp.sum_single (amp unitWeights p (single σ 1)), Finsupp.smul_sum,
      Finsupp.sum_single]
    refine Finsupp.sum_congr fun τ hτ => ?_
    obtain ⟨a, c, rfl, ha, -⟩ := List.map_eq_append_iff.1
      (Option.some.inj ((letters_of_mem_support _ hτ).symm.trans (hσ.symm ▸ hp)))
    rw [show u.length = a.length by simp [← ha],
      show A2Layers.shift a.length (loopWeb x) = [(a.length, .cup x), (a.length, .cap x)] by
        simp [A2Layers.shift, loopWeb],
      amp_loop]
    simp [loopVal, unitWeights, smul_single, mul_comm]

/-- Erasing loops keeps the states of the state sum with natural weights. -/
theorem Erase.support_amp_eq {w : List Bool} {l l' : List Layer} (h : Erase w l l')
    {σ : List End} (hσ : letters σ = w) :
    (amp unitWeights l (single σ 1)).support = (amp unitWeights l' (single σ 1)).support := by
  obtain ⟨c, hc, e⟩ := h.exists_amp_eq hσ
  rw [e, support_smul_eq hc]

/-- States of a state sum with natural weights are states of the sum from a larger start. -/
theorem mem_support_amp {l : List Layer} {f : List End →₀ ℕ} {σ τ : List End}
    (hσ : σ ∈ f.support) (hτ : τ ∈ (amp unitWeights l (single σ 1)).support) :
    τ ∈ (amp unitWeights l f).support := by
  rw [mem_support_iff, amp_eq_sum, Finsupp.sum_apply, Finsupp.sum]
  intro h
  have := Finset.sum_eq_zero_iff.1 h σ hσ
  simp [mem_support_iff.1 hσ, mem_support_iff.1 hτ] at this

/-- An H-shaped piece has a state on every pair of states. -/
theorem exists_mem_support_hPiece (x : Bool) (c d : Fin 3) :
    ∃ τ, τ ∈ (amp unitWeights (hPiece 0 x) (single [(!x, c), (x, d)] 1)).support := by
  refine Finsupp.support_nonempty_iff.2 fun h => ?_
  have h' := congrArg (fun f : List End →₀ ℕ => f.sum fun _ r => r) h
  rw [amp_hPiece] at h'
  fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_three, unitWeights, sum_add_index] at h'

/-- An H-shaped piece keeps the states outside its two ends. -/
theorem Grow.eq_outside_hPiece {u v u' v' : List End} {c d : Fin 3} {σ' : List End} {x : Bool}
    {g g' : List Layer} (h : Grow (u ++ [(!x, c), (x, d)] ++ v) g)
    (h' : Grow (u' ++ σ' ++ v') g') (hu : letters u = letters u')
    (hσ : σ'.length = 2) (hv : letters v = letters v')
    (hi : Erase [] (g ++ shift u.length (hPiece 0 x)) g') : u = u' ∧ v = v' := by
  classical
  set π := u ++ [(!x, c), (x, d)] ++ v with hπdef
  have hlu : u.length = u'.length := by simpa using congrArg List.length hu
  have e := hi.support_amp_eq (σ := []) rfl
  rw [amp_append] at e
  -- from the grown form back
  have h₁ : u' ++ σ' ++ v' ∈ (amp unitWeights g' (single [] 1)).support :=
    h'.mem_support unitWeights
  rw [← e] at h₁
  obtain ⟨τ', hτ', h₁⟩ := exists_of_mem_support_amp _ h₁
  have hl : letters τ' = letters π := by
    have := (letters_of_mem_support _ hτ').symm.trans h.exec_eq
    exact Option.some.inj this
  obtain ⟨a, b, c', rfl, ha, hb, hc⟩ := exists_of_letters_eq (σ := τ') (u := letters u)
    (m := [!x, x]) (v := letters v) (by rw [hl]; simp [hπdef, letters])
  have hla : u.length = a.length := by simpa using (congrArg List.length ha).symm
  have hlb : b.length = 2 := by simpa using congrArg List.length hb
  rw [hla, amp_shift unitWeights (t := [x, !x]) (by rw [hb]; cases x <;> rfl) a c'] at h₁
  obtain ⟨mo, hmo, heq⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h₁)
  have hlmo : mo.length = 2 := by
    have := letters_of_mem_support _ hmo
    rw [hb, show exec [!x, x] (hPiece 0 x) = some [x, !x] by cases x <;> rfl] at this
    simpa using (congrArg List.length (Option.some.inj this)).symm
  simp only [List.append_assoc] at heq
  obtain ⟨ea, heq'⟩ := List.append_inj heq (hla.symm.trans hlu)
  obtain ⟨em, ec⟩ := List.append_inj heq' (hlmo.trans hσ.symm)
  subst ea em ec
  -- from the piece forward
  obtain ⟨no, hno⟩ := exists_mem_support_hPiece x c d
  have h₂ : u ++ no ++ v ∈ (amp unitWeights g' (single [] 1)).support := by
    rw [← e]
    refine mem_support_amp (h.mem_support unitWeights) ?_
    rw [hπdef, amp_shift unitWeights (t := [x, !x]) (by cases x <;> rfl) u v, mem_support_iff,
      mapDomain_apply (ctx_injective u v)]
    exact mem_support_iff.1 hno
  have hlno : no.length = 2 := by
    have := letters_of_mem_support _ hno
    rw [show exec (letters [(!x, c), (x, d)]) (hPiece 0 x) = some [x, !x] by cases x <;> rfl] at this
    simpa using (congrArg List.length (Option.some.inj this)).symm
  have b₁ := h.below_path unitWeights hτ'
  have b₂ := h'.below_path unitWeights h₂
  rw [hπdef, List.append_assoc, List.append_assoc, below_append _ _ hla,
    below_append _ _ (by simp [hlb])] at b₁
  rw [List.append_assoc, List.append_assoc, below_append _ _ hla.symm,
    below_append _ _ (by rw [hlmo, hlno])] at b₂
  obtain ⟨p₁, -, q₁⟩ := b₁
  obtain ⟨p₂, -, q₂⟩ := b₂
  obtain rfl := p₁.antisymm ha.symm (by simpa using p₂)
  refine ⟨rfl, ?_⟩
  refine q₁.antisymm hc.symm ?_
  convert q₂ using 1
  rw [wsum_of_mem_support _ hno, wsum_of_mem_support _ hmo]
  abel

end Skein.A2Layers
