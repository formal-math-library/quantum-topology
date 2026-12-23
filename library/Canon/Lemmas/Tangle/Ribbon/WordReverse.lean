/-
The diagram of a tangle with some components reversed.
-/
import Canon.Lemmas.Skein.Biangle.ClassValue
import Canon.Lemmas.Tangle.FramedRelations
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard
import Canon.Lemmas.Tangle.Ribbon.WordTops
import Canon.Lemmas.Tangle.WordStack

/-!
# Diagrams of reversed tangles

The diagram of a tangle with some components reversed has the same nodes at the same places,
only the directions of the strands change: it reads a word with the same picture.

## Main statements

* `TangleB.IsMorseWord.exists_reverse`: the diagram of a tangle with some components reversed
  reads a word with the same picture, between sign words of the same lengths.
* `TangleB.HasVerticalEnds.reverse`: vertical ends stay vertical.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-! ### Points and velocities of a reversed tangle -/

/-- A point of a tangle with some components reversed, with its velocity, is a point of the
tangle with its velocity or with the opposite velocity. -/
theorem exists_mem_jets_of_mem_jets_reverse_neg (T : TangleB a c) (s : Fin a → Bool)
    (r : Fin c → Bool) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (T.reverse s r).jets) :
    ∃ v, (j.1, v) ∈ T.jets ∧ (j.2 = v ∨ j.2 = -v) := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · refine ⟨deriv (T.arc i) (revParam (s i) t),
      Or.inl ⟨i, revParam (s i) t, revParam_mem_Icc (s i) ht, rfl⟩, ?_⟩
    have h := deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp)) t
    change deriv (fun t => T.arc i (revParam (s i) t)) t = _ ∨
      deriv (fun t => T.arc i (revParam (s i) t)) t = _
    rw [h]
    cases s i <;> simp
  · refine ⟨deriv (T.circle k) (negParam (r k) t), Or.inr ⟨k, negParam (r k) t, rfl⟩, ?_⟩
    have h := deriv_comp_negParam (r k) (T.circle k) t
    change deriv (fun t => T.circle k (negParam (r k) t)) t = _ ∨
      deriv (fun t => T.circle k (negParam (r k) t)) t = _
    rw [h]
    cases r k <;> simp

/-- A point of a tangle, with its velocity, is a point of the tangle with some components
reversed, with its velocity or with the opposite velocity. -/
theorem exists_mem_jets_reverse_of_mem_jets (T : TangleB a c) (s : Fin a → Bool)
    (r : Fin c → Bool) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) :
    ∃ v, (j.1, v) ∈ (T.reverse s r).jets ∧ (j.2 = v ∨ j.2 = -v) := by
  have hj' : j ∈ ((T.reverse s r).reverse s r).jets := by
    rw [reverse_reverse]
    exact hj
  exact exists_mem_jets_of_mem_jets_reverse_neg (T.reverse s r) s r hj'

/-! ### The levels of the diagram of a reversed tangle -/

/-- A level without points over the ends of the window stays such when components are
reversed. -/
theorem IsClearLevel.reverse {T : TangleB a c} {x₀ x₁ z : ℝ} (h : T.IsClearLevel x₀ x₁ z)
    (s : Fin a → Bool) (r : Fin c → Bool) : (T.reverse s r).IsClearLevel x₀ x₁ z := by
  intro j hj hz
  obtain ⟨v, hv, -⟩ := T.exists_mem_jets_of_mem_jets_reverse_neg s r hj
  exact h (j.1, v) hv hz

/-- A level of the diagram that reads a sign word reads a sign word of the same length when
components are reversed: the points of the level are the same, with other directions. -/
theorem IsStrandWord.exists_reverse {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l) (s : Fin a → Bool) (r : Fin c → Bool) :
    ∃ l', (T.reverse s r).IsStrandWord x₀ x₁ z l' ∧ l'.length = l.length := by
  obtain ⟨js, hm, hp, hr, rfl⟩ := h
  have hex : ∀ j ∈ js, ∃ v, (j.1, v) ∈ (T.reverse s r).jets ∧ (j.2 = v ∨ j.2 = -v) :=
    fun j hj => T.exists_mem_jets_reverse_of_mem_jets s r ((hm j).1 hj).1
  choose! f hf using hex
  refine ⟨jetSigns (js.map fun j => (j.1, f j)),
    ⟨js.map fun j => (j.1, f j), fun j' => ?_, List.pairwise_map.2 hp, fun j' hj' => ?_, rfl⟩,
    by simp [jetSigns]⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨-, hj2, hj3, hj4⟩ := (hm j).1 hj
      exact ⟨(hf j hj).1, hj2, hj3, hj4⟩
    · rintro ⟨hj1, hj2, hj3, hj4⟩
      obtain ⟨v, hv, -⟩ := T.exists_mem_jets_of_mem_jets_reverse_neg s r hj1
      have hjs : (j'.1, v) ∈ js := (hm _).2 ⟨hv, hj2, hj3, hj4⟩
      exact ⟨(j'.1, v), hjs, Prod.ext rfl (snd_eq_of_mem_jets (hf _ hjs).1 hj1 rfl)⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    have h0 := hr j hj
    rcases (hf j hj).2 with e | e
    · rwa [e] at h0
    · rw [e] at h0
      simpa using h0

/-- A regular level of the diagram that reads a sign word is regular and reads a sign word of
the same length when components are reversed. -/
theorem IsLevelWord.exists_reverse {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsLevelWord x₀ x₁ z l) (s : Fin a → Bool) (r : Fin c → Bool) :
    ∃ l', (T.reverse s r).IsLevelWord x₀ x₁ z l' ∧ l'.length = l.length := by
  obtain ⟨l', hl', e⟩ := h.2.exists_reverse s r
  exact ⟨l', ⟨h.1.reverse s r, hl'⟩, e⟩

/-! ### The nodes of the diagram of a reversed tangle -/

/-- A crossing of the diagram is a crossing of the same kind, with other directions of its two
branches, when components are reversed. -/
theorem IsCross.exists_reverse {T : TangleB a c} {q : ℝ × ℝ} {p s t : Bool}
    (h : T.IsCross q p s t) (σ : Fin a → Bool) (ρ : Fin c → Bool) :
    ∃ s' t', (T.reverse σ ρ).IsCross q p s' t' := by
  obtain ⟨j, hj, j', hj', hq, hq', hne, hall, h0, h0', hslope, hp, -, -⟩ := h
  have key : ∀ {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}, j ∈ T.jets → j.2.2.2 ≠ 0 →
      ∃ v, (j.1, v) ∈ (T.reverse σ ρ).jets ∧ v.2.2 ≠ 0 ∧ v.1 / v.2.2 = j.2.1 / j.2.2.2 := by
    intro j hj h0
    obtain ⟨v, hv, e⟩ := T.exists_mem_jets_reverse_of_mem_jets σ ρ hj
    refine ⟨v, hv, ?_⟩
    rcases e with e | e
    · rw [← e]
      exact ⟨h0, rfl⟩
    · rw [e] at h0 ⊢
      refine ⟨by simpa using h0, ?_⟩
      simp [neg_div_neg_eq]
  obtain ⟨v, hv, hv0, hvs⟩ := key hj h0
  obtain ⟨v', hv', hv0', hvs'⟩ := key hj' h0'
  refine ⟨decide (v.2.2 < 0), decide (v'.2.2 < 0), (j.1, v), hv, (j'.1, v'), hv', hq, hq', hne,
    fun j'' hj'' hq'' => ?_, hv0, hv0', ?_, hp, by simp, by simp⟩
  · obtain ⟨u, hu, -⟩ := T.exists_mem_jets_of_mem_jets_reverse_neg σ ρ hj''
    exact hall (j''.1, u) hu hq''
  · change v'.1 / v'.2.2 < v.1 / v.2.2
    rw [hvs, hvs']
    exact hslope

/-- A turning point of a curve is one of the curve run backwards, `τ ↦ γ (b - τ)`: the point is
the same, the velocity is the opposite one, and the second derivative of the height is the
same. -/
theorem turn_comp_const_sub (γ : ℝ → ℝ × ℝ × ℝ) (b t : ℝ) :
    γ (b - (b - t)) = γ t ∧ deriv (fun τ => γ (b - τ)) (b - t) = -deriv γ t ∧
      iteratedDeriv 2 (fun τ => (γ (b - τ)).2.2) (b - t) =
        iteratedDeriv 2 (fun τ => (γ τ).2.2) t := by
  refine ⟨by rw [sub_sub_cancel], ?_, ?_⟩
  · rw [deriv_comp_const_sub, sub_sub_cancel]
  · rw [iteratedDeriv_comp_const_sub (n := 2) (f := fun τ => (γ τ).2.2) (s := b)]
    simp

/-- A turning point of the diagram is a turning point of the same kind, passed in the same or in
the other direction, when components are reversed. -/
theorem IsTurn.exists_reverse {T : TangleB a c} {q : ℝ × ℝ} {top sgn : Bool}
    (h : T.IsTurn q top sgn) (σ : Fin a → Bool) (ρ : Fin c → Bool) :
    ∃ sgn', (T.reverse σ ρ).IsTurn q top sgn' := by
  obtain ⟨κ, t, ht, hq, hd, h2, hx, -, hall⟩ := h
  -- the parameter of the turning point on the reversed component
  have key : ∃ t' ∈ familyDomain (a := a) (c := c) κ,
      (T.reverse σ ρ).comp κ t' = T.comp κ t ∧
      (deriv ((T.reverse σ ρ).comp κ) t' = deriv (T.comp κ) t ∨
        deriv ((T.reverse σ ρ).comp κ) t' = -deriv (T.comp κ) t) ∧
      iteratedDeriv 2 (fun τ => ((T.reverse σ ρ).comp κ τ).2.2) t' =
        iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t := by
    rcases κ with i | k
    · cases hσ : σ i
      · have e : (T.reverse σ ρ).comp (Sum.inl i) = T.comp (Sum.inl i) := by
          funext τ
          change T.arc i (revParam (σ i) τ) = T.arc i τ
          rw [hσ]
          rfl
        exact ⟨t, ht, by rw [e], Or.inl (by rw [e]), by rw [e]⟩
      · have e : (T.reverse σ ρ).comp (Sum.inl i) = fun τ => T.arc i (1 - τ) := by
          funext τ
          change T.arc i (revParam (σ i) τ) = T.arc i (1 - τ)
          rw [hσ]
          rfl
        obtain ⟨e1, e2, e3⟩ := turn_comp_const_sub (T.arc i) 1 t
        refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, Or.inr ?_, ?_⟩
        · rw [e]
          exact e1
        · rw [e]
          exact e2
        · rw [e]
          exact e3
    · cases hρ : ρ k
      · have e : (T.reverse σ ρ).comp (Sum.inr k) = T.comp (Sum.inr k) := by
          funext τ
          change T.circle k (negParam (ρ k) τ) = T.circle k τ
          rw [hρ]
          rfl
        exact ⟨t, ht, by rw [e], Or.inl (by rw [e]), by rw [e]⟩
      · have e : (T.reverse σ ρ).comp (Sum.inr k) = fun τ => T.circle k (0 - τ) := by
          funext τ
          change T.circle k (negParam (ρ k) τ) = T.circle k (0 - τ)
          rw [hρ, zero_sub]
          rfl
        obtain ⟨e1, e2, e3⟩ := turn_comp_const_sub (T.circle k) 0 t
        refine ⟨0 - t, mem_univ _, ?_, Or.inr ?_, ?_⟩
        · rw [e]
          exact e1
        · rw [e]
          exact e2
        · rw [e]
          exact e3
  obtain ⟨t', ht', e1, e2, e3⟩ := key
  have hd' : (deriv ((T.reverse σ ρ).comp κ) t').2.2 = 0 := by
    rcases e2 with e | e
    · rw [e]
      exact hd
    · rw [e]
      simpa using hd
  have hx' : (deriv ((T.reverse σ ρ).comp κ) t').1 ≠ 0 := by
    rcases e2 with e | e
    · rw [e]
      exact hx
    · rw [e]
      simpa using hx
  refine ⟨decide (0 < (deriv ((T.reverse σ ρ).comp κ) t').1), κ, t', ht', by rw [e1]; exact hq,
    hd', by rw [e3]; exact h2, hx', by simp, fun j hj hjq => ?_⟩
  obtain ⟨u, hu, -⟩ := T.exists_mem_jets_of_mem_jets_reverse_neg σ ρ hj
  rw [e1]
  exact hall (j.1, u) hu hjq

open Skein.Biangle in
/-- A node of the diagram is a node with the same picture when components are reversed. -/
theorem IsNode.exists_reverse {T : TangleB a c} {q : ℝ × ℝ} {g : Gen RibbonCat.sig}
    (h : T.IsNode q g) (σ : Fin a → Bool) (ρ : Fin c → Bool) :
    ∃ g', (T.reverse σ ρ).IsNode q g' ∧ ∀ b, ofGen b g' = ofGen b g := by
  rcases g with ⟨p, s, t⟩ | s | s
  · obtain ⟨s', t', h'⟩ := IsCross.exists_reverse (p := p) (s := s) (t := t) h σ ρ
    exact ⟨.box (p, s', t'), h', fun _ => rfl⟩
  · obtain ⟨s', h'⟩ := IsTurn.exists_reverse (top := false) (sgn := s) h σ ρ
    exact ⟨.cup s', h', fun _ => rfl⟩
  · obtain ⟨s', h'⟩ := IsTurn.exists_reverse (top := true) (sgn := s) h σ ρ
    exact ⟨.cap s', h', fun _ => rfl⟩

/-! ### The word of the diagram of a reversed tangle -/

open Skein.Biangle in
/-- A level of the diagram with one node reads a slab with the same picture when components are
reversed. -/
theorem IsLayerAt.exists_reverse {T : TangleB a c} {x₀ x₁ z : ℝ} {x : Slab RibbonCat.sig}
    (h : T.IsLayerAt x₀ x₁ z x) (σ : Fin a → Bool) (ρ : Fin c → Bool) :
    ∃ x', (T.reverse σ ρ).IsLayerAt x₀ x₁ z x' ∧ ∀ b, ofSlab b x' = ofSlab b x := by
  obtain ⟨hc, ξ, h0, h1, hn, hl, hr⟩ := h
  obtain ⟨g', hg', eg⟩ := hn.exists_reverse σ ρ
  obtain ⟨L', hL', eL⟩ := hl.exists_reverse σ ρ
  obtain ⟨R', hR', -⟩ := hr.exists_reverse σ ρ
  refine ⟨⟨L', g', R'⟩, ⟨hc.reverse σ ρ, ξ, h0, h1, hg', hL', hR'⟩, fun b => ?_⟩
  simp only [ofSlab, eL, eg]

open Skein.Biangle in
/-- The diagram of a tangle with some components reversed reads, in every window without marks,
a word with the same picture. -/
theorem IsWordIn.exists_reverse {T : TangleB a c} {x₀ x₁ a' b' : ℝ}
    {W : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' [] W) (σ : Fin a → Bool)
    (ρ : Fin c → Bool) :
    ∃ W', (T.reverse σ ρ).IsWordIn x₀ x₁ a' b' [] W' ∧ ∀ b, ofSlabs b W' = ofSlabs b W := by
  obtain ⟨zs, ws, hs, hmem, hF, rfl, hreg⟩ := h
  have key : ∀ (zs : List ℝ) (ws : List (List (Slab RibbonCat.sig))),
      List.Forall₂ (T.IsItemAt x₀ x₁ []) zs ws →
      ∃ ws', List.Forall₂ ((T.reverse σ ρ).IsItemAt x₀ x₁ []) zs ws' ∧
        ∀ b, ofSlabs b ws'.flatten = ofSlabs b ws.flatten := by
    intro zs ws hF
    induction hF with
    | nil => exact ⟨[], List.Forall₂.nil, fun _ => rfl⟩
    | @cons z w zs ws hzw _ ih =>
      obtain ⟨ws', hws', e⟩ := ih
      rcases hzw with ⟨-, x, hx, rfl⟩ | ⟨m, hm, -⟩
      · obtain ⟨x', hx', ex⟩ := hx.exists_reverse σ ρ
        refine ⟨[x'] :: ws', List.Forall₂.cons
          (Or.inl ⟨fun m hm => absurd hm List.not_mem_nil, x', hx', rfl⟩) hws', fun b => ?_⟩
        have e1 : ofSlabs b [x'] = ofSlabs b [x] := by
          simp only [ofSlabs, List.map_cons, List.map_nil, ex b]
        rw [List.flatten_cons, List.flatten_cons, ofSlabs_append, ofSlabs_append, e b, e1]
      · exact absurd hm List.not_mem_nil
  obtain ⟨ws', hF', e⟩ := key zs ws hF
  refine ⟨ws'.flatten, ⟨zs, ws', hs, hmem, hF', rfl, fun z hz hzs => ?_⟩, e⟩
  obtain ⟨⟨l, hl⟩, -⟩ := hreg z hz hzs
  obtain ⟨l', hl', -⟩ := hl.exists_reverse σ ρ
  exact ⟨⟨l', hl'⟩, fun m hm => absurd hm List.not_mem_nil⟩

/-- Reversing components does not change the numbers of ends on the bottom line, when the
diagram reads a word. -/
theorem IsMorseWord.length_botWord_reverse {T : TangleB a c} {W : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord W) (σ : Fin a → Bool) (ρ : Fin c → Bool) :
    (T.reverse σ ρ).botWord.length = T.botWord.length := by
  obtain ⟨l', hl', e⟩ := h.isLevelWord_botWord.exists_reverse σ ρ
  rw [← e, ← IsLevelWord.eq_botWord hl']

open Skein.Biangle in
/-- **The word of a reversed tangle.**  If the diagram of a tangle reads a word, the diagram of
the tangle with some components reversed reads a word with the same picture: the nodes are the
same, only the directions of the strands change. -/
theorem IsMorseWord.exists_reverse {T : TangleB a c} {W : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord W) (σ : Fin a → Bool) (ρ : Fin c → Bool) :
    ∃ W', (T.reverse σ ρ).IsMorseWord W' ∧ ∀ b, ofSlabs b W' = ofSlabs b W :=
  IsWordIn.exists_reverse h σ ρ

/-- The arcs of a tangle with vertical ends stay vertical near their ends when components are
reversed. -/
theorem HasVerticalEnds.reverse {T : TangleB a c} (h : T.HasVerticalEnds) (s : Fin a → Bool)
    (r : Fin c → Bool) : (T.reverse s r).HasVerticalEnds := by
  intro i
  obtain ⟨ε, hε, hv⟩ := h i
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hd : deriv ((T.reverse s r).arc i) t =
      (if s i then (-1 : ℝ) else 1) • deriv (T.arc i) (revParam (s i) t) :=
    deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp)) t
  have hmem : revParam (s i) t ∈ Icc 0 ε ∪ Icc (1 - ε) 1 := by
    cases s i
    · exact ht
    · change 1 - t ∈ Icc 0 ε ∪ Icc (1 - ε) 1
      rcases ht with ht | ht
      · exact Or.inr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · exact Or.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨h1, h2⟩ := hv _ hmem
  rw [hd]
  exact ⟨by rw [Prod.smul_fst, h1, smul_zero],
    by rw [Prod.smul_snd, Prod.smul_fst, h2, smul_zero]⟩

end TangleB
