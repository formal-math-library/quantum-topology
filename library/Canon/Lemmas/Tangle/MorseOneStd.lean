/-
Standard position of a tangle with at most one node: the arcs are renumbered from left to right
in the order in which they meet the level of the node.
-/
import Canon.Lemmas.Tangle.MorseOneLevels
import Canon.Lemmas.Tangle.MorseOneStrands
import Canon.Lemmas.Tangle.StrandArc
import Canon.Lemmas.Analysis.LevelOrder

/-!
# Standard position of a tangle with at most one node

A tangle with at most one node and without closed components, whose arcs through the node are
known (`TangleB.HasNodeArcs`), can be renumbered so that it is in standard position
(`TangleB.IsStd`): every arc meets the level of the node exactly once, and the arcs are numbered
in the left-to-right order of these points.

* `TangleB.IsLevelParam`: the only parameter at which an arc meets a level, the height being
  monotone before and after it.
* `TangleB.IsStrandArc.arcLT_of_lt`, `TangleB.IsStrandArc.arcLT_of_gt`: a strand and an arc that
  never lie over one point of the plane keep their left-to-right order on all common levels.
* `TangleB.IsStrandWord.exists_arcs`: the arcs that meet a level inside a window, from left to
  right, with their directions.
* `TangleB.IsOneNode.exists_isStd`: the standard position.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Properties of arcs under renumbering -/

/-- Being a strand depends only on the parametrised arc. -/
theorem IsStrandArc.of_arc_eq {T T' : TangleB a c} {i i' : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) (he : T'.arc i' = T.arc i) : T'.IsStrandArc i' d := by
  intro t ht
  rw [he]
  exact h t ht

/-- The left-to-right order of two arcs depends only on the parametrised arcs. -/
theorem ArcLT.of_arc_eq {T T' : TangleB a c} {i j i' j' : Fin a} (h : T.ArcLT i j)
    (hi : T'.arc i' = T.arc i) (hj : T'.arc j' = T.arc j) : T'.ArcLT i' j' := by
  intro t ht t' ht'
  rw [hi, hj]
  exact h t ht t' ht'

/-- Crossing once depends only on the parametrised arcs. -/
theorem IsCrossPair.of_arc_eq {T T' : TangleB a c} {i j i' j' : Fin a} {p : Bool} {z₀ : ℝ}
    (h : T.IsCrossPair i j p z₀) (hi : T'.arc i' = T.arc i) (hj : T'.arc j' = T.arc j) :
    T'.IsCrossPair i' j' p z₀ := by
  intro t ht t' ht'
  rw [hi, hj]
  exact h t ht t' ht'

/-- Having one turning point depends only on the parametrised arc and the height of the box. -/
theorem IsTurnArcAt.of_arc_eq {T T' : TangleB a c} {i i' : Fin a} {top s : Bool} {z₀ τ : ℝ}
    (h : T.IsTurnArcAt i top s z₀ τ) (he : T'.arc i' = T.arc i) (hh : T'.height = T.height) :
    T'.IsTurnArcAt i' top s z₀ τ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, by rw [he]; exact h2, by rw [he]; exact h3, by rw [he]; exact h4,
    by rw [he]; exact h5, by rw [he]; exact h6, by rw [he, hh]; exact h7,
    by rw [he, hh]; exact h8, by rw [he]; exact h9, by rw [he]; exact h10⟩

/-- The arcs of a tangle can be renumbered in the order of a list that contains every arc
once. -/
theorem exists_isReparam_arc_eq_getElem (T : TangleB a c) {O : List (Fin a)} (hnd : O.Nodup)
    (hmem : ∀ i, i ∈ O) :
    ∃ (_ : O.length = a) (T' : TangleB a c), T.IsReparam T' ∧ T'.height = T.height ∧
      ∀ (n : ℕ) (hn : n < O.length) (hn' : n < a), T'.arc ⟨n, hn'⟩ = T.arc O[n] := by
  have hlen : O.length = a := by
    simpa using Fintype.card_congr (List.Nodup.getEquivOfForallMemList O hnd hmem)
  obtain ⟨T', hr, -, hh, harc⟩ := T.exists_isReparam_arc_eq
    ((finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList O hnd hmem))
  refine ⟨hlen, T', hr, hh, fun n hn hn' => ?_⟩
  rw [harc]
  rfl

/-! ### The point of an arc on a level -/

/-- The `i`-th arc meets the level `z` exactly once, at the parameter `u`, and the height is
monotone along the arc before this parameter and after it. -/
def IsLevelParam (T : TangleB a c) (i : Fin a) (z u : ℝ) : Prop :=
  u ∈ Icc (0 : ℝ) 1 ∧ (T.arc i u).2.2 = z ∧
  (∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = z → t = u) ∧
  (MonotoneOn (fun s => (T.arc i s).2.2) (Icc 0 u) ∨
    AntitoneOn (fun s => (T.arc i s).2.2) (Icc 0 u)) ∧
  (MonotoneOn (fun s => (T.arc i s).2.2) (Icc u 1) ∨
    AntitoneOn (fun s => (T.arc i s).2.2) (Icc u 1))

/-- A strand meets every level of the box exactly once. -/
theorem IsStrandArc.exists_isLevelParam {T : TangleB a c} {i : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) {z : ℝ} (hz : z ∈ Icc 0 T.height) : ∃ u, T.IsLevelParam i z u := by
  obtain ⟨u, hu, huz⟩ := h.exists_height_eq hz
  refine ⟨u, hu, huz, fun t ht htz => h.eq_of_height_eq ht hu (htz.trans huz.symm), ?_, ?_⟩
  · cases d
    · exact Or.inl (h.strictMonoOn.monotoneOn.mono (Icc_subset_Icc_right hu.2))
    · exact Or.inr (h.strictAntiOn.antitoneOn.mono (Icc_subset_Icc_right hu.2))
  · cases d
    · exact Or.inl (h.strictMonoOn.monotoneOn.mono (Icc_subset_Icc_left hu.1))
    · exact Or.inr (h.strictAntiOn.antitoneOn.mono (Icc_subset_Icc_left hu.1))

/-- An arc with one turning point meets the level of the turning point only there. -/
theorem IsTurnArcAt.isLevelParam {T : TangleB a c} {i : Fin a} {top s : Bool} {z₀ τ : ℝ}
    (h : T.IsTurnArcAt i top s z₀ τ) : T.IsLevelParam i z₀ τ := by
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨h.mem_Ioo.1.le, h.mem_Ioo.2.le⟩
  have hc : Continuous fun s => (T.arc i s).2.2 := T.continuous_arc_height i
  have hder : ∀ t, deriv (fun s => (T.arc i s).2.2) t = (deriv (T.arc i) t).2.2 := fun t =>
    (T.hasDerivAt_arc_snd_snd i t).deriv
  have hbefore := h.before
  have hafter := h.after
  have hz := h.height_eq
  cases top
  · have hb : StrictAntiOn (fun s => (T.arc i s).2.2) (Icc 0 τ) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 τ) hc.continuousOn fun t ht => by
        rw [interior_Icc] at ht
        rw [hder]
        simpa using hbefore t ⟨ht.1.le, ht.2⟩
    have ha : StrictMonoOn (fun s => (T.arc i s).2.2) (Icc τ 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc τ 1) hc.continuousOn fun t ht => by
        rw [interior_Icc] at ht
        rw [hder]
        simpa using hafter t ⟨ht.1, ht.2.le⟩
    refine ⟨hτ, hz, fun t ht htz => ?_, Or.inr hb.antitoneOn, Or.inl ha.monotoneOn⟩
    rcases lt_trichotomy t τ with hlt | heq | hgt
    · have h1 : (T.arc i τ).2.2 < (T.arc i t).2.2 :=
        hb ⟨ht.1, hlt.le⟩ (right_mem_Icc.2 hτ.1) hlt
      rw [hz, htz] at h1
      exact absurd h1 (lt_irrefl _)
    · exact heq
    · have h1 : (T.arc i τ).2.2 < (T.arc i t).2.2 :=
        ha (left_mem_Icc.2 hτ.2) ⟨hgt.le, ht.2⟩ hgt
      rw [hz, htz] at h1
      exact absurd h1 (lt_irrefl _)
  · have hb : StrictMonoOn (fun s => (T.arc i s).2.2) (Icc 0 τ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 τ) hc.continuousOn fun t ht => by
        rw [interior_Icc] at ht
        rw [hder]
        simpa using hbefore t ⟨ht.1.le, ht.2⟩
    have ha : StrictAntiOn (fun s => (T.arc i s).2.2) (Icc τ 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc τ 1) hc.continuousOn fun t ht => by
        rw [interior_Icc] at ht
        rw [hder]
        simpa using hafter t ⟨ht.1, ht.2.le⟩
    refine ⟨hτ, hz, fun t ht htz => ?_, Or.inl hb.monotoneOn, Or.inr ha.antitoneOn⟩
    rcases lt_trichotomy t τ with hlt | heq | hgt
    · have h1 : (T.arc i t).2.2 < (T.arc i τ).2.2 :=
        hb ⟨ht.1, hlt.le⟩ (right_mem_Icc.2 hτ.1) hlt
      rw [hz, htz] at h1
      exact absurd h1 (lt_irrefl _)
    · exact heq
    · have h1 : (T.arc i t).2.2 < (T.arc i τ).2.2 :=
        ha (left_mem_Icc.2 hτ.2) ⟨hgt.le, ht.2⟩ hgt
      rw [hz, htz] at h1
      exact absurd h1 (lt_irrefl _)

/-- In a tangle whose arcs through the node are known, every arc meets the level of the node
exactly once. -/
theorem HasNodeArcs.exists_isLevelParam {T : TangleB a c} {z₀ x₀ : ℝ}
    {g : Option (Gen RibbonCat.sig)} (hn : T.HasNodeArcs z₀ x₀ g) (hz : z₀ ∈ Icc 0 T.height)
    (i : Fin a) : ∃ u, T.IsLevelParam i z₀ u := by
  match g, hn with
  | none, hn =>
    obtain ⟨d, hd⟩ := hn i
    exact hd.exists_isLevelParam hz
  | some (.box b), hn =>
    obtain ⟨d, hd⟩ := hn.1 i
    exact hd.exists_isLevelParam hz
  | some (.cup s), ⟨k, τ, hk, _, hrest⟩ =>
    by_cases hik : i = k
    · subst hik
      exact ⟨τ, hk.isLevelParam⟩
    · obtain ⟨d, hd⟩ := hrest i hik
      exact hd.exists_isLevelParam hz
  | some (.cap s), ⟨k, τ, hk, _, hrest⟩ =>
    by_cases hik : i = k
    · subst hik
      exact ⟨τ, hk.isLevelParam⟩
    · obtain ⟨d, hd⟩ := hrest i hik
      exact hd.exists_isLevelParam hz

/-! ### The order of a strand and another arc -/

/-- A strand and an arc that never lie over one point of the plane: if the strand is on the left
of the arc on one level that each of them meets once, it is on its left on every common
level. -/
theorem IsStrandArc.arcLT_of_lt {T : TangleB a c} {i j : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) {z u v : ℝ} (hu : T.IsLevelParam i z u) (hv : T.IsLevelParam j z v)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, proj (T.arc i t) ≠ proj (T.arc j t'))
    (hlt : (T.arc i u).1 < (T.arc j v).1) : T.ArcLT i j := by
  have hζ₁ : ContDiff ℝ ∞ fun s => (T.arc i s).2.2 := (T.arc_contDiff i).snd.snd
  have hξ₁ : Continuous fun s => (T.arc i s).1 := (T.arc_contDiff i).continuous.fst
  have hζ₂ : Continuous fun s => (T.arc j s).2.2 := T.continuous_arc_height j
  have hξ₂ : Continuous fun s => (T.arc j s).1 := (T.arc_contDiff j).continuous.fst
  have hmono : (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (fun s => (T.arc i s).2.2) t) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s => (T.arc i s).2.2) t < 0 := by
    cases d
    · exact Or.inl fun t ht => by
        rw [(T.hasDerivAt_arc_snd_snd i t).deriv]
        simpa using h t ht
    · exact Or.inr fun t ht => by
        rw [(T.hasDerivAt_arc_snd_snd i t).deriv]
        simpa using h t ht
  have hne' : ∀ p q : ℝ, 0 ≤ p → q ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc p q,
      (T.arc i t).2.2 = (T.arc j w).2.2 → (T.arc i t).1 ≠ (T.arc j w).1 :=
    fun p q hp hq t ht w hw hz hx =>
      hne t ht w ⟨hp.trans hw.1, hw.2.trans hq⟩ (Prod.ext hx hz)
  have key1 := MorseReparam.lt_of_level_eq hζ₁ hξ₁ hζ₂ hξ₂ hmono hv.2.2.2.1
    (hne' 0 v le_rfl hv.1.2) hu.1 (right_mem_Icc.2 hv.1.1) (hu.2.1.trans hv.2.1.symm) hlt
  have key2 := MorseReparam.lt_of_level_eq hζ₁ hξ₁ hζ₂ hξ₂ hmono hv.2.2.2.2
    (hne' v 1 hv.1.1 le_rfl) hu.1 (left_mem_Icc.2 hv.1.2) (hu.2.1.trans hv.2.1.symm) hlt
  intro t ht t' ht' hz
  rcases le_total t' v with hle | hle
  · exact key1 t ht t' ⟨ht'.1, hle⟩ hz
  · exact key2 t ht t' ⟨hle, ht'.2⟩ hz

/-- A strand and an arc that never lie over one point of the plane: if the strand is on the
right of the arc on one level that each of them meets once, it is on its right on every common
level. -/
theorem IsStrandArc.arcLT_of_gt {T : TangleB a c} {i j : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) {z u v : ℝ} (hu : T.IsLevelParam i z u) (hv : T.IsLevelParam j z v)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, proj (T.arc i t) ≠ proj (T.arc j t'))
    (hlt : (T.arc j v).1 < (T.arc i u).1) : T.ArcLT j i := by
  have hζ₁ : ContDiff ℝ ∞ fun s => (T.arc i s).2.2 := (T.arc_contDiff i).snd.snd
  have hξ₁ : Continuous fun s => -(T.arc i s).1 := (T.arc_contDiff i).continuous.fst.neg
  have hζ₂ : Continuous fun s => (T.arc j s).2.2 := T.continuous_arc_height j
  have hξ₂ : Continuous fun s => -(T.arc j s).1 := (T.arc_contDiff j).continuous.fst.neg
  have hmono : (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (fun s => (T.arc i s).2.2) t) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s => (T.arc i s).2.2) t < 0 := by
    cases d
    · exact Or.inl fun t ht => by
        rw [(T.hasDerivAt_arc_snd_snd i t).deriv]
        simpa using h t ht
    · exact Or.inr fun t ht => by
        rw [(T.hasDerivAt_arc_snd_snd i t).deriv]
        simpa using h t ht
  have hne' : ∀ p q : ℝ, 0 ≤ p → q ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc p q,
      (T.arc i t).2.2 = (T.arc j w).2.2 → -(T.arc i t).1 ≠ -(T.arc j w).1 :=
    fun p q hp hq t ht w hw hz hx =>
      hne t ht w ⟨hp.trans hw.1, hw.2.trans hq⟩ (Prod.ext (neg_injective hx) hz)
  have key1 := MorseReparam.lt_of_level_eq hζ₁ hξ₁ hζ₂ hξ₂ hmono hv.2.2.2.1
    (hne' 0 v le_rfl hv.1.2) hu.1 (right_mem_Icc.2 hv.1.1) (hu.2.1.trans hv.2.1.symm)
    (neg_lt_neg hlt)
  have key2 := MorseReparam.lt_of_level_eq hζ₁ hξ₁ hζ₂ hξ₂ hmono hv.2.2.2.2
    (hne' v 1 hv.1.1 le_rfl) hu.1 (left_mem_Icc.2 hv.1.2) (hu.2.1.trans hv.2.1.symm)
    (neg_lt_neg hlt)
  intro t ht t' ht' hz
  rcases le_total t v with hle | hle
  · exact neg_lt_neg_iff.1 (key1 t' ht' t ⟨ht.1, hle⟩ hz.symm)
  · exact neg_lt_neg_iff.1 (key2 t' ht' t ⟨hle, ht.2⟩ hz.symm)

/-! ### The arcs that meet a level inside a window -/

/-- In a tangle without closed components in which every arc meets the level `z` once, the arcs
that meet a regular window of this level can be listed from left to right; they are strands with
the directions that the window spells. -/
theorem IsStrandWord.exists_arcs {T : TangleB a 0} {x₁ x₂ z : ℝ} {W : List Bool}
    (hw : T.IsStrandWord x₁ x₂ z W) {u : Fin a → ℝ} (hu : ∀ i, T.IsLevelParam i z (u i))
    (hstr : ∀ i, x₁ < (T.arc i (u i)).1 → (T.arc i (u i)).1 < x₂ → ∃ d, T.IsStrandArc i d) :
    ∃ A : List (Fin a), (∀ i, i ∈ A ↔ x₁ < (T.arc i (u i)).1 ∧ (T.arc i (u i)).1 < x₂) ∧
      A.Pairwise (fun i j => (T.arc i (u i)).1 < (T.arc j (u j)).1) ∧
      List.Forall₂ (fun i d => T.IsStrandArc i d) A W := by
  obtain ⟨js, hmem, hpw, -, rfl⟩ := hw
  obtain ⟨lev, hlev⟩ : ∃ lev : Fin a → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      ∀ i, lev i = (T.arc i (u i), deriv (T.arc i) (u i)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective lev := by
    intro i j e
    rw [hlev, hlev] at e
    exact (T.arc_injective i j _ (hu i).1 _ (hu j).1 (congrArg Prod.fst e)).1
  have hjets : ∀ i, lev i ∈ T.jets := fun i => Or.inl ⟨i, u i, (hu i).1, hlev i⟩
  have hrange : ∀ j ∈ js, j ∈ Set.range lev := by
    intro j hj
    obtain ⟨hjT, hjz, -, -⟩ := (hmem j).1 hj
    rcases hjT with ⟨i, t, ht, rfl⟩ | ⟨k, -⟩
    · have htu : t = u i := (hu i).2.2.1 t ht hjz
      subst htu
      exact ⟨i, hlev i⟩
    · exact k.elim0
  obtain ⟨A, rfl⟩ : ∃ A : List (Fin a), A.map lev = js := by
    have hjs : js ∈ Set.range (List.map lev) := by
      rw [Set.range_list_map]
      exact hrange
    exact hjs
  have hA : ∀ i, i ∈ A ↔ x₁ < (T.arc i (u i)).1 ∧ (T.arc i (u i)).1 < x₂ := by
    intro i
    rw [← List.mem_map_of_injective hinj, hmem]
    constructor
    · rintro ⟨-, -, h1, h2⟩
      rw [hlev] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hjets i, ?_, ?_, ?_⟩ <;> rw [hlev]
      exacts [(hu i).2.1, h1, h2]
  refine ⟨A, hA, ?_, ?_⟩
  · refine (List.pairwise_map.1 hpw).imp ?_
    intro i j hij
    rw [hlev, hlev] at hij
    exact hij
  · unfold jetSigns
    rw [List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
    intro i hi
    obtain ⟨d, hd⟩ := hstr i ((hA i).1 hi).1 ((hA i).1 hi).2
    have hdi := hd (u i) (hu i).1
    have e : ((fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => decide (j.2.2.2 < 0)) ∘ lev) i = d := by
      show decide ((lev i).2.2.2 < 0) = d
      rw [hlev]
      cases d
      · exact decide_eq_false (not_lt.2 (by simpa using hdi.le))
      · exact decide_eq_true (by simpa using hdi)
    rw [e]
    exact hd

/-! ### The standard position -/

/-- At most two arcs pass through a node. -/
theorem nodeArcs_le_two (g : Option (Gen RibbonCat.sig)) : nodeArcs g ≤ 2 := by
  match g with
  | none => exact Nat.zero_le 2
  | some (.box _) => exact le_rfl
  | some (.cup _) => exact Nat.le_succ 1
  | some (.cap _) => exact Nat.le_succ 1

/-- **Renumbering from left to right.**  In a tangle with at most one node and no closed
components, let every arc meet the level of the node once, let `N` list the arcs whose point on
this level lies over the node, and let every other arc be a strand. Then the arcs can be
renumbered as the strands on the left of the node, the arcs of `N`, and the strands on its
right, each group from left to right. -/
theorem IsOneNode.exists_isReparam_of_nodeList {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g) {u : Fin a → ℝ}
    (hu : ∀ i, T.IsLevelParam i z₀ (u i)) {N : List (Fin a)} (hN : N.Nodup)
    (hNlen : N.length = nodeArcs g) (hNx : ∀ i, (T.arc i (u i)).1 = x₀ ↔ i ∈ N)
    (hstr : ∀ i, i ∉ N → ∃ d, T.IsStrandArc i d) :
    ∃ T' : TangleB a 0, T.IsReparam T' ∧ T'.height = T.height ∧
      a = L.length + nodeArcs g + R.length ∧
      (∀ (i : Fin a) (d : Bool), L[i.val]? = some d → T'.IsStrandArc i d) ∧
      (∀ (i : Fin a) (d : Bool), L.length + nodeArcs g ≤ i.val →
        R[i.val - (L.length + nodeArcs g)]? = some d → T'.IsStrandArc i d) ∧
      (∀ i j : Fin a, i < j →
        ¬(nodeArcs g = 2 ∧ i.val = L.length ∧ j.val = L.length + 1) → T'.ArcLT i j) ∧
      ∀ (m : ℕ) (hm : m < N.length) (hlt : L.length + m < a),
        T'.arc ⟨L.length + m, hlt⟩ = T.arc N[m] := by
  obtain ⟨X, hX⟩ : ∃ X : Fin a → ℝ, ∀ i, X i = (T.arc i (u i)).1 := ⟨_, fun _ => rfl⟩
  simp only [← hX] at hNx
  have hXm : ∀ i, X i ∈ Ioo (0 : ℝ) T.width := fun i => by
    rw [hX]
    exact T.arc_fst_mem_Ioo i (hu i).1
  obtain ⟨AL, hALm, hALp, hALs⟩ := h.left.exists_arcs hu fun i _ hlt => hstr i fun hi =>
    (ne_of_lt hlt) (by rw [← hX]; exact (hNx i).2 hi)
  obtain ⟨AR, hARm, hARp, hARs⟩ := h.right.exists_arcs hu fun i hlt _ => hstr i fun hi =>
    (ne_of_gt hlt) (by rw [← hX]; exact (hNx i).2 hi)
  simp only [← hX] at hALm hALp hARm hARp
  have hlenL : AL.length = L.length := hALs.length_eq
  have hlenR : AR.length = R.length := hARs.length_eq
  -- the arcs in their new order
  have hpw : (AL ++ N ++ AR).Pairwise fun i j => (X i < X j ∨ (i ∈ N ∧ j ∈ N)) ∧ i ≠ j := by
    have hof : ∀ i j, X i < X j → (X i < X j ∨ (i ∈ N ∧ j ∈ N)) ∧ i ≠ j := fun i j hij =>
      ⟨Or.inl hij, fun e => by rw [e] at hij; exact lt_irrefl _ hij⟩
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hALp.imp (hof _ _), ?_, ?_⟩,
      hARp.imp (hof _ _), ?_⟩
    · exact hN.imp_of_mem fun hi hj hij => ⟨Or.inr ⟨hi, hj⟩, hij⟩
    · intro i hi j hj
      refine hof i j ?_
      rw [(hNx j).2 hj]
      exact ((hALm i).1 hi).2
    · intro i hi j hj
      refine hof i j (lt_of_le_of_lt ?_ ((hARm j).1 hj).1)
      rcases List.mem_append.1 hi with hi | hi
      · exact ((hALm i).1 hi).2.le
      · exact ((hNx i).2 hi).le
  have hnd : (AL ++ N ++ AR).Nodup := hpw.imp fun hij => hij.2
  have hall : ∀ i, i ∈ AL ++ N ++ AR := by
    intro i
    rcases lt_trichotomy (X i) x₀ with hlt | heq | hgt
    · exact List.mem_append_left _ (List.mem_append_left _ ((hALm i).2 ⟨(hXm i).1, hlt⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ ((hNx i).1 heq))
    · exact List.mem_append_right _ ((hARm i).2 ⟨hgt, (hXm i).2⟩)
  -- two arcs that are not both through the node never lie over one point of the plane
  have hne : ∀ i j, i ≠ j → ¬(i ∈ N ∧ j ∈ N) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      proj (T.arc i t) ≠ proj (T.arc j t') := by
    intro i j hij hNN t ht t' ht' hp
    have hover : ∀ (k : Fin a) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → proj (T.arc k s) = (x₀, z₀) →
        k ∈ N := by
      intro k s hs hq
      have hsu : s = u k := (hu k).2.2.1 s hs (congrArg Prod.snd hq)
      subst hsu
      exact (hNx k).1 ((hX k).trans (congrArg Prod.fst hq))
    rcases h.eq_or_proj_eq (j := (T.arc i t, deriv (T.arc i) t))
      (j' := (T.arc j t', deriv (T.arc j) t')) (Or.inl ⟨i, t, ht, rfl⟩)
      (Or.inl ⟨j, t', ht', rfl⟩) hp with e | ⟨hq, -⟩
    · exact hij (T.arc_injective i j t ht t' ht' e).1
    · exact hNN ⟨hover i t ht hq, hover j t' ht' (hp ▸ hq)⟩
  have hlt : ∀ i j, X i < X j → ¬(i ∈ N ∧ j ∈ N) → T.ArcLT i j := by
    intro i j hij hNN
    have hne' : i ≠ j := fun e => by rw [e] at hij; exact lt_irrefl _ hij
    rw [hX, hX] at hij
    by_cases hi : i ∈ N
    · obtain ⟨d, hd⟩ := hstr j fun hj => hNN ⟨hi, hj⟩
      exact hd.arcLT_of_gt (hu j) (hu i)
        (hne j i hne'.symm fun hji => hNN ⟨hji.2, hji.1⟩) hij
    · obtain ⟨d, hd⟩ := hstr i hi
      exact hd.arcLT_of_lt (hu i) (hu j) (hne i j hne' hNN) hij
  obtain ⟨hlen, T', hr, hh, harc⟩ := T.exists_isReparam_arc_eq_getElem hnd hall
  have hlen' : AL.length + N.length + AR.length = a := by
    have hlen₂ := hlen
    simp only [List.length_append] at hlen₂
    exact hlen₂
  -- the entries of the new order
  have hgetL : ∀ (n : ℕ) (hn : n < AL.length) (hn' : n < (AL ++ N ++ AR).length),
      (AL ++ N ++ AR)[n] = AL[n] := by
    intro n hn hn'
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hn]
  have hgetN : ∀ (n m : ℕ) (hm : m < N.length) (_ : n = AL.length + m)
      (hn' : n < (AL ++ N ++ AR).length), (AL ++ N ++ AR)[n] = N[m] := by
    intro n m hm hnm hn'
    subst hnm
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  have hgetR : ∀ (n m : ℕ) (hm : m < AR.length) (_ : n = AL.length + N.length + m)
      (hn' : n < (AL ++ N ++ AR).length), (AL ++ N ++ AR)[n] = AR[m] := by
    intro n m hm hnm hn'
    subst hnm
    rw [List.getElem_append_right (by simp)]
    simp
  refine ⟨T', hr, hh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlenL, ← hlenR, ← hNlen, hlen']
  · intro i d hd
    obtain ⟨hi, hid⟩ := List.getElem?_eq_some_iff.1 hd
    have hi' : i.val < AL.length := by rw [hlenL]; exact hi
    have hs := hALs.get hi' hi
    rw [List.get_eq_getElem, List.get_eq_getElem, hid] at hs
    have hiO : i.val < (AL ++ N ++ AR).length := by rw [hlen]; exact i.2
    exact hs.of_arc_eq ((harc i.val hiO i.2).trans (congrArg T.arc (hgetL i.val hi' hiO)))
  · intro i d hle hd
    obtain ⟨hi, hid⟩ := List.getElem?_eq_some_iff.1 hd
    have hi' : i.val - (L.length + nodeArcs g) < AR.length := by rw [hlenR]; exact hi
    have hs := hARs.get hi' hi
    rw [List.get_eq_getElem, List.get_eq_getElem, hid] at hs
    have hiO : i.val < (AL ++ N ++ AR).length := by rw [hlen]; exact i.2
    exact hs.of_arc_eq ((harc i.val hiO i.2).trans
      (congrArg T.arc (hgetR i.val _ hi' (by rw [hlenL, hNlen]; omega) hiO)))
  · intro i j hij hex
    have hi : i.val < (AL ++ N ++ AR).length := by rw [hlen]; exact i.2
    have hj : j.val < (AL ++ N ++ AR).length := by rw [hlen]; exact j.2
    have hR := List.pairwise_iff_getElem.1 hpw i.val j.val hi hj hij
    have hpos : ∀ (n : ℕ) (hn : n < (AL ++ N ++ AR).length), (AL ++ N ++ AR)[n] ∈ N →
        AL.length ≤ n ∧ n < AL.length + N.length := by
      intro n hn hmem
      obtain ⟨m, hm, hmn⟩ := List.mem_iff_getElem.1 hmem
      have e := hgetN (AL.length + m) m hm rfl (by simp; omega)
      have hnm : AL.length + m = n := (hnd.getElem_inj_iff).1 (e.trans hmn)
      omega
    have hNN : ¬((AL ++ N ++ AR)[i.val] ∈ N ∧ (AL ++ N ++ AR)[j.val] ∈ N) := by
      rintro ⟨h1, h2⟩
      have p1 := hpos _ hi h1
      have p2 := hpos _ hj h2
      have hij' : i.val < j.val := hij
      have h2' := nodeArcs_le_two g
      exact hex ⟨by omega, by omega, by omega⟩
    have hX' : X (AL ++ N ++ AR)[i.val] < X (AL ++ N ++ AR)[j.val] := by
      rcases hR.1 with h1 | h1
      · exact h1
      · exact absurd h1 hNN
    exact (hlt _ _ hX' hNN).of_arc_eq (harc i.val hi i.2) (harc j.val hj j.2)
  · intro m hm hlt'
    rw [harc _ (by rw [hlen]; exact hlt') hlt', hgetN _ m hm (by rw [hlenL])]

/-- The standard position of a tangle whose node is a cup or a cap. -/
private theorem IsOneNode.exists_isStd_of_isTurn {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g) {top s : Bool}
    (hg : (g = some (.cup s) ∧ top = false) ∨ (g = some (.cap s) ∧ top = true))
    (hturn : T.IsTurn (x₀, z₀) top s) {k : Fin a} {τ : ℝ} (hk : T.IsTurnArcAt k top s z₀ τ)
    (hx : (T.arc k τ).1 = x₀) (hrest : ∀ i, i ≠ k → ∃ d, T.IsStrandArc i d)
    {u : Fin a → ℝ} (hu : ∀ i, T.IsLevelParam i z₀ (u i)) :
    ∃ T' : TangleB a 0, T.IsReparam T' ∧ T'.IsStd z₀ L R g := by
  have hτ : τ = u k := (hu k).2.2.1 τ ⟨hk.mem_Ioo.1.le, hk.mem_Ioo.2.le⟩ hk.height_eq
  obtain ⟨κ, t₀, -, -, -, -, -, -, hall⟩ := hturn
  have hNx : ∀ i, (T.arc i (u i)).1 = x₀ ↔ i ∈ [k] := by
    intro i
    rw [List.mem_singleton]
    constructor
    · intro hi
      have h1 := hall (T.arc i (u i), deriv (T.arc i) (u i)) (Or.inl ⟨i, u i, (hu i).1, rfl⟩)
        (Prod.ext hi (hu i).2.1)
      have h2 := hall (T.arc k (u k), deriv (T.arc k) (u k)) (Or.inl ⟨k, u k, (hu k).1, rfl⟩)
        (Prod.ext (hτ ▸ hx) (hu k).2.1)
      exact (T.arc_injective i k _ (hu i).1 _ (hu k).1 (h1.trans h2.symm)).1
    · rintro rfl
      rw [← hτ]
      exact hx
  have hNlen : [k].length = nodeArcs g := by
    rcases hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨T', hr, hh, hlen, hleft, hright, hlt, hnode⟩ :=
    h.exists_isReparam_of_nodeList hu (List.nodup_singleton k) hNlen hNx
      fun i hi => hrest i fun e => hi (by rw [e]; exact List.mem_singleton_self k)
  have hLa : L.length < a := by
    rw [← hNlen] at hlen
    simp at hlen
    omega
  have hturn' : T'.IsTurnArcAt ⟨L.length, hLa⟩ top s z₀ τ :=
    hk.of_arc_eq (hnode 0 (by simp) hLa) hh
  refine ⟨T', hr, hlen, fun hgn => hh ▸ h.mem_Ioo hgn, hleft, hright, hlt, ?_⟩
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hLa, τ, hturn'⟩
  · exact ⟨hLa, τ, hturn'⟩

/-- **Standard position.**  A tangle with at most one node and no closed components, whose arcs
through the node are known, can be renumbered so that it is in standard position: its arcs are
numbered from left to right in the order in which they meet the level of the node. -/
theorem IsOneNode.exists_isStd {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g)
    (hn : T.HasNodeArcs z₀ x₀ g) : ∃ T' : TangleB a 0, T.IsReparam T' ∧ T'.IsStd z₀ L R g := by
  choose u hu using hn.exists_isLevelParam h.mem_Icc
  match g, h, hn with
  | none, h, hn =>
    have hNx : ∀ i, (T.arc i (u i)).1 = x₀ ↔ i ∈ ([] : List (Fin a)) := by
      intro i
      simp only [List.not_mem_nil, iff_false]
      intro hi
      exact h.node (T.arc i (u i), deriv (T.arc i) (u i)) (Or.inl ⟨i, u i, (hu i).1, rfl⟩)
        (Prod.ext hi (hu i).2.1)
    obtain ⟨T', hr, hh, hlen, hleft, hright, hlt, -⟩ :=
      h.exists_isReparam_of_nodeList hu List.nodup_nil rfl hNx fun i _ => hn i
    exact ⟨T', hr, hlen, fun hgn => absurd rfl hgn, hleft, hright, hlt, trivial⟩
  | some (.box b), h, hn =>
    obtain ⟨hall, A, B, hAB, ⟨t, ht, hpA⟩, hsA, hsB, hcross⟩ := hn
    have htA : t = u A := (hu A).2.2.1 t ht (congrArg Prod.snd hpA)
    subst htA
    have hXA : (T.arc A (u A)).1 = x₀ := congrArg Prod.fst hpA
    have hXB : (T.arc B (u B)).1 = x₀ := by
      have h1 := (hcross (u A) (hu A).1 (u B) (hu B).1
        ((hu A).2.1.trans (hu B).2.1.symm)).2.2 (hu A).2.1
      rw [← h1.1]
      exact hXA
    obtain ⟨j, -, j', -, -, -, -, honly, -⟩ := h.node
    have hP : ∀ i, (T.arc i (u i)).1 = x₀ → T.arc i (u i) = j.1 ∨ T.arc i (u i) = j'.1 :=
      fun i hi => honly (T.arc i (u i), deriv (T.arc i) (u i))
        (Or.inl ⟨i, u i, (hu i).1, rfl⟩) (Prod.ext hi (hu i).2.1)
    have hd : ∀ i i', T.arc i (u i) = T.arc i' (u i') → i = i' := fun i i' e =>
      (T.arc_injective i i' _ (hu i).1 _ (hu i').1 e).1
    have hNx : ∀ i, (T.arc i (u i)).1 = x₀ ↔ i ∈ [A, B] := by
      intro i
      constructor
      · intro hi
        by_contra hni
        have hiA : i ≠ A := fun e => hni (by simp [e])
        have hiB : i ≠ B := fun e => hni (by simp [e])
        rcases hP i hi with e1 | e1 <;> rcases hP A hXA with e2 | e2 <;>
          rcases hP B hXB with e3 | e3 <;>
          first
          | exact hiA (hd _ _ (e1.trans e2.symm))
          | exact hiB (hd _ _ (e1.trans e3.symm))
          | exact hAB (hd _ _ (e2.trans e3.symm))
      · intro hi
        rcases List.mem_pair.1 hi with rfl | rfl
        · exact hXA
        · exact hXB
    obtain ⟨T', hr, hh, hlen, hleft, hright, hlt, hnode⟩ :=
      h.exists_isReparam_of_nodeList hu (by simp [hAB]) rfl hNx fun i _ => hall i
    have hlen2 : a = L.length + 2 + R.length := hlen
    have hA : L.length < a := by omega
    have hB : L.length + 1 < a := by omega
    have eA : T'.arc ⟨L.length, hA⟩ = T.arc A := hnode 0 (by simp) hA
    have eB : T'.arc ⟨L.length + 1, hB⟩ = T.arc B := hnode 1 (by simp) hB
    exact ⟨T', hr, hlen, fun hgn => hh ▸ h.mem_Ioo hgn, hleft, hright, hlt, hA, hB,
      hsA.of_arc_eq eA, hsB.of_arc_eq eB, hcross.of_arc_eq eA eB⟩
  | some (.cup s), h, ⟨k, τ, hk, hx, hrest⟩ =>
    exact h.exists_isStd_of_isTurn (Or.inl ⟨rfl, rfl⟩) h.node hk hx hrest hu
  | some (.cap s), h, ⟨k, τ, hk, hx, hrest⟩ =>
    exact h.exists_isStd_of_isTurn (Or.inr ⟨rfl, rfl⟩) h.node hk hx hrest hu

end TangleB
