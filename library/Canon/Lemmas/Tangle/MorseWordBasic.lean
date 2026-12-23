/-
The word of a tangle diagram is read in one way only: the word of a level, the kind of a node,
the slab of a level with one node, the slabs of an item and the word of a window are unique.
Windows are pasted and cut side by side and on top of each other.
-/
import Canon.Lemmas.Tangle.MorseLevel

/-!
# The word of a tangle diagram: uniqueness, cutting and pasting

The readings of `Canon.Lemmas.Tangle.MorseWord` are unique, and they are compatible with cutting
a window of the plane into two.

* `TangleB.IsLevelWord.unique`, `TangleB.IsNode.unique`, `TangleB.IsLayerAt.unique`,
  `TangleB.IsItemAt.unique`, `TangleB.IsWordIn.unique`: a level, a node, a level with one node, an
  item and a window are read in one way only.
* `TangleB.IsLevelWord.not_isLayerAt`, `TangleB.IsLevelWord.not_isItemAt`: a regular level carries
  no node and, away from the marks, no item.
* `TangleB.IsStrandWord.append`, `TangleB.IsLevelWord.append`, `TangleB.IsStrandWord.split_of_mem`:
  windows side by side.
* `TangleB.IsWordIn.append`, `TangleB.IsWordIn.exists_split`: windows on top of each other.
* `TangleB.IsWordIn.congr_marks`: marks at heights outside a window do not matter.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-! ### Points of a tangle and their parameters -/

/-- Two parameters of one point of a tangle lie on the same component and differ by an integer
which is a period of the component. -/
theorem exists_period_of_comp_eq (T : TangleB a c) {κ κ' : Fin a ⊕ Fin c} {t t' : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) (ht' : t' ∈ familyDomain (a := a) (c := c) κ')
    (h : T.comp κ t = T.comp κ' t') :
    κ = κ' ∧ ∃ n : ℤ, t = t' + n ∧ ∀ τ, T.comp κ (τ + n) = T.comp κ τ := by
  rcases κ with i | k <;> rcases κ' with i' | k'
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' h
    exact ⟨rfl, 0, by simp, fun τ => by simp⟩
  · exact absurd h (T.arc_ne_circle i k' t ht t')
  · exact absurd h.symm (T.arc_ne_circle i' k t' ht' t)
  · obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp h
    refine ⟨rfl, n, by linarith, fun τ => ?_⟩
    have h1 := (T.circle_periodic k).int_mul n τ
    rw [mul_one] at h1
    exact h1

/-- The velocity of a tangle at a point does not depend on the parameter of the point. -/
theorem deriv_comp_eq_of_comp_eq (T : TangleB a c) {κ κ' : Fin a ⊕ Fin c} {t t' : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) (ht' : t' ∈ familyDomain (a := a) (c := c) κ')
    (h : T.comp κ t = T.comp κ' t') : deriv (T.comp κ) t = deriv (T.comp κ') t' := by
  obtain ⟨rfl, n, rfl, hn⟩ := T.exists_period_of_comp_eq ht ht' h
  have h1 : (fun τ => T.comp κ (τ + n)) = T.comp κ := funext hn
  have h2 := deriv_comp_add_const (T.comp κ) (n : ℝ) t'
  rw [h1] at h2
  exact h2.symm

/-- The second derivative of the height along a tangle at a point does not depend on the
parameter of the point. -/
theorem iteratedDeriv_two_comp_eq_of_comp_eq (T : TangleB a c) {κ κ' : Fin a ⊕ Fin c} {t t' : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) (ht' : t' ∈ familyDomain (a := a) (c := c) κ')
    (h : T.comp κ t = T.comp κ' t') :
    iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t =
      iteratedDeriv 2 (fun τ => (T.comp κ' τ).2.2) t' := by
  obtain ⟨rfl, n, rfl, hn⟩ := T.exists_period_of_comp_eq ht ht' h
  have h1 : (fun τ => (T.comp κ (τ + n)).2.2) = fun τ => (T.comp κ τ).2.2 :=
    funext fun τ => by rw [hn]
  have h2 := congrFun (iteratedDeriv_comp_add_const 2 (fun τ => (T.comp κ τ).2.2) (n : ℝ)) t'
  rw [h1] at h2
  exact h2.symm

/-- A point of a tangle has one velocity: two points with velocities of a tangle at the same
point are equal. -/
theorem jets_ext (T : TangleB a c) {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hj' : j' ∈ T.jets) (h : j.1 = j'.1) : j = j' := by
  obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
  obtain ⟨κ', t', ht', rfl⟩ := T.mem_jets_iff_comp.1 hj'
  have hd : ∀ (κ : Fin a ⊕ Fin c) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      t ∈ familyDomain (a := a) (c := c) κ := by
    intro κ t ht
    rcases κ with i | k
    · exact ht
    · exact mem_univ t
  exact Prod.ext h (T.deriv_comp_eq_of_comp_eq (hd κ ht) (hd κ' ht') h)

/-! ### Strand words and level words -/

/-- Two lists of points with velocities that are ordered from left to right and have the same
members are equal. -/
theorem eq_of_pairwise_fst_lt {js js' : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    (h : js.Pairwise fun j j' => j.1.1 < j'.1.1) (h' : js'.Pairwise fun j j' => j.1.1 < j'.1.1)
    (hm : ∀ j, j ∈ js ↔ j ∈ js') : js = js' := by
  have : Std.Antisymm fun j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1 < j'.1.1 :=
    ⟨fun _ _ h1 h2 => absurd h1 (lt_asymm h2)⟩
  have : Std.Irrefl fun j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1 < j'.1.1 :=
    ⟨fun _ => lt_irrefl _⟩
  exact h.eq_of_mem_iff h' hm

/-- Different members of a list that is ordered from left to right lie over different
abscissas. -/
theorem fst_ne_of_pairwise_fst_lt {js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    (h : js.Pairwise fun j j' => j.1.1 < j'.1.1) {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ js) (hj' : j' ∈ js) (hne : j ≠ j') : j.1.1 ≠ j'.1.1 := by
  have : Std.Symm fun j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1 ≠ j'.1.1 :=
    ⟨fun _ _ h1 => h1.symm⟩
  exact (h.imp fun h1 => ne_of_lt h1).forall hj hj' hne

/-- The sign word of the points of a level in a window is unique. -/
theorem IsStrandWord.unique {T : TangleB a c} {x₀ x₁ z : ℝ} {l l' : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l) (h' : T.IsStrandWord x₀ x₁ z l') : l = l' := by
  obtain ⟨js, hm, hp, -, rfl⟩ := h
  obtain ⟨js', hm', hp', -, rfl⟩ := h'
  rw [eq_of_pairwise_fst_lt hp hp' fun j => (hm j).trans (hm' j).symm]

/-- The word of a regular level in a window is unique. -/
theorem IsLevelWord.unique {T : TangleB a c} {x₀ x₁ z : ℝ} {l l' : List Bool}
    (h : T.IsLevelWord x₀ x₁ z l) (h' : T.IsLevelWord x₀ x₁ z l') : l = l' :=
  h.2.unique h'.2

/-- Windows side by side: if no point of the level lies over the common end `x₁` of two
windows, the sign word of the union of the windows is the sign word of the left window followed
by that of the right window. -/
theorem IsStrandWord.append {T : TangleB a c} {x₀ x₁ x₂ z : ℝ} {l l' : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l) (h' : T.IsStrandWord x₁ x₂ z l') (hx : x₀ < x₁)
    (hx' : x₁ < x₂) (hc : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ x₁) :
    T.IsStrandWord x₀ x₂ z (l ++ l') := by
  obtain ⟨js, hm, hp, hr, rfl⟩ := h
  obtain ⟨js', hm', hp', hr', rfl⟩ := h'
  refine ⟨js ++ js', fun j => ?_, ?_, ?_, ?_⟩
  · rw [List.mem_append, hm, hm']
    constructor
    · rintro (⟨hj, hz, h0, h1⟩ | ⟨hj, hz, h0, h1⟩)
      · exact ⟨hj, hz, h0, h1.trans hx'⟩
      · exact ⟨hj, hz, hx.trans h0, h1⟩
    · rintro ⟨hj, hz, h0, h1⟩
      rcases lt_or_gt_of_ne (hc j hj hz) with h2 | h2
      · exact Or.inl ⟨hj, hz, h0, h2⟩
      · exact Or.inr ⟨hj, hz, h2, h1⟩
  · rw [List.pairwise_append]
    exact ⟨hp, hp', fun j hj j' hj' => (((hm j).1 hj).2.2.2).trans ((hm' j').1 hj').2.2.1⟩
  · intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · exact hr j hj
    · exact hr' j hj
  · simp [jetSigns]

/-- A sign word of a window is cut at one of its points: the points on the left of the point
spell the sign word of the left part of the window, and the points on its right spell the sign
word of the right part. -/
theorem IsStrandWord.split_of_mem {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.levelJets x₀ x₁ z) :
    ∃ L R : List Bool, l = L ++ decide (j.2.2.2 < 0) :: R ∧ T.IsStrandWord x₀ j.1.1 z L ∧
      T.IsStrandWord j.1.1 x₁ z R := by
  obtain ⟨js, hm, hp, hr, rfl⟩ := h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((hm j).2 hj)
  rw [List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨hp₁, ⟨hj₂, hp₂⟩, hp₁₂⟩ := hp
  refine ⟨jetSigns l₁, jetSigns l₂, by simp [jetSigns], ⟨l₁, fun j' => ⟨fun h' => ?_, fun h' => ?_⟩,
    hp₁, fun j' h' => hr j' (List.mem_append_left _ h'), rfl⟩,
    ⟨l₂, fun j' => ⟨fun h' => ?_, fun h' => ?_⟩, hp₂,
      fun j' h' => hr j' (List.mem_append_right _ (List.mem_cons_of_mem _ h')), rfl⟩⟩
  · obtain ⟨h1, h2, h3, -⟩ := (hm j').1 (List.mem_append_left _ h')
    exact ⟨h1, h2, h3, hp₁₂ j' h' j List.mem_cons_self⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h'
    rcases List.mem_append.1 ((hm j').2 ⟨h1, h2, h3, h4.trans hj.2.2.2⟩) with h5 | h5
    · exact h5
    · rcases List.mem_cons.1 h5 with rfl | h5
      · exact absurd h4 (lt_irrefl _)
      · exact absurd h4 (lt_asymm (hj₂ j' h5))
  · obtain ⟨h1, h2, -, h4⟩ := (hm j').1 (List.mem_append_right _ (List.mem_cons_of_mem _ h'))
    exact ⟨h1, h2, hj₂ j' h', h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h'
    rcases List.mem_append.1 ((hm j').2 ⟨h1, h2, hj.2.2.1.trans h3, h4⟩) with h5 | h5
    · exact absurd h3 (lt_asymm (hp₁₂ j' h5 j List.mem_cons_self))
    · rcases List.mem_cons.1 h5 with rfl | h5
      · exact absurd h3 (lt_irrefl _)
      · exact h5

/-- Windows side by side: the word of a regular level in the union of two windows is the word of
the left window followed by that of the right window. -/
theorem IsLevelWord.append {T : TangleB a c} {x₀ x₁ x₂ z : ℝ} {l l' : List Bool}
    (h : T.IsLevelWord x₀ x₁ z l) (h' : T.IsLevelWord x₁ x₂ z l') (hx : x₀ < x₁)
    (hx' : x₁ < x₂) : T.IsLevelWord x₀ x₂ z (l ++ l') :=
  ⟨fun j hj hz => ⟨(h.1 j hj hz).1, (h'.1 j hj hz).2⟩,
    h.2.append h'.2 hx hx' fun j hj hz => (h.1 j hj hz).2⟩

/-! ### Nodes -/

/-- No node lies in a window of a level whose points are regular and lie over different points
of the plane. -/
theorem IsStrandWord.not_isNode {T : TangleB a c} {x₀ x₁ z x : ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l) (hx₀ : x₀ < x) (hx₁ : x < x₁) (g : Gen RibbonCat.sig) :
    ¬ T.IsNode (x, z) g := by
  obtain ⟨js, hm, hp, hr, -⟩ := h
  have hmem : ∀ j ∈ T.jets, proj j.1 = (x, z) → j ∈ js := by
    intro j hj hq
    have h1 : j.1.1 = x := congrArg Prod.fst hq
    have h2 : j.1.2.2 = z := congrArg Prod.snd hq
    exact (hm j).2 ⟨hj, h2, by rw [h1]; exact hx₀, by rw [h1]; exact hx₁⟩
  have hturn : ∀ top s, ¬ T.IsTurn (x, z) top s := by
    rintro top s ⟨κ, t, ht, hq, hd, -⟩
    exact hr _ (hmem _ (T.comp_mem_jets _ ht) hq) hd
  intro hn
  rcases g with g | s | s
  · obtain ⟨j, hj, j', hj', hq, hq', hne, -⟩ := hn
    have h1 : j.1.1 = x := congrArg Prod.fst hq
    have h1' : j'.1.1 = x := congrArg Prod.fst hq'
    have hjj : j ≠ j' := fun e => hne (by rw [e])
    exact fst_ne_of_pairwise_fst_lt hp (hmem j hj hq) (hmem j' hj' hq') hjj (h1.trans h1'.symm)
  · exact hturn _ _ hn
  · exact hturn _ _ hn

/-- A crossing has one kind. -/
theorem IsCross.unique {T : TangleB a c} {q : ℝ × ℝ} {p s t p' s' t' : Bool}
    (h : T.IsCross q p s t) (h' : T.IsCross q p' s' t') : p = p' ∧ s = s' ∧ t = t' := by
  obtain ⟨j, hj, j', hj', hq, hq', hne, hall, -, -, hslope, hp, hs, ht⟩ := h
  obtain ⟨k, hk, k', hk', hq2, hq2', hne2, -, -, -, hslope2, hp2, hs2, ht2⟩ := h'
  have key : k = j ∧ k' = j' := by
    rcases hall k hk hq2 with h1 | h1 <;> rcases hall k' hk' hq2' with h2 | h2
    · exact absurd (by rw [h1, h2]) hne2
    · exact ⟨T.jets_ext hk hj h1, T.jets_ext hk' hj' h2⟩
    · have e1 := T.jets_ext hk hj' h1
      have e2 := T.jets_ext hk' hj h2
      rw [e1, e2] at hslope2
      exact absurd hslope (lt_asymm hslope2)
    · exact absurd (by rw [h1, h2]) hne2
  obtain ⟨rfl, rfl⟩ := key
  exact ⟨Bool.eq_iff_iff.2 (hp.trans hp2.symm), Bool.eq_iff_iff.2 (hs.trans hs2.symm),
    Bool.eq_iff_iff.2 (ht.trans ht2.symm)⟩

/-- A turning point has one kind. -/
theorem IsTurn.unique {T : TangleB a c} {q : ℝ × ℝ} {top s top' s' : Bool}
    (h : T.IsTurn q top s) (h' : T.IsTurn q top' s') : top = top' ∧ s = s' := by
  obtain ⟨κ, t, ht, -, -, hsec, -, hs, hall⟩ := h
  obtain ⟨κ', t', ht', hq', -, hsec', -, hs', -⟩ := h'
  have e : T.comp κ' t' = T.comp κ t := hall _ (T.comp_mem_jets _ ht') hq'
  rw [T.deriv_comp_eq_of_comp_eq ht' ht e] at hs'
  rw [T.iteratedDeriv_two_comp_eq_of_comp_eq ht' ht e] at hsec'
  refine ⟨?_, Bool.eq_iff_iff.2 (hs.trans hs'.symm)⟩
  cases top <;> cases top'
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsec hsec'
    exact absurd hsec (lt_asymm hsec')
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsec hsec'
    exact absurd hsec (lt_asymm hsec')
  · rfl

/-- A crossing is not a turning point. -/
theorem IsCross.not_isTurn {T : TangleB a c} {q : ℝ × ℝ} {p s t : Bool} (h : T.IsCross q p s t)
    (top s' : Bool) : ¬ T.IsTurn q top s' := by
  obtain ⟨j, hj, j', hj', hq, hq', hne, -⟩ := h
  rintro ⟨κ, t, -, -, -, -, -, -, hall⟩
  exact hne (by rw [hall j hj hq, hall j' hj' hq'])

/-- A point of the plane is a node of at most one kind. -/
theorem IsNode.unique {T : TangleB a c} {q : ℝ × ℝ} {g g' : Gen RibbonCat.sig}
    (h : T.IsNode q g) (h' : T.IsNode q g') : g = g' := by
  rcases g with g | s | s <;> rcases g' with g' | s' | s'
  · obtain ⟨h1, h2, h3⟩ := IsCross.unique h h'
    exact congrArg Gen.box (Prod.ext h1 (Prod.ext h2 h3))
  · exact absurd h' (IsCross.not_isTurn h _ _)
  · exact absurd h' (IsCross.not_isTurn h _ _)
  · exact absurd h (IsCross.not_isTurn h' _ _)
  · rw [(IsTurn.unique h h').2]
  · exact absurd (IsTurn.unique h h').1 (by decide)
  · exact absurd h (IsCross.not_isTurn h' _ _)
  · exact absurd (IsTurn.unique h h').1 (by decide)
  · rw [(IsTurn.unique h h').2]

/-- The slab of a level with one node is unique. -/
theorem IsLayerAt.unique {T : TangleB a c} {x₀ x₁ z : ℝ} {s s' : Slab RibbonCat.sig}
    (h : T.IsLayerAt x₀ x₁ z s) (h' : T.IsLayerAt x₀ x₁ z s') : s = s' := by
  obtain ⟨-, x, hx₀, hx₁, hn, hl, hr⟩ := h
  obtain ⟨-, x', hx₀', hx₁', hn', hl', hr'⟩ := h'
  have hxx : x = x' := by
    rcases lt_trichotomy x x' with hlt | heq | hgt
    · exact absurd hn (hl'.not_isNode hx₀ hlt _)
    · exact heq
    · exact absurd hn' (hl.not_isNode hx₀' hgt _)
  subst hxx
  cases s
  cases s'
  simp only [Slab.mk.injEq]
  exact ⟨hl.unique hl', hn.unique hn', hr.unique hr'⟩

/-- A regular level carries no node. -/
theorem IsLevelWord.not_isLayerAt {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsLevelWord x₀ x₁ z l) (s : Slab RibbonCat.sig) : ¬ T.IsLayerAt x₀ x₁ z s := by
  rintro ⟨-, x, hx₀, hx₁, hn, -, -⟩
  exact h.2.not_isNode hx₀ hx₁ _ hn

/-! ### Items -/

/-- A regular level at the height of no mark carries no item. -/
theorem IsLevelWord.not_isItemAt {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    {M : List (Mark a c)} (h : T.IsLevelWord x₀ x₁ z l) (hM : ∀ m ∈ M, m.height T ≠ z)
    (ws : List (Slab RibbonCat.sig)) : ¬ T.IsItemAt x₀ x₁ M z ws := by
  rintro (⟨-, s, hs, -⟩ | ⟨m, hm, hmark, -⟩)
  · exact h.not_isLayerAt s hs
  · exact hM m hm hmark.2.2.1

/-- The slabs of an item are unique. -/
theorem IsItemAt.unique {T : TangleB a c} {x₀ x₁ z : ℝ} {M : List (Mark a c)}
    {ws ws' : List (Slab RibbonCat.sig)} (h : T.IsItemAt x₀ x₁ M z ws)
    (h' : T.IsItemAt x₀ x₁ M z ws') : ws = ws' := by
  rcases h with ⟨hno, s, hs, rfl⟩ | ⟨m, hm, hmark, huniq⟩ <;>
    rcases h' with ⟨hno', s', hs', rfl⟩ | ⟨m', hm', hmark', -⟩
  · rw [hs.unique hs']
  · exact absurd hmark'.2.2.1 (hno m' hm')
  · exact absurd hmark.2.2.1 (hno' m hm)
  · have e : m' = m := huniq m' hm' hmark'.2.2.1
    subst e
    obtain ⟨-, -, -, -, -, -, -, L, R, hL, hR, rfl⟩ := hmark
    obtain ⟨-, -, -, -, -, -, -, L', R', hL', hR', rfl⟩ := hmark'
    rw [hL.unique hL', hR.unique hR']

/-- Without marks, an item is a level with one node, read as one slab. -/
theorem isItemAt_nil_iff {T : TangleB a c} {x₀ x₁ z : ℝ} {ws : List (Slab RibbonCat.sig)} :
    T.IsItemAt x₀ x₁ [] z ws ↔ ∃ s, T.IsLayerAt x₀ x₁ z s ∧ ws = [s] := by
  constructor
  · rintro (⟨-, h⟩ | ⟨m, hm, -⟩)
    · exact h
    · exact absurd hm List.not_mem_nil
  · exact fun h => Or.inl ⟨fun m hm => absurd hm List.not_mem_nil, h⟩

/-! ### Lists of related items -/

/-- A member of the first of two lists related member by member is related to a member of the
second. -/
theorem exists_of_forall₂_of_mem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => exact absurd hx List.not_mem_nil
  | cons hab _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- A relation between two lists member by member may be replaced by a relation that it implies
on the members of the first list. -/
theorem forall₂_imp_of_mem {α β : Type*} {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (H : ∀ x ∈ l₁, ∀ y, R x y → S x y) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (H _ List.mem_cons_self _ hab)
      (ih fun x hx y hxy => H x (List.mem_cons_of_mem _ hx) y hxy)

/-- An increasing list of numbers, related member by member to a second list, is cut at a
number that is not in the list, together with the second list. -/
theorem exists_split_of_forall₂ {β : Type*} {R : ℝ → β → Prop} {zs : List ℝ} {ws : List β}
    (h : List.Forall₂ R zs ws) (hs : zs.Pairwise (· < ·)) {b : ℝ} (hb : b ∉ zs) :
    ∃ zs₁ zs₂ ws₁ ws₂, zs = zs₁ ++ zs₂ ∧ ws = ws₁ ++ ws₂ ∧ List.Forall₂ R zs₁ ws₁ ∧
      List.Forall₂ R zs₂ ws₂ ∧ (∀ z ∈ zs₁, z < b) ∧ ∀ z ∈ zs₂, b < z := by
  induction h with
  | nil =>
    exact ⟨[], [], [], [], rfl, rfl, List.Forall₂.nil, List.Forall₂.nil,
      fun z hz => absurd hz List.not_mem_nil, fun z hz => absurd hz List.not_mem_nil⟩
  | @cons z w zs ws hzw hrest ih =>
    rw [List.pairwise_cons] at hs
    have hbz : b ≠ z := fun e => hb (e ▸ List.mem_cons_self)
    have hb' : b ∉ zs := fun h1 => hb (List.mem_cons_of_mem _ h1)
    rcases lt_or_gt_of_ne hbz with hlt | hgt
    · exact ⟨[], z :: zs, [], w :: ws, rfl, rfl, List.Forall₂.nil, List.Forall₂.cons hzw hrest,
        fun y hy => absurd hy List.not_mem_nil, fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hlt
          · exact hlt.trans (hs.1 y hy)⟩
    · obtain ⟨zs₁, zs₂, ws₁, ws₂, rfl, rfl, h1, h2, h3, h4⟩ := ih hs.2 hb'
      exact ⟨z :: zs₁, zs₂, w :: ws₁, ws₂, rfl, rfl, List.Forall₂.cons hzw h1, h2,
        fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hgt
          · exact h3 y hy, h4⟩

/-! ### The word of a window -/

/-- The word of a window is unique. -/
theorem IsWordIn.unique {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {w w' : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' M w)
    (h' : T.IsWordIn x₀ x₁ a' b' M w') : w = w' := by
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := h
  obtain ⟨zs', ws', hs', hr', hf', rfl, ho'⟩ := h'
  have hsub : ∀ {zs zs' : List ℝ} {ws : List (List (Slab RibbonCat.sig))},
      (∀ z ∈ zs, a' < z ∧ z < b') → List.Forall₂ (T.IsItemAt x₀ x₁ M) zs ws →
      (∀ z ∈ Icc a' b', z ∉ zs' → (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z) →
      ∀ z ∈ zs, z ∈ zs' := by
    intro zs zs' ws hr hf ho' z hz
    by_contra hn
    obtain ⟨⟨l, hl⟩, hM⟩ := ho' z ⟨(hr z hz).1.le, (hr z hz).2.le⟩ hn
    obtain ⟨wz, -, hitem⟩ := exists_of_forall₂_of_mem hf hz
    exact hl.not_isItemAt hM wz hitem
  have hzs : zs = zs' := hs.eq_of_mem_iff hs' fun z => ⟨hsub hr hf ho' z, hsub hr' hf' ho z⟩
  subst hzs
  have hu : Relator.RightUnique (T.IsItemAt x₀ x₁ M) := fun _ _ _ h1 h2 => IsItemAt.unique h1 h2
  rw [List.right_unique_forall₂' hu hf hf']

/-- Windows on top of each other: the word of the union is the word of the lower window
followed by the word of the upper window. -/
theorem IsWordIn.append {T : TangleB a c} {x₀ x₁ a' b' c' : ℝ} {M : List (Mark a c)}
    {w w' : List (Slab RibbonCat.sig)} (hab : a' ≤ b') (hbc : b' ≤ c')
    (h : T.IsWordIn x₀ x₁ a' b' M w) (h' : T.IsWordIn x₀ x₁ b' c' M w') :
    T.IsWordIn x₀ x₁ a' c' M (w ++ w') := by
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := h
  obtain ⟨zs', ws', hs', hr', hf', rfl, ho'⟩ := h'
  refine ⟨zs ++ zs', ws ++ ws', ?_, ?_, List.rel_append hf hf', by simp, ?_⟩
  · rw [List.pairwise_append]
    exact ⟨hs, hs', fun z hz z' hz' => (hr z hz).2.trans (hr' z' hz').1⟩
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact ⟨(hr z hz).1, (hr z hz).2.trans_le hbc⟩
    · exact ⟨hab.trans_lt (hr' z hz).1, (hr' z hz).2⟩
  · intro z hz hn
    rw [List.mem_append, not_or] at hn
    rcases le_total z b' with hzb | hzb
    · exact ho z ⟨hz.1, hzb⟩ hn.1
    · exact ho' z ⟨hzb, hz.2⟩ hn.2

/-- A window is cut at a regular level without marks: its word is the word of the part below
the level followed by the word of the part above. -/
theorem IsWordIn.exists_split {T : TangleB a c} {x₀ x₁ a' b' c' : ℝ} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' c' M w) (hab : a' ≤ b')
    (hbc : b' ≤ c') {l : List Bool} (hl : T.IsLevelWord x₀ x₁ b' l)
    (hM : ∀ m ∈ M, m.height T ≠ b') :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ T.IsWordIn x₀ x₁ a' b' M w₁ ∧ T.IsWordIn x₀ x₁ b' c' M w₂ := by
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := h
  have hb : b' ∉ zs := by
    intro hb
    obtain ⟨wz, -, hitem⟩ := exists_of_forall₂_of_mem hf hb
    exact hl.not_isItemAt hM wz hitem
  obtain ⟨zs₁, zs₂, ws₁, ws₂, rfl, rfl, h1, h2, h3, h4⟩ := exists_split_of_forall₂ hf hs hb
  rw [List.pairwise_append] at hs
  refine ⟨ws₁.flatten, ws₂.flatten, by simp, ⟨zs₁, ws₁, hs.1, fun z hz => ?_, h1, rfl, ?_⟩,
    ⟨zs₂, ws₂, hs.2.1, fun z hz => ?_, h2, rfl, ?_⟩⟩
  · exact ⟨(hr z (List.mem_append_left _ hz)).1, h3 z hz⟩
  · intro z hz hn
    refine ho z ⟨hz.1, hz.2.trans hbc⟩ fun hmem => ?_
    rcases List.mem_append.1 hmem with hmem | hmem
    · exact hn hmem
    · exact absurd hz.2 (not_le.2 (h4 z hmem))
  · exact ⟨h4 z hz, (hr z (List.mem_append_right _ hz)).2⟩
  · intro z hz hn
    refine ho z ⟨hab.trans hz.1, hz.2⟩ fun hmem => ?_
    rcases List.mem_append.1 hmem with hmem | hmem
    · exact absurd hz.1 (not_le.2 (h3 z hmem))
    · exact hn hmem

/-- Marks at heights outside a window do not matter for its word. -/
theorem IsWordIn.congr_marks {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (hM : ∀ m ∈ M, m.height T ∉ Icc a' b') :
    T.IsWordIn x₀ x₁ a' b' M w ↔ T.IsWordIn x₀ x₁ a' b' [] w := by
  constructor
  · rintro ⟨zs, ws, hs, hr, hf, rfl, ho⟩
    refine ⟨zs, ws, hs, hr, forall₂_imp_of_mem hf fun z hz wz hitem => ?_, rfl,
      fun z hz hn => ⟨(ho z hz hn).1, fun m hm => absurd hm List.not_mem_nil⟩⟩
    rcases hitem with ⟨-, hlayer⟩ | ⟨m, hm, hmark, -⟩
    · exact isItemAt_nil_iff.2 hlayer
    · refine absurd ?_ (hM m hm)
      rw [hmark.2.2.1]
      exact ⟨(hr z hz).1.le, (hr z hz).2.le⟩
  · rintro ⟨zs, ws, hs, hr, hf, rfl, ho⟩
    have hne : ∀ z ∈ Icc a' b', ∀ m ∈ M, m.height T ≠ z := fun z hz m hm e => hM m hm (e ▸ hz)
    refine ⟨zs, ws, hs, hr, forall₂_imp_of_mem hf fun z hz wz hitem => ?_, rfl,
      fun z hz hn => ⟨(ho z hz hn).1, hne z hz⟩⟩
    exact Or.inl ⟨hne z ⟨(hr z hz).1.le, (hr z hz).2.le⟩, isItemAt_nil_iff.1 hitem⟩

end TangleB
