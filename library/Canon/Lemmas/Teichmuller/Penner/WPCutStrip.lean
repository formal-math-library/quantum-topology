/-
The strip of faces crossed by a cut of the cusps.
-/
import Canon.Lemmas.FareySet.Faces

/-!
# The strip along a cut of the Farey set

A geodesic of the universal cover cuts the cusps in the set `L` on its left and the others on
its right, and the cusps on one side do not link those on the other.  The edges crossing the cut
form a chain in which two consecutive ones are sides of one face: the forward step from an edge
`(l, r)` keeps the end that lies on the other side of the cut from the third vertex of the face
beyond it.  Between two crossing edges there are only finitely many others, so forward steps
lead from each to every one ahead of it.

## Main definitions and statements

* `FareySet.IdealTriangulation.IsCutCrossing`, `IsStep`, `IsAhead`.
* `FareySet.IdealTriangulation.exists_isStep`, `isStep_right_unique`, `isStep_left_unique`.
* `FareySet.IdealTriangulation.reflTransGen_isStep_of_isAhead`: the chain is connected.
-/

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} (T : IdealTriangulation G p cusp ι) (L : Set C)

/-- An edge crossing the cut, its left end first. -/
def IsCutCrossing (e : C × C) : Prop :=
  e.1 ∈ L ∧ e.2 ∉ L ∧ T.IsEdge s(e.1, e.2)

open Classical in
/-- The forward step: the face beyond the edge is crossed into the next edge. -/
def IsStep (e f : C × C) : Prop :=
  ∃ z, sbtw e.1 e.2 z ∧ T.IsEdge s(e.1, z) ∧ T.IsEdge s(z, e.2) ∧
    f = if z ∈ L then (z, e.2) else (e.1, z)

/-- The crossing edge `f` is not behind `e`. -/
def IsAhead (e f : C × C) : Prop :=
  ¬ sbtw e.1 f.1 e.2 ∧ ¬ sbtw e.1 f.2 e.2

variable {T L}

/-- A step leads to a crossing edge. -/
theorem IsStep.isCutCrossing {e f : C × C} (h : T.IsStep L e f) (he : T.IsCutCrossing L e) :
    T.IsCutCrossing L f := by
  obtain ⟨z, -, h1, h2, rfl⟩ := h
  split_ifs with hz
  · exact ⟨hz, he.2.1, h2⟩
  · exact ⟨he.1, hz, h1⟩

/-- The forward step exists. -/
theorem exists_isStep (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {e : C × C}
    (he : T.IsCutCrossing L e) : ∃ f, T.IsStep L e f := by
  have hr := T.isEdge_comm.1 he.2.2
  obtain ⟨c, hc⟩ := hin _ _ hr
  obtain ⟨z, hz, h1, h2⟩ := T.exists_face hr hc
  exact ⟨_, z, sbtw_cyclic_right hz, T.isEdge_comm.1 h2, T.isEdge_comm.1 h1, rfl⟩

/-- The forward step is unique. -/
theorem isStep_right_unique {e f f' : C × C} (h : T.IsStep L e f) (h' : T.IsStep L e f') :
    f = f' := by
  obtain ⟨z, hz, h1, h2, rfl⟩ := h
  obtain ⟨z', hz', h1', h2', rfl⟩ := h'
  rw [T.face_unique (sbtw_cyclic_left hz) (sbtw_cyclic_left hz') (T.isEdge_comm.1 h2)
    (T.isEdge_comm.1 h1) (T.isEdge_comm.1 h2') (T.isEdge_comm.1 h1')]

/-- Two edges have at most one step into the same edge. -/
theorem isStep_left_unique {e e' f : C × C} (he : T.IsCutCrossing L e)
    (he' : T.IsCutCrossing L e') (h : T.IsStep L e f) (h' : T.IsStep L e' f) : e = e' := by
  obtain ⟨l, r⟩ := e
  obtain ⟨l', r'⟩ := e'
  obtain ⟨z, hz, h1, h2, rfl⟩ := h
  obtain ⟨z', hz', h1', h2', heq⟩ := h'
  simp only [IsCutCrossing] at he he'
  simp only at hz hz' h1 h2 h1' h2' heq ⊢
  have hne : l ≠ r' := fun e => he'.2.1 (e ▸ he.1)
  have hne' : l' ≠ r := fun e => he.2.1 (e ▸ he'.1)
  have hn := T.not_crosses _ _ he.2.2 he'.2.2
  have hn₁ := T.not_crosses _ _ h2 h1'
  have hn₂ := T.not_crosses _ _ h1 h2'
  by_cases ha : z ∈ L <;> by_cases hb : z' ∈ L
  · rw [if_pos ha, if_pos hb, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [T.face_unique (sbtw_cyclic_right hz) (sbtw_cyclic_right hz')
      (T.isEdge_comm.1 h1) he.2.2 (T.isEdge_comm.1 h1') he'.2.2]
  · exfalso
    rw [if_pos ha, if_neg hb, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [crosses_iff] at hn hn₁ hn₂
    obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw z
    have := hbot r'; have := hbot l; have := hbot r
    simp only [hO] at *
    grind
  · exfalso
    rw [if_neg ha, if_pos hb, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [crosses_iff] at hn hn₁ hn₂
    obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw z
    have := hbot r; have := hbot l'
    simp only [hO] at *
    grind
  · rw [if_neg ha, if_neg hb, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [T.face_unique hz hz' he.2.2 (T.isEdge_comm.1 h2) he'.2.2 (T.isEdge_comm.1 h2')]

variable (hL : ∀ a ∈ L, ∀ b ∈ L, ∀ x ∉ L, ∀ y ∉ L, ¬ Crosses s(a, b) s(x, y))
include hL

/-- Of two crossing edges one is ahead of the other. -/
theorem isAhead_or_isAhead {e f : C × C} (he : T.IsCutCrossing L e) (hf : T.IsCutCrossing L f) :
    IsAhead e f ∨ IsAhead f e := by
  obtain ⟨l, r⟩ := e
  obtain ⟨l', r'⟩ := f
  obtain ⟨hl, hr, h⟩ := he
  obtain ⟨hl', hr', h'⟩ := hf
  simp only at hl hr h hl' hr' h'
  have hn := T.not_crosses _ _ h h'
  have hc := hL l hl l' hl' r hr r' hr'
  have : l ≠ r := h.ne
  have : l' ≠ r' := h'.ne
  have : l ≠ r' := fun e => hr' (e ▸ hl)
  have : l' ≠ r := fun e => hr (e ▸ hl')
  rw [crosses_iff] at hn hc
  obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw l
  have := hbot r; have := hbot l'; have := hbot r'
  simp only [IsAhead, hO] at *
  grind

/-- Two crossing edges each ahead of the other are equal. -/
theorem isAhead_antisymm {e f : C × C} (he : T.IsCutCrossing L e) (hf : T.IsCutCrossing L f)
    (h₁ : IsAhead e f) (h₂ : IsAhead f e) : e = f := by
  obtain ⟨l, r⟩ := e
  obtain ⟨l', r'⟩ := f
  obtain ⟨hl, hr, h⟩ := he
  obtain ⟨hl', hr', h'⟩ := hf
  simp only at hl hr h hl' hr' h'
  have hn := T.not_crosses _ _ h h'
  have hc := hL l hl l' hl' r hr r' hr'
  have : l ≠ r := h.ne
  have : l' ≠ r' := h'.ne
  have : l ≠ r' := fun e => hr' (e ▸ hl)
  have : l' ≠ r := fun e => hr (e ▸ hl')
  rw [crosses_iff] at hn hc
  obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw l
  have := hbot r; have := hbot l'; have := hbot r'
  simp only [IsAhead, hO] at *
  rw [Prod.mk.injEq]
  grind

/-- The relation of being ahead is transitive. -/
theorem isAhead_trans {e f g : C × C} (he : T.IsCutCrossing L e) (hf : T.IsCutCrossing L f)
    (hg : T.IsCutCrossing L g) (h₁ : IsAhead e f) (h₂ : IsAhead f g) : IsAhead e g := by
  obtain ⟨l, r⟩ := e
  obtain ⟨l', r'⟩ := f
  obtain ⟨l'', r''⟩ := g
  obtain ⟨hl, hr, h⟩ := he
  obtain ⟨hl', hr', h'⟩ := hf
  obtain ⟨hl'', hr'', h''⟩ := hg
  simp only at hl hr h hl' hr' h' hl'' hr'' h''
  have hn := T.not_crosses _ _ h h'
  have hn' := T.not_crosses _ _ h h''
  have hn'' := T.not_crosses _ _ h' h''
  have hc := hL l hl l' hl' r hr r' hr'
  have hc' := hL l hl l'' hl'' r hr r'' hr''
  have hc'' := hL l' hl' l'' hl'' r' hr' r'' hr''
  have : l ≠ r := h.ne
  have : l' ≠ r' := h'.ne
  have : l'' ≠ r'' := h''.ne
  have : l ≠ r' := fun e => hr' (e ▸ hl)
  have : l' ≠ r := fun e => hr (e ▸ hl')
  have : l ≠ r'' := fun e => hr'' (e ▸ hl)
  have : l'' ≠ r := fun e => hr (e ▸ hl'')
  have : l' ≠ r'' := fun e => hr'' (e ▸ hl')
  have : l'' ≠ r' := fun e => hr' (e ▸ hl'')
  rw [crosses_iff] at hn hn' hn'' hc hc' hc''
  obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw l
  have := hbot r; have := hbot l'; have := hbot r'; have := hbot l''; have := hbot r''
  simp only [IsAhead, hO] at *
  grind

/-- A step goes ahead, and stays behind every other edge that is ahead. -/
theorem IsStep.isAhead {e f g : C × C} (he : T.IsCutCrossing L e) (hg : T.IsCutCrossing L g)
    (h : T.IsStep L e f) : e ≠ f ∧ IsAhead e f ∧ (IsAhead e g → e ≠ g → IsAhead f g) := by
  obtain ⟨l, r⟩ := e
  obtain ⟨l', r'⟩ := g
  obtain ⟨hl, hr, h0⟩ := he
  obtain ⟨hl', hr', h'⟩ := hg
  obtain ⟨z, hz, h1, h2, rfl⟩ := h
  simp only at hl hr h0 hl' hr' h' hz h1 h2
  have hn := T.not_crosses _ _ h0 h'
  have hn1 := T.not_crosses _ _ h1 h'
  have hn2 := T.not_crosses _ _ h2 h'
  have : l ≠ r := h0.ne
  have : l' ≠ r' := h'.ne
  have : l ≠ r' := fun e => hr' (e ▸ hl)
  have : l' ≠ r := fun e => hr (e ▸ hl')
  have hc := hL l hl l' hl' r hr r' hr'
  rw [crosses_iff] at hn hn1 hn2 hc
  obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw l
  have := hbot r; have := hbot l'; have := hbot r'; have := hbot z
  split_ifs with hzL
  · have hc2 := hL z hzL l' hl' r hr r' hr'
    have hc3 := hL l hl z hzL r hr r' hr'
    rw [crosses_iff] at hc2 hc3
    simp only [IsAhead, hO, ne_eq, Prod.mk.injEq] at *
    grind
  · have hc2 := hL l hl l' hl' z hzL r' hr'
    have hc3 := hL l hl l' hl' r hr z hzL
    rw [crosses_iff] at hc2 hc3
    simp only [IsAhead, hO, ne_eq, Prod.mk.injEq] at *
    grind

/-- Finitely many crossing edges lie between two of them. -/
theorem finite_between {e g : C × C} (he : T.IsCutCrossing L e) (hg : T.IsCutCrossing L g) :
    {f | T.IsCutCrossing L f ∧ IsAhead e f ∧ IsAhead f g}.Finite := by
  obtain ⟨l, r⟩ := e
  obtain ⟨l', r'⟩ := g
  have hp : (({l, l'} : Set C) ×ˢ ({r, r'} : Set C)).Finite :=
    ((Set.finite_singleton l').insert l).prod ((Set.finite_singleton r').insert r)
  let X : Set (Sym2 C) := {t | (T.label t).isSome ∧ Crosses s(l, l') t} ∪
    {t | (T.label t).isSome ∧ Crosses s(r, r') t}
  have hX : X.Finite := (T.finite_crosses _).union (T.finite_crosses _)
  refine ((hX.preimage' (f := fun q : C × C => s(q.1, q.2)) fun t _ => ?_).union hp).subset ?_
  · induction t using Sym2.ind with
    | h a b =>
      refine (((Set.finite_singleton ((b, a) : C × C)).insert (a, b))).subset fun q hq => ?_
      simpa [Sym2.eq_iff, Prod.ext_iff] using hq
  · rintro ⟨x, y⟩ ⟨⟨hx, hy, hxy⟩, h₁, h₂⟩
    obtain ⟨hl, hr, h⟩ := he
    obtain ⟨hl', hr', h'⟩ := hg
    simp only at hl hr h hl' hr' h' hx hy hxy
    by_cases hxm : x = l ∨ x = l'
    · by_cases hym : y = r ∨ y = r'
      · exact Or.inr ⟨by simpa using hxm, by simpa using hym⟩
      · refine Or.inl (Or.inr ⟨hxy, ?_⟩)
        show Crosses s(r, r') s(x, y)
        have hc1 := hL l hl x hx r hr y hy
        have : l ≠ r := h.ne
        have : l ≠ r' := fun e => hr' (e ▸ hl)
        have : l' ≠ r' := h'.ne
        have : x ≠ y := hxy.ne
        have : l ≠ y := fun e => hy (e ▸ hl)
        have : x ≠ r := fun e => hr (e ▸ hx)
        have : x ≠ r' := fun e => hr' (e ▸ hx)
        have : l' ≠ y := fun e => hy (e ▸ hl')
        have : l' ≠ r := fun e => hr (e ▸ hl')
        rw [crosses_iff]
        refine Or.inr ?_
        rw [crosses_iff] at hc1
        obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw l
        have := hbot r; have := hbot l'; have := hbot r'; have := hbot x; have := hbot y
        simp only [IsAhead, hO] at h₁ h₂ hc1 ⊢
        clear hL hX hp hxy h h'
        rcases hxm with rfl | rfl <;> grind
    · refine Or.inl (Or.inl ⟨hxy, ?_⟩)
      show Crosses s(l, l') s(x, y)
      have hc1 := hL l hl x hx r hr y hy
      have : l ≠ r := h.ne
      have : l' ≠ r' := h'.ne
      have : x ≠ y := hxy.ne
      have : l ≠ y := fun e => hy (e ▸ hl)
      have : l' ≠ y := fun e => hy (e ▸ hl')
      have : x ≠ r := fun e => hr (e ▸ hx)
      have : x ≠ r' := fun e => hr' (e ▸ hx)
      have : l' ≠ r := fun e => hr (e ▸ hl')
      have : l ≠ r' := fun e => hr' (e ▸ hl)
      rw [crosses_iff]
      refine Or.inr ?_
      rw [crosses_iff] at hc1
      obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw l
      have := hbot r; have := hbot l'; have := hbot r'; have := hbot x; have := hbot y
      simp only [IsAhead, hO] at h₁ h₂ hc1 ⊢
      clear hL hX hp hxy h h'
      grind

/-- **The strip is connected.**  Forward steps lead to every crossing edge ahead. -/
theorem reflTransGen_isStep_of_isAhead (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    {e g : C × C} (he : T.IsCutCrossing L e) (hg : T.IsCutCrossing L g) (h : IsAhead e g) :
    Relation.ReflTransGen (T.IsStep L) e g := by
  induction hn : {f | T.IsCutCrossing L f ∧ IsAhead e f ∧ IsAhead f g}.ncard
    using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    by_cases heg : e = g
    · exact heg ▸ .refl
    obtain ⟨f, hf⟩ := exists_isStep hin he
    obtain ⟨hne, hef, hstay⟩ := hf.isAhead hL he hg
    have hfc := hf.isCutCrossing he
    refine .head hf (ih _ ?_ hfc (hstay h heg) rfl)
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1,
      isAhead_trans hL he hfc hx.1 hef hx.2.1, hx.2.2⟩, fun hsub => ?_⟩ (finite_between hL he hg)
    have hmem : e ∈ {x | T.IsCutCrossing L x ∧ IsAhead f x ∧ IsAhead x g} :=
      hsub ⟨he, by
        constructor
        · exact sbtw_irrefl_left
        · exact sbtw_irrefl_right, h⟩
    exact hne (isAhead_antisymm hL he hfc hef hmem.2.1)

end FareySet.IdealTriangulation
