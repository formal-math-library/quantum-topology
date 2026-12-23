/-
The tetrahedra and faces of a vertex split along part of its star.
-/
import Canon.Lemmas.SpineCalculus.Moves.Star

/-!
# Splitting a vertex along part of its star

In the middle of a sweep of a vertex `v` by a new vertex `w` the set `X` of tetrahedra of the star
has gone over to `w`. The tetrahedra then are the untouched ones, the moved ones with `w` for `v`,
and one with vertices `v` and `w` over each face at `v` between `X` and the rest. A side lies in
one of three kinds of faces: an old face, the copy at `w` of a face at `v`, and the face through
`v` and `w` over an edge at `v`. This file names these and shows that a face has at most two sides,
so that the names determine the gluing.

## Main definitions

* `SpineCalculus.SplitRole`, `SpineCalculus.roleCorner`, `SpineCalculus.roleCell`.

## Main results

* `SpineCalculus.roleCell_pair`: three sides in one face are not all different.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular) (v : M)

/-- The face `f` has a vertex at the point `v`. -/
def IsConeFace (f : T.Face) : Prop :=
  ∃ b, b ≠ (T.side (f, false)).2 ∧ cornerPoint hT (T.side (f, false)).1 b = v

/-- The face `f` has a vertex at `v` and lies between a tetrahedron of `X` and one outside it. -/
def IsCutFace (X : Finset T.Tet) (f : T.Face) : Prop :=
  IsConeFace hT v f ∧ ((T.side (f, false)).1 ∈ X ↔ (T.side (f, true)).1 ∉ X)

/-- The vertex at `v` of a face there, in its first tetrahedron. -/
def coneIndex {f : T.Face} (h : IsConeFace hT v f) : Fin 4 := h.choose

/-- The tetrahedra after the vertex `v` is split along `X`: untouched ones, moved ones and one
over each face at `v` between `X` and the rest. -/
abbrev SplitRole (X : Finset T.Tet) : Type :=
  {u : T.Tet // u ∉ X} ⊕ ({u : T.Tet // u ∈ X} ⊕ {f : T.Face // IsCutFace hT v X f})

variable {hT v} {X : Finset T.Tet}

/-- The chosen index is not the apex and its point is `v`. -/
theorem coneIndex_spec {f : T.Face} (h : IsConeFace hT v f) :
    coneIndex hT v h ≠ (T.side (f, false)).2 ∧
      cornerPoint hT (T.side (f, false)).1 (coneIndex hT v h) = v :=
  h.choose_spec

open Classical in
/-- The vertices of the split tetrahedra, the new vertex being `w`. -/
def roleCorner (w : M) : SplitRole hT v X → Fin 4 → M
  | .inl u, a => cornerPoint hT u.1 a
  | .inr (.inl u), a => if cornerPoint hT u.1 a = v then w else cornerPoint hT u.1 a
  | .inr (.inr f), b =>
    if b = (T.side (f.1, false)).2 then w else cornerPoint hT (T.side (f.1, false)).1 b

/-- A face after the split: an old face, the copy at the new vertex of a face at `v`, or the face
over an edge at `v`. -/
abbrev SplitCell (T : GluedTetrahedra M) : Type :=
  (T.Face × Bool) ⊕ T.Edge

open Classical in
/-- The face in which a side of a split tetrahedron lies; the side is named by its opposite
vertex. -/
def roleCell : SplitRole hT v X → Fin 4 → SplitCell T
  | .inl u, a => .inl ((T.side.symm (u.1, a)).1, false)
  | .inr (.inl u), a => .inl ((T.side.symm (u.1, a)).1, decide (cornerPoint hT u.1 a ≠ v))
  | .inr (.inr f), b =>
    if b = (T.side (f.1, false)).2 then .inl (f.1, false)
    else if b = coneIndex hT v f.2.1 then .inl (f.1, true)
    else .inr (edgeOf T (T.side (f.1, false)).1 (coneIndex hT v f.2.1)
      (2 - b - (T.side (f.1, false)).2 - coneIndex hT v f.2.1))

/-- Three different vertices of a tetrahedron have the fourth as their complement. -/
theorem fourth_spec : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    2 - a - b - c ≠ a ∧ 2 - a - b - c ≠ b ∧ 2 - a - b - c ≠ c := by
  decide

/-- The vertices of a face at `v` are those of its second tetrahedron, too. -/
theorem IsConeFace.exists_side {f : T.Face} (h : IsConeFace hT v f) (i : Bool) :
    ∃ b, b ≠ (T.side (f, i)).2 ∧ cornerPoint hT (T.side (f, i)).1 b = v := by
  obtain ⟨b, hb, hv⟩ := h
  cases i
  · exact ⟨b, hb, hv⟩
  · exact ⟨T.perm f b, fun e => hb ((T.perm f).injective (e.trans (T.perm_apex f).symm)),
      (cornerPoint_perm hT f hb).trans hv⟩

/-- No vertex opposite to a face at `v` is at `v`. -/
theorem IsConeFace.cornerPoint_apex_ne {f : T.Face} (h : IsConeFace hT v f) (i : Bool) :
    cornerPoint hT (T.side (f, i)).1 (T.side (f, i)).2 ≠ v := by
  obtain ⟨b, hb, hv⟩ := h.exists_side i
  exact fun e => hb (cornerPoint_injective hT _ (hv.trans e.symm))

open Classical in
/-- A side of the tetrahedron `u ∈ X` is opposite `v` exactly when its face is not at `v`, provided
that `u` has a vertex there. -/
theorem not_isConeFace_of_cornerPoint_eq {u : T.Tet} {a : Fin 4} (h : cornerPoint hT u a = v) :
    ¬ IsConeFace hT v (T.side.symm (u, a)).1 := fun hc => by
  have := hc.cornerPoint_apex_ne (T.side.symm (u, a)).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
  exact this h

open Classical in
/-- The old side that stands for a side of a split tetrahedron: the side itself, and for a
tetrahedron over a face the side of that face in `X` or outside. -/
def roleKey : SplitRole hT v X → Fin 4 → Bool
  | .inl u, a => (T.side.symm (u.1, a)).2
  | .inr (.inl u), a => (T.side.symm (u.1, a)).2
  | .inr (.inr f), b =>
    if b = (T.side (f.1, false)).2 then decide ((T.side (f.1, true)).1 ∈ X)
    else decide ((T.side (f.1, false)).1 ∈ X)

open Classical in
/-- In a face that is a copy of an old one a side is known from the old side that stands for it. -/
theorem eq_of_roleKey {c : T.Face × Bool} {z z' : SplitRole hT v X × Fin 4}
    (h : roleCell z.1 z.2 = .inl c) (h' : roleCell z'.1 z'.2 = .inl c)
    (hk : roleKey z.1 z.2 = roleKey z'.1 z'.2) : z = z' := by
  -- The side of `c.1` with this key, and what `z` is there.
  have key : ∀ (z : SplitRole hT v X × Fin 4), roleCell z.1 z.2 = .inl c →
      (∃ hu, z = (.inl ⟨(T.side (c.1, roleKey z.1 z.2)).1, hu⟩, (T.side (c.1, roleKey z.1 z.2)).2) ∧
          c.2 = false) ∨
      (∃ hu, z = (.inr (.inl ⟨(T.side (c.1, roleKey z.1 z.2)).1, hu⟩),
          (T.side (c.1, roleKey z.1 z.2)).2) ∧ (c.2 = true ∨ ¬ IsConeFace hT v c.1)) ∨
      (∃ hf : IsCutFace hT v X c.1, z = (.inr (.inr ⟨c.1, hf⟩),
          if c.2 then coneIndex hT v hf.1 else (T.side (c.1, false)).2) ∧
            ((T.side (c.1, roleKey z.1 z.2)).1 ∈ X ↔ c.2 = false)) := by
    rintro ⟨(⟨u, hu⟩ | ⟨u, hu⟩ | ⟨f, hf⟩), a⟩ hz
    · simp only [roleCell, Sum.inl.injEq] at hz
      subst hz
      have hs : T.side ((T.side.symm (u, a)).1, (T.side.symm (u, a)).2) = (u, a) := by simp
      refine .inl ⟨by simp only [roleKey, hs]; exact hu, ?_, rfl⟩
      simp only [roleKey, hs]
    · simp only [roleCell, Sum.inl.injEq] at hz
      subst hz
      have hs : T.side ((T.side.symm (u, a)).1, (T.side.symm (u, a)).2) = (u, a) := by simp
      refine .inr (.inl ⟨by simp only [roleKey, hs]; exact hu, ?_, ?_⟩)
      · simp only [roleKey, hs]
      · by_cases hv : cornerPoint hT u a = v
        · exact .inr (not_isConeFace_of_cornerPoint_eq hv)
        · simp [hv]
    · simp only [roleCell] at hz
      have hiff := hf.2
      by_cases h1 : a = (T.side (f, false)).2
      · rw [if_pos h1, Sum.inl.injEq] at hz
        subst hz
        refine .inr (.inr ⟨hf, by simp [h1], ?_⟩)
        simp only [roleKey, if_pos h1]
        by_cases h2 : (T.side (f, true)).1 ∈ X <;> simp [h2] at hiff ⊢
        exact hiff
      · rw [if_neg h1] at hz
        by_cases h3 : a = coneIndex hT v hf.1
        · rw [if_pos h3, Sum.inl.injEq] at hz
          subst hz
          refine .inr (.inr ⟨hf, by simp [h3], ?_⟩)
          simp only [roleKey, if_neg h1]
          by_cases h2 : (T.side (f, false)).1 ∈ X <;> simp [h2] at hiff ⊢
          exact hiff
        · rw [if_neg h3] at hz
          exact absurd hz (by simp)
  have hz := key z h
  have hz' := key z' h'
  rw [← hk] at hz'
  have hcone : ∀ {hf : IsCutFace hT v X c.1}, IsConeFace hT v c.1 := fun {hf} => hf.1
  rcases hz with ⟨hu, he, hc⟩ | ⟨hu, he, hc⟩ | ⟨hf, he, hc⟩ <;>
    rcases hz' with ⟨hu', he', hc'⟩ | ⟨hu', he', hc'⟩ | ⟨hf', he', hc'⟩
  all_goals first
    | exact he.trans he'.symm
    | exact absurd hu' hu
    | exact absurd hu hu'
    | exact absurd (hc'.2 hc) hu
    | exact absurd (hc.2 hc') hu'
    | exact absurd (hc'.1 hu) (by simpa [@hcone hf'] using hc)
    | exact absurd (hc.1 hu') (by simpa [@hcone hf] using hc')

open Classical in
/-- The edge at `v` of a face between `X` and the rest is an edge of this face. -/
def IsEdgeOfCut (hT : T.IsQuasiRegular) (v : M) (X : Finset T.Tet) (e : T.Edge) (f : T.Face) :
    Prop :=
  ∃ (hf : IsCutFace hT v X f) (c : Fin 4), c ≠ (T.side (f, false)).2 ∧ c ≠ coneIndex hT v hf.1 ∧
    edgeOf T (T.side (f, false)).1 (coneIndex hT v hf.1) c = e

/-- The edges from one vertex of a tetrahedron are different. -/
theorem edgeOf_injective_left (hT : T.IsQuasiRegular) {t : T.Tet} {i c c' : Fin 4} (hc : i ≠ c)
    (hc' : i ≠ c')
    (h : edgeOf T t i c = edgeOf T t i c') : c = c' := by
  have := congrArg (edgeEnds hT) h
  rw [edgeEnds_edgeOf hT hc, edgeEnds_edgeOf hT hc', Sym2.congr_right] at this
  exact cornerPoint_injective hT t this

/-- A side of a face over an edge at `v` belongs to the tetrahedron over a face at that edge. -/
theorem exists_of_roleCell_eq_edge {e : T.Edge} {z : SplitRole hT v X × Fin 4}
    (h : roleCell z.1 z.2 = .inr e) :
    ∃ f : {f : T.Face // IsCutFace hT v X f}, z.1 = .inr (.inr f) ∧ IsEdgeOfCut hT v X e f.1 ∧
      z.2 ≠ (T.side (f.1, false)).2 ∧ z.2 ≠ coneIndex hT v f.2.1 ∧
        edgeOf T (T.side (f.1, false)).1 (coneIndex hT v f.2.1)
          (2 - z.2 - (T.side (f.1, false)).2 - coneIndex hT v f.2.1) = e := by
  obtain ⟨(u | u | f), a⟩ := z
  · simp [roleCell] at h
  · simp [roleCell] at h
  · refine ⟨f, rfl, ?_⟩
    simp only [roleCell] at h ⊢
    split_ifs at h with h1 h2
    obtain rfl := Sum.inr_injective h
    obtain ⟨-, h3, h4⟩ := fourth_spec a _ _ h1 h2 (coneIndex_spec f.2.1).1.symm
    exact ⟨⟨f.2, _, h3, h4, rfl⟩, h1, h2, rfl⟩

open Classical in
/-- If at most two faces between `X` and the rest contain one edge at `v`, three sides in one face
after the split are not all different. -/
theorem roleCell_pair (hdeg : ∀ e : T.Edge,
      (univ.filter fun f => IsEdgeOfCut hT v X e f).card ≤ 2)
    {z₁ z₂ z₃ : SplitRole hT v X × Fin 4} (h₂ : roleCell z₂.1 z₂.2 = roleCell z₁.1 z₁.2)
    (h₃ : roleCell z₃.1 z₃.2 = roleCell z₁.1 z₁.2) : z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃ := by
  rcases hc : roleCell z₁.1 z₁.2 with c | e <;> rw [hc] at h₂ h₃
  · rcases h : roleKey z₁.1 z₁.2 <;> rcases h' : roleKey z₂.1 z₂.2 <;>
      rcases h'' : roleKey z₃.1 z₃.2 <;>
      first
      | exact .inl (eq_of_roleKey hc h₂ (h.trans h'.symm))
      | exact .inr (.inl (eq_of_roleKey hc h₃ (h.trans h''.symm)))
      | exact .inr (.inr (eq_of_roleKey h₂ h₃ (h'.trans h''.symm)))
  · obtain ⟨f₁, r₁, e₁, a₁, b₁, c₁⟩ := exists_of_roleCell_eq_edge hc
    obtain ⟨f₂, r₂, e₂, a₂, b₂, c₂⟩ := exists_of_roleCell_eq_edge h₂
    obtain ⟨f₃, r₃, e₃, a₃, b₃, c₃⟩ := exists_of_roleCell_eq_edge h₃
    have heq : ∀ (f : {f : T.Face // IsCutFace hT v X f}) (a a' : Fin 4),
        a ≠ (T.side (f.1, false)).2 → a ≠ coneIndex hT v f.2.1 →
        a' ≠ (T.side (f.1, false)).2 → a' ≠ coneIndex hT v f.2.1 →
        edgeOf T (T.side (f.1, false)).1 (coneIndex hT v f.2.1)
            (2 - a - (T.side (f.1, false)).2 - coneIndex hT v f.2.1) = e →
        edgeOf T (T.side (f.1, false)).1 (coneIndex hT v f.2.1)
            (2 - a' - (T.side (f.1, false)).2 - coneIndex hT v f.2.1) = e → a = a' := by
      intro f a a' ha hb ha' hb' hc hc'
      have hne := (coneIndex_spec f.2.1).1.symm
      have := edgeOf_injective_left hT (fourth_spec a _ _ ha hb hne).2.2.symm
        (fourth_spec a' _ _ ha' hb' hne).2.2.symm (hc.trans hc'.symm)
      simpa using this
    by_cases h12 : f₁ = f₂
    · subst h12
      exact .inl (Prod.ext (r₁.trans r₂.symm) (heq _ _ _ a₁ b₁ a₂ b₂ c₁ c₂))
    by_cases h13 : f₁ = f₃
    · subst h13
      exact .inr (.inl (Prod.ext (r₁.trans r₃.symm) (heq _ _ _ a₁ b₁ a₃ b₃ c₁ c₃)))
    by_cases h23 : f₂ = f₃
    · subst h23
      exact .inr (.inr (Prod.ext (r₂.trans r₃.symm) (heq _ _ _ a₂ b₂ a₃ b₃ c₂ c₃)))
    exfalso
    have hsub : ({f₁.1, f₂.1, f₃.1} : Finset T.Face) ⊆
        univ.filter fun f => IsEdgeOfCut hT v X e f := by
      simp [insert_subset_iff, e₁, e₂, e₃]
    have := (card_le_card hsub).trans (hdeg e)
    rw [card_insert_of_notMem (by simp [Subtype.coe_inj, h12, h13]),
      card_pair (by simp [Subtype.coe_inj, h23])] at this
    omega

end SpineCalculus
