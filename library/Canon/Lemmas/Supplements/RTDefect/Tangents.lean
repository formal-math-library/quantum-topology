/-
Tangent vectors at points of lines on decorated spheres.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Circle
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Starred
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureSet

/-!
# Tangent vectors at points of lines and walls

An edge from an end of a strand is a tangent vector there if the walls of the strand are met in
their order from it on.  It can be turned within its region.

## Main definitions

* `DefectTQFT.RTDefect.IsTangentOf S X ε p v`: the strand `X` at `p` has the tangent vector `v`.
* `Supplements.IsTangent S p v`: at a point `p` of a line, `v` is a tangent vector.

## Main results

* `DefectTQFT.RTDefect.isTangentOf_iff`: tangent vectors when edges get other names.
* `DefectTQFT.RTDefect.IsTangentOf.of_triangle`: tangent vectors can be turned.
* `Supplements.isTangent_of_isPuncture`, `Supplements.IsTangent.exists_isPuncture`: they are the
  tangent vectors of punctures.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe u v

namespace Supplements

/-- A list without repetitions can be rotated in one way to a given first entry. -/
theorem eq_of_isRotated_cons {α : Type*} {a : α} {l l' : List α} (h : a :: l ~r a :: l')
    (hn : (a :: l).Nodup) : l = l' := by
  obtain ⟨s, t, h₁, rfl⟩ := exists_append_of_isRotated h
  cases s with
  | nil => simpa using h₁
  | cons b s =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj h₁
    simp at hn

theorem not_isWallEdge_of_region {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {u v : ℕ}
    (h : ∃ c, S.label {u, v} = some ⟨3, c⟩) : ¬ IsWallEdge S u v := by
  rintro ⟨-, w, hw⟩
  obtain ⟨c, hc⟩ := h
  simpa using congrArg (Option.map Sigma.fst) (hw.symm.trans hc)

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {I : Finset ι} {S S' : StratifiedComplex (HigherLabel P E) 1} {p u v w : ℕ}

/-- The strand `X` ends at the point `p` with the orientation `ε`, and `v` is the next vertex in the
direction of its tangent vector. -/
def _root_.DefectTQFT.RTDefect.IsTangentOf (S : StratifiedComplex (HigherLabel P E) 1)
    (X : StrandLabel P E I) (ε : ℤˣ) (p v : ℕ) : Prop :=
  ∃ l, IsStar S p (if ε = 1 then v :: l else (v :: l).reverse) ∧ IsStrandAt S p X ε (v :: l)

/-- The tangent vector lies on an edge. -/
theorem _root_.DefectTQFT.RTDefect.IsTangentOf.ne_and_mem {X : StrandLabel P E I} {ε : ℤˣ}
    (h : IsTangentOf S X ε p v) : v ≠ p ∧ {p, v} ∈ S.faces := by
  obtain ⟨l, hl, -⟩ := h
  exact (hl.2.1 v).1 (by split_ifs <;> simp)

/-- If `p` is a point of a line, its walls are met in their order from the edge to `v` on. -/
def IsTangent (S : StratifiedComplex (HigherLabel P E) 1) (p v : ℕ) : Prop :=
  ∀ x : LineLabel P E, S.label {p} = some ⟨1, x⟩ →
    IsTangentOf S (I := loopRegions x.region) (.inl ⟨x, subset_rfl⟩) (S.orient {p}) p v

/-- Tangent vectors when the edges at a vertex get other names. -/
theorem _root_.DefectTQFT.RTDefect.isTangentOf_iff {f : ℕ × ℕ → Option (ℕ × ℕ)}
    (h : AreRenamed f S' S p p) (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hS' : IsDefectSphere (higherData P E).adjacency (i := 0) S') (hf : f (p, u) = some (p, v))
    (hu : u ≠ p ∧ {p, u} ∈ S'.faces) {X : StrandLabel P E I} {ε : ℤˣ} :
    IsTangentOf S' X ε p u ↔ IsTangentOf S X ε p v := by
  have hr (l : List ℕ) : renameStar f p (u :: l) = v :: renameStar f p l :=
    List.filterMap_cons_some (by rw [hf]; rfl)
  have hrev (l : List ℕ) : renameStar f p l.reverse = (renameStar f p l).reverse :=
    List.filterMap_reverse
  have hm {l : List ℕ} (hl : IsStar S' p (if ε = 1 then u :: l else (u :: l).reverse)) :
      ∀ u' ∈ u :: l, u' ≠ p ∧ {p, u'} ∈ S'.faces := fun u' hu' =>
    (hl.2.1 u').1 (by split_ifs <;> simpa [or_comm] using hu')
  constructor
  · rintro ⟨l, h₁, h₂⟩
    have h₃ := h.isStar _ h₁
    have h₄ := (h.isStrandAt_iff (hm h₁)).2 h₂
    rw [hr] at h₄
    refine ⟨renameStar f p l, ?_, h₄⟩
    split_ifs at h₃ ⊢
    · rwa [hr] at h₃
    · rwa [hrev, hr] at h₃
  · rintro ⟨l, h₁, h₂⟩
    obtain ⟨t, ht⟩ := exists_isStar hS' (mem_vertices_of_mem hu.2 (v := p) (by simp))
    obtain ⟨s, r, rfl⟩ := List.append_of_mem ((ht.2.1 u).2 hu)
    obtain ⟨l', hl'⟩ : ∃ l', IsStar S' p (if ε = 1 then u :: l' else (u :: l').reverse) := by
      split_ifs
      · exact ⟨r ++ s, ht.of_isRotated List.isRotated_append⟩
      · refine ⟨(r ++ s).reverse, ht.of_isRotated ?_⟩
        simpa using List.isRotated_append (l := s ++ [u]) (l' := r)
    have h₃ := h.isStar _ hl'
    obtain rfl : renameStar f p l' = l := by
      split_ifs at h₁ h₃
      · rw [hr] at h₃
        exact eq_of_isRotated_cons (h₃.isRotated hS h₁) h₃.1
      · rw [hrev, hr] at h₃
        exact eq_of_isRotated_cons (List.isRotated_reverse_iff.1 (h₃.isRotated hS h₁))
          (List.nodup_reverse.1 h₃.1)
    exact ⟨l', hl', (h.isStrandAt_iff (hm hl')).1 (by rwa [hr])⟩

theorem isTangent_iff {f : ℕ × ℕ → Option (ℕ × ℕ)} (h : AreRenamed f S' S p p)
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hS' : IsDefectSphere (higherData P E).adjacency (i := 0) S') (hf : f (p, u) = some (p, v))
    (hu : u ≠ p ∧ {p, u} ∈ S'.faces) : IsTangent S' p u ↔ IsTangent S p v := by
  have hl := h.label_vertex
  refine ⟨fun h' x hx => ?_, fun h' x hx => ?_⟩
  · rw [h.orient_vertex x hx]
    exact (isTangentOf_iff h hS hS' hf hu).1 (h' x (hl ▸ hx))
  · rw [← h.orient_vertex x (hl.trans hx)]
    exact (isTangentOf_iff h hS hS' hf hu).2 (h' x (hl.trans hx))

/-- The next neighbours of a neighbour `v`. -/
theorem eq_cons_or_concat (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) {l : List ℕ}
    (hl : IsStar S p (v :: l)) (hn : [p, v, w].Nodup) (hf : {p, v, w} ∈ S.faces) :
    ∃ l', l = w :: l' ∨ l = l' ++ [w] := by
  have hc := hl.chain_isTri hS (mem_vertices_of_mem hf (by simp))
  rw [Cycle.chain_coe_cons] at hc
  have hl₀ : l ≠ [] := by
    rintro rfl
    simpa using (List.isChain_pair.1 hc).1
  have h : IsTri S (S.orient {p, v, w} * shuffleSign {p} {v} * shuffleSign {p, v} {w}) p v w :=
    ⟨hn, hf, rfl⟩
  rcases Int.units_eq_one_or (S.orient {p, v, w} * shuffleSign {p} {v} * shuffleSign {p, v} {w})
    with e | e <;> rw [e] at h
  · obtain ⟨u, l, rfl⟩ := List.exists_cons_of_ne_nil hl₀
    exact ⟨l, .inl (by rw [h.unique hS.1 (List.isChain_cons_cons.1 hc).1])⟩
  · obtain ⟨l, u, rfl⟩ := l.eq_nil_or_concat'.resolve_left hl₀
    have h' : IsTri S 1 p u v := by
      have : [u, v] <:+: v :: (l ++ [u] ++ [v]) := ⟨v :: l, [], by simp⟩
      exact List.isChain_pair.1 (hc.infix this)
    have h := h.swap
    rw [neg_neg] at h
    exact ⟨l, .inr (by rw [h.rotate.unique hS.1 h'.rotate])⟩

/-- The tangent vector can be turned to the next edge in the same region. -/
theorem _root_.DefectTQFT.RTDefect.IsTangentOf.of_triangle {X : StrandLabel P E I} {ε : ℤˣ}
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) (h : IsTangentOf S X ε p v)
    (hn : [p, v, w].Nodup) (hf : {p, v, w} ∈ S.faces) (hv : ¬ IsWallEdge S p v)
    (hw : ¬ IsWallEdge S p w) : IsTangentOf S X ε p w := by
  obtain ⟨l, h₁, h₂⟩ := h
  obtain ⟨l', hl'⟩ : ∃ l', l = w :: l' ∨ l = l' ++ [w] := by
    split_ifs at h₁
    · exact eq_cons_or_concat hS h₁ hn hf
    · have h₁ : IsStar S p (v :: l.reverse) := h₁.of_isRotated
        (by simpa using List.isRotated_append (l := l.reverse) (l' := [v]))
      obtain ⟨l', h | h⟩ := eq_cons_or_concat hS h₁ hn hf
      · exact ⟨l'.reverse, .inr (by simpa using congrArg List.reverse h)⟩
      · exact ⟨l'.reverse, .inl (by simpa using congrArg List.reverse h)⟩
  obtain ⟨m, hm, hw'⟩ : ∃ m, v :: l ~r w :: m ∧ onWalls S p (w :: m) = onWalls S p (v :: l) := by
    rcases hl' with rfl | rfl
    · exact ⟨l' ++ [v], by simpa using List.isRotated_append (l := [v]) (l' := w :: l'),
        by simp [onWalls, List.filter_append, hv, hw]⟩
    · exact ⟨v :: l', by simpa using List.isRotated_append (l := v :: l') (l' := [w]),
        by simp [onWalls, List.filter_append, hv, hw]⟩
  refine ⟨m, ?_, h₂.label_point, hw' ▸ h₂.label_ends⟩
  split_ifs at h₁ ⊢
  exacts [h₁.of_isRotated hm, h₁.of_isRotated hm.reverse]

/-- A cyclic list in the other order. -/
theorem _root_.Cycle.Chain.reverse {α : Type*} {r r' : α → α → Prop} {l : List α}
    (h : Cycle.Chain r (l : Cycle α)) (H : ∀ a b, r a b → r' b a) :
    Cycle.Chain r' (l.reverse : List α) := by
  rw [chain_coe_iff] at h ⊢
  exact ⟨List.isChain_reverse.2 (h.1.imp H), fun x hx y hy => H _ _ (h.2 y (by simpa using hy) x
    (by simpa using hx))⟩

section Puncture

variable {R : Finset ι} {x : LineLabel P E} {τ : Set (ℕ × ℤˣ)}

/-- The tangent vector of a puncture at a point of a line. -/
theorem isTangent_of_isPuncture (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    {hx : loopRegions x.region ⊆ R} {ends : List ℕ}
    (h : IsPuncture S τ p (.inl ⟨x, hx⟩) v (S.orient {p}) ends) : IsTangent S p v := by
  intro x' hx'
  obtain rfl : x = x' :=
    eq_of_heq (Sigma.mk.inj (Option.some.inj (h.label_point.1.symm.trans hx'))).2
  obtain ⟨-, _, h₀, h₁, h₂, h₃⟩ := h.isAround
  obtain ⟨T, h₀, hn, hm, hc⟩ := exists_star h₀ h₁ h₂ h₃
  have h₄ := isStrandAt_of_isPuncture h (h₀.cons v) hn.of_cons
  refine ⟨T, ?_, h₄.label_point, h₄.label_ends⟩
  split_ifs with ho
  · exact ⟨hn.of_cons, hm, ho ▸ hc⟩
  · refine isStar_reverse ?_ hn hm ((Int.units_eq_one_or (S.orient {p})).resolve_left ho ▸ hc)
    rintro rfl
    obtain ⟨Q⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem ((hm v).1 (by simp)).2 (v := p)
      (by simp))
    have hQ (i : ℕ) : Q.vertex i = v := List.mem_singleton.1
      ((hm _).2 ⟨(ne_vertex Q i).symm, (mem_faces_link.1 (Q.vertex_mem i)).2.2⟩)
    exact Q.vertex_ne_succ 0 ((hQ 0).trans (hQ 1).symm)

/-- A point is a puncture if the walls of a strand are met in their order from a vector on. -/
theorem exists_isPuncture_of_isStar {X : StrandLabel P E R} {ε : ℤˣ} {l : List ℕ}
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hl : IsStar S p (if ε = 1 then v :: l else (v :: l).reverse))
    (hX : match X with
      | .inl x => S.label {p} = some ⟨1, x.1⟩ ∧ S.orient {p} = ε
      | .inr w => S.label {p} = some ⟨2, w.1.1⟩ ∧ (p, ε) ∈ τ)
    (hw : List.Forall₂ (IsWallOn p S ε) (onWalls S p (v :: l)) X.walls)
    (hv : ∃ c, S.label {p, v} = some ⟨3, c⟩) : ∃ ends, IsPuncture S τ p X v ε ends := by
  have ho : onWalls S p (v :: l) = onWalls S p l :=
    List.filter_cons_of_neg (by simpa using not_isWallEdge_of_region hv)
  have hn : (v :: l).Nodup := by
    split_ifs at hl
    exacts [hl.1, List.nodup_reverse.1 hl.1]
  have hm (u : ℕ) : u ∈ v :: l ↔ u ≠ p ∧ {p, u} ∈ S.faces := by
    rw [← hl.2.1]
    split_ifs
    exacts [.rfl, List.mem_reverse.symm]
  refine ⟨onWalls S p l, hX, hv, ⟨fun u hu => ?_, v :: l, List.filter_sublist.cons_cons v,
    hn, hm, ?_⟩, ho ▸ hw⟩
  · exact List.mem_cons_of_mem v (ho ▸ mem_onWalls.2 ⟨(hm u).2 ⟨hu.1.symm, hu.mem_faces⟩, hu⟩)
  · have hp : p ∈ S.vertices := mem_vertices_of_mem ((hm v).1 (by simp)).2 (by simp)
    split_ifs at hl with ho
    · rw [ho]
      exact hl.2.2
    · rw [(Int.units_eq_one_or ε).resolve_left ho, ← List.reverse_reverse (v :: l)]
      exact (hl.chain_isTri hS hp).reverse fun _ _ h => h.swap.2

/-- A point of a line with a tangent vector is a puncture. -/
theorem IsTangent.exists_isPuncture (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (h : IsTangent S p v) (hp : S.label {p} = some ⟨1, x⟩) (hx : loopRegions x.region ⊆ R)
    (hv : ∃ c, S.label {p, v} = some ⟨3, c⟩) :
    ∃ ends, IsPuncture S τ p (.inl ⟨x, hx⟩) v (S.orient {p}) ends := by
  obtain ⟨l, h₁, h₂⟩ := h x hp
  exact exists_isPuncture_of_isStar hS h₁ ⟨hp, rfl⟩ h₂.label_ends hv

end Puncture

end Supplements

end
