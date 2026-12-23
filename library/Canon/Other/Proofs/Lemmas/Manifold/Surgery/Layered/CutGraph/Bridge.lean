import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.PassageSquare

/-!
# Bridges between curves

Systems which keep the curves `K` and a curve `a` off them form a part of the graph; suppose
classes exact in `K` and a further curve are determined by their ends. A bridge from `a` to `b`
is a class which moves in the part of `a`, passes to the part of `b` at a system with both curves
or by a step from the one to the other, and moves on there. A passage by a step is allowed only
where `a` and `b` cross once or separate the complement of `K` together. Then bridges between
given systems are unique.

## Main definitions

* `CutVertex.IsThin n K`: classes exact in `K` are determined by their ends;
* `CutVertex.IsPassage`, `CutVertex.IsBridge`.

## Main results

* `CutVertex.IsBridge.unique`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {x y z : CutVertex n F} {K : Set (Set F)} {a b : Set F}

variable (n) in
/-- Classes of exact paths keeping `K` are determined by their ends. -/
def IsThin (K : Set (Set F)) : Prop :=
  ∀ ⦃x y : CutVertex n F⦄ (f g : x ⟶ y), IsExactIn K f → IsExactIn K g → f = g

/-- A system with both curves, or a step from the one to the other where they cross once or
separate the complement of the curves kept together. -/
inductive IsPassage (K : Set (Set F)) (a b : Set F) : ∀ {x y : CutVertex n F}, (x ⟶ y) → Prop
  /-- A system with both curves. -/
  | common (x : CutVertex n F) : K ⊆ x.ranges → a ∈ x.ranges → b ∈ x.ranges → IsPassage K a b (𝟙 x)
  /-- A step from the one curve to the other. -/
  | step {x y : CutVertex n F} {i : Fin n} (h : IsStepAt i x y) : K ⊆ x.ranges → K ⊆ y.ranges →
      (x.curve i).range = a → (y.curve i).range = b →
      (Disjoint a b → ¬ IsPreconnected (((⋃₀ K)ᶜ \ a) \ b)) → IsPassage K a b (ofStep h.isStep)

/-- A passage between parts where the one and the other curve are kept. -/
def IsBridge (K : Set (Set F)) (a b : Set F) (f : x ⟶ y) : Prop :=
  ∃ (u v : CutVertex n F) (α : x ⟶ u) (s : u ⟶ v) (β : v ⟶ y), IsExactIn (insert a K) α ∧
    IsPassage K a b s ∧ IsExactIn (insert b K) β ∧ f = α ≫ s ≫ β

/-- The ends of a passage contain the curves. -/
theorem IsPassage.subset_ranges {s : x ⟶ y} (h : IsPassage K a b s) :
    insert a K ⊆ x.ranges ∧ insert b K ⊆ y.ranges := by
  cases h with
  | common hK ha hb => exact ⟨insert_subset ha hK, insert_subset hb hK⟩
  | step _ hx hy ha hb _ => exact ⟨insert_subset ⟨_, ha⟩ hx, insert_subset ⟨_, hb⟩ hy⟩

/-- A passage may be reversed. -/
theorem IsPassage.symm {s : x ⟶ y} (h : IsPassage K a b s) :
    IsPassage K b a (Groupoid.inv s) := by
  cases h with
  | common hK ha hb =>
    rw [Groupoid.inv_eq_inv, IsIso.inv_id]
    exact .common x hK hb ha
  | step h hx hy ha hb hsep =>
    exact .step h.symm hy hx hb ha fun hd => by
      rw [Set.sdiff_sdiff_comm]
      exact hsep hd.symm

namespace IsBridge

variable {f : x ⟶ y}

/-- A bridge may be reversed. -/
theorem symm (h : IsBridge K a b f) : IsBridge K b a (Groupoid.inv f) := by
  obtain ⟨u, v, α, s, β, hα, hs, hβ, rfl⟩ := h
  exact ⟨v, u, _, _, _, hβ.inv, hs.symm, hα.inv, by
    simp [Groupoid.inv_eq_inv, IsIso.inv_comp]⟩

/-- A bridge after a class keeping the first curve is a bridge. -/
theorem comp_left {w : CutVertex n F} {α : w ⟶ x} (hα : IsExactIn (insert a K) α)
    (h : IsBridge K a b f) : IsBridge K a b (α ≫ f) := by
  obtain ⟨u, v, α', s, β, hα', hs, hβ, rfl⟩ := h
  exact ⟨u, v, α ≫ α', s, β, hα.comp hα', hs, hβ, by rw [Category.assoc]⟩

/-- A bridge before a class keeping the second curve is a bridge. -/
theorem comp_right {β : y ⟶ z} (h : IsBridge K a b f) (hβ : IsExactIn (insert b K) β) :
    IsBridge K a b (f ≫ β) := by
  obtain ⟨u, v, α, s, β', hα, hs, hβ', rfl⟩ := h
  exact ⟨u, v, α, s, β' ≫ β, hα, hs, hβ'.comp hβ, by simp only [Category.assoc]⟩

/-- The ends of a bridge contain the curves. -/
theorem subset_ranges (h : IsBridge K a b f) : insert a K ⊆ x.ranges ∧ insert b K ⊆ y.ranges := by
  obtain ⟨u, v, α, s, β, hα, -, hβ, -⟩ := h
  exact ⟨hα.subset_ranges.1, hβ.subset_ranges.2⟩

/-- A passage is a bridge. -/
theorem of_isPassage {s : x ⟶ y} (h : IsPassage K a b s) : IsBridge K a b s :=
  ⟨x, y, 𝟙 x, s, 𝟙 y, .one x h.subset_ranges.1, h, .one y h.subset_ranges.2, by simp⟩

/-- Where both curves are present standing still is a bridge. -/
theorem one (hK : K ⊆ x.ranges) (ha : a ∈ x.ranges) (hb : b ∈ x.ranges) :
    IsBridge K a b (𝟙 x) :=
  of_isPassage (.common x hK ha hb)

/-- A bridge from a curve to itself keeps it. -/
theorem isExactIn (h : IsBridge K a a f) : IsExactIn (insert a K) f := by
  obtain ⟨u, v, α, s, β, hα, hs, hβ, rfl⟩ := h
  cases hs with
  | common hK' h₁ h₂ => rw [Category.id_comp]; exact hα.comp hβ
  | step h _ _ ha ha' _ => exact (h.range_ne (ha.trans ha'.symm)).elim

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- A passage gives a bridge between any systems with the curves. -/
theorem exists_of_isPassage (o : ManifoldOrientation (𝓡 2) F) {u v : CutVertex n F} {s : u ⟶ v}
    (h : IsPassage K a b s) (hx : insert a K ⊆ x.ranges) (hy : insert b K ⊆ y.ranges) :
    ∃ f : x ⟶ y, IsBridge K a b f := by
  obtain ⟨α, hα⟩ := exists_isExactIn o hx h.subset_ranges.1
  obtain ⟨β, hβ⟩ := exists_isExactIn o h.subset_ranges.2 hy
  exact ⟨_, ((of_isPassage h).comp_left hα).comp_right hβ⟩

/-- Two passages between the same curves agree up to classes keeping the one and the other. -/
private theorem exists_square (o : ManifoldOrientation (𝓡 2) F) {u v u' v' : CutVertex n F}
    {s : u ⟶ v} {s' : u' ⟶ v'} (h : IsPassage K a b s) (h' : IsPassage K a b s') :
    ∃ (α : u ⟶ u') (β : v ⟶ v'), IsExactIn (insert a K) α ∧ IsExactIn (insert b K) β ∧
      α ≫ s' = s ≫ β := by
  -- a system with both curves excludes a step from the one to the other
  have hexcl : ∀ {p q w : CutVertex n F} {i : Fin n} (_ : IsStepAt i p q),
      (p.curve i).range = a → (q.curve i).range = b → K ⊆ w.ranges → a ∈ w.ranges →
      b ∈ w.ranges → (Disjoint a b → ¬ IsPreconnected (((⋃₀ K)ᶜ \ a) \ b)) → False := by
    intro p q w i hst hpa hqb hK ha hb hsep
    obtain ⟨j, hj⟩ := ha
    obtain ⟨k, hk⟩ := hb
    have hjk : j ≠ k := fun e => hst.range_ne (by rw [hpa, hqb, ← hj, ← hk, e])
    refine hsep (by rw [← hj, ← hk]; exact w.isCutSystem.1 hjk) ?_
    have := isPreconnected_compl_sUnion (x := w) (K := insert b (insert a K))
      (insert_subset ⟨k, hk⟩ (insert_subset ⟨j, hj⟩ hK))
    simp only [sUnion_insert, compl_union] at this
    convert this using 1
    ext p
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  cases h with
  | common hK ha hb =>
    cases h' with
    | common hK' ha' hb' =>
      obtain ⟨δ, hδ⟩ := exists_isExactIn o (x := u) (y := u') (K := insert a (insert b K))
        (insert_subset ha (insert_subset hb hK)) (insert_subset ha' (insert_subset hb' hK'))
      exact ⟨δ, δ, hδ.mono (insert_subset_insert (subset_insert _ _)),
        hδ.mono (subset_insert _ _), by simp⟩
    | step h' _ _ ha' hb' hsep => exact (hexcl h' ha' hb' hK ha hb hsep).elim
  | step h hx hy ha hb hsep =>
    cases h' with
    | common hK' ha' hb' => exact (hexcl h ha hb hK' ha' hb' hsep).elim
    | step h' hx' hy' ha' hb' _ =>
      subst ha hb
      exact exists_passageSquare o h h' hx hy hx' hy' ha' hb' hsep

/-- Bridges between given systems are unique. -/
theorem unique (o : ManifoldOrientation (𝓡 2) F) (hthin : ∀ c ∉ K, IsThin n (insert c K))
    (ha : a ∉ K) (hb : b ∉ K) {f g : x ⟶ y} (hf : IsBridge K a b f) (hg : IsBridge K a b g) :
    f = g := by
  obtain ⟨u, v, α, s, β, hα, hs, hβ, rfl⟩ := hf
  obtain ⟨u', v', α', s', β', hα', hs', hβ', rfl⟩ := hg
  obtain ⟨α₀, β₀, hα₀, hβ₀, heq⟩ := exists_square o hs hs'
  rw [hthin a ha α' (α ≫ α₀) hα' (hα.comp hα₀), hthin b hb β (β₀ ≫ β') hβ (hβ₀.comp hβ'),
    Category.assoc, ← Category.assoc α₀, heq, Category.assoc]

end IsBridge

end Canon.CutVertex
