import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.NestedBoxes
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.ChainsBelow
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareTable
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Nested intervals for the table of forty-eight generators

Each generator of the table gets an interval with ends among the thirds of the unit interval, so
that the generators below one generator at one vertex get disjoint intervals inside its interval.
For a cube functor with this table of edges the intervals are nested boxes of dimension one.
-/

noncomputable section

namespace Canon.LinkHomology.SquareTable

open RealizationCohomology

/-- The left end of the interval of a generator, in thirds. -/
def left (g : Fin 48) : Fin 4 := if g.1 ∈ [1, 4, 5, 16, 17, 20] then 2 else 0

/-- The right end of the interval of a generator, in thirds. -/
def right (g : Fin 48) : Fin 4 := if g.1 ∈ [0, 3, 6, 15, 18, 19] then 1 else 3

/-- Every interval of the table has positive length. -/
theorem left_lt_right : ∀ g, left g < right g := by decide +kernel

/-- The generators that a generator covers. -/
def children (g : Fin 48) : List (Fin 48) := (List.finRange 48).filter (covers g)

/-- The generators one or two steps below a generator. -/
def descendants (g : Fin 48) : List (Fin 48) := children g ++ (children g).flatMap children

/-- The code of the vertex of a generator. -/
def code (g : Fin 48) : ℕ := vertexCode.getD g 0

/-- Generators on one vertex have one code. -/
theorem code_eq_of_vertex_eq : ∀ g h, vertex g = vertex h → code g = code h := by
  decide +kernel

/-- The weights of the table are two to four. -/
theorem card_vertex : ∀ g,
    2 ≤ (vertexState (vertex g)).card ∧ (vertexState (vertex g)).card ≤ 4 := by
  decide +kernel

/-- A covered generator is one weight below. -/
theorem vertex_lt_of_covers : ∀ g, ∀ m ∈ children g, (∀ i, vertex m i ≤ vertex g i) ∧
    (vertexState (vertex g)).card = (vertexState (vertex m)).card + 1 := by
  decide +kernel

/-- The intervals of descendants lie inside. -/
theorem intervals_nested : ∀ g, ∀ h ∈ descendants g, left g ≤ left h ∧ right h ≤ right g := by
  decide +kernel

/-- Descendants on one vertex have separated intervals. -/
theorem intervals_disjoint : ∀ g, ∀ h ∈ descendants g, ∀ h' ∈ descendants g, code h = code h' →
    h = h' ∨ right h < left h' ∨ right h' < left h := by
  decide +kernel

/-- A composite of coverings has one middle on each vertex. -/
theorem eq_of_common_child : ∀ g, ∀ m ∈ children g, ∀ m' ∈ children g, code m = code m' →
    ∀ h ∈ children m, h ∈ children m' → m = m' := by
  decide +kernel

/-- Children are the covered generators. -/
theorem mem_children {g h : Fin 48} : h ∈ children g ↔ covers g h = true := by
  simp [children]

/-- Descendants are reached by one or two coverings. -/
theorem mem_descendants {g h : Fin 48} :
    h ∈ descendants g ↔ covers g h = true ∨ ∃ m, covers g m = true ∧ covers m h = true := by
  simp [descendants, mem_children]

/-- The interval of a generator as a box. -/
def interval (g : Fin 48) : Box 1 where
  lower _ := (left g : ℕ) / 3
  upper _ := (right g : ℕ) / 3
  lower_lt_upper _ := div_lt_div_of_pos_right (Nat.cast_lt.2 (left_lt_right g)) (by norm_num)

/-- Ordered endpoints give nested intervals. -/
theorem interval_subset {g h : Fin 48} (hl : left g ≤ left h) (hr : right h ≤ right g) :
    (interval h).toSet ⊆ (interval g).toSet := fun p hp i =>
  ⟨le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 hl) (by norm_num)) (hp i).1,
    le_trans (hp i).2 (div_le_div_of_nonneg_right (Nat.cast_le.2 hr) (by norm_num))⟩

/-- Separated endpoints give disjoint intervals. -/
theorem disjoint_interval {g h : Fin 48} (hl : right g < left h) :
    Disjoint (interval g).toSet (interval h).toSet :=
  Set.disjoint_left.2 fun _ hp hq => absurd ((hq 0).1.trans (hp 0).2)
    (not_le.2 (div_lt_div_of_pos_right (Nat.cast_lt.2 hl) (by norm_num)))

section Functor

variable {F : BurnsideCubeFunctor 8} (gen : ∀ v, F.obj v ≃ {g : Fin 48 // vertex g = v})

/-- The edges of a cube functor are those of the table, once each. -/
def IsEdgeTable : Prop :=
  ∀ u v (h : v < u), (vertexState u).card = (vertexState v).card + 1 → ∀ x y,
    Nat.card {a : F.hom u v h // F.src a = x ∧ F.tgt a = y} =
      if covers (gen u x).1 (gen v y).1 then 1 else 0

variable {gen} (hedge : IsEdgeTable gen)
include hedge

/-- An edge is a covering and is fixed by its ends. -/
theorem covers_of_edge {u v : CubeVertex 8} {h : v < u}
    (hc : (vertexState u).card = (vertexState v).card + 1) (a : F.hom u v h) :
    covers (gen u (F.src a)).1 (gen v (F.tgt a)).1 = true ∧
      ∀ a', F.src a' = F.src a → F.tgt a' = F.tgt a → a' = a := by
  have hcard := hedge u v h hc (F.src a) (F.tgt a)
  have hpos : Nat.card {a' : F.hom u v h // F.src a' = F.src a ∧ F.tgt a' = F.tgt a} ≠ 0 :=
    Nat.card_ne_zero.2 ⟨⟨a, rfl, rfl⟩, inferInstance⟩
  have hcov : covers (gen u (F.src a)).1 (gen v (F.tgt a)).1 = true := by
    by_contra hn
    rw [if_neg hn] at hcard
    exact hpos hcard
  rw [if_pos hcov] at hcard
  obtain ⟨this, -⟩ := Nat.card_eq_one_iff_unique.1 hcard
  exact ⟨hcov, fun a' hs ht => congrArg Subtype.val (Subsingleton.elim
    (⟨a', hs, ht⟩ : {a' : F.hom u v h // F.src a' = F.src a ∧ F.tgt a' = F.tgt a}) ⟨a, rfl, rfl⟩)⟩

/-- Every covering is an edge. -/
theorem exists_edge {u v : CubeVertex 8} (h : v < u)
    (hc : (vertexState u).card = (vertexState v).card + 1) {x : F.obj u} {y : F.obj v}
    (hcov : covers (gen u x).1 (gen v y).1 = true) :
    ∃ a : F.hom u v h, F.src a = x ∧ F.tgt a = y := by
  have hcard := hedge u v h hc x y
  rw [if_pos hcov] at hcard
  obtain ⟨⟨a, ha⟩⟩ := (Nat.card_ne_zero.1 (hcard ▸ one_ne_zero)).1
  exact ⟨a, ha⟩

/-- A span leads to a descendant, and at most once to each. -/
theorem descendant_of_span {u v : CubeVertex 8} {h : v < u} (a : F.hom u v h) :
    (gen v (F.tgt a)).1 ∈ descendants (gen u (F.src a)).1 ∧
      ∀ a', F.src a' = F.src a → F.tgt a' = F.tgt a → a' = a := by
  have hlt := Finset.card_lt_card (vertexState_ssubset h)
  have hu := card_vertex (gen u (F.src a)).1
  have hv := card_vertex (gen v (F.tgt a)).1
  rw [(gen u (F.src a)).2] at hu
  rw [(gen v (F.tgt a)).2] at hv
  by_cases hc : (vertexState u).card = (vertexState v).card + 1
  · exact ⟨mem_descendants.2 (.inl (covers_of_edge hedge hc a).1), (covers_of_edge hedge hc a).2⟩
  obtain ⟨i, hiu, hiv⟩ := Finset.exists_of_ssubset (vertexState_ssubset h)
  have hcard : (vertexState (setBit v i)).card = (vertexState v).card + 1 := by
    rw [vertexState_setBit, Finset.card_insert_of_notMem hiv]
  have hvw : v < setBit v i := Pi.lt_def.2 ⟨fun j => by
    rcases eq_or_ne j i with rfl | hj <;> simp [setBit, *], i, by
    rw [mem_vertexState, Bool.not_eq_true] at hiv
    simp [setBit, hiv]⟩
  have hwu : setBit v i < u := lt_of_le_of_ne (fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [mem_vertexState.1 hiu]
      exact le_top
    · simpa [setBit, hj] using h.le j) fun e => by
    rw [e] at hcard
    omega
  have hc₁ : (vertexState u).card = (vertexState (setBit v i)).card + 1 := by omega
  obtain ⟨⟨⟨a₂, a₁⟩, hp⟩, rfl⟩ := (F.comp hwu hvw).surjective a
  obtain ⟨hcov₁, huniq₁⟩ := covers_of_edge hedge hc₁ a₁
  obtain ⟨hcov₂, huniq₂⟩ := covers_of_edge hedge hcard a₂
  rw [F.src_comp, F.tgt_comp]
  dsimp only at hp hcov₂ huniq₂ ⊢
  refine ⟨mem_descendants.2 (.inr ⟨_, hcov₁, hp ▸ hcov₂⟩), fun a' hs ht => ?_⟩
  obtain ⟨⟨⟨a₂', a₁'⟩, hp'⟩, rfl⟩ := (F.comp hwu hvw).surjective a'
  obtain ⟨hcov₁', -⟩ := covers_of_edge hedge hc₁ a₁'
  obtain ⟨hcov₂', -⟩ := covers_of_edge hedge hcard a₂'
  rw [F.src_comp] at hs
  rw [F.tgt_comp] at ht
  dsimp only at hp' hs ht hcov₂'
  have hmid : F.tgt a₁' = F.tgt a₁ := (gen _).injective (Subtype.ext (eq_of_common_child _ _
    (mem_children.2 (hs ▸ hcov₁')) _ (mem_children.2 hcov₁)
    (code_eq_of_vertex_eq _ _ ((gen _ (F.tgt a₁')).2.trans (gen _ (F.tgt a₁)).2.symm)) _
    (mem_children.2 (hp' ▸ ht ▸ hcov₂')) (mem_children.2 (hp ▸ hcov₂))))
  obtain rfl := huniq₁ a₁' hs hmid
  obtain rfl := huniq₂ a₂' (hp'.trans hp.symm) ht
  rfl

/-- Every descendant is at the end of a span. -/
theorem exists_span {u : CubeVertex 8} (x : F.obj u) {g : Fin 48}
    (hg : g ∈ descendants (gen u x).1) :
    ∃ (h : vertex g < u) (a : F.hom u (vertex g) h),
      F.src a = x ∧ (gen _ (F.tgt a)).1 = g := by
  have key : ∀ {u : CubeVertex 8} (x : F.obj u) {g : Fin 48}, covers (gen u x).1 g = true →
      ∃ (h : vertex g < u) (a : F.hom u (vertex g) h),
        F.src a = x ∧ (gen _ (F.tgt a)).1 = g := by
    intro u x g hg
    obtain ⟨hle, hc⟩ := vertex_lt_of_covers _ g (mem_children.2 hg)
    rw [(gen u x).2] at hle hc
    have h : vertex g < u := lt_of_le_of_ne hle fun e => by
      rw [e] at hc
      omega
    obtain ⟨a, ha, ha'⟩ := exists_edge hedge h hc (x := x) (y := (gen _).symm ⟨g, rfl⟩)
      (by rwa [Equiv.apply_symm_apply])
    exact ⟨h, a, ha, by rw [ha', Equiv.apply_symm_apply]⟩
  rcases mem_descendants.1 hg with hg | ⟨m, hm, hg⟩
  · exact key x hg
  · obtain ⟨h₁, a₁, hs₁, ht₁⟩ := key x hm
    obtain ⟨h₂, a₂, hs₂, ht₂⟩ := key (F.tgt a₁) (g := g) (by rwa [ht₁])
    exact ⟨h₂.trans h₁, F.comp h₁ h₂ ⟨(a₂, a₁), hs₂⟩, by rw [F.src_comp]; exact hs₁,
      by rw [F.tgt_comp]; exact ht₂⟩

/-- The nested boxes of the intervals. -/
def nestedBoxes : F.NestedBoxes 1 where
  box {v} x := interval (gen v x).1
  nested a := by
    obtain ⟨hl, hr⟩ := intervals_nested _ _ (descendant_of_span hedge a).1
    exact interval_subset hl hr
  disjoint {u v h} a a' hne hs := by
    have ha := descendant_of_span hedge a
    have ha' := (descendant_of_span hedge a').1
    rw [← hs] at ha'
    rcases intervals_disjoint _ _ ha.1 _ ha'
        (code_eq_of_vertex_eq _ _ ((gen v _).2.trans (gen v _).2.symm)) with e | e | e
    · exact absurd ((ha.2 a' hs.symm ((gen v).injective (Subtype.ext e.symm)))).symm hne
    · exact disjoint_interval e
    · exact (disjoint_interval e).symm

/-- The box of an element is the interval of its generator. -/
theorem box_nestedBoxes {v : CubeVertex 8} (x : F.obj v) :
    (nestedBoxes hedge).box x = interval (gen v x).1 :=
  rfl

end Functor

end Canon.LinkHomology.SquareTable

end
