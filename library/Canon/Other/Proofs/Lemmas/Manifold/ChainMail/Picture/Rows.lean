import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockLegs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Regions
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Word

/-!
# The rows of the chain mail and the tetrahedra of a low point

The entries of the row of blocks and of the row of caps, by their places; and the tetrahedra in
which a point of the dual handlebody lies: one, or the two at a triangle.

## Main definitions

* `Canon.ChainMail.tetPlace`, `Canon.ChainMail.holeSide`: the place of a tetrahedron's block and
  the side put out at one of its holes;
* `Canon.ChainMail.tetPart`, `Canon.ChainMail.tetWeights`: the part of a tetrahedron and the
  coordinates in it.

## Main results

* `Canon.ChainMail.idxOf_holeSide`, `Canon.ChainMail.idxOf_capRow`;
* `Canon.ChainMail.exists_mem_tetPart`, `Canon.ChainMail.exists_common_face`.
-/

open Set

noncomputable section

namespace Canon.ChainMail

open OrientedSingularManifold

attribute [local instance high] instBEqOfDecidableEq

theorem idxOf_flatMap {α γ : Type*} [BEq α] [LawfulBEq α] [BEq γ] [LawfulBEq γ] {n : ℕ}
    (f : α → List γ)
    (hf : ∀ a, (f a).length = n) {ts : List α} (hd : (ts.flatMap f).Nodup) {a : α} (ha : a ∈ ts)
    {y : γ} (hy : y ∈ f a) :
    (ts.flatMap f).idxOf y = n * ts.idxOf a + (f a).idxOf y := by
  induction ts with
  | nil => simp at ha
  | cons b ts ih =>
    rw [List.flatMap_cons] at hd ⊢
    rcases eq_or_ne b a with rfl | hne
    · rw [List.idxOf_append_of_mem hy, List.idxOf_cons_self, Nat.mul_zero, Nat.zero_add]
    · have ha' : a ∈ ts := (List.mem_cons.1 ha).resolve_left (Ne.symm hne)
      rw [List.idxOf_append_of_notMem fun h => List.disjoint_of_nodup_append hd h
          (List.mem_flatMap.2 ⟨a, ha', hy⟩),
        ih hd.of_append_right ha', List.idxOf_cons_ne _ hne, hf, Nat.mul_succ]
      omega

variable {V : Type} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)

/-- Whether a tetrahedron is positive. -/
def isPositive (t : T.Simplex 3) : Bool := decide (T.sign t = 1)

/-- The place of the block of a tetrahedron in the row. -/
def tetPlace (t : T.Simplex 3) : ℕ := (Finset.univ.toList : List (T.Simplex 3)).idxOf t

/-- The side put out at a hole of the block of a tetrahedron. -/
def holeSide (t : T.Simplex 3) (k : Fin 4) : T.Simplex 2 × Bool :=
  side T (t, blockFace (isPositive T t) k)

/-- The part of the space in a tetrahedron. -/
def tetPart (t : T.Simplex 3) : Set (Space T) := {x | ∀ u, u ∉ t.vertices → x.1 u = 0}

/-- The barycentric coordinates in a tetrahedron. -/
def tetWeights (t : T.Simplex 3) (x : Space T) : Fin 4 → ℝ := fun i => x.1 (t i)

/-- The coordinates of a point of a tetrahedron at height at most `c`. -/
def lowWeights (c : ℝ) : Set (Fin 4 → ℝ) :=
  {w ∈ stdSimplex ℝ (Fin 4) | ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ w i + w j ≤ c + 2 * w k}

variable {T}

theorem blockRow_nodup : (blockRow T).Nodup := by
  refine (blockRow_perm_capRow T).nodup_iff.2 (List.nodup_flatMap.2 ⟨fun s _ => ?_, ?_⟩)
  · simp [triangleSides]
  · refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
    intro p hp hq
    simp only [triangleSides, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with hq | hq <;> exact hab (congrArg Prod.fst hq)

theorem capRow_nodup : (capRow T).Nodup :=
  (blockRow_perm_capRow T).nodup_iff.1 blockRow_nodup

theorem mem_capRow (x : T.Simplex 2 × Bool) : x ∈ capRow T :=
  List.mem_flatMap.2 ⟨x.1, by simp, by obtain ⟨x₁, _ | _⟩ := x <;> simp [triangleSides]⟩

theorem mem_blockRow (x : T.Simplex 2 × Bool) : x ∈ blockRow T :=
  (blockRow_perm_capRow T).mem_iff.2 (mem_capRow x)

theorem blockSides_eq (t : T.Simplex 3) : blockSides T t = List.ofFn (holeSide T t) := by
  by_cases h : T.sign t = 1 <;>
    simp [blockSides, blockOrder, holeSide, isPositive, h, blockFace, List.ofFn_succ]

theorem holeSide_mem (t : T.Simplex 3) (k : Fin 4) : holeSide T t k ∈ blockRow T :=
  List.mem_flatMap.2 ⟨t, by simp, by rw [blockSides_eq]; exact List.mem_ofFn.2 ⟨k, rfl⟩⟩

theorem tetPlace_injective : Function.Injective (tetPlace T) := fun t t' h =>
  (List.idxOf_inj (by simp)).1 h

/-- The place of a side in the row of blocks. -/
theorem idxOf_holeSide (t : T.Simplex 3) (k : Fin 4) :
    (blockRow T).idxOf (holeSide T t k) = 4 * tetPlace T t + (k : ℕ) := by
  have hd : (blockSides T t).Nodup :=
    (List.nodup_flatMap.1 (show (blockRow T).Nodup from blockRow_nodup)).1 t (by simp)
  rw [blockRow, idxOf_flatMap (n := 4) _ (fun a => by simp [blockSides_eq])
    (show (blockRow T).Nodup from blockRow_nodup) (a := t) (by simp)
    (by rw [blockSides_eq]; exact List.mem_ofFn.2 ⟨k, rfl⟩)]
  congr 1
  have hk : k.1 < (blockSides T t).length := by rw [blockSides_eq, List.length_ofFn]; exact k.2
  have he : (blockSides T t)[k.1] = holeSide T t k := by
    simp only [blockSides_eq, List.getElem_ofFn]
  rw [← he, hd.idxOf_getElem]

/-- The positive side of a triangle stands at an even place of the row of caps, the other next. -/
theorem idxOf_capRow (s : T.Simplex 2) :
    (capRow T).idxOf (s, true) % 2 = 0 ∧
      (capRow T).idxOf (s, false) = (capRow T).idxOf (s, true) + 1 := by
  have hd : (List.flatMap (triangleSides T) Finset.univ.toList).Nodup := capRow_nodup (T := T)
  rw [capRow, idxOf_flatMap (n := 2) _ (fun _ => rfl) hd (a := s) (by simp)
      (by simp [triangleSides]),
    idxOf_flatMap (n := 2) _ (fun _ => rfl) hd (a := s) (by simp) (by simp [triangleSides])]
  simp [triangleSides]

/-- The side at a hole is the face there with its sign. -/
theorem holeSide_eq (t : T.Simplex 3) (k : Fin 4) :
    holeSide T t k = (t.face (blockFace (isPositive T t) k),
      faceSide (isPositive T t) (blockFace (isPositive T t) k)) := by
  refine Prod.ext rfl ?_
  show decide (T.inducedSign (t, blockFace (isPositive T t) k) = 1) = _
  rcases Int.units_eq_one_or (T.sign t) with h | h <;> fin_cases k <;>
    simp [inducedSign, isPositive, blockFace, faceSide, h, pow_succ]

theorem isClosed_tetPart (t : T.Simplex 3) : IsClosed (tetPart T t) := by
  simp only [tetPart, ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_eq (continuous_coord u) continuous_const

theorem continuous_tetWeights (t : T.Simplex 3) : Continuous (tetWeights T t) :=
  continuous_pi fun i => continuous_coord (t i)

theorem tetWeights_mem {t : T.Simplex 3} {x : Space T} {c : ℝ} (ht : x ∈ tetPart T t)
    (hx : x ∈ lowSet T c) : tetWeights T t x ∈ lowWeights c := by
  have hs : ∑ i, x.1 (t i) = 1 := by
    rw [← sum_coord x, ← Finset.sum_subset (Finset.subset_univ t.vertices) fun v _ hv => ht v hv]
    exact (Finset.sum_image fun i _ j _ e => t.injective e).symm
  refine ⟨⟨fun i => coord_nonneg x _, hs⟩, fun i j hij => ?_⟩
  obtain ⟨u, hu, hu', hle⟩ := hx (t i) (t j) fun e => hij (t.injective e)
  by_cases hu'' : u ∈ t.vertices
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu''
    exact ⟨k, fun e => hu (e ▸ rfl), fun e => hu' (e ▸ rfl), hle⟩
  · obtain ⟨k, hk, hk'⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
      clear hle hu hu' hij
      revert i j; decide
    refine ⟨k, hk, hk', hle.trans ?_⟩
    rw [ht u hu'']
    have := coord_nonneg x (t k)
    simp only [tetWeights]
    linarith

theorem blockHeight_le_of_mem_lowWeights {w : Fin 4 → ℝ} {c : ℝ} (hw : w ∈ lowWeights c) :
    blockHeight w ≤ c := by
  refine (blockHeight_le_iff hw.1 c).2 fun σ => ?_
  obtain ⟨k, hk₀, hk₁, hle⟩ := hw.2 (σ 0) (σ 1) fun e => absurd (σ.injective e) (by decide)
  refine hle.trans ?_
  obtain ⟨m, rfl⟩ := σ.surjective k
  fin_cases m
  · exact absurd rfl hk₀
  · exact absurd rfl hk₁
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)

theorem exists_of_support [Nontrivial V] (x : Space T) {c : ℝ} (hc : c < 1) (hx : x ∈ lowSet T c) :
    ∃ s ∈ T.faces, (∀ u, u ∈ s ↔ 0 < x.1 u) ∧ (s.card = 3 ∨ s.card = 4) := by
  obtain ⟨s, hs, hsu⟩ := exists_support x
  refine ⟨s, hs, hsu, ?_⟩
  have h4 := T.isSingularManifold.card_le s hs
  suffices 3 ≤ s.card by omega
  by_contra h2
  have hsum : ∑ u ∈ s, x.1 u = 1 := by
    rw [← sum_coord x]
    exact Finset.sum_subset (Finset.subset_univ s) fun u _ hu =>
      le_antisymm (not_lt.1 fun h => hu ((hsu u).2 h)) (coord_nonneg x u)
  have zero : ∀ u, u ∉ s → x.1 u = 0 := fun u hu =>
    le_antisymm (not_lt.1 fun h => hu ((hsu u).2 h)) (coord_nonneg x u)
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h | h | h
  · simp [Finset.card_eq_zero.1 h] at hsum
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    simp only [Finset.sum_singleton] at hsum
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨u, hu, hu', hle⟩ := hx v w hw.symm
    rw [hsum, zero u (by simpa using hu), zero w (by simpa using hw)] at hle
    linarith
  · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.sum_pair hvw] at hsum
    obtain ⟨u, hu, hu', hle⟩ := hx v w hvw
    rw [zero u (by simp [hu, hu'])] at hle
    linarith

/-- A low point lies in a tetrahedron. -/
theorem exists_mem_tetPart [Nontrivial V] (x : Space T) {c : ℝ} (hc : c < 1)
    (hx : x ∈ lowSet T c) : ∃ t : T.Simplex 3, x ∈ tetPart T t := by
  obtain ⟨s, hs, hsu, hcard⟩ := exists_of_support x hc hx
  suffices ∃ t : T.Simplex 3, s ⊆ t.vertices by
    obtain ⟨t, ht⟩ := this
    exact ⟨t, fun u hu =>
      le_antisymm (not_lt.1 fun h => hu (ht ((hsu u).2 h))) (coord_nonneg x u)⟩
  rcases hcard with h | h
  · obtain ⟨σ, rfl⟩ := OrderedSimplicialComplex.exists_simplex (n := 2) hs h
    obtain ⟨⟨t, i⟩, ⟨hf, -⟩, -⟩ := T.existsUnique_coface σ 1
    refine ⟨t, ?_⟩
    rw [← hf, OrderedSimplicialComplex.Simplex.vertices_face]
    exact Finset.erase_subset _ _
  · obtain ⟨t, ht⟩ := OrderedSimplicialComplex.exists_simplex (n := 3) hs h
    exact ⟨t, ht.ge⟩

/-- Two tetrahedra share low points only in a common triangle, which they induce oppositely. -/
theorem exists_common_face [Nontrivial V] {t t' : T.Simplex 3} (hne : t ≠ t') {x : Space T}
    {c : ℝ} (hc : c < 1) (hx : x ∈ lowSet T c) (ht : x ∈ tetPart T t) (ht' : x ∈ tetPart T t') :
    ∃ i j, t.face i = t'.face j ∧ x.1 (t i) = 0 ∧ x.1 (t' j) = 0 ∧
      T.inducedSign (t', j) = -T.inducedSign (t, i) := by
  obtain ⟨s, hs, hsu, hcard⟩ := exists_of_support x hc hx
  have sub : ∀ t : T.Simplex 3, x ∈ tetPart T t → s ⊆ t.vertices := fun t ht u hu => by
    by_contra h
    exact ((hsu u).1 hu).ne' (ht u h)
  have h3 : s.card = 3 := hcard.resolve_right fun h => hne
    (OrderedSimplicialComplex.Simplex.eq_of_vertices_eq <| by
      have e := fun t ht => Finset.eq_of_subset_of_card_le (sub t ht)
        (by rw [h, OrderedSimplicialComplex.Simplex.card_vertices])
      rw [← e t ht, e t' ht'])
  have face : ∀ t : T.Simplex 3, x ∈ tetPart T t →
      ∃ i, (t.face i).vertices = s ∧ x.1 (t i) = 0 := fun t ht => by
    obtain ⟨i, hi⟩ := exists_notMem t (B := s) h3.le
    refine ⟨i, (Finset.eq_of_subset_of_card_le ?_ ?_).symm,
      le_antisymm (not_lt.1 fun h => hi ((hsu _).2 h)) (coord_nonneg x _)⟩
    · rw [OrderedSimplicialComplex.Simplex.vertices_face]
      exact Finset.subset_erase.2 ⟨sub t ht, hi⟩
    · rw [h3, OrderedSimplicialComplex.Simplex.card_vertices]
  obtain ⟨i, hi, xi⟩ := face t ht
  obtain ⟨j, hj, xj⟩ := face t' ht'
  have he := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (hi.trans hj.symm)
  exact ⟨i, j, he, xi, xj, T.sign_coherent t t' i j hne he⟩

end Canon.ChainMail

end
