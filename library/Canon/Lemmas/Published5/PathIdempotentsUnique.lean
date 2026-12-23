/-
A system of path idempotents for Young's graph is unique.
-/
import Canon.Lemmas.Published5.HeckeTowerObjects
import Canon.Lemmas.Published5.PathIdempotents
import Canon.Lemmas.Young.LowerCovers

/-!
# A system of path idempotents for Young's graph is unique

Let `P` and `P'` be systems of path idempotents in the tensor powers of an object `X`. A vertex `x`
of the graph of `P` meets a vertex `y` of the graph of `P'` at the level `m` if the simple summands
of `X^{⊗m}` that belong to them are isomorphic. This gives a bijection between the vertices at the
level `m`, and arrows correspond to arrows.

* `Published5.KazhdanWenzl.PathIdempotents.Meets`: the relation between the vertices.
* `Published5.KazhdanWenzl.PathIdempotents.idem_eq_idem`: for the graph of the Young diagrams with
  at most `n` rows the idempotents are determined by the object `X`.
-/

namespace Published5.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur Quiver

universe w v u v₁ u₁

namespace PathIdempotents

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} {V : Type u₁} [Quiver.{v₁} V]
  [∀ x : V, Fintype (Star x)] {o : V} (P P' : PathIdempotents k X o) {m : ℕ}

/-- A morphism that is not zero and begins with the idempotent of a path has an inverse up to this
idempotent. -/
theorem exists_comp_eq_idem (s : PathsOfLength o m) {a : tensorPow X m ⟶ tensorPow X m}
    (h : P.idem s.1.2 s.2 ≫ a = a) (h0 : a ≠ 0) : ∃ b, a ≫ b = P.idem s.1.2 s.2 := by
  have := finite_pathsOfLength o m
  have : Fintype (PathsOfLength o m) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ : ∃ u : PathsOfLength o m, a ≫ P.idem u.1.2 u.2 ≠ 0 := by
    by_contra h1
    push Not at h1
    refine h0 ?_
    rw [← Category.comp_id a, ← P.sum_idem m, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun u _ => h1 u
  have h2 : s.1.1 = u.1.1 := by
    by_contra h2
    refine hu ?_
    rw [← h, Category.assoc]
    exact P.idem_comp_comp_of_ne h2 _ _ _ _ a
  obtain ⟨f, g, h3, h4, h5, h6⟩ := P.exists_equivalent h2
  obtain ⟨c, hc⟩ := P.exists_eq_smul s.1.2 s.2 (a ≫ g)
  rw [Category.assoc, h6, ← Category.assoc, h] at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    refine hu ?_
    rw [← h4, ← Category.assoc, hc, Limits.zero_comp]
  exact ⟨c⁻¹ • g, by rw [Linear.comp_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

/-- The vertex `x` **meets** the vertex `y` at the level `m`: there is a morphism that is not zero
between the idempotents that `P` and `P'` give to two paths of length `m` with these ends. -/
def Meets (m : ℕ) (x y : V) : Prop :=
  ∃ s t : PathsOfLength o m, s.1.1 = x ∧ t.1.1 = y ∧
    ∃ f, P.idem s.1.2 s.2 ≫ f ≫ P'.idem t.1.2 t.2 ≠ 0

variable {P P'}

/-- The idempotents of two vertices that meet are equivalent. -/
theorem exists_equivalent_of_ne_zero {s t : PathsOfLength o m} {f : tensorPow X m ⟶ tensorPow X m}
    (h : P.idem s.1.2 s.2 ≫ f ≫ P'.idem t.1.2 t.2 ≠ 0) :
    ∃ a b : tensorPow X m ⟶ tensorPow X m, a ≫ b = P.idem s.1.2 s.2 ∧ P.idem s.1.2 s.2 ≫ a = a ∧
      a ≫ P'.idem t.1.2 t.2 = a ∧ P'.idem t.1.2 t.2 ≫ b = b := by
  have hp := P.idem_comp_self s.1.2 s.2
  have hp' := P'.idem_comp_self t.1.2 t.2
  obtain ⟨b, hb⟩ := P.exists_comp_eq_idem s (by rw [← Category.assoc, hp]) h
  generalize P.idem s.1.2 s.2 = p at *
  generalize P'.idem t.1.2 t.2 = p' at *
  refine ⟨p ≫ f ≫ p', p' ≫ b, ?_, by rw [← Category.assoc, hp],
    by rw [Category.assoc, Category.assoc, hp'], by rw [← Category.assoc, hp']⟩
  refine Eq.trans ?_ hb
  simp only [Category.assoc]
  rw [← Category.assoc p' p', hp']

/-- The relation is symmetric. -/
theorem Meets.symm {x y : V} (h : Meets P P' m x y) : Meets P' P m y x := by
  obtain ⟨s, t, hs, ht, f, hf⟩ := h
  obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_equivalent_of_ne_zero hf
  refine ⟨t, s, ht, hs, b, fun h0 => P.idem_ne_zero s.1.2 s.2 ?_⟩
  rw [← P.idem_comp_self]
  nth_rw 1 [← h1]
  rw [← h4, Category.assoc, Category.assoc, h0, Limits.comp_zero]

/-- A vertex meets at most one vertex. -/
theorem Meets.unique {x y z : V} (h : Meets P P' m x y) (h' : Meets P P' m x z) : y = z := by
  obtain ⟨s, t, rfl, rfl, f, hf⟩ := h
  obtain ⟨s', t', hs, rfl, f', hf'⟩ := h'
  by_contra hne
  obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_equivalent_of_ne_zero hf
  obtain ⟨c, d, h5, h6, h7, h8⟩ := P.exists_equivalent hs
  refine hf' ?_
  have h9 := P'.idem_comp_comp_of_ne hne t.1.2 t'.1.2 t.2 t'.2 (b ≫ d ≫ f')
  have hp := P.idem_comp_self s'.1.2 s'.2
  have h10 : P.idem s'.1.2 s'.2 = c ≫ a ≫ P'.idem t.1.2 t.2 ≫ b ≫ d := by
    rw [← hp, ← h5, Category.assoc, ← Category.assoc d, h6, ← h1, ← Category.assoc a, h3,
      Category.assoc]
  rw [h10]
  simp only [Category.assoc] at h9 ⊢
  rw [h9, Limits.comp_zero, Limits.comp_zero]

/-- A vertex with a path of length `m` meets a vertex at the level `m`. -/
theorem exists_meets (P P' : PathIdempotents k X o) (s : PathsOfLength o m) :
    ∃ y, Meets P P' m s.1.1 y := by
  have := finite_pathsOfLength o m
  have : Fintype (PathsOfLength o m) := Fintype.ofFinite _
  by_contra h
  refine P.idem_ne_zero s.1.2 s.2 ?_
  rw [← Category.comp_id (P.idem s.1.2 s.2), ← P'.sum_idem m, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_contra h1
  exact h ⟨t.1.1, s, t, rfl, rfl, 𝟙 _, by rwa [Category.id_comp]⟩

/-- An arrow from a vertex that meets `y` corresponds to an arrow from `y`. -/
theorem Meets.exists_arrow {x y x' : V} (h : Meets P P' m x y) (e : x ⟶ x') :
    ∃ y', Nonempty (y ⟶ y') ∧ Meets P P' (m + 1) x' y' := by
  obtain ⟨⟨⟨_, s⟩, hs⟩, ⟨⟨_, t⟩, ht⟩, rfl, rfl, f, hf⟩ := h
  obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_equivalent_of_ne_zero hf
  dsimp only at *
  have hs' : (s.cons e).length = m + 1 := congrArg (· + 1) hs
  -- the idempotent of the longer path lies under the one of `s`
  have h5 : P.idem (s.cons e) hs' ≫ addStrand (P.idem s hs) = P.idem (s.cons e) hs' := by
    rw [P.addStrand_idem, Preadditive.comp_sum, Finset.sum_eq_single ⟨x', e⟩, P.idem_comp_self]
    · intro e' _ he
      refine P.idem_comp_idem_of_ne (s := ⟨⟨_, s.cons e⟩, hs'⟩) (t := ⟨⟨_, s.cons e'.2⟩, hs'⟩)
        fun h6 => he ?_
      have h7 := (pathsSuccEquiv o m).symm.injective (a₁ := ⟨⟨⟨_, s⟩, hs⟩, ⟨x', e⟩⟩)
        (a₂ := ⟨⟨⟨_, s⟩, hs⟩, e'⟩) h6
      exact (eq_of_heq (Sigma.mk.inj h7).2).symm
    · exact fun h6 => absurd (Finset.mem_univ _) h6
  by_contra h6
  refine P.idem_ne_zero (s.cons e) hs' ?_
  rw [← h5, ← h1, ← h3, addStrand_comp, addStrand_comp, P'.addStrand_idem, Preadditive.comp_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun e' _ => ?_
  by_contra h7
  refine h6 ⟨e'.1, ⟨e'.2⟩, ⟨⟨_, s.cons e⟩, hs'⟩, ⟨⟨_, t.cons e'.2⟩, congrArg (· + 1) ht⟩, rfl, rfl,
    addStrand a, fun h8 => h7 ?_⟩
  dsimp only at h8
  rw [← Category.assoc, ← Category.assoc, Category.assoc (P.idem _ _), h8, Limits.zero_comp]

/-- An arrow to a vertex that meets `y'` corresponds to an arrow to `y'`. -/
theorem Meets.exists_arrow_to {x x' y' : V} (h : Meets P P' (m + 1) x' y') (e : x ⟶ x')
    (s : Path o x) (hs : s.length = m) : ∃ y, Nonempty (y ⟶ y') ∧ Meets P P' m x y := by
  obtain ⟨y, hy⟩ := exists_meets P P' ⟨⟨x, s⟩, hs⟩
  obtain ⟨z, hz, hz'⟩ := hy.exists_arrow e
  exact ⟨y, by rwa [h.unique hz'], hy⟩

end PathIdempotents

namespace YoungGraph

variable {n m : ℕ}

/-- A path of length `m` ends at a diagram with `m` cells. -/
theorem card_diagram {μ : YoungGraph n} (t : Path (root n) μ) (ht : t.length = m) :
    μ.diagram.card = m := by
  rw [← shape_cellSeq t ht]
  exact (cellSeq t ht).card_shape

/-- Every Young diagram is the end of a path from the empty diagram. -/
theorem exists_path (μ : YoungGraph n) (h : μ.diagram.card = m) :
    ∃ t : Path (root n) μ, t.length = m := by
  have h1 := Tableau.shape_cellSeq h μ.diagram.rowReadingTableau
  obtain ⟨ν, t, ht, h2⟩ := exists_cellSeq_eq (n := n)
    (Tableau.cellSeq h μ.diagram.rowReadingTableau) (by rw [h1]; exact μ.colLen_le)
  obtain rfl : ν = μ := YoungGraph.ext (by rw [← shape_cellSeq t ht, h2, h1])
  exact ⟨t, ht⟩

end YoungGraph

namespace PathIdempotents

open YoungGraph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} {n m : ℕ}
  {P P' : PathIdempotents k X (root n)}

/-- Vertices that meet at the level `m` are diagrams with `m` cells. -/
theorem Meets.card_left {μ ν : YoungGraph n} (h : Meets P P' m μ ν) : μ.diagram.card = m := by
  obtain ⟨s, -, rfl, -⟩ := h
  exact card_diagram s.1.2 s.2

/-- An automorphism of Young's lattice that describes which diagrams with two cells meet describes
which larger diagrams meet. -/
theorem Meets.eq_apply (σ : YoungDiagram ≃o YoungDiagram) (hσ : ∀ μ, (σ μ).card = μ.card)
    (h2 : ∀ μ ν : YoungGraph n, Meets P P' 2 μ ν → ν.diagram = σ μ.diagram) (hm : 2 ≤ m) :
    ∀ {μ ν : YoungGraph n}, Meets P P' m μ ν → ν.diagram = σ μ.diagram := by
  induction m, hm using Nat.le_induction with
  | base => exact fun h => h2 _ _ h
  | succ m hm ih =>
    intro μ ν h
    have h3 := h.card_left
    have h4 := h.symm.card_left
    have hle : ∀ {κ ρ : YoungDiagram}, κ ⋖ ρ → ρ.colLen 0 ≤ n → κ.colLen 0 ≤ n := fun h5 h6 =>
      not_lt.1 fun h7 => not_lt.2 h6 (YoungDiagram.mem_iff_lt_colLen.1
        (h5.le (YoungDiagram.mem_iff_lt_colLen.2 h7)))
    refine YoungDiagram.eq_of_forall_covBy_iff (by rw [hσ, h3, h4]) (by omega) fun ρ =>
      ⟨fun h5 => ?_, fun h5 => ?_⟩
    · obtain ⟨t, ht⟩ := exists_path (m := m) ⟨ρ, hle h5 ν.colLen_le⟩
        (by have := (YoungDiagram.covBy_iff.1 h5).2; dsimp only; omega)
      obtain ⟨κ, ⟨e⟩, hκ⟩ := h.symm.exists_arrow_to ⟨h5⟩ t ht
      rw [show ρ = σ κ.diagram from ih hκ.symm]
      exact (apply_covBy_apply_iff σ).2 e.down
    · obtain ⟨ρ, rfl⟩ := σ.surjective ρ
      rw [apply_covBy_apply_iff] at h5
      obtain ⟨t, ht⟩ := exists_path (m := m) ⟨ρ, hle h5 μ.colLen_le⟩
        (by have := (YoungDiagram.covBy_iff.1 h5).2; dsimp only; omega)
      obtain ⟨κ, ⟨e⟩, hκ⟩ := h.exists_arrow_to ⟨h5⟩ t ht
      rw [← show κ.diagram = σ ρ from ih hκ]
      exact e.down

/-- If two different diagrams with two cells meet, then all diagrams with two cells meet their
transposes. -/
theorem Meets.eq_transpose {μ ν : YoungGraph n} (h : Meets P P' 2 μ ν)
    (hne : ν.diagram ≠ μ.diagram) {κ ρ : YoungGraph n} (h' : Meets P P' 2 κ ρ) :
    ρ.diagram = κ.diagram.transpose := by
  refine (YoungDiagram.eq_or_eq_transpose_of_card_eq_two h'.card_left
    h'.symm.card_left).resolve_left fun h1 => hne ?_
  have h2 : ρ = κ := YoungGraph.ext h1
  subst h2
  have h3 := (YoungDiagram.eq_or_eq_transpose_of_card_eq_two h.card_left
    h.symm.card_left).resolve_left hne
  rcases YoungDiagram.eq_or_eq_transpose_of_card_eq_two h.card_left h'.card_left with h4 | h4
  · obtain rfl := YoungGraph.ext h4
    rw [h.unique h']
  · obtain rfl := YoungGraph.ext (h4.trans h3.symm)
    rw [h.symm.unique h'.symm]

/-- **Only equal diagrams meet.** -/
theorem Meets.eq {μ ν : YoungGraph n} (h : Meets P P' m μ ν) : μ = ν := by
  have h1 := h.card_left
  have h2 := h.symm.card_left
  refine YoungGraph.ext ?_
  obtain rfl | rfl | hm : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  · rw [YoungDiagram.eq_bot_of_card_eq_zero h1, YoungDiagram.eq_bot_of_card_eq_zero h2]
  · exact YoungDiagram.eq_of_card_eq_one h1 h2
  by_cases h3 : ∀ κ ρ : YoungGraph n, Meets P P' 2 κ ρ → ρ.diagram = κ.diagram
  · exact (h.eq_apply (OrderIso.refl _) (fun _ => rfl) h3 hm).symm
  push Not at h3
  obtain ⟨κ, ρ, h4, h5⟩ := h3
  have hn : 1 ≤ n := (Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_colLen.1
    (YoungDiagram.zero_mem_of_card_ne_zero (by rw [h4.card_left]; omega)))).trans κ.colLen_le
  -- a long row would meet a column with too many cells
  have h6 : (YoungDiagram.Std.row (n + 2)).shape.colLen 0 ≤ n := by
    refine le_trans ?_ hn
    by_contra h7
    obtain ⟨j, hj⟩ :=
      YoungDiagram.Std.mem_shape.1 (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h7))
    exact zero_ne_one (congrArg Prod.fst hj)
  obtain ⟨r, t, ht, hr⟩ := exists_cellSeq_eq _ h6
  obtain ⟨c, hc⟩ := exists_meets P P' ⟨⟨r, t⟩, ht⟩
  have h7 := hc.eq_apply YoungDiagram.transposeOrderIso YoungDiagram.card_transpose
    (fun _ _ h8 => h4.eq_transpose h5 h8) (by omega)
  have h8 : (n + 1, 0) ∈ c.diagram := by
    rw [h7, ← shape_cellSeq t ht, hr]
    exact YoungDiagram.mem_transpose.2 (YoungDiagram.mem_iff_lt_rowLen.2
      ((Nat.lt_succ_self _).trans_eq (YoungDiagram.Std.rowLen_shape_row (n + 2) 0).symm))
  have h9 := YoungDiagram.mem_iff_lt_colLen.1 h8
  have h10 := c.colLen_le
  omega

/-- **A system of path idempotents for Young's graph is unique.** For the graph of the Young
diagrams with at most `n` rows two systems in the tensor powers of the same object are equal. -/
theorem idem_eq_idem (P P' : PathIdempotents k X (root n)) {μ : YoungGraph n}
    (t : Path (root n) μ) (ht : t.length = m) : P.idem t ht = P'.idem t ht := by
  have : ∀ κ ρ : YoungGraph n, Subsingleton (κ ⟶ ρ) := fun _ _ => ⟨hom_ext⟩
  refine idem_eq (fun {κ ρ} hne s t m hs ht => ?_) t ht
  by_contra h
  exact hne (Meets.eq (P := P) (P' := P')
    ⟨⟨⟨κ, s⟩, hs⟩, ⟨⟨ρ, t⟩, ht⟩, rfl, rfl, 𝟙 _, by rwa [Category.id_comp]⟩)

end PathIdempotents

end Published5.KazhdanWenzl
