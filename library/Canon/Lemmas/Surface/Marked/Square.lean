/-
The square as a disc with marked points on its sides and in its interior.
-/
import Canon.Lemmas.Manifold3.DiscNhds
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Surface.Marked.Count
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The square as a marked disc

The square `[0,1]²`, a manifold with corners, is a closed disc whose boundary circle is made of
its four sides. Marking a finite set `B` of points of the sides and a finite set `P` of interior
points gives a `|B|`-gon with `|P|` punctures.

* `MarkedModel.mem_boundary_sq`, `MarkedModel.mem_interior_sq`: the boundary and the interior of
  the square.
* `MarkedModel.nonempty_boundary_sq`, `MarkedModel.isPreconnected_boundary_sq`: the boundary of
  the square is not empty, and it is connected.
* `MarkedModel.nonempty_sq_homeomorph_closedBall`,
  `MarkedModel.not_nonempty_sq_homeomorph_sphere`: the square is a disc, and not a sphere.
* `MarkedModel.forall_exists_mem_connectedComponentIn_sq_iff`: each boundary component of the
  square meets a finite set `M` as soon as `M` has a point on the boundary.
* `MarkedModel.ncard_union_inter_boundary_sq`, `MarkedModel.ncard_union_inter_interior_sq`,
  `MarkedModel.exists_mem_union_mem_boundary_sq_iff`: the marked points on the sides and the
  punctures of the square marked at `B ∪ P`.
* `MarkedModel.card_corners`, `MarkedModel.card_three_corners`, `MarkedModel.card_two_corners`:
  the corners of the square are distinct.
* `MarkedModel.bottomMarks n`: the `n` points `(k/n, 0)`, `k < n`, of the lower side.
-/

noncomputable section

open Set Metric

open scoped Manifold

namespace MarkedModel

/-- The square `[0,1]²`. -/
abbrev Sq : Type := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

/-- The model of the square: the product of two copies of the model of `[0,1]`. -/
abbrev sqModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
  (𝓡∂ 1).prod (𝓡∂ 1)

/-- A point of `[0,1]` is on its boundary exactly when it is `0` or `1`. -/
theorem mem_boundary_Icc_iff (t : Icc (0 : ℝ) 1) :
    t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rw [boundary_Icc]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · rw [mem_singleton_iff] at h
      subst h
      exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- A point of the square is on its boundary exactly when one of its coordinates is `0` or
`1`. -/
theorem mem_boundary_sq {p : Sq} : p ∈ sqModel.boundary Sq ↔
    ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∨ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) := by
  rw [ModelWithCorners.boundary_prod]
  change (_ ∧ p.2 ∈ (𝓡∂ 1).boundary _) ∨ (p.1 ∈ (𝓡∂ 1).boundary _ ∧ _) ↔ _
  rw [mem_boundary_Icc_iff, mem_boundary_Icc_iff]
  simp only [mem_univ, true_and, and_true]
  exact or_comm

/-- A point of the square is in its interior exactly when both coordinates lie strictly between
`0` and `1`. -/
theorem mem_interior_sq {p : Sq} : p ∈ sqModel.interior Sq ↔
    (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1) ∧ (0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_sq]
  have h1 := p.1.2
  have h2 := p.2.2
  constructor
  · intro h
    simp only [not_or] at h
    exact ⟨⟨lt_of_le_of_ne h1.1 (Ne.symm h.1.1), lt_of_le_of_ne h1.2 h.1.2⟩,
      ⟨lt_of_le_of_ne h2.1 (Ne.symm h.2.1), lt_of_le_of_ne h2.2 h.2.2⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ((h | h) | (h | h))
    · exact a.ne' h
    · exact b.ne h
    · exact c.ne' h
    · exact d.ne h

/-- The corner `(0, 0)` is a boundary point of the square. -/
theorem nonempty_boundary_sq : (sqModel.boundary Sq).Nonempty :=
  ⟨(0, 0), mem_boundary_sq.2 (Or.inl (Or.inl rfl))⟩

/-- The boundary of the square is connected. -/
theorem isPreconnected_boundary_sq : IsPreconnected (sqModel.boundary Sq) := by
  have e : sqModel.boundary Sq =
      ((univ ×ˢ {⊥} ∪ {⊥} ×ˢ univ) ∪ univ ×ˢ {⊤}) ∪ {⊤} ×ˢ univ := by
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    ext p
    change (_ ∧ p.2 ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1))) ∨
      (p.1 ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ∧ _) ↔ _
    simp only [mem_union, mem_prod, mem_univ, mem_singleton_iff, mem_insert_iff, true_and,
      and_true]
    tauto
  rw [e]
  exact IsPreconnected.union ((⊤, ⊤) : Sq) (Or.inr ⟨trivial, rfl⟩) ⟨rfl, trivial⟩
    (IsPreconnected.union ((⊥, ⊤) : Sq) (Or.inr ⟨rfl, trivial⟩) ⟨trivial, rfl⟩
      (IsPreconnected.union ((⊥, ⊥) : Sq) ⟨trivial, rfl⟩ ⟨rfl, trivial⟩
        (isPreconnected_univ.prod isPreconnected_singleton)
        (isPreconnected_singleton.prod isPreconnected_univ))
      (isPreconnected_univ.prod isPreconnected_singleton))
    (isPreconnected_singleton.prod isPreconnected_univ)

/-- The square is homeomorphic to the closed unit disc. -/
theorem nonempty_sq_homeomorph_closedBall : Nonempty (Sq ≃ₜ closedBall (0 : ℂ) 1) :=
  Manifold3.nonempty_homeomorph_Icc_prod_Icc_closedBall

/-- The square is not homeomorphic to the 2-sphere. -/
theorem not_nonempty_sq_homeomorph_sphere :
    ¬ Nonempty (Sq ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_sq_homeomorph_closedBall.elim fun e =>
    Manifold3.not_nonempty_closedBall_homeomorph_sphere e

/-- Every component of the boundary of the square meets the finite set `M` exactly when `M` has
a point on the boundary. -/
theorem forall_exists_mem_connectedComponentIn_sq_iff (M : Finset Sq) :
    (∀ x ∈ sqModel.boundary Sq, ∃ p ∈ M, p ∈ connectedComponentIn (sqModel.boundary Sq) x) ↔
      ∃ p ∈ M, p ∈ sqModel.boundary Sq :=
  forall_exists_mem_connectedComponentIn_iff sqModel isPreconnected_boundary_sq
    nonempty_boundary_sq

section Union

variable {B P : Finset Sq}

/-- The square marked at a finite set `B` of points of its sides and at a finite set `P` of
interior points has `|B|` marked points on its boundary. -/
theorem ncard_union_inter_boundary_sq
    (hB : ∀ q ∈ B, ((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1) ∨ ((q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1))
    (hP : ∀ q ∈ P, (0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 1) ∧ (0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1)) :
    (((B ∪ P : Finset Sq) : Set Sq) ∩ sqModel.boundary Sq).ncard = B.card :=
  ncard_union_inter_boundary sqModel (fun q hq => mem_boundary_sq.2 (hB q hq))
    fun q hq => mem_interior_sq.2 (hP q hq)

/-- The square marked at a finite set `B` of points of its sides and at a finite set `P` of
interior points has `|P|` punctures. -/
theorem ncard_union_inter_interior_sq
    (hB : ∀ q ∈ B, ((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1) ∨ ((q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1))
    (hP : ∀ q ∈ P, (0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 1) ∧ (0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1)) :
    (((B ∪ P : Finset Sq) : Set Sq) ∩ sqModel.interior Sq).ncard = P.card :=
  ncard_union_inter_interior sqModel (fun q hq => mem_boundary_sq.2 (hB q hq))
    fun q hq => mem_interior_sq.2 (hP q hq)

/-- The square marked at a finite set `B` of points of its sides and at a finite set `P` of
interior points has a marked point on its boundary exactly when `B` is not empty. -/
theorem exists_mem_union_mem_boundary_sq_iff
    (hB : ∀ q ∈ B, ((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1) ∨ ((q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1))
    (hP : ∀ q ∈ P, (0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 1) ∧ (0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1)) :
    (∃ p ∈ B ∪ P, p ∈ sqModel.boundary Sq) ↔ B.card ≠ 0 := by
  rw [Finset.card_ne_zero]
  constructor
  · rintro ⟨p, hp, hpb⟩
    refine ⟨p, (Finset.mem_union.1 hp).resolve_right fun h => ?_⟩
    exact (sqModel.disjoint_interior_boundary (M := Sq)).le_bot
      ⟨mem_interior_sq.2 (hP p h), hpb⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, Finset.mem_union_left _ hp, mem_boundary_sq.2 (hB p hp)⟩

end Union

/-- The four corners of the square are distinct. -/
theorem card_corners : ({(0, 0), (1, 0), (1, 1), (0, 1)} : Finset Sq).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp

/-- The corners `(0, 0)`, `(1, 0)` and `(1, 1)` of the square are distinct. -/
theorem card_three_corners : ({(0, 0), (1, 0), (1, 1)} : Finset Sq).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp

/-- The opposite corners `(0, 0)` and `(1, 1)` of the square are distinct. -/
theorem card_two_corners : ({(0, 0), (1, 1)} : Finset Sq).card = 2 := by
  rw [Finset.card_pair]
  simp

/-- The point `(k/n, 0)` of the lower side of the square. -/
def bottomPt (n : ℕ) (k : Fin n) : Sq :=
  (⟨(k : ℝ) / n, by positivity, div_le_one_of_le₀ (by exact_mod_cast k.2.le) (by positivity)⟩, 0)

/-- The `n` points `(k/n, 0)`, `k < n`, of the lower side of the square. -/
def bottomMarks (n : ℕ) : Finset Sq :=
  Finset.univ.image (bottomPt n)

/-- The points `(k/n, 0)` are distinct. -/
theorem bottomPt_injective (n : ℕ) : Function.Injective (bottomPt n) := by
  intro k l h
  have h1 : (k : ℝ) / n = (l : ℝ) / n := congrArg (fun p : Sq => (p.1 : ℝ)) h
  have hn : (n : ℝ) ≠ 0 := by
    have := k.2
    exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rw [div_left_inj' hn] at h1
  exact Fin.ext (by exact_mod_cast h1)

/-- There are `n` points in `bottomMarks n`. -/
theorem card_bottomMarks (n : ℕ) : (bottomMarks n).card = n := by
  rw [bottomMarks, Finset.card_image_of_injective _ (bottomPt_injective n), Finset.card_univ,
    Fintype.card_fin]

/-- The points of `bottomMarks n` have height `0`. -/
theorem snd_eq_zero_of_mem_bottomMarks {n : ℕ} {q : Sq} (hq : q ∈ bottomMarks n) :
    (q.2 : ℝ) = 0 := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
  rfl

end MarkedModel

end
