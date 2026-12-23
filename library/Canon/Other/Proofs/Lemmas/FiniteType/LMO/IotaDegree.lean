import Canon.Other.Proofs.FiniteType.LMO.Iota
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Vertices

/-!
# The degrees of the values of `ι_n`

The forest `T^n_m` has `m - 2n` vertices, so `ι_n` lowers the degree of a diagram on `k` circles
by `n k`.
-/

noncomputable section

namespace Canon.FiniteType

open LeggedGraph

variable {R : Type} [CommRing R]

/-- A graph without legs with more than `2j` vertices lies in `D_{>j}`. -/
theorem TrivalentSpace.ofLegged_mem_degreeGTIdeal {N j : ℕ} (hN : 2 * j < N)
    {u : LeggedSpace R Empty} (hu : u ∈ vertexPart R Empty N) :
    TrivalentSpace.ofLegged u ∈ degreeGTIdeal R j := by
  refine mem_of_mem_vertexPart (S := (degreeGTIdeal R j).restrictScalars R)
    TrivalentSpace.ofLegged (fun G => ?_) hu
  refine Ideal.subset_span ⟨G.toDiagram, ?_, ?_⟩
  · have := TrivalentSpace.two_mul_degree_toDiagram G
    rw [TrivalentSpace.degree_toDiagram]
    simp only [Fintype.card_fin] at this ⊢
    omega
  · rw [cls, TrivalentSpace.ofLegged, weaken_mk]

namespace LMO

variable [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- A comb with `k + 2` legs has `k` vertices. -/
theorem comb_mem_vertexPart : ∀ k, comb R k ∈ vertexPart R (Fin (k + 2)) k
  | 0 => cls_mem_vertexPart _ (by simp)
  | k + 1 => mapLegsCls_mem_vertexPart _ (attachCls_mem_vertexPart _ (comb_mem_vertexPart k))

/-- A tree on `b` legs has `b - 2` vertices. -/
theorem treeOn_mem_vertexPart : ∀ b, treeOn R b ∈ vertexPart R (Fin b) (b - 2)
  | 0 => zero_mem _
  | 1 => zero_mem _
  | k + 2 => by
    rw [treeOn, combTree, Nat.add_sub_cancel]
    exact Submodule.sum_mem _ fun τ _ =>
      Submodule.smul_mem _ _ (mapLegsCls_mem_vertexPart _ (comb_mem_vertexPart k))

/-- The forest `T^n_m` has `m - 2n` vertices. -/
theorem forest_mem_vertexPart : ∀ n m : ℕ, forest R n m ∈ vertexPart R (Fin m) (m - 2 * n)
  | 0, 0 => mapLegsCls_mem_vertexPart _ (cls_mem_vertexPart _ (by simp))
  | 0, _ + 1 => zero_mem _
  | n + 1, m => by
    rw [forest_succ]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S _ => mapLegsCls_mem_vertexPart _ ?_)
    have hcard : S.card + Sᶜ.card = m := by simp
    rcases lt_or_ge S.card 2 with h | h
    · simp [treeOn_eq_zero (R := R) h]
    rcases lt_or_ge Sᶜ.card (2 * n) with h' | h'
    · simp [forest_eq_zero h']
    · have := unionCls_mem_vertexPart (treeOn_mem_vertexPart (R := R) S.card)
        (forest_mem_vertexPart n Sᶜ.card)
      rwa [show S.card - 2 + (Sᶜ.card - 2 * n) = m - 2 * (n + 1) by omega] at this

variable {n k : ℕ}

/-- The graphs in the value of `ι_n` on a diagram have the vertices of the diagram and of the
forests. -/
theorem pairCls_skeletonGraph_mem_vertexPart (D : JacobiDiagram (Skeleton.circles k) Empty) :
    pairCls (-(2 * n : R)) (cls R D.skeletonGraph)
        (circleForests R n fun i => D.numPoints (.inl i)) ∈
      vertexPart R Empty (D.numVertices + ∑ i, (D.numPoints (.inl i) - 2 * n)) :=
  pairCls_mem_vertexPart _ (cls_mem_vertexPart _ (Fintype.card_fin _))
    (familyCls_mem_vertexPart _ _ _ fun _ => forest_mem_vertexPart n _)

/-- Twice the degree of a diagram on circles counts its vertices and its points. -/
theorem two_mul_degree_circles (D : JacobiDiagram (Skeleton.circles k) Empty) :
    2 * D.degree = D.numVertices + ∑ i, D.numPoints (.inl i) := by
  have hl : D.numLegs = 0 :=
    Nat.eq_zero_of_not_pos fun h => (D.colour ⟨0, h⟩).elim
  rw [D.two_mul_degree, hl, add_zero, Fintype.sum_sum_type]
  simp [Skeleton.circles]

/-- A diagram on `k` circles of degree above `j + n k` is sent into `D_{>j}`: `ι_n` lowers the
degree by `n k`. -/
theorem iotaDiagram_mem_degreeGTIdeal {j : ℕ} (D : JacobiDiagram (Skeleton.circles k) Empty)
    (h : j + n * k < D.degree) : iotaDiagram R n D ∈ degreeGTIdeal R j := by
  refine TrivalentSpace.ofLegged_mem_degreeGTIdeal ?_ (pairCls_skeletonGraph_mem_vertexPart D)
  have h2 := two_mul_degree_circles D
  have hle : ∑ i, D.numPoints (.inl i) ≤
      (∑ i, (D.numPoints (.inl i) - 2 * n)) + ∑ _i : Fin k, 2 * n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le_tsub_add
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  nlinarith

/-- The value of `ι_n` on a chord diagram is that on its Jacobi diagram. -/
theorem iotaChord_ofDiagram {d : ℕ} (w : ChordWord (Skeleton.circles k) (Fin d)) :
    iotaChord R n k d (FramedChordSpace.ofDiagram R (ChordDiagram.mk w)) =
      iotaDiagram R n w.toJacobiDiagram := by
  rw [iotaChord, LinearMap.comp_apply, LinearMap.comp_apply,
    FramedChordSpace.toClosedJacobiSpace, FramedChordSpace.lift_ofDiagram]
  show iota R n k (allDiagrams R k (JacobiModule.mk _ _)) = _
  rw [allDiagrams, JacobiModule.lift_mk, iota, JacobiModule.lift_mk]

/-- Chord diagrams with more than `j + n k` chords are sent into `D_{>j}`. -/
theorem iotaChord_mem_degreeGTIdeal {d j : ℕ} (h : j + n * k < d)
    (x : FramedChordSpace R (Skeleton.circles k) d) : iotaChord R n k d x ∈ degreeGTIdeal R j := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [iotaChord_ofDiagram]
    exact iotaDiagram_mem_degreeGTIdeal _ (by rwa [w.degree_toJacobiDiagram, Fintype.card_fin])
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx => rw [map_smul]; exact Submodule.smul_of_tower_mem _ r hx

end LMO

end Canon.FiniteType
