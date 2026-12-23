import Canon.Lemmas.Tangle.Higher.Configuration

/-!
# Cells of the space of framed tangles and their boundary

Every cell of the level `(1, …, 1, 0, …, 0)` of the space of framed tangles, with `e` entries
`1`, restricts on the boundary of the `e`-cell to empty tangles: a tangle meets no interval in
the first `e` directions. So the classifying map of any such cell can take the place of that of
the framed point. The pair of framed points at the origin and at `(1/2, …, 1/2)` is such a cell,
different from the framed point at the origin when `e ≥ 1`.
-/

open CategoryTheory Simplicial Opposite

namespace HigherTangle

open HigherBord

variable {r e n l : ℕ} {k k' : Fin (e + n) → ℕ}

/-- If, in one of the first `e` directions in which the level has two intervals, the selected
intervals are not all of them, then the structure map sends every tangle to the empty tangle
over the selected intervals: the selected intervals are copies of one interval, which the
tangle does not meet. -/
theorem TangSimplex.reindex_eq_empty (σ : TangSimplex r e n k l)
    (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1))
    (i : Fin (e + n)) (hi : (i : ℕ) < e) (hk : k i = 1) (hg : ¬ Function.Surjective (g i)) :
    σ.reindex g = TangSimplex.empty r fun i => (σ.I i).reindex (g i) := by
  refine TangSimplex.eq_empty_of_M_eq_empty (σ.reindex g)
    (Set.eq_empty_of_forall_notMem fun x hx => ?_)
  obtain ⟨hxM, hbox⟩ := hx
  obtain ⟨ha, hb⟩ := hbox i
  have hconst : g i 0 = g i (Fin.last (k' i)) := by
    by_contra hne
    apply hg
    have hmono : g i 0 ≤ g i (Fin.last (k' i)) := (g i).monotone (Fin.zero_le _)
    have hlt : ((g i 0 : Fin (k i + 1)) : ℕ) < ((g i (Fin.last (k' i)) : Fin (k i + 1)) : ℕ) :=
      lt_of_le_of_ne hmono fun h => hne (Fin.ext h)
    intro y
    have hy := y.2
    have h1 := (g i (Fin.last (k' i))).2
    by_cases hy0 : (y : ℕ) = 0
    · exact ⟨0, Fin.ext (by omega)⟩
    · exact ⟨Fin.last (k' i), Fin.ext (by omega)⟩
  change (σ.I i).a (g i 0) x.2.2 < x.2.1 i at ha
  change x.2.1 i < (σ.I i).b (g i (Fin.last (k' i))) x.2.2 at hb
  rw [← hconst] at hb
  exact σ.not_mem_interval i hi (g i 0) hxM ⟨ha.le, hb.le⟩

/-- The classifying map of a cell of the level `(1, …, 1, 0, …, 0)` of the space of framed
tangles restricts on the boundary of the `e`-cell to the classifying map of its intervals
followed by the inclusion of the empty tangles. -/
theorem Tang.cellBoundary_desc (r e n : ℕ)
    (τ : TangSimplex r e n (fun i => (HigherCat.cellIndex (e + n) e i).len) 0) :
    HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
        HigherCat.representable.desc (C := Tang r e n) τ =
      (HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
          HigherCat.representable.desc (C := IntN (e + n)) τ.I) ≫
        Tang.empty r e n := by
  ext m L f
  obtain ⟨f, hf'⟩ := f
  obtain ⟨i, hi, hf⟩ := (HigherCat.mem_cubeBoundary_iff f).1 hf'
  change TangSimplex.spatial (L.unop.const ⦋0⦌ 0).toOrderHom
      (TangSimplex.reindex (fun i => (f.down i).toOrderHom) τ) =
    TangSimplex.empty r fun i =>
      ((τ.I i).reindex (f.down i).toOrderHom).spatial (L.unop.const ⦋0⦌ 0).toOrderHom
  rw [TangSimplex.reindex_eq_empty τ _ i hi (by simp [HigherCat.cellIndex, hi]) hf,
    TangSimplex.spatial_empty]

/-- The pair of framed points at the origin and at `(1/2, …, 1/2)`: the vertex of the level
`(1, …, 1, 0, …, 0)` of the space of framed tangles in `ℝ^r × ℝ^e × ℝ^n` whose manifold consists
of the two sheets over the points `(0, 0)` and `(0, (1/2, …, 1/2))` of `ℝ^r × ℝ^e`, with the
intervals and the framing of the framed point at the origin. -/
noncomputable def Tang.twoPoints (r e n : ℕ) :
    ((Tang r e n).obj (op (HigherCat.cellIndex (e + n) e))) _⦋0⦌ :=
  TangSimplex.sheets
    {((0 : Fin r → ℝ), fun _ : Fin e => (0 : ℝ)), ((0 : Fin r → ℝ), fun _ : Fin e => (1 / 2 : ℝ))}
    (Set.toFinite _)
    (fun p hp b => by
      rcases hp with rfl | hp
      · simp
      · rw [Set.mem_singleton_iff.1 hp, abs_of_pos (by norm_num)]
        norm_num) n _ 0

/-- The classifying map of the pair of framed points restricts on the boundary of the `e`-cell
to the classifying map of the intervals of the framed point followed by the inclusion of the
empty tangles. -/
theorem Tang.cellBoundary_twoPoints (r e n : ℕ) :
    HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
        HigherCat.representable.desc (Tang.twoPoints r e n) =
      (HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
          HigherCat.representable.desc (Tang.pointIntervals e n)) ≫
        Tang.empty r e n :=
  Tang.cellBoundary_desc r e n _

/-- The points of the manifold of the pair of framed points. -/
theorem Tang.mem_twoPoints_M_iff (r e n : ℕ) (x : Total r (e + n) 0) :
    x ∈ (Tang.twoPoints r e n).M ↔
      x.1 = 0 ∧ ((∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0) ∨
          ∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 1 / 2) ∧
        ∀ i : Fin (e + n), -3 < x.2.1 i ∧
          x.2.1 i < 4 * ((HigherCat.cellIndex (e + n) e i).len : ℝ) - 1 := by
  change ((x.1, fun b => x.2.1 (Fin.castAdd n b)) ∈
      ({((0 : Fin r → ℝ), fun _ : Fin e => (0 : ℝ)),
        ((0 : Fin r → ℝ), fun _ : Fin e => (1 / 2 : ℝ))} : Set ((Fin r → ℝ) × (Fin e → ℝ))) ∧
    ∀ i : Fin (e + n),
      (standardIntervals ((HigherCat.cellIndex (e + n) e i).len) 0).a 0 x.2.2 < x.2.1 i ∧
        x.2.1 i < (standardIntervals ((HigherCat.cellIndex (e + n) e i).len) 0).b
          (Fin.last _) x.2.2) ↔ _
  simp only [standardIntervals_a_zero, standardIntervals_b_last, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, funext_iff]
  tauto

/-- When `e ≥ 1`, the pair of framed points is not the framed point at the origin: its manifold
has a point over `(1/2, …, 1/2)`. -/
theorem Tang.twoPoints_ne_point (r n : ℕ) {e : ℕ} (he : 0 < e) :
    Tang.twoPoints r e n ≠ Tang.point r e n := by
  intro h
  have hx : ((0 : Fin r → ℝ), (fun i : Fin (e + n) => if (i : ℕ) < e then (1 / 2 : ℝ) else -2),
      ExtSimplex.vertex (0 : Fin (0 + 1))) ∈ (Tang.twoPoints r e n).M := by
    refine (Tang.mem_twoPoints_M_iff r e n _).2
      ⟨rfl, Or.inr fun b => if_pos (by simp), fun i => ?_⟩
    by_cases hi : (i : ℕ) < e
    · simp only [if_pos hi]
      have h1 : (HigherCat.cellIndex (e + n) e i).len = 1 := by simp [HigherCat.cellIndex, hi]
      rw [h1]
      constructor <;> norm_num
    · simp only [if_neg hi]
      have h0 : (HigherCat.cellIndex (e + n) e i).len = 0 := by simp [HigherCat.cellIndex, hi]
      rw [h0]
      constructor <;> norm_num
  rw [h] at hx
  have h2 := ((TangSimplex.mem_point_M_iff _).1 hx).2.1 ⟨0, he⟩
  simp only [Fin.val_castAdd] at h2
  rw [if_pos he] at h2
  norm_num at h2

end HigherTangle
