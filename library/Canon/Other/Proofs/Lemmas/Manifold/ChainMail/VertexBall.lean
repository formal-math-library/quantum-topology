import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Regions
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.StarBall

/-!
# The cells of the vertices are balls

In a triangulation of a three-manifold without boundary the cell of a vertex is cut out on each
segment from the vertex by linear inequalities, so it is the closed unit ball of an open embedding
of space onto the open star of the vertex.

## Main results

* `Canon.ChainMail.exists_vertexDisc`: the disc of the cell of a vertex.
-/

open Set Metric Topology

noncomputable section

namespace Canon.ChainMail

open PLSmoothing

variable {n : ℕ}

/-- The bound on the inverse of the length along the segment towards `y` inside the cell of `v`:
the first entry for the lead over the other coordinates, the second for the height. -/
def cellBound (v : Fin n) (y : Fin n → ℝ) : ℝ :=
  have : Nonempty (Fin n) := ⟨v⟩
  max (Finset.univ.sup' Finset.univ_nonempty fun w => 4 / 3 * (1 + if w = v then 0 else y w))
    (if h : (Finset.univ.erase v).Nonempty then (Finset.univ.erase v).inf' h fun w =>
      Finset.univ.sup' Finset.univ_nonempty fun u =>
        if u = v ∨ u = w then 0 else 2 * (1 + 2 * y u - y w) else 0)

theorem continuous_cellBound (v : Fin n) : Continuous (cellBound v) := by
  have : Nonempty (Fin n) := ⟨v⟩
  refine Continuous.max (Continuous.finset_sup'_apply Finset.univ_nonempty fun w _ => ?_) ?_
  · split_ifs <;> fun_prop
  · split_ifs with h
    · refine Continuous.finset_inf'_apply h fun w _ =>
        Continuous.finset_sup'_apply Finset.univ_nonempty fun u _ => ?_
      split_ifs <;> fun_prop
    · exact continuous_const

theorem one_lt_cellBound (v : Fin n) (y : Fin n → ℝ) : 1 < cellBound v y := by
  have : Nonempty (Fin n) := ⟨v⟩
  refine lt_max_of_lt_left ((Finset.lt_sup'_iff _).2 ⟨v, Finset.mem_univ v, ?_⟩)
  norm_num

variable {T : OrientedSingularManifold (Fin n)}

/-- A point of the open star is in the cell of the vertex where the bound allows it. -/
theorem mem_vertexCell_iff {v : Fin n} (hv : ∃ w, w ≠ v) (x : Space T) :
    x ∈ vertexCell T v ↔
      0 < x.1 v ∧ (1 - x.1 v) * cellBound v (linkPoint v x.1) ≤ 1 := by
  have : Nonempty (Fin n) := ⟨v⟩
  obtain ⟨w₀, hw₀⟩ := hv
  have hne : (Finset.univ.erase v).Nonempty :=
    ⟨w₀, Finset.mem_erase.2 ⟨hw₀, Finset.mem_univ _⟩⟩
  have hhigh : (∀ w, w ≠ v → x.1 w + 1 / 4 ≤ x.1 v) →
      (x ∈ highSet T (1 / 2) ↔ ∃ w, w ≠ v ∧ ∀ u, u ≠ v → u ≠ w →
        1 / 2 + 2 * x.1 u ≤ x.1 v + x.1 w) := by
    intro hlead
    refine ⟨?_, fun ⟨w, hw, h⟩ => ⟨v, w, hw.symm, h⟩⟩
    rintro ⟨a, b, hab, h⟩
    by_cases ha : a = v
    · subst ha; exact ⟨b, hab.symm, h⟩
    by_cases hb : b = v
    · subst hb; exact ⟨a, hab, fun u hu hu' => (h u hu' hu).trans_eq (add_comm _ _)⟩
    exact absurd (h v (Ne.symm ha) (Ne.symm hb)) (by linarith [hlead a ha, hlead b hb])
  rcases (show x.1 v ≤ 1 from sum_coord x ▸ Finset.single_le_sum
    (fun u _ => coord_nonneg x u) (Finset.mem_univ v)).eq_or_lt with h1 | h1
  · have h0 : ∀ u, u ≠ v → x.1 u = 0 := fun u hu =>
      le_antisymm (by linarith [coord_add_le hu x]) (coord_nonneg x u)
    refine iff_of_true ⟨⟨v, w₀, hw₀.symm, fun u hu _ => ?_⟩, fun w hw => ?_⟩ ⟨by linarith, ?_⟩
    · rw [h0 u hu, h1, h0 w₀ hw₀]; norm_num
    · rw [h0 w hw, h1]; norm_num
    · rw [h1, sub_self, zero_mul]; exact zero_le_one
  set y := linkPoint v x.1 with hy
  have hr : 0 < 1 - x.1 v := sub_pos.2 h1
  have hx : ∀ u, u ≠ v → x.1 u = (1 - x.1 v) * y u := fun u hu => by
    rw [hy, linkPoint, if_neg hu, mul_div_cancel₀ _ hr.ne']
  have hA : ∀ w, w ≠ v →
      ((1 - x.1 v) * (4 / 3 * (1 + if w = v then 0 else y w)) ≤ 1 ↔
        x.1 w + 1 / 4 ≤ x.1 v) := fun w hw => by
    rw [if_neg hw, hx w hw]
    constructor <;> intro h <;> linarith
  have hB : ∀ w, w ≠ v → ∀ u, u ≠ v → u ≠ w →
      ((1 - x.1 v) * (2 * (1 + 2 * y u - y w)) ≤ 1 ↔
        1 / 2 + 2 * x.1 u ≤ x.1 v + x.1 w) := fun w hw u hu _ => by
    rw [hx w hw, hx u hu]
    constructor <;> intro h <;> linarith
  rw [mul_comm, ← le_div_iff₀ hr, cellBound, dif_pos hne, max_le_iff, Finset.sup'_le_iff,
    Finset.inf'_le_iff]
  simp only [le_div_iff₀ hr, mul_comm _ (1 - x.1 v), Finset.mem_univ,
    forall_const, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨hhi, hlead⟩
    have hpos : 0 < x.1 v := by linarith [hlead w₀ hw₀, coord_nonneg x w₀]
    refine ⟨hpos, fun w => ?_, ?_⟩
    · rcases eq_or_ne w v with rfl | hw
      · rw [if_pos rfl]
        linarith [hlead w₀ hw₀, coord_nonneg x w₀]
      · exact (hA w hw).2 (hlead w hw)
    · obtain ⟨w, hw, h⟩ := (hhigh hlead).1 hhi
      refine ⟨w, hw, ?_⟩
      rw [← le_div_iff₀' hr, Finset.sup'_le_iff]
      intro u _
      rw [le_div_iff₀' hr]
      split_ifs with hu
      · linarith
      · rw [not_or] at hu
        exact (hB w hw u hu.1 hu.2).2 (h u hu.1 hu.2)
  · rintro ⟨-, h1', w, hw, h2⟩
    have hlead : ∀ u, u ≠ v → x.1 u + 1 / 4 ≤ x.1 v := fun u hu => (hA u hu).1 (h1' u)
    refine ⟨(hhigh hlead).2 ⟨w, hw, fun u hu hu' => (hB w hw u hu hu').1 ?_⟩, hlead⟩
    have := (Finset.sup'_le_iff _ _).1 ((le_div_iff₀' hr).2 h2) u (Finset.mem_univ u)
    rwa [if_neg (not_or.2 ⟨hu, hu'⟩), le_div_iff₀' hr] at this

/-- Where the link of a vertex is carried continuously and bijectively onto the unit sphere, the
cell of the vertex is the closed unit ball of an embedding of space onto its open star. -/
theorem exists_vertexDisc_of_bijOn {v : Fin n}
    {θ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hθc : ContinuousOn θ (vertexLink T.toAbstractSimplicialComplex v))
    (hθ : BijOn θ (vertexLink T.toAbstractSimplicialComplex v) (sphere 0 1)) :
    ∃ d : EuclideanSpace ℝ (Fin 3) → Space T, IsOpenEmbedding d ∧
      d '' closedBall 0 1 = vertexCell T v ∧ ∀ z, 0 < (d z).1 v := by
  let T' : Triangulation (Space T) := ⟨n, T.toAbstractSimplicialComplex, Homeomorph.refl _⟩
  obtain ⟨d, hd, hrange, hball⟩ := T'.exists_starBall hθc hθ
    (continuous_cellBound v).continuousOn fun y _ => one_lt_cellBound v y
  have hv : ∃ w, w ≠ v := by
    obtain ⟨y, hy, -⟩ := hθ.surjOn (show EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 by simp)
    obtain ⟨w, hw⟩ : ∃ w, y w ≠ 0 := by
      by_contra! h0
      simpa [h0] using sum_eq_one_of_mem hy.1
    exact ⟨w, fun e => hw (e ▸ hy.2.1)⟩
  refine ⟨d, hd, hball.trans ?_, fun z => ?_⟩
  · ext x
    exact (mem_vertexCell_iff hv x).symm
  · exact hrange.subset (mem_range_self z)

/-- The cell of a vertex of a triangulated three-manifold without boundary is the closed unit
ball of an embedding of space onto the open star of the vertex. -/
theorem exists_vertexDisc {M : Type*} [TopologicalSpace M] (h : Space T ≃ₜ M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅) (v : Fin n) :
    ∃ d : EuclideanSpace ℝ (Fin 3) → Space T, IsOpenEmbedding d ∧
      d '' closedBall 0 1 = vertexCell T v ∧ ∀ z, 0 < (d z).1 v := by
  let T' : Triangulation M := ⟨n, T.toAbstractSimplicialComplex, h⟩
  obtain ⟨θ, hθc, hθ⟩ := T'.exists_bijOn_sphere hM hb v
  exact exists_vertexDisc_of_bijOn hθc hθ

end Canon.ChainMail

end
