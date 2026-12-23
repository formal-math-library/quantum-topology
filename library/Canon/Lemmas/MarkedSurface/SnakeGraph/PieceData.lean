/-
The pieces of a curve that runs along a path of triangles.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Itinerary
import Canon.MarkedSurface.SnakeGraph.Crossing

/-!
# The pieces of a curve along a path of triangles

A curve that passes through the triangles of a path is cut by its crossings into pieces, each
read in the closed disc of its triangle.  A piece runs inside the open disc, between a side or a
corner at its start and a side or a corner at its finish.

## Main results

* `MarkedSurface.exists_pieces_of_passesThrough`: the pieces and their properties.
-/

open Set Metric Topology Surface Surface.TriangleDisc
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}

omit [T2Space S] [CompactSpace S] in
/-- A point on an open side is a point of the arc of that side in the disc. -/
theorem CrossingPath.OnSide.point_eq {k : Fin 3} {x : Fin 3 → ℝ}
    (h : CrossingPath.OnSide k x) (hs : x 0 + x 1 + x 2 = 1) :
    0 < x (k + 1) ∧ x (k + 1) < 1 ∧ point x = sideArc k (x (k + 1)) := by
  obtain ⟨h2, h0, h1⟩ := h
  refine ⟨h1, ?_, coord_injective ?_⟩
  · fin_cases k <;> simp at h0 h1 h2 ⊢ <;> linarith
  · rw [coord_point hs, coord_sideArc]
    funext i
    fin_cases k <;> fin_cases i <;> simp [sideAt] at h0 h1 h2 ⊢ <;> linarith

/-- **The pieces of a curve along a path.**  With `τ` the times of the crossings, the piece `i` is
`β i` on `[τ i, τ (i + 1)]`. -/
theorem exists_pieces_of_passesThrough {c : CrossingPath R.triangulation.side d} {g : ℝ → S} {t : Fin (d + 2) → ℝ}
    {h : Fin (d + 1) → ℝ → Fin 3 → ℝ} (hc : c.PassesThrough g t h) (h0 : g 0 ∈ M) (h1 : g 1 ∈ M) :
    ∃ (τ : ℕ → ℝ) (β : ℕ → ℝ → ℂ), τ 0 = 0 ∧ τ (d + 1) = 1 ∧
      (∀ i ≤ d, τ i < τ (i + 1)) ∧ (∀ i ≤ d, 0 ≤ τ i ∧ τ (i + 1) ≤ 1) ∧
      (∀ i ≤ d, ContinuousOn (β i) (Icc (τ i) (τ (i + 1))) ∧
        ∀ s ∈ Ioo (τ i) (τ (i + 1)), β i s ∈ ball (0 : ℂ) 1) ∧
      (∀ i (hi : i ≤ d), ∀ s ∈ Icc (τ i) (τ (i + 1)),
        discMap (M := (↑M : Set S)) R.triangulation (c.face ⟨i, Nat.lt_succ_of_le hi⟩) (β i s) =
          g s) ∧
      β 0 0 ∈ range corner ∧ β d 1 ∈ range corner ∧
      ∀ (i : ℕ) (hi : i < d), ∃ u : ℝ, 0 < u ∧ u < 1 ∧
        β i (τ (i + 1)) = sideArc (c.exit ⟨i, hi⟩) u ∧
        β (i + 1) (τ (i + 1)) = sideArc (c.entry ⟨i, hi⟩) (1 - u) := by
  obtain ⟨hg, ht, ht0, htl, hh, hin, hside⟩ := hc
  let τ : ℕ → ℝ := fun i => t ⟨min i (d + 1), by omega⟩
  let H : ℕ → ℝ → Fin 3 → ℝ := fun i => h ⟨min i d, by omega⟩
  let β : ℕ → ℝ → ℂ := fun i s => point (H i s)
  have e1 : ∀ i (hi : i ≤ d), (⟨min i d, by omega⟩ : Fin (d + 1)) = ⟨i, by omega⟩ := fun i hi =>
    Fin.ext (min_eq_left hi)
  have e2 : ∀ i (hi : i ≤ d + 1), τ i = t ⟨i, by omega⟩ := fun i hi =>
    congrArg t (Fin.ext (min_eq_left hi))
  have hlt : ∀ i ≤ d, τ i < τ (i + 1) := fun i hi => by
    rw [e2 i (by omega), e2 (i + 1) (by omega)]
    exact ht (show i < i + 1 by omega)
  have hτ0 : τ 0 = 0 := (e2 0 (by omega)).trans ht0
  have hτl : τ (d + 1) = 1 := (e2 (d + 1) le_rfl).trans htl
  have hI : ∀ i ≤ d, 0 ≤ τ i ∧ τ (i + 1) ≤ 1 := fun i hi => by
    rw [e2 i (by omega), e2 (i + 1) (by omega), ← ht0, ← htl]
    exact ⟨ht.monotone (Fin.zero_le _), ht.monotone (Fin.le_last _)⟩
  have hIcc : ∀ i ≤ d, Icc (τ i) (τ (i + 1)) ⊆ Icc 0 1 := fun i hi =>
    Icc_subset_Icc (hI i hi).1 (hI i hi).2
  have hH : ∀ i ≤ d, ContinuousOn (H i) (Icc (τ i) (τ (i + 1))) ∧
      ∀ s ∈ Ioo (τ i) (τ (i + 1)), ∃ hx : H i s ∈ idealTriangle, (∀ j, 0 < H i s j) ∧
        (R.triangulation.faceMap (c.face ⟨min i d, by omega⟩) ⟨H i s, hx⟩).1 = g s := by
    intro i hi
    have a := hh ⟨min i d, by omega⟩
    have b := hin ⟨min i d, by omega⟩
    have c1 : t (⟨min i d, by omega⟩ : Fin (d + 1)).castSucc = τ i :=
      congrArg t (Fin.ext (by simp [hi]; omega))
    have c2 : t (⟨min i d, by omega⟩ : Fin (d + 1)).succ = τ (i + 1) :=
      congrArg t (Fin.ext (by simp [hi]))
    rw [c1, c2] at a b
    exact ⟨a, b⟩
  -- the closed simplex
  have hsimp : ∀ i ≤ d, ∀ s ∈ Icc (τ i) (τ (i + 1)),
      (∀ j, 0 ≤ H i s j) ∧ H i s 0 + H i s 1 + H i s 2 = 1 := by
    intro i hi s hs
    have hK : IsClosed {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ x 0 + x 1 + x 2 = 1} := by
      simp only [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    rw [← closure_Ioo (hlt i hi).ne] at hs
    refine closure_minimal ?_ hK (((hH i hi).1.mono (by rw [closure_Ioo (hlt i hi).ne])).image_closure
      ⟨s, hs, rfl⟩)
    rintro _ ⟨s', hs', rfl⟩
    obtain ⟨hx, -, -⟩ := (hH i hi).2 s' hs'
    exact ⟨hx.1.1, by rw [← Fin.sum_univ_three]; exact hx.1.2⟩
  have hcb : ∀ i ≤ d, ∀ s ∈ Icc (τ i) (τ (i + 1)), β i s ∈ closedBall (0 : ℂ) 1 :=
    fun i hi s hs => forall_coord_nonneg_iff.1 fun j => by
      rw [coord_point (hsimp i hi s hs).2]
      exact (hsimp i hi s hs).1 j
  have hβc : ∀ i ≤ d, ContinuousOn (β i) (Icc (τ i) (τ (i + 1))) := fun i hi =>
    continuous_point.comp_continuousOn (hH i hi).1
  have hball : ∀ i ≤ d, ∀ s ∈ Ioo (τ i) (τ (i + 1)), β i s ∈ ball (0 : ℂ) 1 := by
    intro i hi s hs
    obtain ⟨hx, hpos, -⟩ := (hH i hi).2 s hs
    exact forall_coord_pos_iff.1 fun j => by
      rw [coord_point (hsimp i hi s (Ioo_subset_Icc_self hs)).2]
      exact hpos j
  -- the pieces lie over the curve
  have hmap : ∀ i (hi : i ≤ d), ∀ s ∈ Icc (τ i) (τ (i + 1)),
      discMap (M := (↑M : Set S)) R.triangulation (c.face ⟨i, Nat.lt_succ_of_le hi⟩) (β i s) =
        g s := by
    intro i hi
    have hcont : ContinuousOn
        (fun s => discMap (M := (↑M : Set S)) R.triangulation (c.face ⟨i, Nat.lt_succ_of_le hi⟩)
          (β i s)) (Icc (τ i) (τ (i + 1))) :=
      (continuousOn_discMap M.finite_toSet _).comp (hβc i hi) (hcb i hi)
    have heq : EqOn (fun s => discMap (M := (↑M : Set S)) R.triangulation
        (c.face ⟨i, Nat.lt_succ_of_le hi⟩) (β i s)) g (Ioo (τ i) (τ (i + 1))) := by
      intro s hs
      obtain ⟨hx, -, hgs⟩ := (hH i hi).2 s hs
      have hs' := (hsimp i hi s (Ioo_subset_Icc_self hs)).2
      show discMap (M := (↑M : Set S)) R.triangulation _ (point (H i s)) = g s
      rw [discMap_eq (by rw [coord_point hs']; exact hx), ← hgs, e1 i hi]
      exact congrArg (fun u => (R.triangulation.faceMap _ u).1) (Subtype.ext (coord_point hs'))
    exact heq.of_subset_closure hcont (hg.mono (hIcc i hi))
      Ioo_subset_Icc_self (closure_Ioo (hlt i hi).ne).ge
  refine ⟨τ, β, hτ0, hτl, hlt, hI, fun i hi => ⟨hβc i hi, hball i hi⟩, hmap, ?_, ?_,
    fun i hi => ?_⟩
  · have hs : (0 : ℝ) ∈ Icc (τ 0) (τ (0 + 1)) :=
      ⟨hτ0.le, hτ0 ▸ (hlt 0 (Nat.zero_le _)).le⟩
    exact (discMap_mem_iff M.finite_toSet (hcb 0 (Nat.zero_le _) 0 hs)).1
      (by rw [hmap 0 (Nat.zero_le _) 0 hs]; exact h0)
  · have hs : (1 : ℝ) ∈ Icc (τ d) (τ (d + 1)) := ⟨hτl ▸ (hlt d le_rfl).le, hτl.ge⟩
    exact (discMap_mem_iff M.finite_toSet (hcb d le_rfl 1 hs)).1
      (by rw [hmap d le_rfl 1 hs]; exact h1)
  · have hr : τ (i + 1) ∈ Icc (τ i) (τ (i + 1)) := ⟨(hlt i hi.le).le, le_rfl⟩
    have hl : τ (i + 1) ∈ Icc (τ (i + 1)) (τ (i + 1 + 1)) := ⟨le_rfl, (hlt (i + 1) hi).le⟩
    obtain ⟨hx, hy⟩ := hside ⟨i, hi⟩
    have f1 : H i = h (⟨i, hi⟩ : Fin d).castSucc := congrArg h (Fin.ext (by simp; omega))
    have f2 : H (i + 1) = h (⟨i, hi⟩ : Fin d).succ := congrArg h (Fin.ext (by simp; omega))
    have f3 : t (⟨i, hi⟩ : Fin d).castSucc.succ = τ (i + 1) :=
      congrArg t (Fin.ext (by simp; omega))
    have f4 : t (⟨i, hi⟩ : Fin d).succ.castSucc = τ (i + 1) :=
      congrArg t (Fin.ext (by simp; omega))
    rw [f3, ← f1] at hx
    rw [f4, ← f2] at hy
    obtain ⟨u0, u1, hu⟩ := hx.point_eq (hsimp i hi.le _ hr).2
    obtain ⟨v0, v1, hv⟩ := hy.point_eq (hsimp (i + 1) hi _ hl).2
    refine ⟨_, u0, u1, hu, ?_⟩
    have heq := (hmap i hi.le _ hr).trans (hmap (i + 1) hi _ hl).symm
    change discMap _ _ (point _) = discMap _ _ (point _) at heq
    rw [hu, hv] at heq
    rcases (discMap_sideArc_eq_iff u0 u1 v0 v1).1 heq with ⟨e, -⟩ | ⟨-, -, e⟩
    · exact absurd e (c.exit_ne_entry ⟨i, hi⟩)
    · show point _ = _
      rw [hv, e]

end MarkedSurface
