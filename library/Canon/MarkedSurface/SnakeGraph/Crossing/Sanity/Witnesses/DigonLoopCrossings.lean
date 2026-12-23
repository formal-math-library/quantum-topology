import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingSequence
import Canon.MarkedSurface.SnakeGraph.Crossing.Sanity.Witnesses.DigonLoop

/-!
# The crossings of a loop of the punctured digon

The punctured digon is cut by a loop and a radius into a self-folded triangle and another one. A
loop at the other marked point of the boundary crosses them. It enters and leaves the self-folded
triangle by different sides, so it crosses the radius.
-/

open Set
open scoped Manifold

noncomputable section

namespace MarkedSurface.DigonModel

open SquareModel

/-- The self-folded triangle lies inside the circle of the triangulation. -/
theorem inner_mem (x : stdSimplex ℝ (Fin 3)) :
    ((inner x).val 0 + 1 / 4) ^ 2 + (inner x).val 1 ^ 2 ≤ 9 / 16 := by
  have hs : x.1 0 + x.1 1 + x.1 2 = 1 := by simpa [Fin.sum_univ_three] using x.2.2
  have h := x.2.1
  rw [inner_sq]
  nlinarith [h 0, h 1, h 2]

/-- The first and the last triangle of a path along the loop are not self-folded. -/
theorem face_eq_one {d : ℕ} {c : CrossingPath realisation.triangulation.side d}
    (h : c.Follows eastLoop) : c.face 0 = (1 : Fin 2) ∧ c.face (Fin.last d) = (1 : Fin 2) := by
  obtain ⟨g, t, h, ⟨hg, ht, ht0, ht1, -, hf, -⟩, ⟨hC, hrep⟩, -, -, hg0, hg1⟩ := h
  have hends : g '' Icc 0 1 ∩ ↑marked = {east} := ends_eastLoop ▸ congrArg Arc.ends hrep
  have key (j : Fin (d + 1)) {s : ℝ} (hs : s ∈ Icc (t j.castSucc) (t j.succ))
      (hs' : s ∈ Icc (0 : ℝ) 1) (hM : g s ∈ marked) : c.face j = (1 : Fin 2) := by
    have he : g s = east := hends.subset ⟨⟨s, hs', rfl⟩, hM⟩
    by_contra hj
    have hj : c.face j = (0 : Fin 2) := by
      have : ∀ i : Fin 2, i ≠ 1 → i = 0 := by decide
      exact this _ hj
    have hlt := ht (Fin.castSucc_lt_succ (i := j))
    have hsub : Icc (t j.castSucc) (t j.succ) ⊆ Icc 0 1 :=
      Icc_subset_Icc (ht0 ▸ ht.monotone (Fin.zero_le _)) (ht1 ▸ ht.monotone (Fin.le_last _))
    let K : Set Disc := {y | (y.val 0 + 1 / 4) ^ 2 + y.val 1 ^ 2 ≤ 9 / 16}
    have hK : IsClosed K := by
      refine isClosed_le ?_ continuous_const
      fun_prop
    have hin : MapsTo g (Ioo (t j.castSucc) (t j.succ)) K := by
      intro u hu
      obtain ⟨hx, -, e⟩ := hf j u hu
      have e : face (c.face j) (Surface.toSimplex ⟨h j u, hx⟩) = g u := e
      rw [hj] at e
      exact e ▸ inner_mem _
    have hsK : g s ∈ K := by
      refine hK.closure_subset (hin.closure_of_continuousOn (hg.mono ?_) ?_) <;>
        rw [closure_Ioo hlt.ne]
      exacts [hsub, hs]
    norm_num [he, K, east] at hsK
  exact ⟨key 0 ⟨ht0.le, ht0 ▸ ht.monotone (Fin.zero_le _)⟩ ⟨le_rfl, zero_le_one⟩ hg0,
    key (Fin.last d) ⟨ht1 ▸ ht.monotone (Fin.le_last _), ht1.ge⟩ ⟨zero_le_one, le_rfl⟩ hg1⟩

/-- A path along the loop crosses the radius of the self-folded triangle. -/
theorem exists_label_eq_zero {d : ℕ} {c : CrossingPath realisation.triangulation.side d}
    (h : c.Follows eastLoop) :
    ∃ j, c.label j = (0 : Fin 2) ∧ c.face j.castSucc = c.face j.succ := by
  have h₀ : ∀ (f f' : Fin 2) (k l : Fin 3) (i : Fin 2), side f k = .inl i → side f' l = .inl i →
      (f, k) ≠ (f', l) → (f = 1 → f' = 0 ∧ l = 0) ∧ (f = 0 → k ≠ 0 → i = 0 ∧ f' = 0) := by
    unfold side
    decide
  obtain ⟨hf, hl⟩ := face_eq_one h
  have hd : d ≠ 0 := by
    obtain ⟨Q, rfl, hQ, -⟩ := h.exists_itinerary
    exact Itinerary.n_ne_zero_of_notMem eastLoop_notMem hQ
  obtain _ | _ | d := d
  · exact absurd rfl hd
  · obtain ⟨h₁, -⟩ := (h₀ _ _ _ _ _ (c.side_exit 0) (c.side_entry 0) (c.exit_ne_entry 0)).1 hf
    exact absurd (h₁.symm.trans hl) (by decide)
  · obtain ⟨h₁, h₂⟩ := (h₀ _ _ _ _ _ (c.side_exit 0) (c.side_entry 0) (c.exit_ne_entry 0)).1 hf
    obtain ⟨h₃, h₄⟩ := (h₀ _ _ _ _ _ (c.side_exit 1) (c.side_entry 1) (c.exit_ne_entry 1)).2 h₁
      fun e ↦ c.entry_ne_exit 0 1 rfl (h₂.trans e.symm)
    exact ⟨1, h₃, h₁.trans h₄.symm⟩

/-- A loop may have crossings. -/
theorem exists_isCrossingSequence_eastLoop :
    ∃ (d : ℕ) (c : CrossingPath realisation.triangulation.side d), c.IsCrossingSequence eastLoop :=
  exists_isCrossingSequence eastLoop_notMem

end MarkedSurface.DigonModel
