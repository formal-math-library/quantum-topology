/-
Chains of pieces with vertices off a family.
-/
import Canon.Lemmas.Surface.FlatCover.Parity.Approximation

/-!
# Chains of pieces

* `Surface.FlatCover.IsPieces.exists_chain`: in a connected open set two regular points off a
  family of pieces are joined by at least one piece, all vertices being off the family.
-/

open Filter Topology Set

namespace Surface.FlatCover

variable {G X ι : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {g₀ : ι → ℝ → X} {a₀ : ι → ℝ}

/-- **Chains.** In a connected open set two regular points off a family of pieces are joined by at
least one piece, each beginning off the family. -/
theorem IsPieces.exists_chain [T2Space X] (hP : D.IsPieces g₀ a₀) {W : Set X} (hW : IsOpen W)
    (hWc : IsPreconnected W) {y z : X} (hy : y ∈ W) (hz : z ∈ W)
    (hyr : ∃ e ∈ D.charts, y ∈ e.source) (hzr : ∃ e ∈ D.charts, z ∈ e.source)
    (hy₀ : y ∉ pieceSet g₀ a₀) (hz₀ : z ∉ pieceSet g₀ a₀) :
    ∃ (m : ℕ) (g : Fin (m + 1) → ℝ → X) (a : Fin (m + 1) → ℝ), D.IsPieces g a ∧
      g 0 0 = y ∧ g (Fin.last m) (a (Fin.last m)) = z ∧
      (∀ i : Fin m, g i.castSucc (a i.castSucc) = g i.succ 0) ∧ pieceSet g a ⊆ W ∧
      ∀ i, g i 0 ∉ pieceSet g₀ a₀ := by
  obtain ⟨e, he, hye⟩ := hyr
  have hjoin : ∀ {w}, w ∈ W → (∀ q, D.point q ≠ some w) → w ∉ pieceSet g₀ a₀ →
      D.StaircaseJoined g₀ a₀ W y w := fun hw hwr hw₀ =>
    hP.staircaseJoined hW hWc hy hw (point_ne_of_mem_source he hye) hwr hy₀ hw₀
  rcases eq_or_ne y z with rfl | hne
  · -- out and back
    obtain ⟨w, ⟨hwW, hw₀⟩, hwe, -, ⟨hwre, -⟩, -⟩ := exists_near_avoiding he he hye hye
      (inter_mem (hW.mem_nhds hy) (hP.isClosed_pieceSet.isOpen_compl.mem_nhds hy₀))
      (finite_singleton (e y).re) finite_empty finite_empty finite_empty
    rcases (hjoin hwW (point_ne_of_mem_source he hwe) hw₀).cases_head with rfl | ⟨c, hc, -⟩
    · exact absurd rfl hwre
    obtain ⟨h, b, hb, hseg, hh0, hh1, hhW, -, hc₀, -⟩ := hc
    have hm : ∀ r ∈ Icc 0 b, b - r ∈ Icc 0 b := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    refine ⟨1, ![h, fun r => h (b - r)], ![b, b], ⟨?_, ?_, locallyFinite_of_finite _⟩,
      by simp [hh0], by simp [hh0], fun i => ?_, iUnion_subset fun i => ?_, fun i => ?_⟩
    · intro i
      fin_cases i <;> exact hb
    · intro i
      fin_cases i
      · exact hseg
      · exact hseg.imp (fun h' => h'.comp_const_sub b hm) fun h' => h'.comp_const_sub b hm
    · fin_cases i
      simp
    · rintro _ ⟨r, hr, rfl⟩
      fin_cases i
      exacts [hhW hr, hhW (hm r hr)]
    · fin_cases i
      · simpa [hh0] using hy₀
      · simpa [hh1] using hc₀
  · obtain ⟨e', he', hze⟩ := hzr
    obtain ⟨n, k, b, v, hk, rfl, rfl, hv, hkW, hoff, -⟩ :=
      (hjoin hz (point_ne_of_mem_source he' hze) hz₀).exists_pieces
    rcases n with - | m
    · exact absurd rfl hne
    refine ⟨m, k, b, hk, ?_, ?_, fun i => ?_, iUnion_subset fun i => (hkW i).image_subset,
      fun i => (hoff i).1⟩
    · rw [(hv 0).1, Fin.castSucc_zero]
    · rw [(hv _).2, Fin.succ_last]
    · rw [(hv _).2, (hv _).1, Fin.succ_castSucc]

end Surface.FlatCover
