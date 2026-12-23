/-
The two strands of a U-turn in the far triangle of an innermost returning piece.
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn.Free

/-!
# The strands of a U-turn

For an innermost returning piece of a curve of a curve system, the pieces before and after it
lie in the face on the other side of the edge; near the side they are the two strands of a
U-turn (`Surface.IsUTurnData`) for the trace of the curves in the triangle of that face.

## Main statements

* `Surface.IdealTriangulation.IsInnermostReturn.exists_isUTurnData`: the two strands of an
  innermost returning piece.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}
  {lam : IdealTriangulation S F E}

/-- **The two strands of an innermost returning piece.**  For suitable times `c₁` before `t j`
and `c₂` after `t (j + 1)`, less than a period apart, the pieces `y (j - 1)` on `[c₁, t j]` and
`y (j + 1)` on `[t (j + 1), c₂]` are the two strands of a U-turn near the side `b (j - 1)` of
the triangle of the face `f (j - 1)`, for the trace of the curves in this triangle. -/
theorem IsInnermostReturn.exists_isUTurnData [T2Space S] {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) {i : Fin n} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
    {y : ℤ → ℝ → Fin 3 → ℝ} {j : ℤ} (hI : lam.IsInnermostReturn γ i m t f a b y j) :
    ∃ c₁ c₂ : ℝ, t (j - 1) < c₁ ∧ c₂ < t (j + 2) ∧ c₂ < c₁ + 1 ∧
      IsUTurnData (b (j - 1)) c₁ (t j) (t (j + 1)) c₂ (y (j - 1)) (y (j + 1))
        (lam.faceTrace (f (j - 1)) (⋃ i', range (γ i'))) := by
  have hc := hI.cut
  obtain ⟨hf, ha, -, -, htlt⟩ := hc.far_eq hI.side_eq
  have h0 : t (j - 1) < t j := hc.strictMono (by omega)
  have h1 : t j < t (j + 1) := hc.strictMono (by omega)
  have h2 : t (j + 1) < t (j + 2) := hc.strictMono (by omega)
  have e1 : j - 1 + 1 = j := sub_add_cancel j 1
  have e2 : j + 1 + 1 = j + 2 := by ring
  -- the two times
  obtain ⟨ε, hε, hε0, hε2, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < t j - t (j - 1) ∧
      ε < t (j + 2) - t (j + 1) ∧ 2 * ε < t j + 1 - t (j + 1) := by
    refine ⟨min (min (t j - t (j - 1)) (t (j + 2) - t (j + 1))) (t j + 1 - t (j + 1)) / 3,
      ?_, ?_, ?_, ?_⟩
    · have : 0 < min (min (t j - t (j - 1)) (t (j + 2) - t (j + 1))) (t j + 1 - t (j + 1)) :=
        lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      linarith
    · have h3 := min_le_left (min (t j - t (j - 1)) (t (j + 2) - t (j + 1)))
        (t j + 1 - t (j + 1))
      have h4 := min_le_left (t j - t (j - 1)) (t (j + 2) - t (j + 1))
      linarith
    · have h3 := min_le_left (min (t j - t (j - 1)) (t (j + 2) - t (j + 1)))
        (t j + 1 - t (j + 1))
      have h4 := min_le_right (t j - t (j - 1)) (t (j + 2) - t (j + 1))
      linarith
    · have h3 := min_le_right (min (t j - t (j - 1)) (t (j + 2) - t (j + 1)))
        (t j + 1 - t (j + 1))
      linarith
  have hsub₁ : Icc (t j - ε) (t j) ⊆ Icc (t (j - 1)) (t (j - 1 + 1)) := by
    rw [e1]
    exact fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hsub₂ : Icc (t (j + 1)) (t (j + 1) + ε) ⊆ Icc (t (j + 1)) (t (j + 1 + 1)) := by
    rw [e2]
    exact fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hstop : y (j - 1) (t j) (b (j - 1) + 2) = 0 := by
    have := hc.stop (j - 1)
    rwa [e1] at this
  have hstart : y (j + 1) (t (j + 1)) (b (j - 1) + 2) = 0 := by
    have := hc.start (j + 1)
    rwa [ha] at this
  refine ⟨t j - ε, t (j + 1) + ε, by linarith, by linarith, by linarith, ?_⟩
  refine
    { lt_left := by linarith
      lt := h1
      lt_right := by linarith
      contDiffOn_left := (hc.contDiffOn (j - 1)).mono hsub₁
      contDiffOn_right := (hc.contDiffOn (j + 1)).mono hsub₂
      mem_left := fun s hs => (hc.lift (j - 1) s (hsub₁ hs)).1
      mem_right := fun s hs => (hc.lift (j + 1) s (hsub₂ hs)).1
      pos_left := fun s hs => hc.pos_of_mem_Ioo (j - 1) s
        ⟨by linarith [hs.1], by rw [e1]; exact hs.2⟩
      pos_right := fun s hs => hc.pos_of_mem_Ioo (j + 1) s
        ⟨hs.1, by rw [e2]; linarith [hs.2]⟩
      left_zero := hstop
      right_zero := hstart
      deriv_left := ?_
      deriv_right := ?_
      ne := ?_
      free := hI.exists_free hγ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ }
  · -- the derivative of the height at the end of the first strand
    have hd := hc.deriv_stop (j - 1)
    rw [e1] at hd
    have hset : Icc (t j - ε) (t j) =ᶠ[𝓝 (t j)] Icc (t (j - 1)) (t j) := by
      have hmem : Ioi (t j - ε) ∈ 𝓝 (t j) := Ioi_mem_nhds (by linarith)
      filter_upwards [hmem] with z hz
      exact propext ⟨fun hz' => ⟨by linarith [hz'.1], hz'.2⟩,
        fun hz' => ⟨(mem_Ioi.1 hz).le, hz'.2⟩⟩
    rwa [derivWithin_congr_set hset]
  · -- the derivative of the height at the start of the second strand
    have hd := hc.deriv_start (j + 1)
    rw [e2, ha] at hd
    have hset : Icc (t (j + 1)) (t (j + 1) + ε) =ᶠ[𝓝 (t (j + 1))]
        Icc (t (j + 1)) (t (j + 2)) := by
      have hmem : Iio (t (j + 1) + ε) ∈ 𝓝 (t (j + 1)) := Iio_mem_nhds (by linarith)
      filter_upwards [hmem] with z hz
      exact propext ⟨fun hz' => ⟨hz'.1, by linarith [hz'.2]⟩,
        fun hz' => ⟨hz'.1, (mem_Iio.1 hz).le⟩⟩
    rwa [derivWithin_congr_set hset]
  · -- the two strands are disjoint
    intro s hs s' hs' heq
    obtain ⟨hy, hys⟩ := hc.lift (j - 1) s (hsub₁ hs)
    obtain ⟨hy', hys'⟩ := hc.lift (j + 1) s' (hsub₂ hs')
    have hpt : γ i s = γ i s' := by
      rw [← hys, ← hys']
      have hsub : (⟨y (j - 1) s, hy⟩ : idealTriangle) = ⟨y (j + 1) s', hy'⟩ := Subtype.ext heq
      rw [hsub, hf]
    obtain ⟨-, k, hk⟩ := hγ.eq_imp i i s s' hpt
    have hk1 : (0 : ℝ) < k := by linarith [hs.2, hs'.1]
    have hk2 : (k : ℝ) < 1 := by linarith [hs.1, hs'.2]
    have hk3 : 0 < k := by exact_mod_cast hk1
    have hk4 : k < 1 := by exact_mod_cast hk2
    omega

end IdealTriangulation

end Surface
