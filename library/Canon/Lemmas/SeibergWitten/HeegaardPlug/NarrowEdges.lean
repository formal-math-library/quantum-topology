/-
Narrow discs near their edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearEdges

/-!
# Narrow discs near their edges

A holomorphic disc is read on a strip that is a little wider than the pages. Near the edges of the
pages its points are near those of the edges of the disc, at all times and for all such strips.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_narrowDisc_mem_of_lt`
-/

open FloerAnalysis HeegaardFloer Metric Set Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Near an edge** of the pages a narrow disc is near the edge of the disc. -/
theorem exists_forall_narrowDisc_mem_of_lt {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X}
    {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) {e : ℝ}
    (he : e = 0 ∨ e = 1) {V : Set X} (hx : V ∈ 𝓝 x) (hy : V ∈ 𝓝 y)
    (hV : ∀ t, V ∈ 𝓝 (stripForm u (e, t))) :
    ∃ s > 0, ∀ ε ∈ Ioo (0 : ℝ) (1 / 4), ∀ μ ∈ Ioo 0 ε, ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      |ζ.re - e| < s → narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ ∈ V := by
  obtain ⟨s, hs, h1⟩ := mem_nhdsWithin_iff.1 (eventually_forall_stripForm_mem hu
    (by obtain rfl | rfl := he <;> simp) hx hy hV)
  refine ⟨s / 2, half_pos hs, fun ε hε μ hμ ζ hζ hζs => ?_⟩
  have hl : 1 / 2 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  rw [show ζ = ⟨ζ.re, ζ.im⟩ from rfl, narrowDisc_stripForm]
  refine h1 ⟨?_, div_nonneg (by linarith [hζ.1, hμ.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hζ.2, hμ.1])⟩ _
  rw [mem_ball, Real.dist_eq]
  obtain rfl | rfl := he
  · rw [sub_zero] at hζs ⊢
    rw [abs_of_pos (by linarith [hζ.1, hε.1])] at hζs
    rw [abs_of_pos (div_pos (by linarith [hζ.1, hμ.1]) (by linarith)), div_lt_iff₀ (by linarith)]
    nlinarith [hμ.2]
  · rw [abs_sub_comm, abs_of_pos (by linarith [hζ.2, hε.1])] at hζs
    rw [abs_sub_comm, one_sub_div (by linarith), abs_of_pos (div_pos (by linarith [hζ.2, hμ.1])
      (by linarith)), div_lt_iff₀ (by linarith)]
    nlinarith [hμ.2]

end SeibergWitten.HeegaardPlug
