/-
The local sign along a family of injective maps of the plane.
-/
import Canon.Lemmas.Knot.PlanarPart
import Canon.Lemmas.Topology.PlanarSign

/-!
# The local sign along a family of injective maps

* `Complex.isOrientationPreservingAt_of_family`: along a continuous family of maps that are
  injective on a disc, preserving orientation at the centre persists.
* `Complex.localSign_eq_of_family`: the local sign at the centre is constant.
* `Complex.localSign_eq_of_mem_ball`: the same for times in a ball of the unit interval.
-/

open Metric Filter Topology Set ComplexConjugate

noncomputable section

namespace Complex

variable {H : ℝ × ℂ → ℂ} {p : ℂ} {R : ℝ}

/-- Preserving orientation at the centre of a disc persists along a continuous family of maps
that are injective on the disc. -/
theorem isOrientationPreservingAt_of_family (hR : 0 < R)
    (hc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ ball p R))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun z => H (t, z)) (ball p R))
    (h : IsOrientationPreservingAt (fun z => H (0, z)) p) :
    IsOrientationPreservingAt (fun z => H (1, z)) p := by
  obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, hhom⟩ := h
  obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hhom₀⟩ := IsOrientationPreservingAt.exists_homotopic_of_le
    (g := fun z => H (0, z)) hφ hψ hhom (min_le_left ε R)
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun z => H (t, z)) (ball p R) := fun t ht =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨ht, hz⟩
  have hne : ∀ t : unitInterval, ∀ y : {y : ℂ // y ∈ ball p (min ε R) \ {p}},
      H ((t : ℝ), y) - H ((t : ℝ), p) ≠ 0 := fun t y h0 =>
    y.2.2 (hi t t.2 (ball_subset_ball (min_le_right ε R) y.2.1) (mem_ball_self hR)
      (sub_eq_zero.1 h0))
  have hmem : ∀ y : {y : ℂ // y ∈ ball p (min ε R) \ {p}}, (y : ℂ) ∈ ball p R := fun y =>
    ball_subset_ball (min_le_right ε R) y.2.1
  have hC : Continuous fun q : unitInterval × {y : ℂ // y ∈ ball p (min ε R) \ {p}} =>
      H ((q.1 : ℝ), q.2) - H ((q.1 : ℝ), p) :=
    (hc.comp_continuous (by fun_prop) fun q => ⟨q.1.2, hmem q.2⟩).sub
      (hc.comp_continuous (by fun_prop) fun q => ⟨q.1.2, mem_ball_self hR⟩)
  let φ₁ : C({y : ℂ // y ∈ ball p (min ε R) \ {p}}, {z : ℂ // z ≠ 0}) :=
    ⟨fun y => ⟨H (1, y) - H (1, p), by simpa using hne 1 y⟩,
      Continuous.subtype_mk
        (((hsl 1 (right_mem_Icc.2 zero_le_one)).comp_continuous continuous_subtype_val hmem).sub
          continuous_const) fun y => by simpa using hne 1 y⟩
  have hfam : φ₀.Homotopic φ₁ := ⟨
    { toFun := fun q => ⟨H ((q.1 : ℝ), q.2) - H ((q.1 : ℝ), p), hne q.1 q.2⟩
      continuous_toFun := hC.subtype_mk _
      map_zero_left := fun y => Subtype.ext (by simp [hφ₀])
      map_one_left := fun y => Subtype.ext (by simp [φ₁]) }⟩
  exact ⟨(hsl 1 (right_mem_Icc.2 zero_le_one)).continuousAt (ball_mem_nhds p hR), min ε R,
    lt_min hε hR, φ₁, ψ₀, fun y => rfl, hψ₀, hfam.symm.trans hhom₀⟩

/-- The local sign at the centre of a disc is constant along a continuous family of maps that are
injective on the disc. -/
theorem localSign_eq_of_family (hR : 0 < R)
    (hc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ ball p R))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun z => H (t, z)) (ball p R)) :
    localSign (fun z => H (1, z)) p = localSign (fun z => H (0, z)) p := by
  by_cases h : IsOrientationPreservingAt (fun z => H (0, z)) p
  · rw [localSign, localSign, if_pos h, if_pos (isOrientationPreservingAt_of_family hR hc hi h)]
  · have h0 := (isOrientationPreservingAt_or_conj (g := fun z => H (0, z)) isOpen_ball
      (hc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz =>
        ⟨left_mem_Icc.2 zero_le_one, hz⟩) (hi 0 (left_mem_Icc.2 zero_le_one))
      (mem_ball_self hR)).resolve_left h
    have h1 := isOrientationPreservingAt_of_family (H := fun q => conj (H q)) hR
      (continuous_conj.comp_continuousOn hc)
      (fun t ht a ha b hb hab => hi t ht ha hb ((starRingEnd ℂ).injective hab)) h0
    rw [localSign, localSign, if_neg h,
      if_neg fun h2 => not_isOrientationPreservingAt_conj h2 h1]

/-- The local sign at the centre of a disc is the same for all times in a ball of the unit
interval on which the family is injective on the disc. -/
theorem localSign_eq_of_mem_ball {K : unitInterval → ℂ → ℂ} {t₀ s : unitInterval} {δ : ℝ}
    (hR : 0 < R) (hs : s ∈ ball t₀ δ)
    (hc : ContinuousOn (fun q : unitInterval × ℂ => K q.1 q.2) (ball t₀ δ ×ˢ ball p R))
    (hi : ∀ t ∈ ball t₀ δ, InjOn (K t) (ball p R)) :
    localSign (K s) p = localSign (K t₀) p := by
  let τ : ℝ → unitInterval := fun r =>
    projIcc 0 1 zero_le_one ((t₀ : ℝ) + r * ((s : ℝ) - t₀))
  have hτ : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hτmem : ∀ r ∈ Icc (0 : ℝ) 1, τ r ∈ ball t₀ δ := fun r hr => by
    have hI : (t₀ : ℝ) + r * ((s : ℝ) - t₀) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [t₀.2.1, t₀.2.2, s.2.1, s.2.2, hr.1, hr.2]
    rw [mem_ball, Subtype.dist_eq, show ((τ r : unitInterval) : ℝ) =
        (t₀ : ℝ) + r * ((s : ℝ) - t₀) by
      simp only [τ, projIcc_of_mem zero_le_one hI], Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_nonneg hr.1]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hr.2) ?_
    rwa [← Real.dist_eq, ← Subtype.dist_eq]
  have h := localSign_eq_of_family (H := fun q => K (τ q.1) q.2) hR
    (hc.comp ((hτ.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => ⟨hτmem _ hq.1, hq.2⟩) fun r hr => hi _ (hτmem r hr)
  have e1 : τ 1 = s := by simp [τ]
  have e0 : τ 0 = t₀ := by simp [τ]
  simpa only [e0, e1] using h

end Complex
