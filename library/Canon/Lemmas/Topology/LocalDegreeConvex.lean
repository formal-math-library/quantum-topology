/-
Local degree one from the values of a map on the frontier of a convex set.
-/
import Canon.Lemmas.Topology.NonvanishingHomotopy
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.Convex.Gauge

/-!
# Local degree one on convex sets

A continuous map of a compact convex set that takes an interior value only at one interior point,
and that moves the points of the frontier along segments which avoid this value, has local degree
one at this point.

## Main results

* `isOrientationPreservingAt_of_frontier`
-/

open Metric Set Topology NonvanishingHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Let `h` be continuous on the compact convex set `C`, and let it take its value at the interior
point `x` nowhere else.  If this value is an interior point of `C` that lies on no segment from a
point `y` of the frontier to `h y`, then `h` has local degree one at `x`. -/
theorem isOrientationPreservingAt_of_frontier {C : Set E} (hC : Convex ℝ C)
    (hb : Bornology.IsBounded C) (hcl : IsClosed C) {h : E → E} (hc : ContinuousOn h C) {x : E}
    (hx : x ∈ interior C) (hp : h x ∈ interior C) (hne : ∀ y ∈ C, h y = h x → y = x)
    (hf : ∀ y ∈ frontier C, h x ∉ segment ℝ y (h y)) : IsOrientationPreservingAt h x := by
  let K : Set E := (fun y => x + y) ⁻¹' C
  have hK : Convex ℝ K := hC.translate_preimage_right x
  have hK0 : K ∈ 𝓝 (0 : E) := (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
    (by simpa using mem_interior_iff_mem_nhds.1 hx)
  have hKb : Bornology.IsVonNBounded ℝ K := (NormedSpace.isVonNBounded_iff ℝ).2
    ((hb.vadd (-x)).subset fun y hy => ⟨x + y, hy, by simp⟩)
  have hγ : Continuous (gauge K) := continuous_gauge hK hK0
  have hγpos : ∀ {w : E}, w ≠ 0 → 0 < gauge K w := (gauge_pos (absorbent_nhds_zero hK0) hKb).2
  have hKcl : IsClosed K := hcl.preimage (by fun_prop)
  have hmem : ∀ {w : E}, gauge K w ≤ 1 → x + w ∈ C := fun {w} hw =>
    hKcl.closure_subset ((gauge_le_one_iff_mem_closure hK hK0).1 hw)
  have hfr : ∀ {w : E}, gauge K w = 1 → x + w ∈ frontier C := fun {w} hw => by
    have h1 := (gauge_eq_one_iff_mem_frontier hK hK0).1 hw
    exact ((Homeomorph.addLeft x).preimage_frontier C).symm.subset h1
  obtain ⟨ε, hε, hεC⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hγle : ∀ y ∈ ball x ε, gauge K (y - x) ≤ 1 := fun y hy =>
    gauge_le_one_of_mem (show x + (y - x) ∈ C by simpa using hεC hy)
  let S : Set E := ball x ε \ {x}
  have hS : ∀ y ∈ S, 0 < gauge K (y - x) := fun y hy => hγpos (sub_ne_zero.2 hy.2)
  -- the point of the frontier behind `y`
  let z : E → E := fun y => x + (gauge K (y - x))⁻¹ • (y - x)
  have hγy : Continuous fun y => gauge K (y - x) := hγ.comp (continuous_id.sub continuous_const)
  have hz : ContinuousOn z S := fun y hy =>
    (continuousWithinAt_const.add ((hγy.continuousWithinAt.inv₀ (hS y hy).ne').smul
      (continuous_id.sub continuous_const).continuousWithinAt))
  have hzf : ∀ y ∈ S, z y ∈ frontier C := fun y hy => hfr (by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 (hS y hy).le), smul_eq_mul, inv_mul_cancel₀ (hS y hy).ne'])
  have hfrC : frontier C ⊆ C := hcl.frontier_subset
  have hnint : ∀ {y}, y ∈ frontier C → y ∉ interior C := fun h h' => h.2 h'
  have hhz : ContinuousOn (fun y => h (z y)) S := hc.comp hz fun y hy => hfrC (hzf y hy)
  refine ⟨hc.continuousAt (mem_interior_iff_mem_nhds.1 hx), ε, hε, ?_⟩
  -- along the rays
  obtain ⟨φ₀, φ₁, hφ₀, hφ₁, h₁⟩ := exists_homotopic (S := S) (f₀ := fun y => h y - h x)
    (f₁ := fun y => h (z y) - h x)
    (fun t y => h (x + ((1 - t) + t * (gauge K (y - x))⁻¹) • (y - x)) - h x) (by
      refine ContinuousOn.sub (hc.comp (fun p hp => ?_) fun p hp => hmem ?_) continuousOn_const
      · have h1 : ContinuousWithinAt (fun p : ℝ × E => (gauge K (p.2 - x))⁻¹)
            (Icc (0 : ℝ) 1 ×ˢ S) p := ((hγy.comp continuous_snd).continuousWithinAt.inv₀
          (hS _ hp.2).ne')
        exact continuousWithinAt_const.add (((continuousWithinAt_const.sub
          continuousWithinAt_fst).add (continuousWithinAt_fst.mul h1)).smul
            (continuousWithinAt_snd.sub continuousWithinAt_const))
      · have h2 := hS _ hp.2
        have h3 := hγle _ hp.2.1
        rw [gauge_smul_of_nonneg (add_nonneg (sub_nonneg.2 hp.1.2)
          (mul_nonneg hp.1.1 (inv_nonneg.2 h2.le))), smul_eq_mul, add_mul, mul_assoc,
          inv_mul_cancel₀ h2.ne']
        nlinarith [hp.1.1, hp.1.2])
    (fun y _ => by simp) (fun y _ => by simp [z]) (fun t ht y hy h0 => by
      have h2 := hS y hy
      have h3 := hγle y hy.1
      have h4 : 0 < (1 - t) + t * (gauge K (y - x))⁻¹ := by
        have := (one_le_inv₀ h2).2 h3
        nlinarith [ht.1, ht.2]
      have h5 := hne _ (hmem (by
        rw [gauge_smul_of_nonneg h4.le, smul_eq_mul, add_mul, mul_assoc, inv_mul_cancel₀ h2.ne']
        nlinarith [ht.1, ht.2])) (sub_eq_zero.1 h0)
      exact (smul_ne_zero h4.ne' (sub_ne_zero.2 hy.2)) (by simpa using h5))
  -- straight on the frontier
  obtain ⟨φ₁', φ₂, hφ₁', hφ₂, h₂⟩ := exists_homotopic_of_segment (S := S)
    (f₀ := fun y => h (z y) - h x) (f₁ := fun y => z y - h x) (hhz.sub continuousOn_const)
    (hz.sub continuousOn_const) fun t ht y hy h0 => hf _ (hzf y hy)
      ⟨t, 1 - t, ht.1, sub_nonneg.2 ht.2, by ring, by
        rw [← sub_eq_zero, ← h0]
        module⟩
  -- the value moves to the point
  obtain ⟨φ₂', φ₃, hφ₂', hφ₃, h₃⟩ := exists_homotopic_of_segment (S := S)
    (f₀ := fun y => z y - h x) (f₁ := fun y => z y - x) (hz.sub continuousOn_const)
    (hz.sub continuousOn_const) fun t ht y hy h0 => hnint (hzf y hy) (by
      have h1 : z y = (1 - t) • h x + t • x := by
        rw [← sub_eq_zero, ← h0]
        module
      rw [h1]
      exact hC.interior hp hx (sub_nonneg.2 ht.2) ht.1 (by ring))
  -- back along the rays
  obtain ⟨φ₃', φ₄, hφ₃', hφ₄, h₄⟩ := exists_homotopic_of_segment (S := S)
    (f₀ := fun y => z y - x) (f₁ := fun y => y - x) (hz.sub continuousOn_const)
    (continuousOn_id.sub continuousOn_const) fun t ht y hy h0 => by
      have h1 : ((1 - t) * (gauge K (y - x))⁻¹ + t) • (y - x) = 0 := by
        rw [← h0]
        simp only [z, add_sub_cancel_left]
        module
      have h2 := (one_le_inv₀ (hS y hy)).2 (hγle y hy.1)
      refine smul_ne_zero (ne_of_gt ?_) (sub_ne_zero.2 hy.2) h1
      nlinarith [ht.1, ht.2]
  obtain rfl : φ₁ = φ₁' := ContinuousMap.ext fun y => Subtype.ext ((hφ₁ y).trans (hφ₁' y).symm)
  obtain rfl : φ₂ = φ₂' := ContinuousMap.ext fun y => Subtype.ext ((hφ₂ y).trans (hφ₂' y).symm)
  obtain rfl : φ₃ = φ₃' := ContinuousMap.ext fun y => Subtype.ext ((hφ₃ y).trans (hφ₃' y).symm)
  exact ⟨φ₀, φ₄, hφ₀, hφ₄, h₁.trans (h₂.trans (h₃.trans h₄))⟩
