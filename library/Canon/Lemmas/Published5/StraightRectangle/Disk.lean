/-
A holomorphic rectangle between products of horizontal and vertical lines.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiscHomotopy
import Canon.Lemmas.Links5.WhitneyRectangle
import Canon.Lemmas.Published5.StraightRectangle.Vertices
import Canon.Lemmas.Published5.TurnedTriangle

/-!
# The straight rectangle as a holomorphic rectangle

The conformal map onto a straight rectangle, taken in each entry, is a holomorphic rectangle in
`ℂ^d` between products of horizontal and of vertical lines.

## Main definitions

* `Published5.StraightRectangle.level`, `Published5.StraightRectangle.column`: the products of
  lines.

## Main results

* `Published5.StraightRectangle.exists_mem_rectangleModuli`: the rectangle.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.TurnedTriangle (flat)

noncomputable section

namespace Published5.StraightRectangle

variable {h : ℝ}

/-- The vectors whose entries have the imaginary part `a`. -/
def level (d : ℕ) (a : ℝ) : Set (Fin d → ℂ) :=
  {w | ∀ k, (w k).im = a}

/-- The vectors whose entries have the real part `b`. -/
def column (d : ℕ) (b : ℝ) : Set (Fin d → ℂ) :=
  {w | ∀ k, (w k).re = b}

/-- A function with a limit at the end `t → -∞` has it there. -/
theorem tendsto_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E} {x : E}
    (hf : EndLimit f (fun _ => x) (-1)) : Tendsto f FloerAnalysis.GLUB.stripBot (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := hf.exists_norm_sub_le (half_pos hε)
  filter_upwards [mem_inf_of_right (mem_principal_self _),
    (tendsto_comap.mono_left inf_le_left).eventually (eventually_le_atBot (-T))] with p hp ht
  rw [dist_eq_norm]
  exact (hT p hp (by simpa using le_neg_of_le_neg ht)).trans_lt (half_lt_self hε)

/-- A function with a limit at the end `t → +∞` has it there. -/
theorem tendsto_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E} {x : E}
    (hf : EndLimit f (fun _ => x) 1) : Tendsto f FloerAnalysis.GLUB.stripTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := hf.exists_norm_sub_le (half_pos hε)
  filter_upwards [mem_inf_of_right (mem_principal_self _),
    (tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop T)] with p hp ht
  rw [dist_eq_norm]
  exact (hT p hp (by simpa using ht)).trans_lt (half_lt_self hε)

/-- **The straight rectangle.**  For every height it is a holomorphic rectangle, and its entries are
the conformal map. -/
theorem exists_mem_rectangleModuli (hh : 0 < h) (d : ℕ) : ∃ (m : ℝ × ℝ → ℂ) (A B : ℝ)
    (φ : RectangleClass (level d 0) (column d 0) (level d A) (column d B) (0 : Fin d → ℂ)
      (fun _ => A * I) (fun _ => B + A * I) fun _ => B)
    (u : C(Metric.closedBall (0 : ℂ) 1, Fin d → ℂ)), 0 < A ∧ 0 < B ∧
    (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => flat d) φ ∧
    (∀ p ∈ strip \ {(0, 0), (0, h)}, diskExtension u (stripPoint p) = fun _ => m p) ∧
    (∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p) ∧
    (∀ t : ℝ, (m (1, t)).im = 0 ∧ (t < 0 → (m (0, t)).re = 0) ∧
      (0 < t → t < h → (m (0, t)).im = A) ∧ (h < t → (m (0, t)).re = B)) ∧
    EndLimit m (fun _ => 0) (-1) ∧
    EndLimit (fun q => m (cornerPoint q + (0, 0))) (fun _ => A * I) (-1) ∧
    EndLimit (fun q => m (cornerPoint q + (0, h))) (fun _ => B + A * I) (-1) ∧
    EndLimit m (fun _ => B) 1 := by
  obtain ⟨m, A, B, hA, hB, hm, he, hx, hy, hv, hw⟩ := exists_map hh
  have hset : {q : ℝ × ℝ | q ∈ strip ∧ q ≠ 0 ∧ q ≠ (0, h)} = strip \ {(0, 0), (0, h)} := by
    ext q
    rw [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    rfl
  have hc : ContinuousOn (fun p (_ : Fin d) => m p) (strip \ {(0, 0), (0, h)}) :=
    continuousOn_pi.2 fun _ p hp => (hm p hp).continuousWithinAt.mono sdiff_subset
  have hk : ∀ k, k = 0 ∨ k = h →
      {q : ℝ × ℝ | q ∈ strip ∧ q ≠ 0 ∧ q ≠ (0, h)} ⊆ strip \ {(0, k)} := by
    rintro k (rfl | rfl) q hq
    exacts [⟨hq.1, hq.2.1⟩, ⟨hq.1, hq.2.2⟩]
  obtain ⟨u, hu, hform⟩ := FloerAnalysis.exists_rectangle_of_strip (Ta := level d 0)
    (Tb := column d 0) (Tc := level d A) (Td := column d B) (x := 0) (y := fun _ => A * I)
    (z := fun _ => B + A * I) (v := fun _ => B) hh (f := fun p (_ : Fin d) => m p) (hset ▸ hc)
    (tendsto_pi_nhds.2 fun _ => tendsto_bot hx) (tendsto_pi_nhds.2 fun _ => tendsto_top hw)
    (tendsto_pi_nhds.2 fun _ => tendsto_corner (fun _ => hy.exists_norm_sub_le) (hk 0 (Or.inl rfl)))
    (tendsto_pi_nhds.2 fun _ => tendsto_corner (fun _ => hv.exists_norm_sub_le) (hk h (Or.inr rfl)))
    (fun t _ => (he t).1) (fun t ht _ => (he t).2.1 ht)
    (fun t h1 h2 _ => (he t).2.2.1 h1 h2) (fun t ht _ => (he t).2.2.2 ht)
    ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => by simp, fun _ => by simp⟩
    ⟨fun _ => by simp, fun _ => by simp⟩ ⟨fun _ => by simp, fun _ => by simp⟩
  have hW := Links5.isWhitneyRectangle_iff.2 ⟨hh, hu⟩
  have hsf : ∀ p ∈ strip \ {(0, 0), (0, h)}, FloerAnalysis.stripForm u p = fun _ => m p :=
    fun p hp => hform p (hset ▸ hp)
  have hin : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ∈ strip \ {(0, 0), (0, h)} := fun p hp =>
    ⟨⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩, fun e => by
      rcases e with rfl | rfl <;> exact lt_irrefl _ hp.1.1⟩
  have hol : HeegaardFloer.IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (fun _ => flat d 0) u := by
    refine FloerAnalysis.isHolomorphicDisk_of_strip (fun _ _ _ a => ?_)
      (v := FloerAnalysis.stripForm u) (fun _ _ => rfl) ?_ fun p hp => ?_
    · funext k
      show I * (I * a k) = -a k
      rw [← mul_assoc, I_mul_I, neg_one_mul]
    · exact (contDiffOn_pi.2 fun _ => (contDiffOn_map hm).mono hin).congr
        (fun p hp => hsf p (hin p hp)) |>.contMDiffOn
    · have hO := (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
      have hd : HasFDerivAt (FloerAnalysis.stripForm u)
          (ContinuousLinearMap.pi fun _ => dz (-I * (slowness h (pt p))⁻¹)) p :=
        (hasFDerivAt_pi.2 fun _ => (hm p (hin p hp)).hasFDerivAt
          (Filter.mem_of_superset hO fun q hq => (hin q hq).1)).congr_of_eventuallyEq
            (Filter.eventually_of_mem hO fun q hq => hsf q (hin q hq))
      rw [mfderiv_eq_fderiv, hd.fderiv]
      funext k
      show dz (-I * (slowness h (pt p))⁻¹) (1, 0) + I * dz (-I * (slowness h (pt p))⁻¹) (0, 1) = 0
      simp only [dz_apply, pt_eq, ofReal_zero, ofReal_one]
      linear_combination (-I * (slowness h _)⁻¹) * I_sq
  exact ⟨m, A, B, Quotient.mk _ ⟨(h, u), hW⟩, u, hA, hB, ⟨hW, rfl, hol.1, hol.2⟩, fun p hp =>
    (stripForm_eq_diskExtension u p).symm.trans (hsf p hp), hm, he, hx, hy, hv, hw⟩

end Published5.StraightRectangle

end
