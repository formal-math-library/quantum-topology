/-
The positions of the ends of strips on the boundary of a tube.
-/
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.Hairpins

/-!
# The positions of the ends of strips

The ends of the strips that sweep tunnels lie on the longitude of the tube in the page.  Their
points have positions there, in an order that depends on the ends only.

## Main results

* `RefinedNotions.OpenBookClass.exists_positions`: the positions.
-/

open Set Function Topology FarFloer.LensSpace Manifold3
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M} {b δ : ℝ}

/-- **The ends of the strips have positions** on the longitude, in one order. -/
theorem exists_positions (h : IsPageTunnels θ H T G) (hδ : 0 < δ)
    (hfeet : ∀ p : ℝ × ℝ, |p.1 - b| ≤ 2 * δ →
      rimPoint T p ∉ ⋃ i, pageTunnel H G i '' closedFeet) :
    ∃ a : Fin d × Bool → ℝ → ℝ, (∀ k, Continuous (a k)) ∧
      (∀ k x, G k.1 (x, endHeight k.2) = rimPoint T (a k x, 0)) ∧
      (∀ k, ∀ x ∈ Icc (-1 : ℝ) 1, a k x ∈ Ioo (b + 2 * δ) (b + 2 * π - 2 * δ)) ∧
      (∀ k k' x x', a k x = a k' x' → k = k' ∧ x = x') ∧
      ∀ k k', a k 0 < a k' 0 → ∀ x x', a k x < a k' x' := by
  have hend : ∀ k : Fin d × Bool, |endHeight k.2| = 1 := fun k => by
    cases hk : k.2 <;> simp [endHeight]
  have hshift : ∀ (y : ℝ) (n : ℤ), rimPoint T (y + n * (2 * π), 0) = rimPoint T (y, 0) :=
    fun y n => T.apply_add_int_mul 0 y n _
  have key : ∀ k : Fin d × Bool, ∃ a : ℝ → ℝ, Continuous a ∧ a 0 ∈ Ico b (b + 2 * π) ∧
      ∀ x, G k.1 (x, endHeight k.2) = rimPoint T (a x, 0) := fun k => by
    have h1 : Continuous fun x => G k.1 (x, endHeight k.2) := by
      have h2 : Continuous (pageTunnel H G k.1) :=
        (isOpenEmbedding_chart h.isTunnelCharts _).continuous
      refine (h2.comp (f := fun x : ℝ => WithLp.toLp 2 ![0, x, endHeight k.2]) ?_).congr fun x =>
        h.pageTunnel_flat k.1 (x, endHeight k.2)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    obtain ⟨φ, hφ, hφe⟩ := Knot.Link.exists_continuous_lift_of_range_subset
      (γ := fun t => rimPoint T (t, 0)) (continuous_rimPoint.comp (by fun_prop))
      (fun t => by simpa using hshift t 1) (fun s t e => (T.injective e).2.2) h1 (by
        rintro _ ⟨x, rfl⟩
        obtain ⟨⟨a, w⟩, ⟨-, rfl : w = -1⟩, e⟩ := (h.mem_rim_iff
          ((h.strip_mem_cutPage_iff k.1 (x, endHeight k.2)).1.2 (hend k).le)).1
            ((h.strip_mem_cutPage_iff k.1 (x, endHeight k.2)).2.2 (hend k).ge)
        exact ⟨a, by simpa [rimPoint] using e⟩)
    refine ⟨fun x => φ x + (-toIcoDiv Real.two_pi_pos b (φ 0) : ℤ) * (2 * π), by fun_prop, ?_,
      fun x => by rw [hshift, hφe]⟩
    have h2 := toIcoMod_mem_Ico Real.two_pi_pos b (φ 0)
    rw [toIcoMod, zsmul_eq_mul] at h2
    simpa [sub_eq_add_neg] using h2
  choose a hac ha0 ha using key
  have hoff : ∀ k, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ n : ℤ, ¬|a k x + n * (2 * π) - b| ≤ 2 * δ :=
    fun k x hx n hn => hfeet (a k x + n * (2 * π), 0) hn (mem_iUnion.2
      ⟨k.1, WithLp.toLp 2 ![0, x, endHeight k.2], ⟨by simpa using hend k, by
        simpa using abs_le.2 hx⟩, by
        rw [hshift, ← ha k]
        exact h.pageTunnel_flat k.1 (x, endHeight k.2)⟩)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hinj : ∀ k k' x x', a k x = a k' x' → k = k' ∧ x = x' := fun k k' x x' e => by
    have h1 := ha k x
    rw [e, ← ha k' x'] at h1
    obtain ⟨h2, h3⟩ := h.strip_eq_strip h1
    refine ⟨Prod.ext h2 ?_, congrArg Prod.fst h3⟩
    have h4 : endHeight k.2 = endHeight k'.2 := congrArg Prod.snd h3
    revert h4
    cases k.2 <;> cases k'.2 <;> norm_num [endHeight]
  refine ⟨a, hac, ha, fun k x hx => ⟨not_le.1 fun hn => ?_, not_le.1 fun hn => ?_⟩, hinj,
    fun k k' hk x x' => not_le.1 fun hn => ?_⟩
  · have h1 := hoff k 0 h0 0
    obtain ⟨y, hy, e⟩ := isPreconnected_Icc.intermediate_value₂ hx h0 (hac k).continuousOn
      continuousOn_const hn (by
        by_contra! h2
        exact h1 (abs_le.2 ⟨by simp; linarith [(ha0 k).1], by simp; linarith⟩))
    exact hoff k y hy 0 (by simp [e, abs_of_pos hδ])
  · have h1 := hoff k 0 h0 (-1)
    obtain ⟨y, hy, e⟩ := isPreconnected_Icc.intermediate_value₂ h0 hx (hac k).continuousOn
      continuousOn_const (by
        by_contra! h2
        exact h1 (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith [(ha0 k).2]⟩)) hn
    exact hoff k y hy (-1) (by
      rw [e, show b + 2 * π - 2 * δ + ((-1 : ℤ) : ℝ) * (2 * π) - b = -(2 * δ) by push_cast; ring,
        abs_neg, abs_of_pos (by positivity)])
  · obtain ⟨y, e⟩ := intermediate_value_univ₂ (a := ((0 : ℝ), (0 : ℝ))) (b := (x, x'))
      (f := fun p => a k p.1) (g := fun p => a k' p.2) ((hac k).comp continuous_fst)
      ((hac k').comp continuous_snd) hk.le hn
    exact hk.ne (congrArg (fun k => a k 0) (hinj k k' _ _ e).1)

end RefinedNotions.OpenBookClass

end
