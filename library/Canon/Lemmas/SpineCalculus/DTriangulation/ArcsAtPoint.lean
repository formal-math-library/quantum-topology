/-
A point of a curve is an end of two of the arcs into which the curve is cut.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Arcs of a curve at a point

A set which near a point is a curve without ends, covered near the point by finitely many arcs
that start at the point and meet only at their ends, is covered by exactly two of them.

## Main results

* `SpineCalculus.card_arcs_eq_two`: there are exactly two arcs.
* `SpineCalculus.exists_circle_coordinate`: a coordinate along an embedded circle near a point.
-/

open Set Topology Filter
open scoped unitInterval

namespace SpineCalculus

variable {X ι : Type*} [TopologicalSpace X]

/-- Exactly two arcs of a curve start at a point inside it. -/
theorem card_arcs_eq_two [T2Space X] [Finite ι] {L F U : Set X} {p : X} {γ : ι → C(I, X)}
    (h0 : ∀ i, γ i 0 = p) (hinj : ∀ i, Function.Injective (γ i)) (hsub : ∀ i r, γ i r ∈ L)
    (hdisj : ∀ i j r r', r ≠ 0 → r ≠ 1 → γ i r = γ j r' → i = j)
    (hF : IsClosed F) (hpF : p ∉ F) (hcov : L ⊆ F ∪ ⋃ i, range (γ i))
    {c : C(ℝ, X)} (hc0 : c 0 = p) (hcL : ∀ s, c s ∈ L) (hU : IsOpen U) (hpU : p ∈ U)
    {θ : X → ℝ} (hθ : ContinuousOn θ (L ∩ U)) (hθc : ∀ x ∈ L ∩ U, c (θ x) = x)
    (hcθ : ∀ᶠ s in 𝓝 (0 : ℝ), θ (c s) = s) : Nat.card ι = 2 := by
  classical
  have hU' : IsOpen (U ∩ Fᶜ) := hU.inter hF.isOpen_compl
  have hdl : ∀ i, ∃ d : I, 0 < d ∧ d < 1 ∧ ∀ r ≤ d, γ i r ∈ L ∩ U := fun i => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hU'.preimage (γ i).continuous) 0
      (by simpa [h0 i] using ⟨hpU, hpF⟩)
    have hm : (0 : ℝ) < min ε 1 / 2 := half_pos (lt_min hε one_pos)
    refine ⟨⟨min ε 1 / 2, hm.le, by linarith [min_le_right ε 1]⟩, hm,
      Subtype.coe_lt_coe.1 (show min ε 1 / 2 < (1 : ℝ) by linarith [min_le_right ε 1]),
      fun r hr => ⟨hsub i r, (hb ?_).1⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg r.2.1]
    exact lt_of_le_of_lt (Subtype.coe_le_coe.2 hr) (by linarith [min_le_left ε 1])
  choose d hd0 hd1 hdU using hdl
  have hθp : θ p = 0 := by simpa [hc0] using hcθ.self_of_nhds
  have hne : ∀ i r, 0 < r → r ≤ d i → θ (γ i r) ≠ 0 := fun i r hr hrd h => hr.ne' (hinj i (by
    rw [h0 i, ← hθc _ (hdU i r hrd), h, hc0]))
  have hcont : ∀ i, ContinuousOn (fun r => θ (γ i r)) (Icc 0 (d i)) := fun i =>
    hθ.comp (γ i).continuous.continuousOn fun r hr => hdU i r hr.2
  have hkey : ∀ i s, 0 < s → s ≤ d i → (0 < θ (γ i s) ↔ 0 < θ (γ i (d i))) := fun i s hs hsd => by
    have h := intermediate_value_uIcc ((hcont i).mono (by
      rw [uIcc_of_le hsd]; exact Icc_subset_Icc hs.le le_rfl))
    by_contra hiff
    obtain ⟨r, hr, he⟩ := h (show (0 : ℝ) ∈ uIcc (θ (γ i s)) (θ (γ i (d i))) from mem_uIcc.2 (by
      rcases lt_or_gt_of_ne (hne i s hs hsd) with a | a <;>
        rcases lt_or_gt_of_ne (hne i (d i) (hd0 i) le_rfl) with b | b
      · exact absurd (iff_of_false a.le.not_gt b.le.not_gt) hiff
      · exact Or.inl ⟨a.le, b.le⟩
      · exact Or.inr ⟨b.le, a.le⟩
      · exact absurd (iff_of_true a b) hiff))
    rw [uIcc_of_le hsd] at hr
    exact hne i r (hs.trans_le hr.1) hr.2 he
  let sgn : ι → Bool := fun i => decide (0 < θ (γ i (d i)))
  have hsgn : Function.Bijective sgn := by
    refine ⟨fun i j hij => ?_, fun b => ?_⟩
    · wlog hle : |θ (γ i (d i))| ≤ |θ (γ j (d j))| generalizing i j
      · exact (this j i hij.symm (le_of_not_ge hle)).symm
      have hiff : 0 < θ (γ i (d i)) ↔ 0 < θ (γ j (d j)) := decide_eq_decide.1 hij
      have hmem : θ (γ i (d i)) ∈ uIcc (θ (γ j 0)) (θ (γ j (d j))) := by
        rw [h0 j, hθp, mem_uIcc]
        rcases lt_or_gt_of_ne (hne i (d i) (hd0 i) le_rfl) with a | a
        · have b : θ (γ j (d j)) ≤ 0 := not_lt.1 fun b => a.le.not_gt (hiff.2 b)
          rw [abs_of_neg a, abs_of_nonpos b] at hle
          exact Or.inr ⟨by linarith, a.le⟩
        · rw [abs_of_pos a, abs_of_pos (hiff.1 a)] at hle
          exact Or.inl ⟨a.le, hle⟩
      obtain ⟨r, hr, he⟩ := intermediate_value_uIcc
        ((hcont j).mono (by rw [uIcc_of_le (hd0 j).le])) hmem
      rw [uIcc_of_le (hd0 j).le] at hr
      refine hdisj i j (d i) r (hd0 i).ne' (hd1 i).ne ?_
      rw [← hθc _ (hdU i _ le_rfl), ← hθc _ (hdU j r hr.2)]
      exact congrArg c he.symm
    · let C : Set X := F ∪ ⋃ i, γ i '' Icc (d i) 1
      have hC : IsClosed C :=
        hF.union
          (isClosed_iUnion_of_finite fun i => (isCompact_Icc.image (γ i).continuous).isClosed)
      have hpC : p ∉ C := by
        rintro (h | h)
        · exact hpF h
        · obtain ⟨i, r, hr, he⟩ := mem_iUnion.1 h
          exact ((hd0 i).trans_le hr.1).ne' (hinj i (he.trans (h0 i).symm))
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), θ (c s) = s ∧ c s ∈ Cᶜ :=
        hcθ.and (c.continuous.continuousAt.preimage_mem_nhds
          (hC.isOpen_compl.mem_nhds (by simpa [hc0] using hpC)))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      let s : ℝ := if b then ε / 2 else -(ε / 2)
      have hs : dist s 0 < ε := by
        cases b <;> simp [s] <;> rw [abs_of_pos hε] <;> linarith
      obtain ⟨hθs, hsC⟩ := hball hs
      rcases hcov (hcL s) with h | h
      · exact absurd (Or.inl h) hsC
      obtain ⟨i, r, hr⟩ := mem_iUnion.1 h
      have hrd : r < d i := lt_of_not_ge fun hh =>
        hsC (Or.inr (mem_iUnion.2 ⟨i, r, ⟨hh, le_top⟩, hr⟩))
      have hr0 : 0 < r := lt_of_le_of_ne r.2.1 fun e => by
        have hr' : r = 0 := e.symm
        rw [← hr, hr', h0 i, hθp] at hθs
        cases b <;> simp [s] at hθs <;> linarith
      have hiff := hkey i r hr0 hrd.le
      rw [hr, hθs] at hiff
      refine ⟨i, ?_⟩
      cases b
      · exact decide_eq_false fun h => by
          have h' := hiff.2 h
          simp [s] at h'
          linarith
      · exact decide_eq_true (hiff.1 (by simp [s, hε]))
  rw [Nat.card_congr (Equiv.ofBijective sgn hsgn), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Near a point of an embedded circle the angle from that point is a coordinate along it. -/
theorem exists_circle_coordinate [T2Space X] {k : Circle → X} (hk : IsEmbedding k) {C : Set X}
    (hC : IsClosed C) (z : Circle) (hz : k z ∉ C) :
    ∃ (c : C(ℝ, X)) (U : Set X) (θ : X → ℝ), c 0 = k z ∧ (∀ s, c s ∈ range k) ∧ IsOpen U ∧
      k z ∈ U ∧ ContinuousOn θ ((range k ∪ C) ∩ U) ∧ (∀ x ∈ (range k ∪ C) ∩ U, c (θ x) = x) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), θ (c s) = s := by
  let V : Set Circle := {w | ((w * z⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hcl : IsClosed (k '' Vᶜ) := (hV.isClosed_compl.isCompact.image hk.continuous).isClosed
  let θ : X → ℝ := fun x => Complex.arg ((Function.invFun k x * z⁻¹ : Circle) : ℂ)
  have hθk : ∀ w, θ (k w) = Complex.arg ((w * z⁻¹ : Circle) : ℂ) := fun w => by
    simp only [θ, Function.leftInverse_invFun hk.injective w]
  refine ⟨⟨fun s => k (Circle.exp s * z), by
      exact hk.continuous.comp (Circle.exp.continuous.mul continuous_const)⟩,
    (k '' Vᶜ ∪ C)ᶜ, θ, by simp, fun s => mem_range_self _, (hcl.union hC).isOpen_compl,
    ?_, ?_, ?_, ?_⟩
  · rintro (⟨w, hw, he⟩ | h)
    · rw [hk.injective he] at hw
      exact hw (by simp only [V, mem_ofPred_eq, mul_inv_cancel, Circle.coe_one,
        Complex.one_mem_slitPlane])
    · exact hz h
  · intro x hx
    obtain ⟨w, rfl⟩ : x ∈ range k := hx.1.resolve_right fun h => hx.2 (Or.inr h)
    have hw : ((w * z⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane :=
      by_contra fun h => hx.2 (Or.inl ⟨w, h, rfl⟩)
    have hca : ContinuousWithinAt θ (range k) (k w) := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict θ (mem_range_self w)]
      have : (range k).domRestrict θ =
          (fun w : Circle => Complex.arg ((w * z⁻¹ : Circle) : ℂ)) ∘ hk.toHomeomorph.symm := by
        funext y
        obtain ⟨v, rfl⟩ := hk.toHomeomorph.surjective y
        simp only [domRestrict_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
        exact hθk v
      rw [this]
      refine ContinuousAt.comp ?_ hk.toHomeomorph.symm.continuous.continuousAt
      rw [show (⟨k w, mem_range_self w⟩ : range k) = hk.toHomeomorph w from rfl,
        Homeomorph.symm_apply_apply]
      exact (Complex.continuousAt_arg hw).comp (f := fun w : Circle => ((w * z⁻¹ : Circle) : ℂ))
        (Continuous.continuousAt (by fun_prop))
    exact (hca.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨(k '' Vᶜ ∪ C)ᶜ, (hcl.union hC).isOpen_compl, hx.2,
        fun y hy => hy.2.1.resolve_right fun h => hy.1 (Or.inr h)⟩))
  · rintro x ⟨hx, hxU⟩
    obtain ⟨w, rfl⟩ : x ∈ range k := hx.resolve_right fun h => hxU (Or.inr h)
    show k (Circle.exp (θ (k w)) * z) = k w
    rw [hθk, Circle.exp_arg, inv_mul_cancel_right]
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos] with s hs
    show θ (k (Circle.exp s * z)) = s
    rw [hθk, mul_inv_cancel_right, Circle.arg_exp hs.1 hs.2.le]

end SpineCalculus
