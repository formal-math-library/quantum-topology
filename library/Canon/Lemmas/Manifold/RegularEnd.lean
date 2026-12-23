/-
The flow along the regular end of a manifold.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Regular ends

Let the superlevel sets of a smooth function on a manifold be compact and let it have no critical
point below some level.  Then a flow, defined for all times, raises the function at unit speed
below a lower level.

## Main results

* `Manifold.exists_flow_of_regular_end`: the flow.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A space is a countable union of compact sets if the superlevel sets of some function are
compact. -/
theorem sigmaCompactSpace_of_superlevel {M : Type*} [TopologicalSpace M] {f : M → ℝ}
    (hc : ∀ c, IsCompact {x | c ≤ f x}) : SigmaCompactSpace M :=
  ⟨⟨fun k : ℕ => {x | -(k : ℝ) ≤ f x}, fun _ => hc _, eq_univ_of_forall fun x => by
    obtain ⟨k, hk⟩ := exists_nat_ge (-f x)
    exact mem_iUnion.2 ⟨k, show -(k : ℝ) ≤ f x by linarith⟩⟩⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- **The flow along a regular end.**  It is smooth, defined for all times, and raises the function
at unit speed below the level `a`. -/
theorem exists_flow_of_regular_end {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hc : ∀ c, IsCompact {x | c ≤ f x}) {a b : ℝ} (hab : a < b)
    (hreg : ∀ x, f x ≤ b → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ Θ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      ∀ x r, f x ≤ a → f x + r ≤ a → f (Θ r x) = f x + r := by
  have := sigmaCompactSpace_of_superlevel hc
  -- a field of unit speed on the end
  let t : (x : M) → Set (TangentSpace (𝓡 n) x) := fun x =>
    {v | f x ≤ b → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v = (1 : ℝ)}
  have ht : ∀ x, Convex ℝ (t x) := fun x v₁ h₁ v₂ h₂ c₁ c₂ _ _ hc hx => by
    rw [map_add, map_smul, map_smul, h₁ hx, h₂ hx]
    show c₁ * 1 + c₂ * 1 = 1
    rw [mul_one, mul_one, hc]
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace (𝓡 n) x,
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
        (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 n) M)) U ∧ ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases h : f x₀ ≤ b
    · obtain ⟨U, hU, Z, hZ, hZ1⟩ := exists_local_field_mfderiv_eq_one hf (hreg x₀ h)
      exact ⟨U, hU, Z, hZ, fun y hy _ => hZ1 y hy⟩
    · exact ⟨{x | b < f x}, (isOpen_lt continuous_const hf.continuous).mem_nhds (not_le.1 h),
        fun _ => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) (M := M))).contMDiffOn,
        fun y hy h' => absurd h' (not_le.2 hy)⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n)
    (TangentSpace (𝓡 n)) (n := ⊤) t ht hloc
  -- cut off above the end and far down
  let χ : ℕ → ℝ → ℝ := fun k u =>
    Real.smoothTransition ((b - u) / (b - a)) * Real.smoothTransition (u + k + 1)
  have hχs : ∀ k, ContDiff ℝ ∞ (χ k) := fun k =>
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const))
  have hχ0 : ∀ k u, 0 ≤ χ k u := fun k u =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ1 : ∀ k u, χ k u ≤ 1 := fun k u =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hχe : ∀ (k : ℕ) (u : ℝ), -(k : ℝ) ≤ u → χ k u = Real.smoothTransition ((b - u) / (b - a)) :=
    fun k u hu => by
      simp only [χ, Real.smoothTransition.one_of_one_le (show 1 ≤ u + k + 1 by linarith), mul_one]
  have hχin : ∀ k : ℕ, ∀ u ∈ Icc (-(k : ℝ)) a, χ k u = 1 := fun k u hu => by
    rw [hχe k u hu.1, Real.smoothTransition.one_of_one_le]
    rw [le_div_iff₀ (sub_pos.2 hab)]
    linarith [hu.2]
  have hχb : ∀ k u, b ≤ u → χ k u = 0 := fun k u hu => by
    simp only [χ, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu) (sub_pos.2 hab).le), zero_mul]
  let Y : ℕ → (x : M) → TangentSpace (𝓡 n) x := fun k x => χ k (f x) • X x
  have hflow := fun k : ℕ => exists_contMDiff_flow (v := Y k)
    (ContMDiff.smul_section ((hχs k).contMDiff.comp hf) X.contMDiff) (hc (-(k : ℝ) - 1))
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => by
      have hx' : f x < -(k : ℝ) - 1 := not_le.1 hx
      simp only [Y, χ, Real.smoothTransition.zero_of_nonpos (show f x + k + 1 ≤ 0 by linarith),
        mul_zero, zero_smul]
  choose Θ hΘs hΘ0 hΘc hΘadd _ _ huniq using hflow
  -- the levels along the flow lines
  have hu : ∀ k x t, HasDerivAt (fun t => f (Θ k t x)) (χ k (f (Θ k t x))) t := fun k x t => by
    have h1 := hasDerivAt_comp_of_hasMFDerivAt (f := f)
      ((hf _).mdifferentiableAt (by simp)) (hΘc k x t)
    have e : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (Θ k t x) (Y k (Θ k t x)) = χ k (f (Θ k t x)) := by
      simp only [Y]
      rw [map_smul]
      by_cases h : f (Θ k t x) ≤ b
      · rw [hX (Θ k t x) h]
        show χ k (f (Θ k t x)) * (1 : ℝ) = χ k (f (Θ k t x))
        exact mul_one _
      · rw [hχb k _ (not_le.1 h).le]
        exact zero_smul ℝ _
    rw [e] at h1
    exact h1
  have hlip : ∀ k x t, |f (Θ k t x) - f x| ≤ |t| := fun k x t => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (s := univ) (x := 0)
      (y := t) (fun s _ => (hu k x s).hasDerivWithinAt)
      (fun s _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 _ _)]; exact hχ1 _ _) convex_univ
      (mem_univ _) (mem_univ _)
    simpa [hΘ0] using h
  -- the flows agree
  have hagree : ∀ (k m : ℕ) x t, |f x| + |t| + 1 ≤ k → |f x| + |t| + 1 ≤ m →
      Θ k t x = Θ m t x := fun k m x t hk hm => by
    have h0 : (0 : ℝ) < |t| + 1 := by positivity
    have h := huniq m (fun s => Θ k s x) (-(|t| + 1)) (|t| + 1) ⟨by linarith, h0⟩
      (fun s hs => ?_) t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    · rw [h, hΘ0]
    · have h1 : |s| < |t| + 1 := abs_lt.2 hs
      have h2 : -(|f x| + |t| + 1) ≤ f (Θ k s x) := by
        linarith [(abs_le.1 (hlip k x s)).1, neg_abs_le (f x)]
      have h3 := (hΘc k x s).hasMFDerivWithinAt (s := Ioo (-(|t| + 1)) (|t| + 1))
      rwa [show Y k (Θ k s x) = Y m (Θ k s x) by
        simp only [Y, hχe k _ (show -(k : ℝ) ≤ f (Θ k s x) by linarith),
          hχe m _ (show -(m : ℝ) ≤ f (Θ k s x) by linarith)]] at h3
  let Ψ : ℝ → M → M := fun t x => Θ ⌈|f x| + |t| + 1⌉₊ t x
  have hΨ : ∀ (k : ℕ) x t, |f x| + |t| + 1 ≤ k → Ψ t x = Θ k t x := fun k x t hk =>
    hagree _ k x t (Nat.le_ceil _) hk
  refine ⟨Ψ, fun p => ?_, fun x => hΘ0 _ x, fun s t x => ?_, fun x r hx hr => ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (|f p.2| + |p.1| + 1)
    have ho : IsOpen {q : ℝ × M | |f q.2| + |q.1| + 1 < k} :=
      isOpen_lt (((continuous_abs.comp (hf.continuous.comp continuous_snd)).add
        (continuous_abs.comp continuous_fst)).add continuous_const) continuous_const
    exact ((hΘs k) p).congr_of_eventuallyEq
      (eventually_of_mem (ho.mem_nhds hk) fun q hq => hΨ k q.2 q.1 (le_of_lt hq))
  · obtain ⟨k, hk⟩ := exists_nat_ge (|f x| + |t| + |s| + 1)
    have h1 := hΨ k x t (by linarith [abs_nonneg s])
    have h2 : |f (Θ k t x)| ≤ |f x| + |t| := by
      have := abs_add_le (f (Θ k t x) - f x) (f x)
      rw [sub_add_cancel] at this
      linarith [hlip k x t]
    rw [h1, hΨ k _ s (by linarith), hΨ k x (s + t) (by linarith [abs_add_le s t]), hΘadd]
  · obtain ⟨k, hk⟩ := exists_nat_ge (|f x| + |r| + 1)
    rw [hΨ k x r hk]
    have h := eq_add_of_hasDerivAt_comp (hu k x) (hχ0 k) (hχ1 k) (hχin k) (r := r)
      (by rw [hΘ0]; exact ⟨by linarith [neg_abs_le (f x), abs_nonneg r], hx⟩)
      (by rw [hΘ0]; exact ⟨by linarith [neg_abs_le (f x), neg_abs_le r], hr⟩)
    rwa [hΘ0] at h

end Manifold

end
