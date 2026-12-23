/-
The flow across a regular band of a function on a closed manifold.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Topology.IsotopyClasses
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Regular bands

A smooth function on a compact manifold without boundary which has no critical point with value
in `[a, b]` has a flow that raises it at unit speed between these values. The flow at time
`b - a` is isotopic to the identity and carries the sublevel, level and superlevel sets at `a`
to those at `b`. Critical points are fixed by the flow.

## Main results

* `Manifold.exists_flow_of_regular_band`: the flow.
* `Manifold.exists_isotopicThrough_of_regular_band`: the levels of a band are ambient isotopic.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- **The flow across a regular band.** It is smooth, defined for all times, never lowers the
function as time goes on and raises it at unit speed between the values `a` and `b`; it fixes
the critical points. -/
theorem exists_flow_of_regular_band {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ}
    (hab : a ≤ b)
    (hreg : ∀ x, f x ∈ Icc a b → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ Θ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ x, Monotone fun t => f (Θ t x)) ∧
      (∀ x r, f x ∈ Icc a b → f x + r ∈ Icc a b → f (Θ r x) = f x + r) ∧
      ∀ x, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = 0 → ∀ t, Θ t x = x := by
  -- the values near the band are regular
  obtain ⟨δ, hδ, hband⟩ : ∃ δ > 0, ∀ x, f x ∈ Icc (a - δ) (b + δ) →
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    set C : Set M := {x | mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = 0} with hC
    have hCc : IsClosed C := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      obtain ⟨U, hU, Z, -, hZ⟩ := exists_local_field_mfderiv_eq_one hf hx
      refine Filter.mem_of_superset hU fun y hy h0 => ?_
      have h1 := hZ y hy
      rw [show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y = 0 from h0] at h1
      exact (one_ne_zero : (1 : ℝ) ≠ 0) h1.symm
    have hI : IsClosed (f '' C) := (hCc.isCompact.image hf.continuous).isClosed
    have hd : Disjoint (Icc a b) (f '' C) :=
      disjoint_left.2 fun t ht ⟨x, hx, hxt⟩ => hreg x (hxt ▸ ht) hx
    obtain ⟨δ, hδ, hdd⟩ := hd.exists_thickenings isCompact_Icc hI
    refine ⟨δ / 2, by positivity, fun x hx h0 => disjoint_left.1 hdd ?_
      (Metric.self_subset_thickening hδ _ ⟨x, h0, rfl⟩)⟩
    rw [Metric.mem_thickening_iff]
    rcases le_or_gt (f x) a with h | h
    · exact ⟨a, ⟨le_rfl, hab⟩, by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hx.1]⟩
    rcases le_or_gt b (f x) with h' | h'
    · exact ⟨b, ⟨hab, le_rfl⟩, by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hx.2]⟩
    · exact ⟨f x, ⟨h.le, h'.le⟩, by simpa using hδ⟩
  -- a field of unit speed on the band
  let t : (x : M) → Set (TangentSpace (𝓡 n) x) := fun x =>
    {v | f x ∈ Icc (a - δ) (b + δ) → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v = (1 : ℝ)}
  have ht : ∀ x, Convex ℝ (t x) := fun x v₁ h₁ v₂ h₂ c₁ c₂ _ _ hc hx => by
    rw [map_add, map_smul, map_smul, h₁ hx, h₂ hx]
    show c₁ * 1 + c₂ * 1 = 1
    rw [mul_one, mul_one, hc]
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace (𝓡 n) x,
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
        (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 n) M)) U ∧ ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases h : f x₀ ∈ Icc (a - δ) (b + δ)
    · obtain ⟨U, hU, Z, hZ, hZ1⟩ := exists_local_field_mfderiv_eq_one hf (hband x₀ h)
      exact ⟨U, hU, Z, hZ, fun y hy _ => hZ1 y hy⟩
    · exact ⟨f ⁻¹' (Icc (a - δ) (b + δ))ᶜ,
        (isClosed_Icc.isOpen_compl.preimage hf.continuous).mem_nhds h, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) (M := M))).contMDiffOn,
        fun y hy h' => absurd h' hy⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n)
    (TangentSpace (𝓡 n)) (n := ⊤) t ht hloc
  -- cut off outside the band
  set χ : ℝ → ℝ := fun u =>
    Real.smoothTransition ((u - (a - δ)) / δ) * Real.smoothTransition ((b + δ - u) / δ) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
  have hχ0 : ∀ u, 0 ≤ χ u := fun u =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ1 : ∀ u, χ u ≤ 1 := fun u =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hχin : ∀ u ∈ Icc a b, χ u = 1 := fun u hu => by
    simp only [hχ, Real.smoothTransition.one_of_one_le
      (show 1 ≤ (u - (a - δ)) / δ by rw [le_div_iff₀ hδ]; linarith [hu.1]),
      Real.smoothTransition.one_of_one_le
      (show 1 ≤ (b + δ - u) / δ by rw [le_div_iff₀ hδ]; linarith [hu.2]), mul_one]
  have hχout : ∀ u, u ∉ Icc (a - δ) (b + δ) → χ u = 0 := fun u hu => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · simp only [hχ, Real.smoothTransition.zero_of_nonpos
        (show (u - (a - δ)) / δ ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
        zero_mul]
    · simp only [hχ, Real.smoothTransition.zero_of_nonpos
        (show (b + δ - u) / δ ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
        mul_zero]
  set Y : (x : M) → TangentSpace (𝓡 n) x := fun x => χ (f x) • X x with hY
  have hYs : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) :=
    ContMDiff.smul_section (hχs.contMDiff.comp hf) X.contMDiff
  obtain ⟨Θ, hΘs, hΘ0, hΘc, hΘadd, hfix, -, -⟩ := exists_contMDiff_flow hYs
    (isClosed_Icc.preimage hf.continuous).isCompact
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => by
      simp only [hY]
      rw [hχout (f x) hx, zero_smul]
  have hu : ∀ x t, HasDerivAt (fun t => f (Θ t x)) (χ (f (Θ t x))) t := fun x t => by
    have h1 := hasDerivAt_comp_of_hasMFDerivAt (f := f)
      ((hf _).mdifferentiableAt (by simp)) (hΘc x t)
    have e : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (Θ t x) (Y (Θ t x)) = χ (f (Θ t x)) := by
      simp only [hY]
      rw [map_smul]
      by_cases h : f (Θ t x) ∈ Icc (a - δ) (b + δ)
      · rw [hX (Θ t x) h]
        show χ (f (Θ t x)) * (1 : ℝ) = χ (f (Θ t x))
        exact mul_one _
      · rw [hχout _ h]
        exact zero_smul ℝ _
    rw [e] at h1
    exact h1
  refine ⟨Θ, hΘs, hΘ0, hΘadd, fun x => monotone_of_deriv_nonneg
    (fun t => (hu x t).differentiableAt) fun t => ?_, fun x r hx hr => ?_,
    fun x hx t => hfix t x fun hb => hband x hb hx⟩
  · rw [(hu x t).deriv]
    exact hχ0 _
  · have h2 := eq_add_of_hasDerivAt_comp (hu x) hχ0 hχ1 hχin (r := r)
      (by rw [hΘ0]; exact hx) (by rw [hΘ0]; exact hr)
    rwa [hΘ0] at h2

/-- **The levels of a regular band are ambient isotopic**, with their two sides, by a
diffeomorphism that fixes the critical points. -/
theorem exists_isotopicThrough_of_regular_band {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ x, f x ∈ Icc a b → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, Homeomorph.IsotopicThrough ⊤ Φ.toHomeomorph 1 ∧
      (∀ x, f (Φ x) = b ↔ f x = a) ∧ (∀ x, f (Φ x) ≤ b ↔ f x ≤ a) ∧
      ∀ x, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = 0 → Φ x = x := by
  obtain ⟨Θ, hs, h0, hadd, hmono, hlev, hfix⟩ := exists_flow_of_regular_band hf hab hreg
  have hΘ : ∀ r, ContMDiff (𝓡 n) (𝓡 n) ∞ (Θ r) := fun r =>
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : ∀ r x, Θ (-r) (Θ r x) = x := fun r x => by rw [← hadd, neg_add_cancel, h0]
  let Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M :=
    { toFun := Θ (b - a)
      invFun := Θ (-(b - a))
      left_inv := hinv _
      right_inv := fun x => by simpa using hinv (-(b - a)) x
      contMDiff_toFun := hΘ _
      contMDiff_invFun := hΘ _ }
  have hat : ∀ x, f x = a → f (Θ (b - a) x) = b := fun x hx => by
    rw [hlev x (b - a) (by rw [hx]; exact ⟨le_rfl, hab⟩)
      (by rw [hx]; exact ⟨by linarith, by linarith⟩), hx]
    ring
  have hlt : ∀ x, f x < a → f (Θ (b - a) x) < b := by
    intro x hx
    by_contra! h
    obtain ⟨t, ht, htb⟩ : ∃ t ∈ Icc 0 (b - a), f (Θ t x) = a :=
      intermediate_value_Icc (sub_nonneg.2 hab)
        (hf.continuous.comp (hs.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
        (show a ∈ Icc (f (Θ 0 x)) (f (Θ (b - a) x)) by rw [h0]; exact ⟨hx.le, hab.trans h⟩)
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht.1 fun e => ?_
      rw [← e, h0] at htb
      exact hx.ne htb
    have h1 : f (Θ ((b - a) - t) (Θ t x)) = a + ((b - a) - t) := by
      rw [hlev _ _ (by rw [htb]; exact ⟨le_rfl, hab⟩)
        (by rw [htb]; exact ⟨by linarith [ht.2], by linarith⟩), htb]
    rw [← hadd, sub_add_cancel] at h1
    linarith
  have hgt : ∀ x, a < f x → b < f (Θ (b - a) x) := by
    intro x hx
    by_contra! h
    have hu : f x ≤ f (Θ (b - a) x) := by
      have := hmono x (sub_nonneg.2 hab)
      simpa [h0] using this
    -- flow back from the image
    obtain ⟨t, ht, htb⟩ : ∃ t ∈ Icc 0 (b - a), f (Θ t x) = f (Θ (b - a) x) :=
      ⟨b - a, ⟨sub_nonneg.2 hab, le_rfl⟩, rfl⟩
    have h1 := hlev (Θ (b - a) x) (-(f x - a) - (f (Θ (b - a) x) - f x))
      ⟨by linarith, h⟩ ⟨by linarith, by linarith⟩
    have hmono' := hmono (Θ (b - a) x) (show -(b - a) ≤
      -(f x - a) - (f (Θ (b - a) x) - f x) by linarith)
    simp only [hinv] at hmono'
    linarith
  refine ⟨Φ, Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => Θ ((1 - (p.1 : ℝ)) * (b - a)) p.2,
    hs.continuous.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).prodMk continuous_snd)⟩, fun x => ?_, fun x => ?_, fun s => ?_⟩,
    fun x => ⟨fun h => ?_, hat x⟩, fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x hx => hfix x hx _⟩
  · show Θ _ x = Θ (b - a) x
    simp
  · show Θ _ x = x
    simp [h0]
  · refine ⟨⟨⟨Θ ((1 - (s : ℝ)) * (b - a)), Θ (-((1 - (s : ℝ)) * (b - a))), hinv _, fun x => ?_⟩,
      (hΘ _).continuous, (hΘ _).continuous⟩, Subgroup.mem_top _, fun x => rfl⟩
    simpa using hinv (-((1 - (s : ℝ)) * (b - a))) x
  · change f (Θ (b - a) x) = b at h
    rcases lt_trichotomy (f x) a with h' | h' | h'
    · exact absurd h (hlt x h').ne
    · exact h'
    · exact absurd h (hgt x h').ne'
  · change f (Θ (b - a) x) ≤ b at h
    exact not_lt.1 fun h' => (hgt x h').not_ge h
  · show f (Θ (b - a) x) ≤ b
    rcases h.lt_or_eq with h' | h'
    · exact (hlt x h').le
    · exact (hat x h').le

end Manifold
