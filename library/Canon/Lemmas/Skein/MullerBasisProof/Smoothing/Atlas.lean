/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.LeftInverseWithin
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A smooth parameter of a topological curve with local smooth parameters

Let `γ` be a continuous curve in a manifold on an interval `J`, which near every parameter has a
chart: a smooth function `Φ` of the manifold which increases strictly along the curve, together
with a smooth map `c` of the line which inverts `Φ` on the curve.  A sum of smooth steps in the
charts is then a strictly increasing change of parameter after which the curve is smooth and
regular, and which is smooth after composition with every map `u` for which `γ ∘ u` is smooth.

## Main definitions

* `Skein.MullerSmoothing.IsParamChart I γ A B Φ c`: a chart of the curve over `[A, B]`.
* `Skein.MullerSmoothing.IsSmoothInCharts I γ J F`: a function of the parameter is smooth in the
  charts.

## Main statements

* `Skein.MullerSmoothing.exists_coordinate_Icc`: the parameter of an arc.
* `Skein.MullerSmoothing.exists_coordinate_periodic`: the parameter of a closed curve.
-/

open Set Filter Function SmoothReparam
open scoped Topology ContDiff Manifold

noncomputable section

namespace Skein.MullerSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A chart of the curve `γ` over the parameters of `[A, B]`: the function `Φ` is smooth at the
points of the curve and increases strictly along it, and the smooth map `c` inverts it there. -/
structure IsParamChart (γ : ℝ → S) (A B : ℝ) (Φ : S → ℝ) (c : ℝ → S) : Prop where
  /-- The interval is not a point. -/
  lt : A < B
  /-- The curve is continuous on the interval. -/
  continuousOn : ContinuousOn γ (Icc A B)
  /-- The function is smooth at the points of the curve. -/
  contMDiffAt : ∀ θ ∈ Icc A B, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Φ (γ θ)
  /-- The inverse is smooth on the values. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c (Icc (Φ (γ A)) (Φ (γ B)))
  /-- The function increases along the curve. -/
  strictMonoOn : StrictMonoOn (fun θ => Φ (γ θ)) (Icc A B)
  /-- The map inverts the function on the curve. -/
  apply_eq : ∀ θ ∈ Icc A B, c (Φ (γ θ)) = γ θ

variable {I} {γ : ℝ → S} {A B : ℝ} {Φ : S → ℝ} {c : ℝ → S}

/-- A small interval in `[A, B]` around one of its points. -/
theorem exists_Icc_mem_nhdsWithin {A B θ : ℝ} {s : Set ℝ} (hAB : A < B) (hθ : θ ∈ Icc A B)
    (hs : s ∈ 𝓝[Icc A B] θ) :
    ∃ a b, a < b ∧ θ ∈ Icc a b ∧ Icc a b ⊆ Icc A B ∧ Icc a b ⊆ s ∧
      Icc a b ∈ 𝓝[Icc A B] θ := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hs
  refine ⟨max A (θ - ε / 2), min B (θ + ε / 2), ?_,
    ⟨max_le hθ.1 (by linarith), le_min hθ.2 (by linarith)⟩,
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _), fun x hx => hεs ⟨?_,
      (le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩, ?_⟩
  · rcases le_total A (θ - ε / 2) with h | h <;> rcases le_total B (θ + ε / 2) with h' | h' <;>
      simp [h, h'] <;> linarith [hθ.1, hθ.2]
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right A (θ - ε / 2)).trans hx.1,
      hx.2.trans (min_le_right B (θ + ε / 2))]
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (show θ - ε / 2 < θ by linarith)
        (show θ < θ + ε / 2 by linarith))] with x hx hx'
    exact ⟨max_le hx.1 hx'.1, le_min hx.2 hx'.2⟩

/-- A smooth step rises inside its interval. -/
theorem deriv_step_pos {α β x : ℝ} (h1 : α < x) (h2 : x < β) : 0 < deriv (step α β) x := by
  have hβα : 0 < β - α := by linarith
  have hS : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((x - α) / (β - α))) ((x - α) / (β - α)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h : HasDerivAt (step α β)
      (deriv Real.smoothTransition ((x - α) / (β - α)) * (1 / (β - α))) x :=
    hS.comp x (((hasDerivAt_id x).sub_const α).div_const (β - α))
  rw [h.deriv]
  exact mul_pos (Real.deriv_smoothTransition_pos (div_pos (by linarith) hβα)
    ((div_lt_one hβα).2 (by linarith))) (one_div_pos.2 hβα)

/-- A continuous injective function on a compact set has a continuous inverse on the image. -/
theorem continuousOn_invFunOn_of_isCompact {f : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hinj : InjOn f K) : ContinuousOn (invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn
    (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hy⟩
    refine ⟨?_, hy⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx]
    exact hxt

namespace IsParamChart

/-- The function along the curve is continuous. -/
theorem continuousOn_comp (h : IsParamChart I γ A B Φ c) :
    ContinuousOn (fun θ => Φ (γ θ)) (Icc A B) := fun θ hθ =>
  (h.contMDiffAt θ hθ).continuousAt.comp_continuousWithinAt (h.continuousOn θ hθ)

/-- The image of an interval in the chart is the interval of the values at its ends. -/
theorem image_Icc (h : IsParamChart I γ A B Φ c) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc A B) :
    (fun θ => Φ (γ θ)) '' Icc a b = Icc (Φ (γ a)) (Φ (γ b)) :=
  Subset.antisymm
    (image_subset_iff.2 fun _ hθ => ⟨(h.strictMonoOn.mono hsub).monotoneOn ⟨le_rfl, hab⟩ hθ hθ.1,
      (h.strictMonoOn.mono hsub).monotoneOn hθ ⟨hab, le_rfl⟩ hθ.2⟩)
    (intermediate_value_Icc hab (h.continuousOn_comp.mono hsub))

/-- The value at the left end of a subinterval is smaller than that at the right end. -/
theorem apply_lt (h : IsParamChart I γ A B Φ c) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc A B) : Φ (γ a) < Φ (γ b) :=
  h.strictMonoOn (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab

/-- The change between two charts is smooth. -/
theorem contDiffOn_change {A' B' : ℝ} {Φ' : S → ℝ} {c' : ℝ → S} (h : IsParamChart I γ A B Φ c)
    (h' : IsParamChart I γ A' B' Φ' c') {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc A B)
    (hsub' : Icc a b ⊆ Icc A' B') :
    ContDiffOn ℝ ∞ (fun r => Φ' (c r)) (Icc (Φ (γ a)) (Φ (γ b))) := by
  intro r hr
  obtain ⟨θ, hθ, rfl⟩ := (h.image_Icc hab hsub).symm.subset hr
  have hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ c (Icc (Φ (γ a)) (Φ (γ b))) (Φ (γ θ)) := by
    have hAB : A ≤ B := h.lt.le
    refine (h.contMDiffOn.mono (Icc_subset_Icc ?_ ?_)) _ hr
    · exact h.strictMonoOn.monotoneOn ⟨le_rfl, hAB⟩ (hsub ⟨le_rfl, hab⟩) (hsub ⟨le_rfl, hab⟩).1
    · exact h.strictMonoOn.monotoneOn (hsub ⟨hab, le_rfl⟩) ⟨hAB, le_rfl⟩ (hsub ⟨hab, le_rfl⟩).2
  have hΦ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Φ' (c (Φ (γ θ))) := by
    rw [h.apply_eq θ (hsub hθ)]
    exact h'.contMDiffAt θ (hsub' hθ)
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 (hΦ.comp_contMDiffWithinAt _ hc)

/-- The change between two charts has positive derivative. -/
theorem derivWithin_change_pos {A' B' : ℝ} {Φ' : S → ℝ} {c' : ℝ → S}
    (h : IsParamChart I γ A B Φ c) (h' : IsParamChart I γ A' B' Φ' c') {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc A B) (hsub' : Icc a b ⊆ Icc A' B') {θ : ℝ} (hθ : θ ∈ Icc a b) :
    0 < derivWithin (fun r => Φ' (c r)) (Icc (Φ (γ a)) (Φ (γ b))) (Φ (γ θ)) := by
  set s := Icc (Φ (γ a)) (Φ (γ b)) with hs
  set s' := Icc (Φ' (γ a)) (Φ' (γ b)) with hs'
  have hu : UniqueDiffWithinAt ℝ s (Φ (γ θ)) :=
    uniqueDiffOn_Icc (h.apply_lt hab hsub) _ ((h.image_Icc hab.le hsub).subset ⟨θ, hθ, rfl⟩)
  have hval : ∀ x ∈ Icc a b, Φ' (c (Φ (γ x))) = Φ' (γ x) := fun x hx => by
    rw [h.apply_eq x (hsub hx)]
  have hmaps : MapsTo (fun r => Φ' (c r)) s s' := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := (h.image_Icc hab.le hsub).symm.subset hr
    show Φ' (c (Φ (γ x))) ∈ s'
    rw [hval x hx]
    exact (h'.image_Icc hab.le hsub').subset ⟨x, hx, rfl⟩
  have hmem : Φ (γ θ) ∈ s := (h.image_Icc hab.le hsub).subset ⟨θ, hθ, rfl⟩
  have hd : DifferentiableWithinAt ℝ (fun r => Φ' (c r)) s (Φ (γ θ)) :=
    ((h.contDiffOn_change h' hab.le hsub hsub').differentiableOn (by simp)) _ hmem
  have hd' : DifferentiableWithinAt ℝ (fun r => Φ (c' r)) s' (Φ' (c (Φ (γ θ)))) :=
    ((h'.contDiffOn_change h hab.le hsub' hsub).differentiableOn (by simp)) _ (hmaps hmem)
  have hcomp := (hd'.hasDerivWithinAt.comp (Φ (γ θ)) hd.hasDerivWithinAt hmaps).congr
    (f₁ := fun r => r) (fun r hr => by
      obtain ⟨x, hx, rfl⟩ := (h.image_Icc hab.le hsub).symm.subset hr
      show Φ (γ x) = Φ (c' (Φ' (c (Φ (γ x)))))
      rw [hval x hx, h'.apply_eq x (hsub' hx)]) (by
      show Φ (γ θ) = Φ (c' (Φ' (c (Φ (γ θ)))))
      rw [hval θ hθ, h'.apply_eq θ (hsub' hθ)])
  have h1 := (hcomp.derivWithin hu).symm.trans (derivWithin_id _ _ hu)
  refine lt_of_le_of_ne (MonotoneOn.derivWithin_nonneg fun r hr r' hr' hrr' => ?_) fun e => ?_
  · obtain ⟨x, hx, rfl⟩ := (h.image_Icc hab.le hsub).symm.subset hr
    obtain ⟨x', hx', rfl⟩ := (h.image_Icc hab.le hsub).symm.subset hr'
    show Φ' (c (Φ (γ x))) ≤ Φ' (c (Φ (γ x')))
    rw [hval x hx, hval x' hx']
    exact h'.strictMonoOn.monotoneOn (hsub' hx) (hsub' hx')
      ((h.strictMonoOn.le_iff_le (hsub hx) (hsub hx')).1 hrr')
  · rw [← e, mul_zero] at h1
    exact zero_ne_one h1

/-- A chart moved by a period of the curve. -/
theorem add_int (h : IsParamChart I γ A B Φ c) (hγ : Periodic γ 1) (k : ℤ) :
    IsParamChart I γ (A + k) (B + k) Φ c := by
  have hk : ∀ θ, γ (θ - k) = γ θ := fun θ => by
    have := hγ.sub_int_mul_eq (x := θ) k
    simpa using this
  have hmem : ∀ θ ∈ Icc (A + (k : ℝ)) (B + k), θ - (k : ℝ) ∈ Icc A B := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨by linarith [h.lt], ?_, fun θ hθ => hk θ ▸ h.contMDiffAt _ (hmem θ hθ), ?_,
    fun θ hθ θ' hθ' hlt => ?_, fun θ hθ => ?_⟩
  · exact (h.continuousOn.comp (continuous_id.sub continuous_const).continuousOn hmem).congr
      fun θ _ => (hk θ).symm
  · have e : ∀ x : ℝ, Φ (γ (x + k)) = Φ (γ x) := fun x => by
      rw [← hk (x + k), add_sub_cancel_right]
    rw [e A, e B]
    exact h.contMDiffOn
  · show Φ (γ θ) < Φ (γ θ')
    rw [← hk θ, ← hk θ']
    exact h.strictMonoOn (hmem θ hθ) (hmem θ' hθ') (by linarith)
  · rw [← hk θ]
    exact h.apply_eq _ (hmem θ hθ)

end IsParamChart

variable (I) in
/-- The function `F` of the parameter is *smooth in the charts*: near every parameter of a chart
it is a smooth function of the value of the chart. -/
def IsSmoothInCharts (γ : ℝ → S) (J : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ A B Φ c, IsParamChart I γ A B Φ c → Icc A B ⊆ J → ∀ θ ∈ Icc A B,
    ∃ a b, a < b ∧ θ ∈ Icc a b ∧ Icc a b ⊆ Icc A B ∧ Icc a b ∈ 𝓝[Icc A B] θ ∧
      ∃ P : ℝ → ℝ, ContDiffOn ℝ ∞ P (Icc (Φ (γ a)) (Φ (γ b))) ∧
        ∀ x ∈ Icc a b, F x = P (Φ (γ x))

variable {J : Set ℝ} {F : ℝ → ℝ}

/-- A function is smooth in the charts if near every parameter it is a smooth function of some
chart. -/
theorem isSmoothInCharts_of_local
    (h : ∀ θ ∈ J, (∃ v, ∀ᶠ x in 𝓝[J] θ, F x = v) ∨
      ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ∈ 𝓝[J] θ ∧
        ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ∀ᶠ x in 𝓝[J] θ, F x = P (Φ (γ x))) :
    IsSmoothInCharts I γ J F := by
  intro A B Φ c hC hJ θ hθ
  rcases h θ (hJ hθ) with ⟨v, hv⟩ | ⟨A', B', Φ', c', hC', hN, P, hP, hF⟩
  · obtain ⟨a, b, hab, ha, hsub, hs, hnhds⟩ :=
      exists_Icc_mem_nhdsWithin hC.lt hθ (nhdsWithin_mono θ hJ hv)
    exact ⟨a, b, hab, ha, hsub, hnhds, fun _ => v, contDiffOn_const, fun x hx => hs hx⟩
  · obtain ⟨a, b, hab, ha, hsub, hs, hnhds⟩ :=
      exists_Icc_mem_nhdsWithin hC.lt hθ (nhdsWithin_mono θ hJ (inter_mem hN hF))
    refine ⟨a, b, hab, ha, hsub, hnhds, fun r => P (Φ' (c r)),
      hP.comp_contDiffOn (hC.contDiffOn_change hC' hab.le hsub fun x hx => (hs hx).1),
      fun x hx => ?_⟩
    show F x = P (Φ' (c (Φ (γ x))))
    rw [hC.apply_eq x (hsub hx)]
    exact (hs hx).2

/-- A finite sum of functions smooth in the charts is smooth in the charts. -/
theorem IsSmoothInCharts.sum {ι : Type*} {G : ι → ℝ → ℝ} (s : Finset ι)
    (hG : ∀ i ∈ s, IsSmoothInCharts I γ J (G i)) :
    IsSmoothInCharts I γ J fun x => ∑ i ∈ s, G i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro A B Φ c hC _ θ hθ
    exact ⟨A, B, hC.lt, hθ, Subset.rfl, self_mem_nhdsWithin, fun _ => 0, contDiffOn_const,
      fun x _ => Finset.sum_empty⟩
  | insert i s hi IH =>
    intro A B Φ c hC hJ θ hθ
    obtain ⟨a, b, hab, ha, hsub, hn, P, hP, hPF⟩ :=
      hG i (Finset.mem_insert_self i s) A B Φ c hC hJ θ hθ
    obtain ⟨a', b', hab', ha', hsub', hn', P', hP', hPF'⟩ :=
      IH (fun j hj => hG j (Finset.mem_insert_of_mem hj)) A B Φ c hC hJ θ hθ
    obtain ⟨a₀, b₀, hab₀, ha₀, hsub₀, hs, hn₀⟩ :=
      exists_Icc_mem_nhdsWithin hC.lt hθ (inter_mem hn hn')
    have hr : ∀ {p q : ℝ}, p < q → Icc p q ⊆ Icc A B → Icc a₀ b₀ ⊆ Icc p q →
        Icc (Φ (γ a₀)) (Φ (γ b₀)) ⊆ Icc (Φ (γ p)) (Φ (γ q)) := fun hpq hpqs h0 => by
      rw [← hC.image_Icc hab₀.le hsub₀, ← hC.image_Icc hpq.le hpqs]
      exact image_mono h0
    refine ⟨a₀, b₀, hab₀, ha₀, hsub₀, hn₀, fun r => P r + P' r,
      (hP.mono (hr hab hsub fun x hx => (hs hx).1)).add
        (hP'.mono (hr hab' hsub' fun x hx => (hs hx).2)), fun x hx => ?_⟩
    show (∑ j ∈ insert i s, G j x) = P (Φ (γ x)) + P' (Φ (γ x))
    rw [Finset.sum_insert hi, hPF x (hs hx).1, ← hPF' x (hs hx).2]

/-- Affine changes of a function smooth in the charts are smooth in the charts. -/
theorem IsSmoothInCharts.sub_div (hF : IsSmoothInCharts I γ J F) (v w : ℝ) :
    IsSmoothInCharts I γ J fun x => (F x - v) / w := by
  intro A B Φ c hC hJ θ hθ
  obtain ⟨a, b, hab, ha, hsub, hn, P, hP, hPF⟩ := hF A B Φ c hC hJ θ hθ
  exact ⟨a, b, hab, ha, hsub, hn, fun r => (P r - v) / w,
    (hP.sub contDiffOn_const).div_const w,
    fun x hx => congrArg (fun y => (y - v) / w) (hPF x hx)⟩

/-! ### The steps -/

/-- The step of a chart from the value `la` to the value `lb`, continued by constants. -/
def chartStep (γ : ℝ → S) (A B : ℝ) (Φ : S → ℝ) (la lb x : ℝ) : ℝ :=
  if x < A then 0 else if x ≤ B then step la lb (Φ (γ x)) else 1

variable {la lb : ℝ}

omit [TopologicalSpace S] in
/-- The step of a chart takes its values in `[0, 1]`. -/
theorem chartStep_mem_Icc (x : ℝ) : chartStep γ A B Φ la lb x ∈ Icc (0 : ℝ) 1 := by
  unfold chartStep
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨step_nonneg _ _ _, step_le_one _ _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

omit [TopologicalSpace S] in
/-- On the chart the step is the smooth step of the value. -/
theorem chartStep_of_mem {x : ℝ} (hx : x ∈ Icc A B) :
    chartStep γ A B Φ la lb x = step la lb (Φ (γ x)) := by
  simp [chartStep, not_lt.2 hx.1, hx.2]

/-- The step of a chart is monotone. -/
theorem monotone_chartStep (h : IsParamChart I γ A B Φ c) (hl : la < lb) :
    Monotone (chartStep γ A B Φ la lb) := by
  intro x y hxy
  by_cases hx : x < A
  · rw [show chartStep γ A B Φ la lb x = 0 by simp [chartStep, hx]]
    exact (chartStep_mem_Icc y).1
  by_cases hy : B < y
  · rw [show chartStep γ A B Φ la lb y = 1 by
      simp [chartStep, not_lt.2 (h.lt.le.trans hy.le), not_le.2 hy]]
    exact (chartStep_mem_Icc x).2
  rw [not_lt] at hx hy
  rw [chartStep_of_mem ⟨hx, hxy.trans hy⟩, chartStep_of_mem ⟨hx.trans hxy, hy⟩]
  exact monotone_step hl (h.strictMonoOn.monotoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy)

/-- The step of a chart is a smooth function of the chart near the parameters inside its
interval, and constant near the others. -/
theorem chartStep_local (h : IsParamChart I γ A B Φ c) (hl : la < lb)
    (hA : Φ (γ A) < la ∨ ∀ x ∈ J, A ≤ x) (hB : lb < Φ (γ B) ∨ ∀ x ∈ J, x ≤ B) {θ : ℝ}
    (hθ : θ ∈ J) :
    (∃ v, ∀ᶠ x in 𝓝[J] θ, chartStep γ A B Φ la lb x = v) ∨
      (Icc A B ∈ 𝓝[J] θ ∧
        ∀ᶠ x in 𝓝[J] θ, chartStep γ A B Φ la lb x = step la lb (Φ (γ x))) := by
  have hA0 : θ ≤ A → (Φ (γ A) < la ∨ θ < A) →
      ∀ᶠ x in 𝓝[J] θ, chartStep γ A B Φ la lb x = 0 := by
    intro hle hcase
    rcases hle.eq_or_lt with rfl | hlt
    · have hcase' : Φ (γ θ) < la := hcase.resolve_right (lt_irrefl θ)
      have h1 : ∀ᶠ x in 𝓝[Icc θ B] θ, Φ (γ x) < la :=
        (h.continuousOn_comp θ ⟨le_rfl, h.lt.le⟩).eventually (gt_mem_nhds hcase')
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1, gt_mem_nhds h.lt] with x hx1 hxB _
      rcases lt_or_ge x θ with hx | hx
      · simp [chartStep, hx]
      · rw [chartStep_of_mem ⟨hx, hxB.le⟩, step_of_le hl (hx1 ⟨hx, hxB.le⟩).le]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with x hx
      simp [chartStep, hx]
  have hB1 : B ≤ θ → (lb < Φ (γ B) ∨ B < θ) →
      ∀ᶠ x in 𝓝[J] θ, chartStep γ A B Φ la lb x = 1 := by
    intro hle hcase
    rcases hle.eq_or_lt with rfl | hlt
    · have hcase' : lb < Φ (γ B) := hcase.resolve_right (lt_irrefl B)
      have h1 : ∀ᶠ x in 𝓝[Icc A B] B, lb < Φ (γ x) :=
        (h.continuousOn_comp B ⟨h.lt.le, le_rfl⟩).eventually (lt_mem_nhds hcase')
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1, lt_mem_nhds h.lt] with x hx1 hxA _
      rcases lt_or_ge B x with hx | hx
      · simp [chartStep, not_lt.2 hxA.le, not_le.2 hx]
      · rw [chartStep_of_mem ⟨hxA.le, hx⟩, step_of_ge hl (hx1 ⟨hxA.le, hx⟩).le]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlt)] with x hx
      simp [chartStep, not_lt.2 (h.lt.le.trans hx.le), not_le.2 hx]
  by_cases hL : θ ≤ A ∧ (Φ (γ A) < la ∨ θ < A)
  · exact Or.inl ⟨0, hA0 hL.1 hL.2⟩
  by_cases hR : B ≤ θ ∧ (lb < Φ (γ B) ∨ B < θ)
  · exact Or.inl ⟨1, hB1 hR.1 hR.2⟩
  have e1 : ∀ᶠ x in 𝓝[J] θ, A ≤ x := by
    rcases lt_or_ge A θ with hh | hh
    · exact mem_nhdsWithin_of_mem_nhds
          (mem_of_superset (lt_mem_nhds hh) fun x (hx : A < x) => hx.le)
    · rcases hA with hA | hA
      · exact absurd ⟨hh, Or.inl hA⟩ hL
      · filter_upwards [self_mem_nhdsWithin] with x hx using hA x hx
  have e2 : ∀ᶠ x in 𝓝[J] θ, x ≤ B := by
    rcases lt_or_ge θ B with hh | hh
    · exact mem_nhdsWithin_of_mem_nhds
          (mem_of_superset (gt_mem_nhds hh) fun x (hx : x < B) => hx.le)
    · rcases hB with hB | hB
      · exact absurd ⟨hh, Or.inl hB⟩ hR
      · filter_upwards [self_mem_nhdsWithin] with x hx using hB x hx
  refine Or.inr ⟨e1.and e2, ?_⟩
  filter_upwards [e1, e2] with x hx1 hx2 using chartStep_of_mem ⟨hx1, hx2⟩

/-- The step of a chart is smooth in the charts. -/
theorem isSmoothInCharts_chartStep (h : IsParamChart I γ A B Φ c) (hl : la < lb)
    (hA : Φ (γ A) < la ∨ ∀ x ∈ J, A ≤ x) (hB : lb < Φ (γ B) ∨ ∀ x ∈ J, x ≤ B) :
    IsSmoothInCharts I γ J (chartStep γ A B Φ la lb) :=
  isSmoothInCharts_of_local fun _ hθ => (chartStep_local h hl hA hB hθ).imp_right fun h' =>
    ⟨A, B, Φ, c, h, h'.1, step la lb, contDiff_step _ _, h'.2⟩

/-- The step of a chart repeated with period `1`, raised by `1` over every period. -/
def chartStair (γ : ℝ → S) (A B : ℝ) (Φ : S → ℝ) (la lb x : ℝ) : ℝ :=
  (⌊x - A⌋ : ℝ) + chartStep γ A B Φ la lb (x - ⌊x - A⌋)

omit [TopologicalSpace S] in
/-- The repeated step is raised by `1` over a period. -/
theorem chartStair_add_one (x : ℝ) :
    chartStair γ A B Φ la lb (x + 1) = chartStair γ A B Φ la lb x + 1 := by
  unfold chartStair
  rw [show x + 1 - A = x - A + 1 by ring, Int.floor_add_one]
  push_cast
  rw [show x + 1 - (⌊x - A⌋ + 1 : ℝ) = x - ⌊x - A⌋ by ring]
  ring

/-- The repeated step is monotone. -/
theorem monotone_chartStair (h : IsParamChart I γ A B Φ c) (hl : la < lb) :
    Monotone (chartStair γ A B Φ la lb) := by
  intro x y hxy
  rcases (Int.floor_le_floor (show x - A ≤ y - A by linarith)).eq_or_lt with e | e
  · unfold chartStair
    rw [e]
    exact add_le_add le_rfl (monotone_chartStep h hl (by linarith))
  · have h1 : (⌊x - A⌋ : ℝ) + 1 ≤ ⌊y - A⌋ := by exact_mod_cast e
    unfold chartStair
    linarith [(chartStep_mem_Icc (γ := γ) (A := A) (B := B) (Φ := Φ) (la := la) (lb := lb)
      (x - ⌊x - A⌋)).2, (chartStep_mem_Icc (γ := γ) (A := A) (B := B) (Φ := Φ) (la := la)
      (lb := lb) (y - ⌊y - A⌋)).1]

omit [TopologicalSpace S] in
/-- Near the window of a translate the repeated step is the translated step. -/
theorem chartStair_eq_of_mem {k : ℤ} {x : ℝ} (hx : x ∈ Ico (A + k) (A + k + 1)) :
    chartStair γ A B Φ la lb x = k + chartStep γ A B Φ la lb (x - k) := by
  have hf : ⌊x - A⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp [chartStair, hf]

/-- Around every parameter there is a translate of the window near which the repeated step is
the translated step, raised by a constant. -/
theorem chartStair_local (h : IsParamChart I γ A B Φ c) (hwidth : B < A + 1) (θ : ℝ) :
    ∃ k : ℤ, θ ∈ Ico (A + k) (A + k + 1) ∧
      ∀ᶠ x in 𝓝 θ, chartStair γ A B Φ la lb x = k + chartStep γ A B Φ la lb (x - k) := by
  refine ⟨⌊θ - A⌋, ⟨by linarith [Int.floor_le (θ - A)],
    by linarith [Int.lt_floor_add_one (θ - A)]⟩, ?_⟩
  set k := ⌊θ - A⌋ with hk
  have hθ1 : A + k ≤ θ := by linarith [Int.floor_le (θ - A)]
  have hθ2 : θ < A + k + 1 := by linarith [Int.lt_floor_add_one (θ - A)]
  rcases hθ1.eq_or_lt with e | e
  · filter_upwards [Ioo_mem_nhds (show B + k - 1 < θ by linarith) hθ2] with x hx
    rcases le_or_gt (A + k) x with h1 | h1
    · exact chartStair_eq_of_mem ⟨h1, hx.2⟩
    · rw [chartStair_eq_of_mem (k := k - 1) (show x ∈ Ico (A + ((k - 1 : ℤ) : ℝ))
        (A + ((k - 1 : ℤ) : ℝ) + 1) by push_cast; exact ⟨by linarith [hx.1, h.lt], by linarith⟩)]
      push_cast
      rw [show chartStep γ A B Φ la lb (x - k) = 0 by simp [chartStep, show x - k < A by linarith],
        show chartStep γ A B Φ la lb (x - ((k : ℝ) - 1)) = 1 by
          simp [chartStep, show ¬ x - ((k : ℝ) - 1) < A by linarith [hx.1, h.lt],
            show ¬ x - ((k : ℝ) - 1) ≤ B by linarith [hx.1]]]
      ring
  · filter_upwards [Ioo_mem_nhds e hθ2] with x hx
    exact chartStair_eq_of_mem ⟨hx.1.le, hx.2⟩

/-- The repeated step is smooth in the charts. -/
theorem isSmoothInCharts_chartStair (h : IsParamChart I γ A B Φ c) (hγ : Periodic γ 1)
    (hl : la < lb) (hwidth : B < A + 1) (hA : Φ (γ A) < la) (hB : lb < Φ (γ B)) :
    IsSmoothInCharts I γ univ (chartStair γ A B Φ la lb) := by
  refine isSmoothInCharts_of_local fun θ _ => ?_
  simp only [nhdsWithin_univ]
  obtain ⟨k, -, hk⟩ := chartStair_local h hwidth θ
  have ht : Tendsto (fun x : ℝ => x - k) (𝓝 θ) (𝓝 (θ - k)) :=
    (continuous_id.sub continuous_const).tendsto θ
  rcases chartStep_local (J := univ) h hl (Or.inl hA) (Or.inl hB) (mem_univ (θ - k)) with
    ⟨v, hv⟩ | ⟨hN, hv⟩
  · rw [nhdsWithin_univ] at hv
    refine Or.inl ⟨k + v, ?_⟩
    filter_upwards [hk, ht.eventually hv] with x hx hx'
    rw [hx, hx']
  · rw [nhdsWithin_univ] at hN hv
    refine Or.inr ⟨A + k, B + k, Φ, c, h.add_int hγ k, ?_, fun r => k + step la lb r,
      contDiff_const.add (contDiff_step _ _), ?_⟩
    · filter_upwards [ht.eventually hN] with x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · filter_upwards [hk, ht.eventually hv] with x hx hx'
      rw [hx, hx']
      congr 3
      have := hγ.sub_int_mul_eq (x := x) k
      simpa using this

/-! ### The coordinate -/

/-- A sum of monotone functions smooth in the charts is strictly increasing with positive
derivative in every chart, if near every parameter one of them is a step rising there. -/
theorem exists_coordinate_of_steps {ι : Type*} [Fintype ι] {G : ι → ℝ → ℝ}
    (hJ : J.OrdConnected) (hmono : ∀ i, MonotoneOn (G i) J)
    (hsm : ∀ i, IsSmoothInCharts I γ J (G i))
    (hpos : ∀ θ ∈ J, ∃ i, ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ⊆ J ∧
      Icc A B ∈ 𝓝[J] θ ∧ ∃ la lb v, la < Φ (γ θ) ∧ Φ (γ θ) < lb ∧
        ∀ᶠ x in 𝓝[J] θ, G i x = v + step la lb (Φ (γ x))) :
    StrictMonoOn (fun x => ∑ i, G i x) J ∧ ∀ A B Φ c, IsParamChart I γ A B Φ c → Icc A B ⊆ J →
      ∀ a b (P : ℝ → ℝ), a < b → Icc a b ⊆ Icc A B →
        ContDiffOn ℝ ∞ P (Icc (Φ (γ a)) (Φ (γ b))) →
        (∀ x ∈ Icc a b, (∑ i, G i x) = P (Φ (γ x))) →
        ∀ θ ∈ Icc a b, 0 < derivWithin P (Icc (Φ (γ a)) (Φ (γ b))) (Φ (γ θ)) := by
  classical
  have key : ∀ A B Φ c, IsParamChart I γ A B Φ c → Icc A B ⊆ J →
      ∀ a b (P : ℝ → ℝ), a < b → Icc a b ⊆ Icc A B →
        ContDiffOn ℝ ∞ P (Icc (Φ (γ a)) (Φ (γ b))) →
        (∀ x ∈ Icc a b, (∑ i, G i x) = P (Φ (γ x))) →
        ∀ θ ∈ Icc a b, 0 < derivWithin P (Icc (Φ (γ a)) (Φ (γ b))) (Φ (γ θ)) := by
    intro A B Φ c hC hCJ a b P hab hsub hP hPF θ hθ
    obtain ⟨i, A', B', Φ', c', hC', -, hN, la, lb, v, hla, hlb, hGi⟩ := hpos θ (hCJ (hsub hθ))
    have hθAB : θ ∈ Icc A B := hsub hθ
    obtain ⟨p, q, hpq, hp, hpAB, hpn, Q, hQ, hQF⟩ :=
      IsSmoothInCharts.sum (Finset.univ.erase i) (fun j _ => hsm j) A B Φ c hC hCJ θ hθAB
    obtain ⟨a₀, b₀, hab₀, hθ₀, hsub₀, hs, -⟩ :=
      exists_Icc_mem_nhdsWithin hab hθ (inter_mem
        (nhdsWithin_mono θ (hsub.trans hCJ) (inter_mem hN hGi))
        (nhdsWithin_mono θ hsub hpn))
    set s := Icc (Φ (γ a₀)) (Φ (γ b₀)) with hs_def
    have h₀AB : Icc a₀ b₀ ⊆ Icc A B := hsub₀.trans hsub
    have hmem : Φ (γ θ) ∈ s := (hC.image_Icc hab₀.le h₀AB).subset ⟨θ, hθ₀, rfl⟩
    have hu : UniqueDiffWithinAt ℝ s (Φ (γ θ)) := uniqueDiffOn_Icc (hC.apply_lt hab₀ h₀AB) _ hmem
    have hss : s ⊆ Icc (Φ (γ a)) (Φ (γ b)) := by
      rw [hs_def, ← hC.image_Icc hab₀.le h₀AB, ← hC.image_Icc hab.le hsub]
      exact image_mono hsub₀
    have hsq : s ⊆ Icc (Φ (γ p)) (Φ (γ q)) := by
      rw [hs_def, ← hC.image_Icc hab₀.le h₀AB, ← hC.image_Icc hpq.le hpAB]
      exact image_mono fun x hx => (hs hx).2
    rw [← derivWithin_subset hss hu ((hP.differentiableOn (by simp)) _ (hss hmem))]
    -- split off the step
    have heq : ∀ r ∈ s, P r = (v + step la lb (Φ' (c r))) + Q r := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := (hC.image_Icc hab₀.le h₀AB).symm.subset hr
      have hQx : ∑ j ∈ Finset.univ.erase i, G j x = Q (Φ (γ x)) := hQF x (hs hx).2
      show P (Φ (γ x)) = (v + step la lb (Φ' (c (Φ (γ x))))) + Q (Φ (γ x))
      rw [← hPF x (hsub₀ hx), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        (hs hx).1.2, hQx, hC.apply_eq x (h₀AB hx)]
    have hT : DifferentiableWithinAt ℝ (fun r => Φ' (c r)) s (Φ (γ θ)) :=
      ((hC.contDiffOn_change hC' hab₀.le h₀AB fun x hx => (hs hx).1.1).differentiableOn
        (by simp)) _ hmem
    have hQd : DifferentiableWithinAt ℝ Q s (Φ (γ θ)) :=
      (((hQ.mono hsq)).differentiableOn (by simp)) _ hmem
    have hd := (((hasDerivAt_step la lb (Φ' (c (Φ (γ θ))))).comp_hasDerivWithinAt (Φ (γ θ))
      hT.hasDerivWithinAt).const_add v).add hQd.hasDerivWithinAt
    rw [(hd.congr heq (heq _ hmem)).derivWithin hu]
    refine add_pos_of_pos_of_nonneg (mul_pos ?_
      (hC.derivWithin_change_pos hC' hab₀ h₀AB (fun x hx => (hs hx).1.1) hθ₀))
      (MonotoneOn.derivWithin_nonneg fun r hr r' hr' hrr' => ?_)
    · rw [hC.apply_eq θ hθAB]
      exact deriv_step_pos hla hlb
    · obtain ⟨x, hx, rfl⟩ := (hC.image_Icc hab₀.le h₀AB).symm.subset hr
      obtain ⟨x', hx', rfl⟩ := (hC.image_Icc hab₀.le h₀AB).symm.subset hr'
      show Q (Φ (γ x)) ≤ Q (Φ (γ x'))
      rw [← hQF x (hs hx).2, ← hQF x' (hs hx').2]
      exact Finset.sum_le_sum fun j _ => hmono j (hCJ (h₀AB hx)) (hCJ (h₀AB hx'))
        ((hC.strictMonoOn.le_iff_le (h₀AB hx) (h₀AB hx')).1 hrr')
  refine ⟨fun x hx y hy hxy => ?_, key⟩
  have hle : ∀ {z w : ℝ}, z ∈ J → w ∈ J → z ≤ w → (∑ i, G i z) ≤ ∑ i, G i w := fun hz hw hzw =>
    Finset.sum_le_sum fun i _ => hmono i hz hw hzw
  refine lt_of_le_of_ne (hle hx hy hxy.le) fun e => ?_
  set θ := (x + y) / 2 with hθdef
  have hθ : θ ∈ Ioo x y := ⟨by linarith, by linarith⟩
  have hθJ : θ ∈ J := hJ.out hx hy ⟨hθ.1.le, hθ.2.le⟩
  obtain ⟨i, A', B', Φ', c', hC', hJ', hN, -⟩ := hpos θ hθJ
  obtain ⟨a, b, hab, hθ', hsub, hn, P, hP, hPF⟩ :=
    IsSmoothInCharts.sum Finset.univ (fun j _ => hsm j) A' B' Φ' c' hC' hJ' θ
      (mem_of_mem_nhdsWithin hθJ hN)
  obtain ⟨a₀, b₀, hab₀, hθ₀, hsub₀, hs, -⟩ := exists_Icc_mem_nhdsWithin hC'.lt
    (mem_of_mem_nhdsWithin hθJ hN) (inter_mem hn (mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds hθ.1 hθ.2)))
  have hcon : ∀ r ∈ Icc (Φ' (γ a₀)) (Φ' (γ b₀)), P r = ∑ i, G i x := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := (hC'.image_Icc hab₀.le hsub₀).symm.subset hr
    rw [← hPF z (hs hz).1]
    exact le_antisymm ((hle (hJ' (hsub₀ hz)) hy (hs hz).2.2.le).trans e.ge)
      (hle hx (hJ' (hsub₀ hz)) (hs hz).2.1.le)
  have hss : Icc (Φ' (γ a₀)) (Φ' (γ b₀)) ⊆ Icc (Φ' (γ a)) (Φ' (γ b)) := by
    rw [← hC'.image_Icc hab₀.le hsub₀, ← hC'.image_Icc hab.le hsub]
    exact image_mono fun z hz => (hs hz).1
  have hmem : Φ' (γ θ) ∈ Icc (Φ' (γ a₀)) (Φ' (γ b₀)) :=
    (hC'.image_Icc hab₀.le hsub₀).subset ⟨θ, hθ₀, rfl⟩
  have h0 := key A' B' Φ' c' hC' hJ' a₀ b₀ P hab₀ hsub₀ (hP.mono hss)
    (fun z hz => hPF z (hs hz).1) θ hθ₀
  rw [derivWithin_congr hcon (hcon _ hmem)] at h0
  simp at h0

/-- The interval of a chart may be shortened. -/
theorem IsParamChart.mono (h : IsParamChart I γ A B Φ c) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc A B) : IsParamChart I γ a b Φ c := by
  refine ⟨hab, h.continuousOn.mono hsub, fun θ hθ => h.contMDiffAt θ (hsub hθ),
    h.contMDiffOn.mono (Icc_subset_Icc ?_ ?_), h.strictMonoOn.mono hsub,
    fun θ hθ => h.apply_eq θ (hsub hθ)⟩
  · exact h.strictMonoOn.monotoneOn ⟨le_rfl, h.lt.le⟩ (hsub ⟨le_rfl, hab.le⟩)
      (hsub ⟨le_rfl, hab.le⟩).1
  · exact h.strictMonoOn.monotoneOn (hsub ⟨hab.le, le_rfl⟩) ⟨h.lt.le, le_rfl⟩
      (hsub ⟨hab.le, le_rfl⟩).2

/-- A neighbourhood of a parameter in an interval is carried to a neighbourhood by a strictly
increasing surjection of the interval. -/
theorem Icc_mem_nhdsWithin_of_strictMonoOn (hJ : J.OrdConnected) {G : ℝ → ℝ}
    (hG : StrictMonoOn G J) (hsurj : SurjOn G J J) {a b θ : ℝ}
    (hab : Icc a b ⊆ J) (hθ : θ ∈ Icc a b) (hn : Icc a b ∈ 𝓝[J] θ) :
    Icc (G a) (G b) ∈ 𝓝[J] (G θ) := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hn
  have ha : a ∈ J := hab ⟨le_rfl, hθ.1.trans hθ.2⟩
  have hb : b ∈ J := hab ⟨hθ.1.trans hθ.2, le_rfl⟩
  have hleft : ∀ᶠ X in 𝓝[J] (G θ), G a ≤ X := by
    rcases hθ.1.eq_or_lt with e | e
    · filter_upwards [self_mem_nhdsWithin] with X hX
      obtain ⟨z, hz, rfl⟩ := hsurj hX
      refine hG.monotoneOn ha hz (not_lt.1 fun hza => ?_)
      have hw : max z (θ - ε / 2) < θ := max_lt (by linarith) (by linarith)
      have h1 := hεs ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right z (θ - ε / 2)],
        hJ.out hz (hab hθ) ⟨le_max_left _ _, hw.le⟩⟩
      linarith [h1.1]
    · exact mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (hG ha (hab hθ) e))
  have hright : ∀ᶠ X in 𝓝[J] (G θ), X ≤ G b := by
    rcases hθ.2.eq_or_lt with e | e
    · filter_upwards [self_mem_nhdsWithin] with X hX
      obtain ⟨z, hz, rfl⟩ := hsurj hX
      refine hG.monotoneOn hz hb (not_lt.1 fun hza => ?_)
      have hw : θ < min z (θ + ε / 2) := lt_min (by linarith) (by linarith)
      have h1 := hεs ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right z (θ + ε / 2)],
        hJ.out (hab hθ) hz ⟨hw.le, min_le_left _ _⟩⟩
      linarith [h1.2]
    · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hG (hab hθ) hb e))
  exact hleft.and hright

/-- A function smooth in the charts is continuous, if charts are near every parameter. -/
theorem IsSmoothInCharts.continuousOn (hF : IsSmoothInCharts I γ J F)
    (hatlas : ∀ θ ∈ J, ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ⊆ J ∧ Icc A B ∈ 𝓝[J] θ) :
    ContinuousOn F J := by
  intro θ hθ
  obtain ⟨A, B, Φ, c, hC, hJ, hN⟩ := hatlas θ hθ
  obtain ⟨a, b, hab, hθ', hsub, hn, P, hP, hPF⟩ :=
    hF A B Φ c hC hJ θ (mem_of_mem_nhdsWithin hθ hN)
  have h1 : ContinuousOn (fun x => P (Φ (γ x))) (Icc a b) :=
    hP.continuousOn.comp (hC.continuousOn_comp.mono hsub)
      fun x hx => (hC.image_Icc hab.le hsub).subset ⟨x, hx, rfl⟩
  exact ((h1.congr hPF) θ hθ').mono_of_mem_nhdsWithin (nhdsWithin_le_of_mem hN hn)

/-- The parameter given by a strictly increasing surjection of the interval which is smooth with
positive derivative in the charts. -/
theorem exists_param_of_coordinate (hJ : J.OrdConnected)
    (hatlas : ∀ θ ∈ J, ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ⊆ J ∧ Icc A B ∈ 𝓝[J] θ)
    {G : ℝ → ℝ} (hG : StrictMonoOn G J) (hmaps : MapsTo G J J) (hsurj : SurjOn G J J)
    (hsm : IsSmoothInCharts I γ J G)
    (hpos : ∀ A B Φ c, IsParamChart I γ A B Φ c → Icc A B ⊆ J →
      ∀ a b (P : ℝ → ℝ), a < b → Icc a b ⊆ Icc A B →
        ContDiffOn ℝ ∞ P (Icc (Φ (γ a)) (Φ (γ b))) → (∀ x ∈ Icc a b, G x = P (Φ (γ x))) →
        ∀ θ ∈ Icc a b, 0 < derivWithin P (Icc (Φ (γ a)) (Φ (γ b))) (Φ (γ θ))) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ ∘ invFunOn G J) J ∧
      (∀ X ∈ J, mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ invFunOn G J) J X ≠ 0) ∧
      (∀ θ ∈ J, (γ ∘ invFunOn G J) (G θ) = γ θ) ∧
      ∀ (K : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ), ContinuousOn u K → MapsTo u K J →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (γ ∘ u) K → ContDiffOn ℝ ∞ (G ∘ u) K := by
  have hinv : ∀ θ ∈ J, invFunOn G J (G θ) = θ := fun θ hθ => hG.injOn.leftInvOn_invFunOn hθ
  set δ := γ ∘ invFunOn G J with hδ
  have hval : ∀ θ ∈ J, δ (G θ) = γ θ := fun θ hθ => congrArg γ (hinv θ hθ)
  have hlocal : ∀ X ∈ J, ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ δ J X ∧
      mfderivWithin 𝓘(ℝ, ℝ) I δ J X ≠ 0 := by
    intro X hX
    obtain ⟨θ, hθ, rfl⟩ := hsurj hX
    obtain ⟨A, B, Φ, c, hC, hCJ, hN⟩ := hatlas θ hθ
    obtain ⟨a, b, hab, hθ', hsub, hn, P, hP, hPG⟩ :=
      hsm A B Φ c hC hCJ θ (mem_of_mem_nhdsWithin hθ hN)
    have habJ : Icc a b ⊆ J := hsub.trans hCJ
    set s := Icc (Φ (γ a)) (Φ (γ b)) with hs
    set t := Icc (G a) (G b) with ht
    have htn : t ∈ 𝓝[J] (G θ) :=
      Icc_mem_nhdsWithin_of_strictMonoOn hJ hG hsurj habJ hθ' (nhdsWithin_le_of_mem hN hn)
    have hpre : ∀ r ∈ s, ∃ z ∈ Icc a b, Φ (γ z) = r := fun r hr =>
      (hC.image_Icc hab.le hsub).symm.subset hr
    have hPinj : InjOn P s := by
      intro r hr r' hr' e
      obtain ⟨z, hz, rfl⟩ := hpre r hr
      obtain ⟨z', hz', rfl⟩ := hpre r' hr'
      rw [← hPG z hz, ← hPG z' hz'] at e
      rw [hG.injOn (habJ hz) (habJ hz') e]
    have himg : P '' s = t := by
      refine Subset.antisymm ?_ fun X hX => ?_
      · rintro _ ⟨r, hr, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hpre r hr
        rw [← hPG z hz]
        exact ⟨hG.monotoneOn (habJ ⟨le_rfl, hab.le⟩) (habJ hz) hz.1,
          hG.monotoneOn (habJ hz) (habJ ⟨hab.le, le_rfl⟩) hz.2⟩
      · obtain ⟨z, hz, rfl⟩ := hsurj (hJ.out (hmaps (habJ ⟨le_rfl, hab.le⟩))
          (hmaps (habJ ⟨hab.le, le_rfl⟩)) hX)
        have hz' : z ∈ Icc a b := ⟨(hG.le_iff_le (habJ ⟨le_rfl, hab.le⟩) hz).1 hX.1,
          (hG.le_iff_le hz (habJ ⟨hab.le, le_rfl⟩)).1 hX.2⟩
        exact ⟨Φ (γ z), (hC.image_Icc hab.le hsub).subset ⟨z, hz', rfl⟩, (hPG z hz').symm⟩
    set Q := invFunOn P s with hQ
    have hsu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (hC.apply_lt hab hsub)
    have hQsm : ContDiffOn ℝ ∞ Q t := by
      rw [← himg]
      refine hP.leftInverse hsu (fun r hr => ?_) (fun r hr => hPinj.leftInvOn_invFunOn hr)
        (continuousOn_invFunOn_of_isCompact isCompact_Icc hP.continuousOn hPinj)
      obtain ⟨z, hz, rfl⟩ := hpre r hr
      refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 _ (hpos A B Φ c hC hCJ a b P hab hsub hP hPG z hz).ne'), ?_⟩
      ext
      simp [derivWithin]
      rfl
    have hδeq : ∀ X ∈ t, δ X = c (Q X) ∧ Φ (δ X) = Q X := by
      intro X hX
      obtain ⟨r, hr, rfl⟩ := himg.symm.subset hX
      obtain ⟨z, hz, rfl⟩ := hpre r hr
      rw [show Q (P (Φ (γ z))) = Φ (γ z) from hPinj.leftInvOn_invFunOn hr, ← hPG z hz,
        hval z (habJ hz)]
      exact ⟨(hC.apply_eq z (hsub hz)).symm, rfl⟩
    have hθt : G θ ∈ t := mem_of_mem_nhdsWithin (hmaps hθ) htn
    have hQmaps : MapsTo Q t s := by
      intro X hX
      obtain ⟨r, hr, rfl⟩ := himg.symm.subset hX
      rw [show Q (P r) = r from hPinj.leftInvOn_invFunOn hr]
      exact hr
    have hcsm : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ δ t (G θ) := by
      have hcs : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c s :=
        (hC.mono hab hsub).contMDiffOn
      exact ((hcs.comp hQsm.contMDiffOn hQmaps) _ hθt).congr (fun X hX => (hδeq X hX).1)
        (hδeq _ hθt).1
    have hsmJ : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ δ J (G θ) := hcsm.mono_of_mem_nhdsWithin htn
    refine ⟨hsmJ, fun h0 => ?_⟩
    have hΦ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Φ (δ (G θ)) := by
      rw [hval θ hθ]
      exact hC.contMDiffAt θ (hsub hθ')
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I δ J (G θ) 0 := by
      rw [← h0]
      exact (hsmJ.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hcomp := HasMFDerivAt.comp_hasMFDerivWithinAt (G θ)
      (hΦ.mdifferentiableAt (by simp)).hasMFDerivAt hd
    rw [ContinuousLinearMap.comp_zero] at hcomp
    have hF : HasFDerivWithinAt (Φ ∘ δ) (0 : ℝ →L[ℝ] ℝ) t (G θ) :=
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hcomp).mono
        fun X hX => hJ.out (hmaps (habJ ⟨le_rfl, hab.le⟩)) (hmaps (habJ ⟨hab.le, le_rfl⟩)) hX
    have hQ0 : HasDerivWithinAt Q 0 t (G θ) := by
      simpa using (hF.congr (fun X hX => (hδeq X hX).2.symm) (hδeq _ hθt).2.symm).hasDerivWithinAt
    have hr : Φ (γ θ) ∈ s := (hC.image_Icc hab.le hsub).subset ⟨θ, hθ', rfl⟩
    rw [hPG θ hθ'] at hQ0
    have hid := (hQ0.comp (Φ (γ θ)) ((hP.differentiableOn (by simp)) _ hr).hasDerivWithinAt
      fun r hr => himg.subset ⟨r, hr, rfl⟩).congr (f₁ := fun r => r)
      (fun r hr => (hPinj.leftInvOn_invFunOn hr).symm) (hPinj.leftInvOn_invFunOn hr).symm
    have := (hid.derivWithin (hsu _ hr)).symm.trans (derivWithin_id _ _ (hsu _ hr))
    simp at this
  refine ⟨fun X hX => (hlocal X hX).1, fun X hX => (hlocal X hX).2, hval, ?_⟩
  intro K u hu hmu hγu q hq
  obtain ⟨A, B, Φ, c, hC, hCJ, hN⟩ := hatlas (u q) (hmu hq)
  obtain ⟨a, b, hab, hθ', hsub, hn, P, hP, hPG⟩ :=
    hsm A B Φ c hC hCJ (u q) (mem_of_mem_nhdsWithin (hmu hq) hN)
  have hev : ∀ᶠ p in 𝓝[K] q, u p ∈ Icc a b :=
    ((hu q hq).tendsto_nhdsWithin hmu).eventually (nhdsWithin_le_of_mem hN hn)
  set K' := K ∩ u ⁻¹' Icc a b with hK'
  have hΦu : ContDiffWithinAt ℝ ∞ (fun p => Φ (γ (u p))) K' q :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hC.contMDiffAt _ (hsub hθ')).comp_contMDiffWithinAt q
        ((hγu q hq).mono inter_subset_left))
  have hPu : ContDiffWithinAt ℝ ∞ (P ∘ fun p => Φ (γ (u p))) K' q :=
    (hP _ ((hC.image_Icc hab.le hsub).subset ⟨u q, hθ', rfl⟩)).comp q hΦu
      fun p hp => (hC.image_Icc hab.le hsub).subset ⟨u p, hp.2, rfl⟩
  exact (hPu.congr (fun p hp => hPG (u p) hp.2) (hPG (u q) hθ')).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin hev)

/-- The derivative conclusion of `exists_coordinate_of_steps` for an affine change of the sum. -/
theorem derivWithin_pos_of_sub_div {A' B' : ℝ} {S' : ℝ → ℝ} {v w : ℝ} (hw : 0 < w)
    (hC : IsParamChart I γ A' B' Φ c)
    (hkey : ∀ a b (P : ℝ → ℝ), a < b → Icc a b ⊆ Icc A' B' →
      ContDiffOn ℝ ∞ P (Icc (Φ (γ a)) (Φ (γ b))) → (∀ x ∈ Icc a b, S' x = P (Φ (γ x))) →
      ∀ θ ∈ Icc a b, 0 < derivWithin P (Icc (Φ (γ a)) (Φ (γ b))) (Φ (γ θ)))
    {a b : ℝ} {P : ℝ → ℝ} (hab : a < b) (hsub : Icc a b ⊆ Icc A' B')
    (hP : ContDiffOn ℝ ∞ P (Icc (Φ (γ a)) (Φ (γ b))))
    (hPS : ∀ x ∈ Icc a b, (S' x - v) / w = P (Φ (γ x))) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    0 < derivWithin P (Icc (Φ (γ a)) (Φ (γ b))) (Φ (γ θ)) := by
  have h := hkey a b (fun r => w * P r + v) hab hsub ((hP.const_smul w).add contDiffOn_const)
    (fun x hx => by
      rw [← hPS x hx]
      field_simp
      ring) θ hθ
  have hr : Φ (γ θ) ∈ Icc (Φ (γ a)) (Φ (γ b)) :=
    (hC.image_Icc hab.le hsub).subset ⟨θ, hθ, rfl⟩
  rw [((((hP.differentiableOn (by simp)) _ hr).hasDerivWithinAt.const_mul w).add_const v
    ).derivWithin (uniqueDiffOn_Icc (hC.apply_lt hab hsub) _ hr)] at h
  exact (mul_pos_iff_of_pos_left hw).1 h

/-- **A smooth parameter of an arc.**  A curve on `[0, 1]` with charts near every parameter has a
strictly increasing change of parameter after which it is smooth and regular; the change is
smooth after composition with every map `u` for which `γ ∘ u` is smooth. -/
theorem exists_coordinate_Icc
    (hatlas : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ A B Φ c, IsParamChart I γ A B Φ c ∧
      Icc A B ⊆ Icc 0 1 ∧ Icc A B ∈ 𝓝[Icc 0 1] θ) :
    ∃ (G : ℝ → ℝ) (δ : ℝ → S), StrictMonoOn G (Icc 0 1) ∧ G 0 = 0 ∧ G 1 = 1 ∧
      SurjOn G (Icc 0 1) (Icc 0 1) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ (Icc 0 1) ∧
      (∀ X ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I δ (Icc 0 1) X ≠ 0) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, δ (G θ) = γ θ) ∧ δ '' Icc 0 1 = γ '' Icc 0 1 ∧
      ∀ (K : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ), ContinuousOn u K → MapsTo u K (Icc 0 1) →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (γ ∘ u) K → ContDiffOn ℝ ∞ (G ∘ u) K := by
  classical
  have : Nonempty S := ⟨γ 0⟩
  choose! A B Φ c hC hJ hN using hatlas
  have hbound : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ la lb : ℝ, la < Φ θ (γ θ) ∧ Φ θ (γ θ) < lb ∧
      (Φ θ (γ (A θ)) < la ∨ ∀ x ∈ Icc (0 : ℝ) 1, A θ ≤ x) ∧
      (lb < Φ θ (γ (B θ)) ∨ ∀ x ∈ Icc (0 : ℝ) 1, x ≤ B θ) := by
    intro θ hθ
    have hθ' : θ ∈ Icc (A θ) (B θ) := mem_of_mem_nhdsWithin hθ (hN θ hθ)
    have hla : ∃ la, la < Φ θ (γ θ) ∧ (Φ θ (γ (A θ)) < la ∨ ∀ x ∈ Icc (0 : ℝ) 1, A θ ≤ x) := by
      rcases hθ'.1.eq_or_lt with e | e
      · refine ⟨Φ θ (γ θ) - 1, by linarith, Or.inr fun x hx => le_trans ?_ hx.1⟩
        by_contra hA
        obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (hN θ hθ)
        have h1 := hεs (show max 0 (θ - ε / 2) ∈ Metric.ball θ ε ∩ Icc (0 : ℝ) 1 from ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [le_max_right 0 (θ - ε / 2),
            max_le hθ.1 (show θ - ε / 2 ≤ θ by linarith)],
          le_max_left _ _, max_le zero_le_one (by linarith [hθ.2])⟩)
        have : max 0 (θ - ε / 2) < θ := max_lt (by linarith) (by linarith)
        linarith [h1.1]
      · obtain ⟨la, h1, h2⟩ := exists_between
          ((hC θ hθ).strictMonoOn ⟨le_rfl, (hC θ hθ).lt.le⟩ hθ' e)
        exact ⟨la, h2, Or.inl h1⟩
    have hlb : ∃ lb, Φ θ (γ θ) < lb ∧ (lb < Φ θ (γ (B θ)) ∨ ∀ x ∈ Icc (0 : ℝ) 1, x ≤ B θ) := by
      rcases hθ'.2.eq_or_lt with e | e
      · refine ⟨Φ θ (γ θ) + 1, by linarith, Or.inr fun x hx => le_trans hx.2 ?_⟩
        by_contra hB
        obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (hN θ hθ)
        have h1 := hεs (show min 1 (θ + ε / 2) ∈ Metric.ball θ ε ∩ Icc (0 : ℝ) 1 from ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [min_le_right 1 (θ + ε / 2),
            le_min hθ.2 (show θ ≤ θ + ε / 2 by linarith)],
          le_min zero_le_one (by linarith [hθ.1]), min_le_left _ _⟩)
        have : θ < min 1 (θ + ε / 2) := lt_min (by linarith) (by linarith)
        linarith [h1.2]
      · obtain ⟨lb, h1, h2⟩ := exists_between
          ((hC θ hθ).strictMonoOn hθ' ⟨(hC θ hθ).lt.le, le_rfl⟩ e)
        exact ⟨lb, h1, Or.inl h2⟩
    obtain ⟨la, h1, h2⟩ := hla
    obtain ⟨lb, h3, h4⟩ := hlb
    exact ⟨la, lb, h1, h3, h2, h4⟩
  choose! la lb hla hlb hA hB using hbound
  have hcover : ∀ θ ∈ Icc (0 : ℝ) 1, {x | x ∈ Icc (0 : ℝ) 1 ∧ Icc (A θ) (B θ) ∈ 𝓝[Icc 0 1] x ∧
      la θ < Φ θ (γ x) ∧ Φ θ (γ x) < lb θ} ∈ 𝓝[Icc 0 1] θ := by
    intro θ hθ
    have hc : ContinuousWithinAt (fun x => Φ θ (γ x)) (Icc 0 1) θ :=
      ((hC θ hθ).continuousOn_comp θ (mem_of_mem_nhdsWithin hθ (hN θ hθ))).mono_of_mem_nhdsWithin
        (hN θ hθ)
    filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 (hN θ hθ),
      hc.eventually (lt_mem_nhds (hla θ hθ)), hc.eventually (gt_mem_nhds (hlb θ hθ))]
      with x h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨s, hs, hscov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhdsWithin_subcover _ hcover
  set total : ℝ → ℝ := fun x => ∑ i : s, chartStep γ (A i) (B i) (Φ i) (la i) (lb i) x
  have hl : ∀ i : s, la i < lb i := fun i => (hla i (hs i i.2)).trans (hlb i (hs i i.2))
  have hsm : ∀ i : s, IsSmoothInCharts I γ (Icc 0 1)
      (chartStep γ (A i) (B i) (Φ i) (la i) (lb i)) := fun i =>
    isSmoothInCharts_chartStep (hC i (hs i i.2)) (hl i) (hA i (hs i i.2)) (hB i (hs i i.2))
  obtain ⟨hmono, hkey⟩ := exists_coordinate_of_steps (I := I) (γ := γ) (J := Icc (0 : ℝ) 1)
    (G := fun i : s => chartStep γ (A i) (B i) (Φ i) (la i) (lb i)) ordConnected_Icc
    (fun i => (monotone_chartStep (hC i (hs i i.2)) (hl i)).monotoneOn _) hsm (by
      intro x hx
      obtain ⟨θ, hθs, hθx⟩ := mem_iUnion₂.1 (hscov hx)
      refine ⟨⟨θ, hθs⟩, A θ, B θ, Φ θ, c θ, hC θ (hs θ hθs), hJ θ (hs θ hθs), hθx.2.1, la θ,
        lb θ, 0, hθx.2.2.1, hθx.2.2.2, ?_⟩
      filter_upwards [hθx.2.1] with y hy
      rw [zero_add]
      exact chartStep_of_mem hy)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hw : 0 < total 1 - total 0 := sub_pos.2 (hmono h0 h1 one_pos)
  set G : ℝ → ℝ := fun x => (total x - total 0) / (total 1 - total 0) with hG
  have hGsm : IsSmoothInCharts I γ (Icc 0 1) G :=
    (IsSmoothInCharts.sum Finset.univ fun i _ => hsm i).sub_div _ _
  have hGm : StrictMonoOn G (Icc 0 1) := fun x hx y hy hxy =>
    div_lt_div_of_pos_right (sub_lt_sub_right (hmono hx hy hxy) _) hw
  have hG0 : G 0 = 0 := by simp [G]
  have hG1 : G 1 = 1 := div_self hw.ne'
  have hatlas' : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ A B Φ c, IsParamChart I γ A B Φ c ∧
      Icc A B ⊆ Icc 0 1 ∧ Icc A B ∈ 𝓝[Icc 0 1] θ := fun θ hθ =>
    ⟨A θ, B θ, Φ θ, c θ, hC θ hθ, hJ θ hθ, hN θ hθ⟩
  have hmaps : MapsTo G (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨hG0 ▸ hGm.monotoneOn h0 hx hx.1, hG1 ▸ hGm.monotoneOn hx h1 hx.2⟩
  have hsurj : SurjOn G (Icc 0 1) (Icc 0 1) := by
    have := intermediate_value_Icc zero_le_one (hGsm.continuousOn hatlas')
    rwa [hG0, hG1] at this
  obtain ⟨hδ, hδd, hval, hcomp⟩ := exists_param_of_coordinate ordConnected_Icc
    hatlas' hGm hmaps hsurj hGsm
    fun A' B' Φ' c' hC' hJ' a b P hab hsub hP hPS θ hθ =>
      derivWithin_pos_of_sub_div hw hC' (hkey A' B' Φ' c' hC' hJ') hab hsub hP hPS hθ
  refine ⟨G, γ ∘ invFunOn G (Icc 0 1), hGm, hG0, hG1, hsurj, hδ, hδd, hval, Subset.antisymm ?_ ?_,
    hcomp⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact ⟨invFunOn G (Icc 0 1) X, invFunOn_mem (hsurj hX), rfl⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨G θ, hmaps hθ, hval θ hθ⟩

/-- **A smooth parameter of a closed curve.**  A curve of period `1` with charts near every
parameter has a strictly increasing change of parameter, commuting with the translation by `1`,
after which it is smooth and regular of period `1`. -/
theorem exists_coordinate_periodic (hγ : Periodic γ 1)
    (hatlas : ∀ θ : ℝ, ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ∈ 𝓝 θ) :
    ∃ (G : ℝ → ℝ) (δ : ℝ → S), StrictMono G ∧ (∀ x, G (x + 1) = G x + 1) ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ δ ∧ (∀ X, mfderiv 𝓘(ℝ, ℝ) I δ X ≠ 0) ∧ Periodic δ 1 ∧
      (∀ θ, δ (G θ) = γ θ) ∧ Surjective G ∧
      ∀ (K : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ), ContinuousOn u K →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (γ ∘ u) K → ContDiffOn ℝ ∞ (G ∘ u) K := by
  classical
  have hsmall : ∀ θ : ℝ, ∃ (A B : ℝ) (Φ : S → ℝ) (c : ℝ → S) (la lb : ℝ),
      IsParamChart I γ A B Φ c ∧ B < A + 1 ∧ Φ (γ A) < la ∧ la < Φ (γ θ) ∧ Φ (γ θ) < lb ∧
        lb < Φ (γ B) ∧ θ ∈ Ioo A B := by
    intro θ
    obtain ⟨A, B, Φ, c, hC, hN⟩ := hatlas θ
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hN
    set e := min (ε / 2) (1 / 4) with he
    have he0 : 0 < e := lt_min (half_pos hε) (by norm_num)
    have hsub : Icc (θ - e) (θ + e) ⊆ Icc A B := fun x hx => hεs (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, min_le_left (ε / 2) (1 / 4 : ℝ)])
    have hC' := hC.mono (show θ - e < θ + e by linarith) hsub
    have h1 : Φ (γ (θ - e)) < Φ (γ θ) :=
      hC'.strictMonoOn ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h2 : Φ (γ θ) < Φ (γ (θ + e)) :=
      hC'.strictMonoOn ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    obtain ⟨la, h3, h4⟩ := exists_between h1
    obtain ⟨lb, h5, h6⟩ := exists_between h2
    exact ⟨_, _, Φ, c, la, lb, hC', by linarith [min_le_right (ε / 2) (1 / 4 : ℝ)], h3, h4, h5,
      h6, by linarith, by linarith⟩
  choose A B Φ c la lb hC hwid hA hla hlb hB hmem using hsmall
  have hl : ∀ θ, la θ < lb θ := fun θ => (hla θ).trans (hlb θ)
  have hcover : ∀ θ ∈ Icc (0 : ℝ) 1,
      {x | x ∈ Ioo (A θ) (B θ) ∧ la θ < Φ θ (γ x) ∧ Φ θ (γ x) < lb θ} ∈ 𝓝 θ := by
    intro θ _
    have hc : ContinuousAt (fun x => Φ θ (γ x)) θ :=
      (hC θ).continuousOn_comp.continuousAt (Icc_mem_nhds (hmem θ).1 (hmem θ).2)
    filter_upwards [Ioo_mem_nhds (hmem θ).1 (hmem θ).2, hc.eventually (lt_mem_nhds (hla θ)),
      hc.eventually (gt_mem_nhds (hlb θ))] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨s, -, hscov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover _ hcover
  set total : ℝ → ℝ := fun x => ∑ i : s, chartStair γ (A i) (B i) (Φ i) (la i) (lb i) x
  have hsm : ∀ i : s, IsSmoothInCharts I γ univ
      (chartStair γ (A i) (B i) (Φ i) (la i) (lb i)) := fun i =>
    isSmoothInCharts_chartStair (hC i) hγ (hl i) (hwid i) (hA i) (hB i)
  obtain ⟨hmono, hkey⟩ := exists_coordinate_of_steps (I := I) (γ := γ) (J := univ)
    (G := fun i : s => chartStair γ (A i) (B i) (Φ i) (la i) (lb i)) ordConnected_univ
    (fun i => (monotone_chartStair (hC i) (hl i)).monotoneOn _) hsm (by
      intro x _
      obtain ⟨θ, hθs, hθx⟩ := mem_iUnion₂.1
        (hscov (show Int.fract x ∈ Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg _,
            (Int.fract_lt_one _).le⟩))
      have hx : x - ⌊x⌋ = Int.fract x := rfl
      have hγx : ∀ y, γ (y - ⌊x⌋) = γ y := fun y => by
        have := hγ.sub_int_mul_eq (x := y) ⌊x⌋
        simpa using this
      have hwin : Icc (A θ + ⌊x⌋) (B θ + ⌊x⌋) ∈ 𝓝 x :=
        Icc_mem_nhds (by linarith [hθx.1.1]) (by linarith [hθx.1.2])
      refine ⟨⟨θ, hθs⟩, A θ + ⌊x⌋, B θ + ⌊x⌋, Φ θ, c θ, (hC θ).add_int hγ _, subset_univ _,
        mem_nhdsWithin_of_mem_nhds hwin, la θ, lb θ, ⌊x⌋, ?_, ?_, ?_⟩
      · rw [← hγx x, hx]
        exact hθx.2.1
      · rw [← hγx x, hx]
        exact hθx.2.2
      · filter_upwards [mem_nhdsWithin_of_mem_nhds hwin] with y hy
        rw [chartStair_eq_of_mem (k := ⌊x⌋) ⟨hy.1, by linarith [hy.2, hwid θ]⟩,
          chartStep_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩, hγx y])
  have hN : (0 : ℝ) < s.card := by
    obtain ⟨θ, hθ, -⟩ := mem_iUnion₂.1 (hscov ⟨le_rfl, zero_le_one (α := ℝ)⟩)
    exact_mod_cast Finset.card_pos.2 ⟨θ, hθ⟩
  set G : ℝ → ℝ := fun x => (total x - total 0) / s.card with hG
  have hGsm : IsSmoothInCharts I γ univ G :=
    (IsSmoothInCharts.sum Finset.univ fun i _ => hsm i).sub_div _ _
  have hGm : StrictMono G := fun x y hxy =>
    div_lt_div_of_pos_right (sub_lt_sub_right (hmono (mem_univ x) (mem_univ y) hxy) _) hN
  have hG1 : ∀ x, G (x + 1) = G x + 1 := by
    intro x
    have : total (x + 1) = total x + s.card := by
      simp only [total, chartStair_add_one, Finset.sum_add_distrib]
      simp
    simp only [G]
    rw [this]
    field_simp
    ring
  have hatlas' : ∀ θ ∈ (univ : Set ℝ), ∃ A B Φ c, IsParamChart I γ A B Φ c ∧
      Icc A B ⊆ univ ∧ Icc A B ∈ 𝓝[univ] θ := fun θ _ => by
    rw [nhdsWithin_univ]
    exact ⟨A θ, B θ, Φ θ, c θ, hC θ, subset_univ _, Icc_mem_nhds (hmem θ).1 (hmem θ).2⟩
  have hGz : ∀ z : ℤ, G z = z := by
    intro z
    induction z using Int.induction_on with
    | zero => simp [G]
    | succ k ih =>
      push_cast at ih ⊢
      rw [hG1, ih]
    | pred k ih =>
      have := hG1 ((-k - 1 : ℤ) : ℝ)
      push_cast at ih this ⊢
      rw [show -(k : ℝ) - 1 + 1 = -k by ring, ih] at this
      linarith
  have hGc : Continuous G := continuousOn_univ.1 (hGsm.continuousOn hatlas')
  have hsurj : Surjective G := fun X => by
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show ((⌊X⌋ : ℤ) : ℝ) ≤ ((⌊X⌋ + 1 : ℤ) : ℝ) by push_cast; linarith) hGc.continuousOn
      (show X ∈ Icc (G (⌊X⌋ : ℤ)) (G ((⌊X⌋ + 1 : ℤ) : ℝ)) by
        rw [hGz, hGz]
        push_cast
        exact ⟨Int.floor_le X, (Int.lt_floor_add_one X).le⟩)
    exact ⟨x, hx⟩
  obtain ⟨hδ, hδd, hval, hcomp⟩ := exists_param_of_coordinate ordConnected_univ
    hatlas' (hGm.strictMonoOn _) (mapsTo_univ _ _)
    (fun X _ => let ⟨x, hx⟩ := hsurj X; ⟨x, mem_univ x, hx⟩) hGsm
    fun A' B' Φ' c' hC' hJ' a b P hab hsub hP hPS θ hθ =>
      derivWithin_pos_of_sub_div hN hC' (hkey A' B' Φ' c' hC' hJ') hab hsub hP hPS hθ
  refine ⟨G, γ ∘ invFunOn G univ, hGm, hG1, contMDiffOn_univ.1 hδ, fun X => ?_, fun X => ?_,
    fun θ => hval θ (mem_univ θ), hsurj, fun K u hu h => hcomp K u hu (mapsTo_univ _ _) h⟩
  · rw [← mfderivWithin_univ]
    exact hδd X (mem_univ X)
  · obtain ⟨x, rfl⟩ := hsurj X
    rw [← hG1, hval _ (mem_univ _), hval x (mem_univ x)]
    exact hγ x

end Skein.MullerSmoothing
