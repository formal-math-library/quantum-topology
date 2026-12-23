/-
A smooth substitute of the logarithm of the distance to a link.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Bounds
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Profile
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The logarithmic weight of a link

A distance `ρ` to a link is only continuous, but its square is comparable to a smooth function
`S`: glue the squares of the distances to the axis in straightening charts and constants off the
link.  A function that is continuously differentiable up to the boundary and vanishes on the link
is `O(ρ)`, so `y` and `dS` are, and `κ / 2 log S` stands for `κ log ρ`.

## Main results

* `KapustinWitten.exists_sq_knotDistance`: the smooth function comparable to `ρ²`.
* `KapustinWitten.exists_le_knotDistance`: vanishing on the link means `O(ρ)`.
* `KapustinWitten.exists_isLogWeight`: the weight exists.
-/

open Set Filter Topology
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}

/-- A coordinate that vanishes on the axis is bounded by the distance to it. -/
theorem abs_apply_le_axisDist (z : Coord) {μ : Fin 4} (hμ : μ ≠ 0) : |z μ| ≤ axisDist z := by
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [axisDist_sq]
  fin_cases μ
  · exact absurd rfl hμ
  all_goals
    simp only [Fin.mk_one, Fin.reduceFinMk]
    nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]

variable [CompactSpace W] [T2Space W]

/-- **A smooth function comparable to the square of a distance to a link.** -/
theorem exists_sq_knotDistance (hρ : IsKnotDistance K ρ) :
    ∃ S : W → ℝ, ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ S ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x, c * ρ x ^ 2 ≤ S x ∧ S x ≤ C * ρ x ^ 2 := by
  obtain ⟨hρc, hρ0, hρK, hρloc⟩ := hρ
  have hKc : IsCompact (ρ ⁻¹' {0}) := (isClosed_singleton.preimage hρc).isCompact
  choose φ hφ c C hxφ hstr hc hbd using fun x : ↥(ρ ⁻¹' {0}) => hρloc x.1 ((hρK x.1).1 x.2)
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun x => (φ x).source) (fun x => (φ x).open_source)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxφ ⟨x, hx⟩⟩
  set B := 2 + ∑ x ∈ s, (((c x)⁻¹) ^ 2 + max (C x) 1 ^ 2) with hBdef
  have hterm : ∀ x ∈ s, (0 : ℝ) ≤ ((c x)⁻¹) ^ 2 + max (C x) 1 ^ 2 := fun x _ => by positivity
  have hB : 2 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg hterm)
  have hB0 : 0 < B := two_pos.trans_le hB
  refine (exists_contMDiffMap_forall_mem_convex_of_local (𝓡∂ 4) (n := ⊤)
    (t := fun x => Icc (B⁻¹ * ρ x ^ 2) (B * ρ x ^ 2)) (fun x => convex_Icc _ _) fun x => ?_).elim
      fun S hS => ⟨S, S.contMDiff, B⁻¹, B, inv_pos.2 hB0, hB0, hS⟩
  by_cases hx : ρ x = 0
  · obtain ⟨a, has, hxa⟩ := mem_iUnion₂.1 (hs hx)
    refine ⟨(φ a).source, (φ a).open_source.mem_nhds hxa,
      fun y => coords (φ a) y 1 ^ 2 + coords (φ a) y 2 ^ 2 + coords (φ a) y 3 ^ 2,
      ((((contDiff_apply ℝ ℝ (1 : Fin 4)).pow 2).add ((contDiff_apply ℝ ℝ (2 : Fin 4)).pow 2)).add
        ((contDiff_apply ℝ ℝ (3 : Fin 4)).pow 2)).contMDiff.comp_contMDiffOn
          (contMDiffOn_coords (hφ a)), fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hbd a (coords (φ a) y) (coords_mem_domain hy)
    rw [param_coords hy] at h1 h2
    simp only [← axisDist_sq]
    set d := axisDist (coords (φ a) y)
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hle := Finset.single_le_sum hterm has
    have hc2 : ((c a)⁻¹) ^ 2 ≤ B := by
      nlinarith [sq_nonneg (max (C a) 1)]
    have hC2 : max (C a) 1 ^ 2 ≤ B := by
      nlinarith [sq_nonneg ((c a)⁻¹)]
    refine ⟨?_, ?_⟩
    · rw [inv_mul_le_iff₀ hB0]
      refine (pow_le_pow_left₀ (hρ0 y)
        (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) hd)) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
    · have h : d ≤ (c a)⁻¹ * ρ y := by rwa [le_inv_mul_iff₀ (hc a)]
      refine (pow_le_pow_left₀ hd h 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
  · have hpos : 0 < ρ x ^ 2 := by positivity
    refine ⟨{y | ρ y ^ 2 ∈ Ioo (ρ x ^ 2 / 2) (2 * ρ x ^ 2)},
      ContinuousAt.preimage_mem_nhds (f := fun y => ρ y ^ 2) (hρc.pow 2).continuousAt
        (Ioo_mem_nhds (half_lt_self hpos) (lt_two_mul_self hpos)),
      fun _ => ρ x ^ 2, contMDiffOn_const, fun y hy => ⟨?_, ?_⟩⟩
    · rw [inv_mul_le_iff₀ hB0]
      nlinarith [hy.2]
    · nlinarith [hy.1]

omit [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W] in
/-- **Vanishing on the link means `O(ρ)`.**  A function of the coordinates of a chart that is
continuously differentiable up to `y = 0` and vanishes on the link is bounded by a multiple of
the distance near every point of the link. -/
theorem exists_le_knotDistance (hρ : IsKnotDistance K ρ)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {q : Coord} (hq : q ∈ domain φ)
    (hq0 : ρ (param φ q) = 0) {h : Coord → ℝ} (hh : ContDiffOn ℝ 1 h (domain φ))
    (h0 : ∀ z ∈ domain φ, ρ (param φ z) = 0 → h z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝[domain φ] q, |h z| ≤ B * ρ (param φ z) := by
  obtain ⟨-, hρ0, hρK, hρloc⟩ := hρ
  obtain ⟨ψ, hψ, c, C, hxψ, hstr, hc, hbd⟩ := hρloc _ ((hρK _).1 hq0)
  set T : Coord → Coord := fun z => coords ψ (param φ z) with hT
  set R : Coord → Coord := fun w => coords φ (param ψ w) with hR
  set w₀ := T q
  have hw₀ : w₀ ∈ domain ψ := coords_mem_domain hxψ
  have haxis : w₀ 1 = 0 ∧ w₀ 2 = 0 ∧ w₀ 3 = 0 := (hstr _ hxψ).1 ((hρK _).1 hq0)
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq ψ
  have hO : domain ψ ∩ param ψ ⁻¹' φ.source ∈ 𝓝[domain ψ] w₀ :=
    overlap_mem_nhdsWithin hψ hw₀ (by simpa [w₀, hT, param_coords hxψ] using param_mem_source hq)
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhdsWithin_iff.1 hO
  obtain ⟨r', hr', hrU⟩ := Metric.isOpen_iff.1 hU w₀ (hUe ▸ hw₀).1
  set s := min r r' / 2 with hs_def
  have hs : 0 < s := half_pos (lt_min hr hr')
  set D := Metric.closedBall w₀ s ∩ {w : Coord | 0 ≤ w 3} with hD
  have hDO : D ⊆ domain ψ ∩ param ψ ⁻¹' φ.source := fun w hw => by
    have hd : dist w w₀ < min r r' :=
      (Metric.mem_closedBall.1 hw.1).trans_lt (half_lt_self (lt_min hr hr'))
    exact hrO ⟨hd.trans_le (min_le_left _ _),
      hUe ▸ ⟨hrU (hd.trans_le (min_le_right _ _)), hw.2⟩⟩
  have hhR : ContDiffOn ℝ 1 (h ∘ R) D :=
    hh.comp (((contDiffOn_coords_param hψ hφ).of_le (by simp)).mono hDO)
      fun w hw => coords_mem_domain (hDO hw).2
  obtain ⟨M, hM⟩ := hhR.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall _ _).inter (convex_halfSpace_ge (f := fun w : Coord => w 3)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0))
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_apply 3)))
  refine ⟨M / c, by positivity, ?_⟩
  have hTc : ContinuousWithinAt T (domain φ) q :=
    ((contDiffOn_coords_param hφ hψ).continuousOn _ ⟨hq, hxψ⟩).mono_of_mem_nhdsWithin
      (overlap_mem_nhdsWithin hφ hq hxψ)
  filter_upwards [overlap_mem_nhdsWithin hφ hq hxψ,
    hTc.preimage_mem_nhdsWithin (Metric.closedBall_mem_nhds w₀ hs)] with z hz hzs
  have hzD : T z ∈ D := ⟨hzs, nonneg_of_mem_domain (coords_mem_domain hz.2)⟩
  set p : Coord := fun μ => if μ = 0 then T z 0 else 0 with hp
  have hpD : p ∈ D := by
    refine ⟨Metric.mem_closedBall.2 ((dist_pi_le_iff hs.le).2 fun μ => ?_), by simp [hp]⟩
    by_cases hμ : μ = 0
    · subst hμ
      simpa [hp] using (dist_le_pi_dist (T z) w₀ 0).trans (Metric.mem_closedBall.1 hzs)
    · simp only [hp, if_neg hμ]
      fin_cases μ
      · exact absurd rfl hμ
      all_goals simp [haxis, hs.le]
  have hp0 : h (R p) = 0 := by
    refine h0 _ (coords_mem_domain (hDO hpD).2) ?_
    rw [param_coords (hDO hpD).2, hρK, hstr _ (param_mem_source (hDO hpD).1),
      coords_param (hDO hpD).1]
    simp [hp]
  have hRT : R (T z) = z := by
    simp only [hR, hT, param_coords hz.2, coords_param hz.1]
  have hdist : dist (T z) p ≤ axisDist (T z) := by
    refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun μ => ?_
    by_cases hμ : μ = 0
    · subst hμ; simp [hp]
    · rw [show p μ = 0 by simp [hp, hμ], Real.dist_eq, sub_zero]
      exact abs_apply_le_axisDist (T z) hμ
  have hkey := hM.dist_le_mul _ hzD _ hpD
  simp only [Function.comp_apply, hRT, hp0, Real.dist_eq, sub_zero] at hkey
  refine hkey.trans ((mul_le_mul_of_nonneg_left hdist M.2).trans ?_)
  have hlow := (hbd (T z) (coords_mem_domain hz.2)).1
  rw [hT, param_coords hz.2] at hlow
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm (axisDist (T z))]
  exact mul_le_mul_of_nonneg_left hlow M.2

omit [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W] in
/-- A smooth function comparable to the square of the distance has no derivative on the link. -/
theorem fderivWithin_eq_zero_of_le_sq (hρ : IsKnotDistance K ρ) {S : W → ℝ} {C : ℝ}
    (hS : ∀ x, 0 ≤ S x ∧ S x ≤ C * ρ x ^ 2) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {q : Coord} (hq : q ∈ domain φ)
    (hq0 : ρ (param φ q) = 0) : fderivWithin ℝ (S ∘ param φ) (domain φ) q = 0 := by
  obtain ⟨-, hρ0, hρK, hρloc⟩ := hρ
  obtain ⟨ψ, hψ, c, C', hxψ, hstr, hc, hbd⟩ := hρloc _ ((hρK _).1 hq0)
  set T : Coord → Coord := fun z => coords ψ (param φ z) with hT
  have hn := overlap_mem_nhdsWithin hφ hq hxψ
  have hTd : DifferentiableWithinAt ℝ T (domain φ) q :=
    (((contDiffOn_coords_param hφ hψ).differentiableOn (by simp)) _
      ⟨hq, hxψ⟩).mono_of_mem_nhdsWithin hn
  have hz : T q 1 = 0 ∧ T q 2 = 0 ∧ T q 3 = 0 := (hstr _ hxψ).1 ((hρK _).1 hq0)
  have hsq : ∀ μ, T q μ = 0 →
      HasFDerivWithinAt (fun z => T z μ ^ 2) (0 : Coord →L[ℝ] ℝ) (domain φ) q := fun μ hμ => by
    simpa [hμ] using ((differentiableWithinAt_pi.1 hTd μ).hasFDerivWithinAt).pow 2
  have hG : HasFDerivWithinAt (fun z => axisDist (T z) ^ 2) (0 : Coord →L[ℝ] ℝ) (domain φ) q := by
    simp only [axisDist_sq]
    simpa using ((hsq 1 hz.1).fun_add (hsq 2 hz.2.1)).fun_add (hsq 3 hz.2.2)
  have hq' : axisDist (T q) ^ 2 = 0 := by rw [axisDist_sq]; simp [hz]
  have hSq : S (param φ q) = 0 :=
    le_antisymm (by simpa [hq0] using (hS (param φ q)).2) (hS _).1
  have h : HasFDerivWithinAt (S ∘ param φ) (0 : Coord →L[ℝ] ℝ) (domain φ) q := by
    rw [hasFDerivWithinAt_iff_isLittleO] at hG ⊢
    simp only [hq', sub_zero, zero_apply] at hG
    simp only [Function.comp_apply, hSq, sub_zero, zero_apply]
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound (|C| * C' ^ 2) ?_) hG
    filter_upwards [hn] with z hz
    have h2 := (hbd (T z) (coords_mem_domain hz.2)).2
    rw [hT, param_coords hz.2] at h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hS _).1,
      abs_of_nonneg (sq_nonneg (axisDist (T z)))]
    refine (hS _).2.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hρ0 _) h2 2) (abs_nonneg C)).trans_eq ?_))
    ring
  exact h.fderivWithin (uniqueDiffOn_domain φ q hq)

omit [CompactSpace W] [T2Space W] in
/-- A distance to a link is positive above `y = 0`. -/
theorem IsKnotDistance.pos_of_mem_domain (hρ : IsKnotDistance K ρ)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} (hz : z ∈ domain φ) (hz3 : 0 < z 3) :
    0 < ρ (param φ z) := by
  refine lt_of_le_of_ne (hρ.2.1 _) fun h => ?_
  obtain ⟨ψ, hψ, c', C', hxψ, hstr, -⟩ := hρ.2.2.2 _ ((hρ.2.2.1 _).1 h.symm)
  have h3 := ((hstr _ hxψ).1 ((hρ.2.2.1 _).1 h.symm)).2.2
  exact absurd h3 ((coords_param_pos_iff hφ hψ hz hxψ).2 hz3).ne'

/-- **The logarithmic weight of a link exists.** -/
theorem exists_isLogWeight (hρ : IsKnotDistance K ρ) (κ : ℝ) :
    ∃ f : W → ℝ, IsLogWeight ρ κ f := by
  obtain ⟨S, hS, c, C, hc, hC, hcC⟩ := exists_sq_knotDistance hρ
  have hS0 : ∀ x, 0 ≤ S x := fun x => le_trans (by positivity) (hcC x).1
  have hSD : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W,
      ContDiffOn ℝ ∞ (S ∘ param φ) (domain φ) := fun φ hφ =>
    contMDiffOn_iff_contDiffOn.1 (hS.comp_contMDiffOn (contMDiffOn_param hφ))
  have hρpos : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ z ∈ domain φ, 0 < z 3 →
      0 < ρ (param φ z) := fun φ hφ z hz hz3 => hρ.pos_of_mem_domain hφ hz hz3
  have hSpos : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ z ∈ domain φ, 0 < z 3 →
      0 < S (param φ z) := fun φ hφ z hz hz3 =>
    (mul_pos hc (pow_pos (hρpos φ hφ z hz hz3) 2)).trans_le (hcC _).1
  set f : W → ℝ := fun x => κ / 2 * Real.log (S x) with hf
  have hgrad : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ z ∈ domain φ, 0 < z 3 → ∀ μ,
      chartGrad φ f z μ = κ / 2 *
        ((S (param φ z))⁻¹ * fderivWithin ℝ (S ∘ param φ) (domain φ) z (Pi.single μ 1)) := by
    intro φ hφ z hz hz3 μ
    have hn : domain φ ∈ 𝓝 z :=
      mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hz3⟩) inter_subset_left
    have hd : HasFDerivAt (S ∘ param φ) (fderivWithin ℝ (S ∘ param φ) (domain φ) z) z :=
      (((hSD φ hφ).differentiableOn (by simp)) z hz).hasFDerivWithinAt.hasFDerivAt hn
    have h := (hd.log (hSpos φ hφ z hz hz3).ne').const_mul (κ / 2)
    rw [chartGrad, show f ∘ param φ = fun w => κ / 2 * Real.log ((S ∘ param φ) w) from rfl,
      h.fderiv]
    simp
  have hdS : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ μ : Fin 4,
      ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (S ∘ param φ) (domain φ) z (Pi.single μ 1))
        (domain φ) := fun φ hφ μ =>
    ((hSD φ hφ).fderivWithin (uniqueDiffOn_domain φ) le_rfl).clm_apply contDiffOn_const
  refine ⟨f, ⟨fun φ hφ => ?_, fun φ hφ L hL hLd => ?_, fun φ hφ L hL hLd hLρ => ?_,
    ⟨|κ| / 2 * (|Real.log c| + |Real.log C|), fun φ hφ z hz hz3 => ?_⟩⟩⟩
  · exact (((hSD φ hφ).mono inter_subset_left).log
      fun z hz => (hSpos φ hφ z hz.1 hz.2).ne').const_smul (κ / 2)
  · set L' := L ∩ {z : Coord | 0 ≤ z 3}
    have hL' : IsCompact L' := hL.inter_right (isClosed_le continuous_const (continuous_apply 3))
    set Q := fun (s : Set Coord) => ∃ B : ℝ, ∀ z ∈ s, 0 < z 3 → ∀ μ : Fin 4,
      z 3 * |fderivWithin ℝ (S ∘ param φ) (domain φ) z (Pi.single μ 1)| ≤ B * S (param φ z)
    suffices hQ : Q L' by
      obtain ⟨B, hB⟩ := hQ
      refine ⟨|κ| / 2 * |B|, fun z hz hz3 μ => ?_⟩
      have hzd : z ∈ domain φ := hLd ⟨hz, hz3.le⟩
      have hp := hSpos φ hφ z hzd hz3
      rw [hgrad φ hφ z hzd hz3 μ, abs_mul, abs_mul, abs_inv, abs_of_pos hp, abs_div,
        abs_two, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_left_comm, inv_mul_le_iff₀ hp, mul_comm (S (param φ z))]
      exact (hB z ⟨hz, hz3.le⟩ hz3 μ).trans (mul_le_mul_of_nonneg_right (le_abs_self B) hp.le)
    refine hL'.induction_on ⟨0, fun z hz => hz.elim⟩ (fun s t hst => ?_) (fun s t hs ht => ?_)
      fun q hq => ?_
    · exact fun ⟨B, hB⟩ => ⟨B, fun z hz => hB z (hst hz)⟩
    · obtain ⟨B₁, hB₁⟩ := hs
      obtain ⟨B₂, hB₂⟩ := ht
      refine ⟨max B₁ B₂, fun z hz hz3 μ => ?_⟩
      rcases hz with hz | hz
      · exact (hB₁ z hz hz3 μ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hS0 _))
      · exact (hB₂ z hz hz3 μ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hS0 _))
    have hqd : q ∈ domain φ := hLd hq
    have hsub : 𝓝[L'] q ≤ 𝓝[domain φ] q := nhdsWithin_mono _ hLd
    by_cases hq0 : ρ (param φ q) = 0
    · obtain ⟨B₁, hB₁0, hB₁⟩ := exists_le_knotDistance hρ hφ hqd hq0 (h := fun z => z 3)
        (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn fun z hz hz0 => by
          by_contra hne
          exact (hρpos φ hφ z hz (lt_of_le_of_ne (nonneg_of_mem_domain hz) (Ne.symm hne))).ne' hz0
      choose B₂ hB₂0 hB₂ using fun μ : Fin 4 => exists_le_knotDistance hρ hφ hqd hq0
        ((hdS φ hφ μ).of_le (by simp)) fun z hz hz0 => by
          simp [fderivWithin_eq_zero_of_le_sq hρ (fun x => ⟨hS0 x, (hcC x).2⟩) hφ hz hz0]
      refine ⟨{z | |z 3| ≤ B₁ * ρ (param φ z) ∧ ∀ μ,
        |fderivWithin ℝ (S ∘ param φ) (domain φ) z (Pi.single μ 1)| ≤ B₂ μ * ρ (param φ z)},
        hsub (hB₁.and (eventually_all.2 hB₂)), ⟨B₁ * (∑ μ, B₂ μ) / c, fun z hz hz3 μ => ?_⟩⟩
      have hρz := hρ.2.1 (param φ z)
      have h1 : z 3 ≤ B₁ * ρ (param φ z) := (le_abs_self _).trans hz.1
      refine (mul_le_mul h1 (hz.2 μ) (abs_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      have h2 := mul_le_mul_of_nonneg_left (hcC (param φ z)).1
        (mul_nonneg hB₁0 (Finset.sum_nonneg fun ν (_ : ν ∈ Finset.univ) => hB₂0 ν))
      have h3 : B₂ μ ≤ ∑ ν, B₂ ν :=
        Finset.single_le_sum (fun ν _ => hB₂0 ν) (Finset.mem_univ μ)
      nlinarith [mul_le_mul_of_nonneg_left h3
        (show (0 : ℝ) ≤ c * (B₁ * ρ (param φ z) ^ 2) by positivity)]
    · have hSq : S (param φ q) ≠ 0 :=
        ((mul_pos hc (by positivity)).trans_le (hcC _).1).ne'
      have hm : ContinuousWithinAt (fun z : Coord => ∑ μ, z 3 *
          |fderivWithin ℝ (S ∘ param φ) (domain φ) z (Pi.single μ 1)| / S (param φ z))
          (domain φ) q :=
        (tendsto_finsetSum _ fun μ _ => ((((continuous_apply (3 : Fin 4)).continuousWithinAt).mul
          ((hdS φ hφ μ).continuousOn q hqd).abs).div ((hSD φ hφ).continuousOn q hqd) hSq).tendsto)
      obtain ⟨B, hB⟩ := (hm.tendsto.eventually (eventually_lt_nhds (lt_add_one _))).exists_mem
      refine ⟨B ∩ domain φ, hsub (inter_mem hB.1 self_mem_nhdsWithin), (∑ μ, q 3 *
        |fderivWithin ℝ (S ∘ param φ) (domain φ) q (Pi.single μ 1)| / S (param φ q)) + 1,
        fun z hz hz3 μ => ?_⟩
      rcases (hS0 (param φ z)).eq_or_lt with h0 | hp
      · exact absurd h0.symm (hSpos φ hφ z hz.2 hz3).ne'
      · rw [← div_le_iff₀ hp]
        refine le_trans ?_ (hB.2 z hz.1).le
        exact Finset.single_le_sum (f := fun ν => z 3 *
          |fderivWithin ℝ (S ∘ param φ) (domain φ) z (Pi.single ν 1)| / S (param φ z))
          (fun ν _ => div_nonneg (mul_nonneg hz3.le (abs_nonneg _)) (hS0 _)) (Finset.mem_univ μ)
  · set L' := L ∩ {z : Coord | 0 ≤ z 3}
    have hne : ∀ z ∈ L', S (param φ z) ≠ 0 := fun z hz =>
      ((mul_pos hc (pow_pos (lt_of_le_of_ne (hρ.2.1 _) (Ne.symm (hLρ z hz.1 hz.2))) 2)).trans_le
        (hcC _).1).ne'
    obtain ⟨B, hB⟩ := (hL.inter_right
      (isClosed_le continuous_const (continuous_apply (3 : Fin 4)))).exists_bound_of_continuousOn
      (f := fun z μ => (S (param φ z))⁻¹ *
        fderivWithin ℝ (S ∘ param φ) (domain φ) z (Pi.single μ 1))
      (continuousOn_pi.2 fun μ => (((hSD φ hφ).continuousOn.mono hLd).inv₀ hne).mul
        ((hdS φ hφ μ).continuousOn.mono hLd))
    refine ⟨|κ / 2| * B, fun z hz hz3 μ => ?_⟩
    rw [hgrad φ hφ z (hLd ⟨hz, hz3.le⟩) hz3 μ, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (fun μ => (S (param φ z))⁻¹ *
      fderivWithin ℝ (S ∘ param φ) (domain φ) z (Pi.single μ 1)) μ).trans (hB z ⟨hz, hz3.le⟩))
  · have hr := hρpos φ hφ z hz hz3
    set r := ρ (param φ z)
    have hp := hSpos φ hφ z hz hz3
    have e : f (param φ z) - κ * Real.log r = κ / 2 * Real.log (S (param φ z) / r ^ 2) := by
      rw [Real.log_div hp.ne' (pow_ne_zero 2 hr.ne'), Real.log_pow]
      simp only [hf]
      push_cast
      ring
    rw [e, abs_mul, abs_div, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : Real.log c ≤ Real.log (S (param φ z) / r ^ 2) :=
      Real.log_le_log hc ((le_div_iff₀ (pow_pos hr 2)).2 (hcC _).1)
    have h2 : Real.log (S (param φ z) / r ^ 2) ≤ Real.log C :=
      Real.log_le_log (div_pos hp (pow_pos hr 2)) ((div_le_iff₀ (pow_pos hr 2)).2 (hcC _).2)
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)],
      by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩

end KapustinWitten

end
