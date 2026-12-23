/-
A smooth invariant curve along a translated real factor.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Translation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A smooth axis

If a cyclic group acts by smooth isometries and translates the coordinate `b` of a split real
factor, some smooth invariant curve has `b` as its parameter (`LocalModels.exists_smooth_axis`):
a smooth path from a point to its translate, pushed along the factor.

## Main results

* `LocalModels.exists_contMDiff_path`: smooth paths that are constant near their ends.
* `LocalModels.exists_smooth_axis`: the axis.
-/

open Set Filter Bundle Metric Topology
open scoped ContDiff Manifold ENNReal

set_option maxSynthPendingDepth 3

namespace LocalModels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any two points of a connected manifold are joined by a smooth curve that is constant outside
the unit interval. -/
theorem exists_contMDiff_path {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y] [PreconnectedSpace Y] (x y : Y) :
    ∃ σ : ℝ → Y, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ σ ∧ (∀ t ≤ 0, σ t = x) ∧ ∀ t, 1 ≤ t → σ t = y := by
  set R : Y → Y → Prop := fun a c =>
    ∃ σ : ℝ → Y, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ σ ∧ (∀ t ≤ 0, σ t = a) ∧ ∀ t, 1 ≤ t → σ t = c
  have htrans : ∀ a c d, R a c → R c d → R a d := by
    rintro a c d ⟨σ, hσ, hσa, hσc⟩ ⟨τ, hτ, hτc, hτd⟩
    refine ⟨fun t => if t < 1 / 2 then σ (3 * t) else τ (3 * t - 2), fun t => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · rcases lt_or_ge t (1 / 2) with h | h
      · refine ((hσ.comp ((contDiff_const (c := (3 : ℝ))).mul contDiff_id).contMDiff) t).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h] with s hs
        simp only [Function.comp_apply, id, if_pos (show s < 1 / 2 from hs)]
      · refine ((hτ.comp (((contDiff_const (c := (3 : ℝ))).mul contDiff_id).sub
          (contDiff_const (c := (2 : ℝ)))).contMDiff)
          t).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (show 1 / 3 < t by linarith)] with s hs
        simp only [Function.comp_apply, id]
        split_ifs with hs'
        · rw [hσc _ (by linarith [mem_Ioi.1 hs]), hτc _ (by linarith)]
        · rfl
    · show (if _ then _ else _) = a
      rw [if_pos (by linarith)]
      exact hσa _ (by linarith)
    · show (if _ then _ else _) = d
      rw [if_neg (by linarith)]
      exact hτd _ (by linarith)
  have hsymm : ∀ a c, R a c → R c a := by
    rintro a c ⟨σ, hσ, hσa, hσc⟩
    exact ⟨fun t => σ (1 - t), hσ.comp (contDiff_const.sub contDiff_id).contMDiff,
      fun t ht => hσc _ (by linarith), fun t ht => hσa _ (by linarith)⟩
  have hlocal : ∀ z, ∀ᶠ w in 𝓝 z, R z w := fun z => by
    set e := chartAt E z
    have hze : z ∈ e.source := mem_chart_source E z
    have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Y :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas E z)
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hze)
    filter_upwards [e.open_source.mem_nhds hze,
      (e.continuousAt hze).preimage_mem_nhds (ball_mem_nhds _ hδ)] with w hw hwb
    have hmem : ∀ t, e z + Real.smoothTransition t • (e w - e z) ∈ e.target := fun t =>
      hsub ((convex_ball (e z) δ).add_smul_sub_mem (mem_ball_self hδ) hwb
        ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
    refine ⟨fun t => e.symm (e z + Real.smoothTransition t • (e w - e z)),
      (contMDiffOn_symm_of_mem_maximalAtlas hem).comp_contMDiff (contDiff_const.add
        (Real.smoothTransition.contDiff.smul contDiff_const)).contMDiff hmem,
      fun t ht => ?_, fun t ht => ?_⟩
    · dsimp only
      rw [Real.smoothTransition.zero_of_nonpos ht, zero_smul, add_zero, e.left_inv hze]
    · dsimp only
      rw [Real.smoothTransition.one_of_one_le ht, one_smul, add_sub_cancel, e.left_inv hw]
  have hclopen : IsClopen {c | R x c} := ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz =>
      (hlocal z).mono fun w hw hxw => hz (htrans _ _ _ hxw (hsymm _ _ hw))),
    isOpen_iff_mem_nhds.2 fun z hz => (hlocal z).mono fun w hw => htrans _ _ _ hz hw⟩
  exact (hclopen.eq_univ ⟨x, (hlocal x).self_of_nhds⟩).ge (mem_univ y)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [MetricSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : Y => TangentSpace 𝓘(ℝ, E) x))
  {b : Y → ℝ} {P : Y → Y}

/-- **A smooth axis.** A cyclic group of smooth isometries that translates the coordinate of a
split real factor has a smooth invariant curve with that coordinate as parameter. -/
theorem exists_smooth_axis [PreconnectedSpace Y] {G : Type*} [Group G] [MulAction G Y]
    [IsIsometricSMul G Y] [IsCyclic G] [Nontrivial G]
    (hd : letI : RiemannianBundle (fun x : Y => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : Y, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (hsq : ∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ x u, ∃ y, b y = u ∧ P y = P x) {o : Y} (ho : b o = 0)
    (heq : ∀ (k : G) y, b (k • y) = b y + b (k • o)) (hne : ∀ k : G, b (k • o) = 0 → k = 1)
    (hsmooth : ∀ k : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (k • · : Y → Y)) :
    ∃ (a : ℝ) (c : ℝ → Y), 0 < a ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c ∧ (∀ t, b (c t) = t) ∧
      (∀ t, ∃ k : G, c (t + a) = k • c t) ∧ ∀ (k : G) t, ∃ n : ℤ, k • c t = c (t + n * a) := by
  obtain ⟨T, hT, hTbP⟩ := exists_smooth_translation g hd hsq hsurj
  have hext : ∀ {x y : Y}, b x = b y → P x = P y → x = y := fun {x y} h1 h2 => by
    rw [← dist_eq_zero, ← sq_eq_zero_iff, hsq, h1, h2]
    simp
  have hT0 : ∀ y, T 0 y = y := fun y => hext (by rw [(hTbP 0 y).1, add_zero]) (hTbP 0 y).2
  have hTk : ∀ (k : G) s y, T s (k • y) = k • T s y := fun k s y => by
    refine hext (by rw [(hTbP s _).1, heq, heq k (T s y), (hTbP s y).1]; ring) ?_
    rw [(hTbP s _).2]
    have h1 := hsq (k • T s y) (k • y)
    rw [dist_smul, hsq, (hTbP s y).2, dist_self, heq, heq k y] at h1
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm
  -- a generator that moves upwards
  obtain ⟨γ, hγ, ha⟩ : ∃ γ : G, (∀ k, k ∈ Subgroup.zpowers γ) ∧ 0 < b (γ • o) := by
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := G)
    rcases lt_trichotomy (b (γ • o)) 0 with h | h | h
    · refine ⟨γ⁻¹, fun k => by rw [Subgroup.zpowers_inv]; exact hγ k, ?_⟩
      have := heq γ (γ⁻¹ • o)
      rw [smul_inv_smul, ho] at this
      linarith
    · obtain ⟨k, hk⟩ := exists_ne (1 : G)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hγ k)
      exact absurd (by rw [hne γ h, one_zpow]) hk
    · exact ⟨γ, hγ, h⟩
  set a := b (γ • o)
  have hpow : ∀ n : ℤ, b ((γ ^ n) • o) = n * a := fun n => by
    induction n using Int.induction_on with
    | zero => simp [ho]
    | succ i ih => rw [zpow_add_one, mul_smul, heq, ih]; push_cast; ring
    | pred i ih =>
      have h := heq (γ ^ (-(i : ℤ) - 1)) (γ • o)
      rw [← mul_smul, ← zpow_add_one, show -(i : ℤ) - 1 + 1 = -i by ring, ih] at h
      push_cast at h ⊢
      linarith
  -- one period, pushed along the factor
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := exists_contMDiff_path (E := E) o (γ • o)
  set h : ℝ → Y := fun t => σ (3 * (t / a) - 1)
  have hh : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ h :=
    hσ.comp (((contDiff_const (c := (3 : ℝ))).mul (contDiff_id.div_const a)).sub
      (contDiff_const (c := (1 : ℝ)))).contMDiff
  set α : ℝ → Y := fun t => T (t - b (h t)) (h t)
  have hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ α :=
    hT.comp (((contDiff_fst.sub contDiff_snd).contMDiff.comp (contMDiff_id.prodMk_space
      ((Riemannian.contMDiff_of_splitting g hd hsq hsurj).comp hh))).prodMk hh)
  have hαb : ∀ t, b (α t) = t := fun t => by rw [(hTbP _ _).1]; ring
  have hα0 : ∀ t ≤ a / 3, α t = T t o := fun t ht => by
    have : h t = o := hσ0 _ (by rw [sub_nonpos, mul_div, div_le_one ha]; linarith)
    simp only [α, this, ho, sub_zero]
  have hα1 : ∀ t, 2 * a / 3 ≤ t → α t = γ • T (t - a) o := fun t ht => by
    have : h t = γ • o := hσ1 _ (by rw [le_sub_iff_add_le, mul_div, le_div_iff₀ ha]; linarith)
    simp only [α, this]
    exact hTk γ (t - a) o
  set c : ℝ → Y := fun t => (γ ^ ⌊t / a⌋) • α (t - ⌊t / a⌋ * a)
  have hshift : ∀ (k : G) t, c (t + b (k • o)) = k • c t := fun k t => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hγ k)
    have hfl : ⌊(t + b (γ ^ m • o)) / a⌋ = ⌊t / a⌋ + m := by
      rw [hpow, add_div, mul_div_cancel_right₀ _ ha.ne', Int.floor_add_intCast]
    simp only [c, hfl]
    rw [← mul_smul, ← zpow_add, add_comm m, hpow]
    congr 2
    push_cast
    ring
  refine ⟨a, c, ha, fun t => ?_, fun t => ?_, fun t => ⟨γ, hshift γ t⟩, fun k t => by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hγ k)
    exact ⟨n, by rw [← hpow, hshift]⟩⟩
  · set n := ⌊t / a⌋
    have hn1 : (n : ℝ) * a ≤ t := (le_div_iff₀ ha).1 (Int.floor_le _)
    have hn2 : t < (n + 1) * a := (div_lt_iff₀ ha).1 (Int.lt_floor_add_one _)
    refine (((hsmooth (γ ^ n)).comp (hα.comp (contDiff_id.sub contDiff_const).contMDiff))
      t).congr_of_eventuallyEq (f := fun s => (γ ^ n) • α (s - n * a)) ?_
    filter_upwards [Ioo_mem_nhds (show n * a - a / 3 < t by linarith) hn2] with s hs
    rcases le_or_gt ((n : ℝ) * a) s with h' | h'
    · have : ⌊s / a⌋ = n := Int.floor_eq_iff.2 ⟨(le_div_iff₀ ha).2 h', (div_lt_iff₀ ha).2 hs.2⟩
      simp only [c, this]
    · have : ⌊s / a⌋ = n - 1 := Int.floor_eq_iff.2 (by
        push_cast
        exact ⟨(le_div_iff₀ ha).2 (by linarith [hs.1]), (div_lt_iff₀ ha).2 (by linarith)⟩)
      simp only [c, this]
      rw [hα1 _ (by push_cast; linarith [hs.1]), hα0 (s - n * a) (by linarith), ← mul_smul,
        ← zpow_add_one, sub_add_cancel]
      congr 2
      push_cast
      ring
  · simp only [c]
    rw [heq, hαb, hpow]
    ring

end LocalModels
