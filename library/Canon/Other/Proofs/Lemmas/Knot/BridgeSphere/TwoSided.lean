import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Two-sided closed sets separate simply connected spaces

A connected closed set which near itself is the zero set of a real function is, in a simply
connected space, the zero set of a function on the whole space with the same signs near it: the
circle-valued map that turns once across the set lifts to the line.

## Main result

* `Canon.exists_sign_of_twoSided`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon

/-- In a simply connected space let the connected closed set `D` be the zero set of `g` in the
open set `V` around it. A continuous function vanishes exactly on `D` and has near it the signs
of `g`. -/
theorem exists_sign_of_twoSided {X : Type*} [MetricSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {D V : Set X} {g : X → ℝ} (hD : IsClosed D)
    (hDc : IsPreconnected D) (hne : D.Nonempty) (hV : IsOpen V) (hDV : D ⊆ V)
    (hg : ContinuousOn g V) (hzero : ∀ x ∈ V, g x = 0 ↔ x ∈ D) :
    ∃ (Z : X → ℝ) (W : Set X), Continuous Z ∧ (∀ x, Z x = 0 ↔ x ∈ D) ∧ IsOpen W ∧ D ⊆ W ∧
      W ⊆ V ∧ ∀ x ∈ W, (0 < Z x ↔ 0 < g x) ∧ (Z x < 0 ↔ g x < 0) := by
  classical
  rcases Set.eq_empty_or_nonempty Vᶜ with he | hVc
  · have hVu : V = univ := compl_empty_iff.1 he
    exact ⟨g, univ, continuousOn_univ.1 (hVu ▸ hg), fun x => hzero x (hVu ▸ mem_univ x),
      isOpen_univ, subset_univ _, hVu ▸ Subset.rfl, fun x _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  set q : X → ℝ := fun x => max (infDist x Vᶜ - infDist x D) 0 with hqdef
  have hq : Continuous q :=
    ((continuous_infDist_pt _).sub (continuous_infDist_pt _)).max continuous_const
  have hq0 : ∀ x, 0 ≤ q x := fun x => le_max_right _ _
  have hqV : ∀ x, x ∉ V → q x = 0 := fun x hx => by
    simp [hqdef, infDist_zero_of_mem (show x ∈ Vᶜ from hx), infDist_nonneg]
  have hqD : ∀ x ∈ D, 0 < q x := fun x hx => by
    have h : 0 < infDist x Vᶜ :=
      (hV.isClosed_compl.notMem_iff_infDist_pos hVc).1 fun h => h (hDV hx)
    simp [hqdef, infDist_zero_of_mem hx, h]
  set h : X → ℝ := fun x => g x / (|g x| + q x) with hhdef
  have hden : ∀ x ∈ V, 0 < |g x| + q x := fun x hx => by
    by_cases hx0 : g x = 0
    · linarith [hqD x ((hzero x hx).1 hx0), abs_nonneg (g x)]
    · linarith [abs_pos.2 hx0, hq0 x]
  have hh : ContinuousOn h V :=
    hg.div (hg.abs.add hq.continuousOn) fun x hx => (hden x hx).ne'
  have hhalf : ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨-1, by norm_num⟩
  set θ : X → AddCircle (1 : ℝ) := fun x =>
    if x ∈ V then ((h x / 2 : ℝ) : AddCircle (1 : ℝ)) else ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    with hθdef
  have hθ : Continuous θ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ V
    · have : θ =ᶠ[𝓝 x] fun y => ((h y / 2 : ℝ) : AddCircle (1 : ℝ)) :=
        eventually_of_mem (hV.mem_nhds hx) fun y hy => if_pos hy
      exact (((AddCircle.continuous_mk' 1).continuousAt.comp
        ((hh.continuousAt (hV.mem_nhds hx)).div_const 2))).congr this.symm
    · have hfar : ∀ᶠ y in 𝓝 x, infDist y Vᶜ < infDist y D := by
        refine (continuous_infDist_pt _).continuousAt.eventually_lt
          (continuous_infDist_pt _).continuousAt ?_
        rw [infDist_zero_of_mem (show x ∈ Vᶜ from hx)]
        exact (hD.notMem_iff_infDist_pos hne).1 fun h => hx (hDV h)
      refine (continuousAt_const (y := ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))).congr ?_
      filter_upwards [hfar] with y hy
      have hy0 : q y = 0 := by simp [hqdef, hy.le]
      by_cases hyV : y ∈ V
      · have hgy : g y ≠ 0 := fun h0 => (hqD y ((hzero y hyV).1 h0)).ne' hy0
        rw [hθdef]
        simp only [hyV, if_true, hhdef, hy0, add_zero]
        rcases hgy.lt_or_gt with h1 | h1
        · rw [abs_of_neg h1, div_neg, div_self hgy, neg_div, hhalf]
        · rw [abs_of_pos h1, div_self hgy]
      · simp [hθdef, hyV]
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨Θ, ⟨hΘ0, hΘ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨θ, hθ⟩ x₀ 0 (by simp [hθdef, hDV hx₀, hhdef, (hzero x₀ (hDV hx₀)).2 hx₀])
  have hΘ' : ∀ x, ((Θ x : ℝ) : AddCircle (1 : ℝ)) = θ x := fun x => congrFun hΘ x
  have hθD : ∀ x ∈ D, θ x = 0 := fun x hx => by
    simp [hθdef, hDV hx, hhdef, (hzero x (hDV hx)).2 hx]
  have hint : ∀ x, θ x = 0 ↔ ∃ n : ℤ, Θ x = n := fun x => by
    rw [← hΘ', AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have hD0 : ∀ x ∈ D, Θ x = 0 := fun x hx => by
    obtain ⟨n, hn⟩ := (hint x).1 (hθD x hx)
    by_contra hne'
    have hn0 : n ≠ 0 := fun h => hne' (by simp [hn, h])
    have himg := (hDc.image Θ Θ.continuous.continuousOn).ordConnected
    rcases hn0.lt_or_gt with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      obtain ⟨y, hy, hy'⟩ := himg.out (mem_image_of_mem Θ hx) (mem_image_of_mem Θ hx₀)
        (show (-(1 / 2) : ℝ) ∈ Icc (Θ x) (Θ x₀) by rw [hΘ0, hn]; constructor <;> linarith)
      obtain ⟨k, hk⟩ := (hint y).1 (hθD y hy)
      have : (2 * k : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = -1)
      omega
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      obtain ⟨y, hy, hy'⟩ := himg.out (mem_image_of_mem Θ hx₀) (mem_image_of_mem Θ hx)
        (show ((1 / 2) : ℝ) ∈ Icc (Θ x₀) (Θ x) by rw [hΘ0, hn]; constructor <;> linarith)
      obtain ⟨k, hk⟩ := (hint y).1 (hθD y hy)
      have : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
      omega
  have habs : ∀ x ∈ V, 0 < q x → |h x| < 1 := fun x hx hqx => by
    rw [hhdef, abs_div, abs_of_pos (hden x hx), div_lt_one (hden x hx)]
    linarith
  refine ⟨Θ, {x | 0 < q x ∧ |Θ x| < 1 / 2}, Θ.continuous, fun x => ⟨fun hx => ?_, hD0 x⟩,
    (isOpen_lt continuous_const hq).inter (isOpen_lt Θ.continuous.abs continuous_const),
    fun x hx => ⟨hqD x hx, by simp [hD0 x hx]⟩,
    fun x hx => by_contra fun h => hx.1.ne' (hqV x h), fun x ⟨hqx, hΘx⟩ => ?_⟩
  · have hθx : θ x = 0 := by rw [← hΘ' x, hx]; rfl
    by_cases hxV : x ∈ V
    · rw [hθdef] at hθx
      simp only [hxV, if_true, AddCircle.coe_eq_zero_iff] at hθx
      obtain ⟨n, hn⟩ := hθx
      simp only [zsmul_eq_mul, mul_one] at hn
      have hle : |h x| ≤ 1 := by
        rw [hhdef, abs_div, abs_of_pos (hden x hxV), div_le_one (hden x hxV)]
        linarith [hq0 x]
      rw [abs_le] at hle
      have hn0 : n = 0 := by
        have h1 : (n : ℝ) < 1 := by linarith [hle.2]
        have h2 : (-1 : ℝ) < n := by linarith [hle.1]
        have : n < 1 := by exact_mod_cast h1
        have : -1 < n := by exact_mod_cast h2
        omega
      have : g x / (|g x| + q x) = 0 := by
        have : h x = 0 := by simp [hn0] at hn; linarith
        exact this
      exact (hzero x hxV).1 (by simpa [(hden x hxV).ne'] using this)
    · rw [hθdef] at hθx
      simp only [hxV, if_false, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one] at hθx
      obtain ⟨n, hn⟩ := hθx
      have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
      omega
  · have hxV : x ∈ V := by_contra fun h => hqx.ne' (hqV x h)
    have e : Θ x = h x / 2 := by
      have hh1 := abs_lt.1 (habs x hxV hqx)
      obtain ⟨hl, hr⟩ := abs_lt.1 hΘx
      refine (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := -(1 / 2))
        ⟨hl.le, by linarith⟩ ⟨by linarith [hh1.1], by linarith [hh1.2]⟩).1 ?_
      rw [hΘ' x, hθdef]
      simp [hxV]
    rw [e, hhdef]
    simp only
    constructor
    · rw [div_pos_iff_of_pos_right two_pos, div_pos_iff_of_pos_right (hden x hxV)]
    · rw [div_neg_iff, div_neg_iff]
      constructor
      · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
        · linarith
        · rcases h1 with ⟨-, h2⟩ | ⟨h1, -⟩
          · linarith [hden x hxV]
          · exact h1
      · exact fun h => Or.inr ⟨Or.inr ⟨h, hden x hxV⟩, two_pos⟩

end Canon
