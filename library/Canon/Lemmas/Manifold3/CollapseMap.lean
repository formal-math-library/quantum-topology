/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.CircleDegree

/-!
# The collapse map of a bicollar

Let `S` be a compact subset of a Hausdorff space `M` with a bicollar: an embedding `h` of
`S × [-1, 1]` onto a neighbourhood of `S` with `h (x, 0) = x`.  Collapsing the complement of a
thinner bicollar to a point and wrapping the interval direction once around the circle gives a
continuous map `f : M → S¹` with `f = -1` exactly on `S`.

If the two ends `h (x₀, 1)` and `h (x₀, -1)` of one fibre of the bicollar can be joined in the
complement of `S`, in the sense that they lie in a set `B` with `B \ S` preconnected, then `f`
has no continuous logarithm: along the fibre a logarithm would grow by `2π`, while on `B \ S` it
avoids the values `π + 2πℤ`.

## Main results

* `Manifold3.exists_map_circle_of_bicollar`: the collapse map of a bicollar whose fibre ends are
  joined outside `S` has no continuous logarithm.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A bicollar of a compact set contains a thinner bicollar in its interior: for some
`ε` in `(0, 1]`, the points `h (x, t)` with `|t| ≤ ε` are interior points of the image of `h`. -/
private theorem exists_pos_forall_mem_interior_range {S : Set M} (hS : IsCompact S)
    (h : S × Icc (-1 : ℝ) 1 → M) (hh : Continuous h)
    (h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) (hn : range h ∈ 𝓝ˢ S) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (x : S) (t : Icc (-1 : ℝ) 1), |(t : ℝ)| ≤ ε → h (x, t) ∈ interior (range h) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hopen : IsOpen (h ⁻¹' interior (range h)) := isOpen_interior.preimage hh
  have hsub : (univ : Set S) ×ˢ ({⟨0, by norm_num⟩} : Set (Icc (-1 : ℝ) 1)) ⊆
      h ⁻¹' interior (range h) := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have ht' : (t : ℝ) = 0 := congrArg Subtype.val ht
    show h (x, t) ∈ interior (range h)
    rw [h0 x t ht']
    exact (subset_interior_iff_mem_nhdsSet.2 hn) x.2
  obtain ⟨u, v, -, hv, hsu, htv, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv _ (htv rfl)
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun x t ht => ?_⟩
  have htv' : t ∈ v := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
    have := min_le_left (δ / 2) 1
    linarith
  exact huv (mk_mem_prod (hsu (mem_univ x)) htv')

/-- The angle of the collapse map at the level `s` of a bicollar of thickness `1`: it grows
from `0` at `s ≤ -1` to `2π` at `s ≥ 1`. -/
private noncomputable def collapseAngle (s : ℝ) : ℝ := Real.pi * (1 + max (-1) (min 1 s))

/-- The angle of the collapse map depends continuously on the level. -/
private theorem continuous_collapseAngle : Continuous collapseAngle := by
  unfold collapseAngle
  fun_prop

/-- At the middle level the angle of the collapse map is `π`. -/
private theorem collapseAngle_zero : collapseAngle 0 = Real.pi := by
  simp [collapseAngle]

/-- Above the level `1` the angle of the collapse map is `2π`. -/
private theorem collapseAngle_of_one_le {s : ℝ} (hs : 1 ≤ s) : collapseAngle s = 2 * Real.pi := by
  rw [collapseAngle, min_eq_left hs, max_eq_right (by norm_num)]
  ring

/-- Below the level `-1` the angle of the collapse map is `0`. -/
private theorem collapseAngle_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : collapseAngle s = 0 := by
  rw [collapseAngle, min_eq_right (by linarith), max_eq_left hs]
  ring

/-- The collapse map takes the value `-1` only at the middle level. -/
private theorem eq_zero_of_exp_collapseAngle {s : ℝ}
    (hs : Circle.exp (collapseAngle s) = Circle.exp Real.pi) : s = 0 := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hs
  have hpi := Real.pi_pos
  have hc : max (-1) (min 1 s) = 2 * m := by
    have : Real.pi * max (-1) (min 1 s) = Real.pi * (2 * m) := by
      unfold collapseAngle at hm
      linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hc1 : (-1 : ℝ) ≤ max (-1) (min 1 s) := le_max_left _ _
  have hc2 : max (-1) (min 1 s) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hm0 : m = 0 := by
    rw [hc] at hc1 hc2
    have h3 : (-1 : ℝ) < m := by linarith
    have h4 : (m : ℝ) < 1 := by linarith
    have h3' : (-1 : ℤ) < m := by exact_mod_cast h3
    have h4' : m < 1 := by exact_mod_cast h4
    omega
  rw [hm0] at hc
  rcases max_choice (-1 : ℝ) (min 1 s) with h | h
  · rw [h] at hc
    norm_num at hc
  · rw [h] at hc
    rcases min_choice (1 : ℝ) s with h' | h'
    · rw [h'] at hc
      norm_num at hc
    · rw [h'] at hc
      simpa using hc

/-- The value `1` of the collapse map is not `-1`. -/
private theorem exp_zero_ne_exp_pi : Circle.exp 0 ≠ Circle.exp Real.pi := by
  intro hs
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hs
  have hpi := Real.pi_pos
  have h1 : Real.pi * (1 + 2 * m) = Real.pi * 0 := by linarith
  have h2 : (1 : ℝ) + 2 * m = 0 := mul_left_cancel₀ hpi.ne' h1
  have h3 : (1 : ℤ) + 2 * m = 0 := by exact_mod_cast h2
  omega

/-- **The collapse map of a bicollar has no logarithm.**  Let `S` be a compact subset of a
Hausdorff space `M` and `h` an embedding of `S × [-1, 1]` onto a neighbourhood of `S` with
`h (x, 0) = x`.  If the two ends `h (x₀, 1)`, `h (x₀, -1)` of a fibre lie in a set `B` such that
`B \ S` is preconnected, then there is a continuous map from `M` to the circle, with the value
`-1` on `S`, which is not the exponential of a continuous real function. -/
theorem exists_map_circle_of_bicollar [T2Space M]
    {S B : Set M} (hS : IsCompact S) (h : S × Icc (-1 : ℝ) 1 → M) (hh : IsEmbedding h)
    (h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x)
    (hn : range h ∈ 𝓝ˢ S) (hB : IsPreconnected (B \ S)) (x₀ : S)
    (h1 : h (x₀, ⟨1, by norm_num⟩) ∈ B) (h2 : h (x₀, ⟨-1, by norm_num⟩) ∈ B) :
    ∃ f : C(M, Circle), (∀ x ∈ S, f x = Circle.exp Real.pi) ∧
      ¬ ∃ F : C(M, ℝ), ∀ y, f y = Circle.exp (F y) := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_pos_forall_mem_interior_range hS h hh.continuous h0 hn
  -- the angle on the bicollar and its extension by zero
  set g : S × Icc (-1 : ℝ) 1 → ℝ := fun p => collapseAngle ((p.2 : ℝ) / ε) with hg
  have hgc : Continuous g := by
    refine continuous_collapseAngle.comp ?_
    fun_prop
  set k : M → ℝ := fun y => if hy : y ∈ range h then g (hh.toHomeomorph.symm ⟨y, hy⟩) else 0
    with hk
  have hkh : ∀ p, k (h p) = g p := by
    intro p
    have hp : h p ∈ range h := mem_range_self p
    have : hh.toHomeomorph.symm ⟨h p, hp⟩ = p :=
      hh.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)
    simp only [hk, dif_pos hp, this]
  -- outside the thin bicollar the map is constant
  have hC : IsClosed (h '' {p | |(p.2 : ℝ)| ≤ ε}) := by
    refine (IsCompact.image ?_ hh.continuous).isClosed
    exact (isClosed_le (by fun_prop) continuous_const).isCompact
  have hf1 : ∀ y ∉ h '' {p | |(p.2 : ℝ)| ≤ ε}, Circle.exp (k y) = 1 := by
    intro y hy
    by_cases hyr : y ∈ range h
    · obtain ⟨p, rfl⟩ := hyr
      rw [hkh]
      have hp : ε < |(p.2 : ℝ)| := by
        by_contra hle
        exact hy ⟨p, not_lt.1 hle, rfl⟩
      rcases lt_abs.1 hp with hp' | hp'
      · have : 1 ≤ (p.2 : ℝ) / ε := by
          rw [le_div_iff₀ hε0]
          linarith
        show Circle.exp (collapseAngle ((p.2 : ℝ) / ε)) = 1
        rw [collapseAngle_of_one_le this, Circle.exp_two_pi]
      · have : (p.2 : ℝ) / ε ≤ -1 := by
          rw [div_le_iff₀ hε0]
          linarith
        show Circle.exp (collapseAngle ((p.2 : ℝ) / ε)) = 1
        rw [collapseAngle_of_le_neg_one this, Circle.exp_zero]
    · simp only [hk, dif_neg hyr, Circle.exp_zero]
  have hcont : Continuous fun y => Circle.exp (k y) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ h '' {p | |(p.2 : ℝ)| ≤ ε}
    · obtain ⟨p, hp, rfl⟩ := hy
      have hU : h p ∈ interior (range h) := hε p.1 p.2 hp
      have hkU : ContinuousOn k (interior (range h)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hc : Continuous fun y : interior (range h) =>
            g (hh.toHomeomorph.symm (inclusion interior_subset y)) :=
          hgc.comp (hh.toHomeomorph.symm.continuous.comp
            (continuous_inclusion interior_subset))
        convert hc using 1
        funext y
        show k y = _
        rw [hk]
        simp only
        rw [dif_pos (interior_subset y.2)]
      exact Circle.exp.continuous.continuousAt.comp
        (hkU.continuousAt (isOpen_interior.mem_nhds hU))
    · have hV : (h '' {p | |(p.2 : ℝ)| ≤ ε})ᶜ ∈ 𝓝 y := hC.isOpen_compl.mem_nhds hy
      refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [hV] with z hz
      exact (hf1 z hz).symm
  -- the value `-1` is taken on `S` and nowhere else
  have hfS : ∀ x ∈ S, Circle.exp (k x) = Circle.exp Real.pi := by
    intro x hx
    have hx' : h (⟨x, hx⟩, ⟨0, by norm_num⟩) = x := h0 ⟨x, hx⟩ _ rfl
    rw [← hx', hkh, hg]
    simp only [zero_div, collapseAngle_zero]
  have hSf : ∀ y, Circle.exp (k y) = Circle.exp Real.pi → y ∈ S := by
    intro y hy
    by_cases hyr : y ∈ range h
    · obtain ⟨⟨x, t⟩, rfl⟩ := hyr
      rw [hkh] at hy
      have ht : (t : ℝ) / ε = 0 := eq_zero_of_exp_collapseAngle hy
      have ht' : (t : ℝ) = 0 := by
        rcases div_eq_zero_iff.1 ht with h' | h'
        · exact h'
        · exact absurd h' hε0.ne'
      rw [h0 x t ht']
      exact x.2
    · exfalso
      simp only [hk, dif_neg hyr] at hy
      exact exp_zero_ne_exp_pi hy
  refine ⟨⟨fun y => Circle.exp (k y), hcont⟩, hfS, ?_⟩
  rintro ⟨F, hF⟩
  have hF' : ∀ y, Circle.exp (k y) = Circle.exp (F y) := hF
  -- along the fibre over `x₀` the logarithm grows by `2π`
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc (-1 : ℝ) 1)
    (F := fun t => F (h (x₀, t))) (G := fun t => g (x₀, t))
    (F.continuous.comp (hh.continuous.comp (by fun_prop))) (hgc.comp (by fun_prop))
    (fun t => by rw [← hF', hkh])
  have hg1 : g (x₀, ⟨1, by norm_num⟩) = 2 * Real.pi := by
    rw [hg]
    refine collapseAngle_of_one_le ?_
    rw [le_div_iff₀ hε0]
    simpa using hε1
  have hg2 : g (x₀, ⟨-1, by norm_num⟩) = 0 := by
    rw [hg]
    refine collapseAngle_of_le_neg_one ?_
    rw [div_le_iff₀ hε0]
    simp only [neg_mul, one_mul, neg_le_neg_iff]
    exact hε1
  have hab : F (h (x₀, ⟨1, by norm_num⟩)) = F (h (x₀, ⟨-1, by norm_num⟩)) + 2 * Real.pi := by
    have e1 := hm ⟨1, by norm_num⟩
    have e2 := hm ⟨-1, by norm_num⟩
    simp only [hg1] at e1
    simp only [hg2] at e2
    linarith
  -- the two ends of the fibre lie in `B \ S`
  have hnotS : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ 0 → h (x₀, t) ∉ S := by
    intro t ht hmem
    have e1 : h (⟨h (x₀, t), hmem⟩, ⟨0, by norm_num⟩) = h (x₀, t) := h0 ⟨_, hmem⟩ _ rfl
    have e2 := hh.injective e1
    exact ht (congrArg (fun p : S × Icc (-1 : ℝ) 1 => (p.2 : ℝ)) e2).symm
  have hmem1 : h (x₀, ⟨1, by norm_num⟩) ∈ B \ S := ⟨h1, hnotS _ (by norm_num)⟩
  have hmem2 : h (x₀, ⟨-1, by norm_num⟩) ∈ B \ S := ⟨h2, hnotS _ (by norm_num)⟩
  -- the image of `B \ S` under the logarithm is an interval of length at least `2π`
  have hpre : IsPreconnected (F '' (B \ S)) := hB.image F F.continuous.continuousOn
  have hIcc := hpre.Icc_subset (mem_image_of_mem F hmem2) (mem_image_of_mem F hmem1)
  set a := F (h (x₀, ⟨-1, by norm_num⟩)) with ha
  have hpi := Real.pi_pos
  -- it contains a point of `π + 2πℤ`
  set n : ℤ := ⌈(a - Real.pi) / (2 * Real.pi)⌉ with hn'
  have hn1 : (a - Real.pi) / (2 * Real.pi) ≤ n := Int.le_ceil _
  have hn2 : (n : ℝ) < (a - Real.pi) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  rw [div_le_iff₀ (by positivity)] at hn1
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at hn2
  have hz : Real.pi + n * (2 * Real.pi) ∈ Icc a (F (h (x₀, ⟨1, by norm_num⟩))) := by
    rw [hab]
    constructor <;> nlinarith
  obtain ⟨y, hy, hyz⟩ := hIcc hz
  refine hy.2 (hSf y ?_)
  rw [hF', hyz]
  exact Circle.exp_eq_exp.2 ⟨n, rfl⟩

end Manifold3
