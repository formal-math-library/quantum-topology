/-
Every class of paths in a manifold with corners has a smooth representative.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Smooth representatives of classes of paths

On a manifold, with or without boundary, every path is homotopic with fixed ends to a path whose
extension
by constants is smooth on the whole line, being constant near both ends: the path is cut into
pieces inside charts with convex images, each piece is replaced by a segment of the chart run with
flat ends, and flat paths concatenate smoothly.

## Main results

* `Manifold.exists_contMDiff_path_homotopic`: the smooth path.
* `Manifold.exists_contMDiffOn_loop_homotopic`: the smooth loop of a class.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- A class of paths with a representative which is smooth on the line and constant near the two
ends. -/
private def HasFlatRep (I : ModelWithCorners ℝ E H) {x y : M} (γ : Path x y) : Prop :=
  ∃ (f : ℝ → M) (δ : Path x y), ContMDiff 𝓘(ℝ, ℝ) I ∞ f ∧
    (∃ ε > (0 : ℝ), (∀ t ≤ ε, f t = x) ∧ ∀ t, 1 - ε ≤ t → f t = y) ∧ (∀ t : unitInterval, δ t =
        f t) ∧ δ.Homotopic γ

/-- A flat representative of a path is one of every homotopic path. -/
private theorem HasFlatRep.of_homotopic {x y : M} {γ γ' : Path x y} (h : HasFlatRep I γ)
    (h' : γ.Homotopic γ') : HasFlatRep I γ' := by
  obtain ⟨f, δ, hf, hflat, hδ, hh⟩ := h
  exact ⟨f, δ, hf, hflat, hδ, hh.trans h'⟩

/-- A change of the names of the ends. -/
private theorem HasFlatRep.cast {x y x' y' : M} {γ : Path x y} (h : HasFlatRep I γ) (hx : x' = x)
    (hy : y' = y) : HasFlatRep I (γ.cast hx hy) := by
  subst hx hy
  exact h

/-- Flat representatives of two paths concatenate. -/
private theorem HasFlatRep.trans {x y z : M} {γ : Path x y} {γ' : Path y z} (h : HasFlatRep I γ)
    (h' : HasFlatRep I γ') : HasFlatRep I (γ.trans γ') := by
  obtain ⟨f, δ, hf, ⟨ε, hε, hf0, hf1⟩, hδ, hh⟩ := h
  obtain ⟨f', δ', hf', ⟨ε', hε', hf0', hf1'⟩, hδ', hh'⟩ := h'
  have hsc : ∀ a : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 2 * t - a := fun a =>
    (contDiff_const.mul contDiff_id).sub contDiff_const |>.contMDiff
  let g : ℝ → M := fun t => if t ≤ 1 / 2 then f (2 * t) else f' (2 * t - 1)
  have hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g := by
    intro t
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · refine ((hf.comp (by simpa using hsc 0)) t).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact if_pos (mem_Iio.1 hs).le
    · refine (contMDiffAt_const (c := y)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds (show (1 / 2 - ε / 2 : ℝ) < 1 / 2 by linarith)
        (show (1 / 2 : ℝ) < 1 / 2 + ε' / 2 by linarith)] with s hs
      simp only [g]
      split_ifs
      · exact hf1 _ (by linarith [hs.1])
      · exact hf0' _ (by linarith [hs.2])
    · refine ((hf'.comp (hsc 1)) t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact if_neg (not_le.2 (mem_Ioi.1 hs))
  set η := min (min ε ε') (1 / 2) / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 2 * η ≤ ε := by linarith [min_le_left (min ε ε') (1 / 2), min_le_left ε ε']
  have hη2 : 2 * η ≤ ε' := by linarith [min_le_left (min ε ε') (1 / 2), min_le_right ε ε']
  have hη3 : 2 * η ≤ 1 / 2 := by linarith [min_le_right (min ε ε') (1 / 2)]
  refine ⟨g, δ.trans δ', hg, ⟨η, hη0, fun t ht => ?_, fun t ht => ?_⟩, fun t => ?_, hh.hcomp hh'⟩
  · simp only [g]
    rw [if_pos (by linarith)]
    exact hf0 _ (by linarith)
  · simp only [g]
    rw [if_neg (by linarith)]
    exact hf1' _ (by linarith)
  · rw [Path.trans_apply]
    simp only [g]
    split_ifs with h
    · exact hδ _
    · exact hδ' _

/-- **Smooth paths.**  On a manifold with corners every path is homotopic with fixed ends to
one which is the restriction of a smooth map of the line. -/
theorem exists_contMDiff_path_homotopic [IsManifold I ∞ M] {x y : M}
    (γ : Path x y) :
    ∃ (f : ℝ → M) (δ : Path x y), ContMDiff 𝓘(ℝ, ℝ) I ∞ f ∧
      (∃ ε > (0 : ℝ), (∀ t ≤ ε, f t = x) ∧ ∀ t, 1 - ε ≤ t → f t = y) ∧ (∀ t : unitInterval, δ t =
          f t) ∧ δ.Homotopic γ := by
  -- charts with convex images
  have hball : ∀ z : M, ∃ r > 0,
      Metric.ball (extChartAt I z z) r ∩ range I ⊆ (extChartAt I z).target :=
    fun z => Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin z)
  choose r hr hball using hball
  let W : M → Set M := fun z =>
    (extChartAt I z).source ∩ extChartAt I z ⁻¹' Metric.ball (extChartAt I z z) (r z)
  have hWo : ∀ z, IsOpen (W z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  -- a path inside one chart has a flat representative
  have hloc : ∀ (z : M) {a b : M} (p : Path a b), (∀ t, p t ∈ W z) → HasFlatRep I p := by
    intro z a b p hp
    set φ := extChartAt I z
    set B := Metric.ball (φ z) (r z) ∩ range I
    have hB : Convex ℝ B := (convex_ball (φ z) (r z)).inter I.convex_range
    have hφB : ∀ {q : M}, q ∈ W z → φ q ∈ B := fun hq =>
      ⟨hq.2, extChartAt_target_subset_range z (φ.map_source hq.1)⟩
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm z
    have ha : a ∈ W z := p.source ▸ hp 0
    have hb : b ∈ W z := p.target ▸ hp 1
    let s : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2)
    have hs : ContDiff ℝ ∞ s :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have hs01 : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hmem : ∀ t : ℝ, φ a + s t • (φ b - φ a) ∈ B := fun t =>
      hB.add_smul_sub_mem (hφB ha) (hφB hb) (hs01 t)
    let f : ℝ → M := fun t => φ.symm (φ a + s t • (φ b - φ a))
    have hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f :=
      hsymm.comp_contMDiff (contDiff_const.add (hs.smul contDiff_const)).contMDiff
        fun t => hball z (hmem t)
    have h0 : ∀ t ≤ (1 / 4 : ℝ), f t = a := fun t ht => by
      simp only [f, s]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
      exact φ.left_inv ha.1
    have h1 : ∀ t, (3 / 4 : ℝ) ≤ t → f t = b := fun t ht => by
      simp only [f, s]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]
      exact φ.left_inv hb.1
    let δ : Path a b :=
      ⟨⟨fun t => f t, hf.continuous.comp continuous_subtype_val⟩,
        h0 0 (by norm_num), h1 1 (by norm_num)⟩
    refine ⟨f, δ, hf, ⟨1 / 4, by norm_num, h0, fun t ht => h1 t (by linarith)⟩, fun t => rfl, ⟨{
      toFun := fun q => φ.symm (φ a + s (q.2 : ℝ) • (φ b - φ a) +
        (q.1 : ℝ) • (φ (p q.2) - (φ a + s (q.2 : ℝ) • (φ b - φ a))))
      continuous_toFun := ?_
      map_zero_left := fun t => by simp [δ, f]
      map_one_left := fun t => ?_
      prop' := fun u t ht => ?_ }⟩⟩
    · have hφp : Continuous fun t => φ (p t) :=
        (continuousOn_extChartAt z).comp_continuous p.continuous fun t => (hp t).1
      refine hsymm.continuousOn.comp_continuous ?_ fun q => hball z
        (hB.add_smul_sub_mem (hmem _) (hφB (hp q.2)) q.1.2)
      have := hs.continuous
      have h1 : Continuous fun q : unitInterval × unitInterval => s (q.2 : ℝ) :=
        hs.continuous.comp (continuous_subtype_val.comp continuous_snd)
      exact (continuous_const.add (h1.smul continuous_const)).add
        ((continuous_subtype_val.comp continuous_fst).smul ((hφp.comp continuous_snd).sub
          (continuous_const.add (h1.smul continuous_const))))
    · simp only [Icc.coe_one, one_smul, add_sub_cancel]
      exact φ.left_inv (hp t).1
    · rcases ht with rfl | rfl
      · have e : s ((0 : unitInterval) : ℝ) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by simp)
        show φ.symm _ = δ 0
        rw [δ.source, e, p.source]
        simpa using φ.left_inv ha.1
      · have e : s ((1 : unitInterval) : ℝ) = 1 :=
          Real.smoothTransition.one_of_one_le (by norm_num)
        show φ.symm _ = δ 1
        rw [δ.target, e, p.target]
        simpa using φ.left_inv hb.1
  -- a subdivision subordinate to the charts
  have hcov : univ ⊆ ⋃ z, γ ⁻¹' W z := fun t _ =>
    mem_iUnion.2 ⟨γ t, mem_extChartAt_source (γ t), Metric.mem_ball_self (hr _)⟩
  obtain ⟨c, hc0, hmono, ⟨m, hm⟩, hcW⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun z => (hWo z).preimage γ.continuous) hcov
  have hstep : ∀ k, HasFlatRep I (γ.subpath 0 (c k)) := by
    have hpiece : ∀ k, HasFlatRep I (γ.subpath (c k) (c (k + 1))) := fun k => by
      obtain ⟨z, hz⟩ := hcW k
      refine hloc z _ fun t => ?_
      have h : γ.subpath (c k) (c (k + 1)) t ∈ range (γ.subpath (c k) (c (k + 1))) :=
        mem_range_self t
      rw [Path.range_subpath_of_le _ _ _ (hmono k.le_succ)] at h
      obtain ⟨w, hw, hwt⟩ := h
      rw [← hwt]
      exact hz hw
    intro k
    induction k with
    | zero =>
      rw [hc0, Path.subpath_self]
      exact hloc (γ 0) _ fun t => ⟨mem_extChartAt_source _, Metric.mem_ball_self (hr _)⟩
    | succ k ih =>
      exact (ih.trans (hpiece k)).of_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 (c k) _⟩
  have h := hstep m
  rw [hm m le_rfl, Path.subpath_zero_one] at h
  have h' := h.cast γ.source.symm γ.target.symm
  exact h'.of_homotopic (by
    convert Path.Homotopic.refl γ using 1
    exact Path.ext rfl)

/-- **Smooth loops.**  Every element of the fundamental group is the class of a loop smooth on the
unit interval. -/
theorem exists_contMDiffOn_loop_homotopic [IsManifold I ∞ M] {x : M}
    (c : FundamentalGroup M x) :
    ∃ δ : Path x x, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ.extend (Icc 0 1) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = c := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath c)
  obtain ⟨f, δ, hf, -, hδ, hh⟩ := exists_contMDiff_path_homotopic (I := I) γ
  refine ⟨δ, hf.contMDiffOn.congr fun t ht => ?_, ?_⟩
  · rw [δ.extend_apply ht]
    exact hδ _
  · rw [Path.Homotopic.Quotient.eq.2 hh]

end Manifold

end
