/-
The signed number of points of the fibres of a function on an oriented curve.
-/
import Canon.Lemmas.Topology.OrientedCurveCount.Jump
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Signed counts on oriented curves

The jumps of a step function with compact support on an oriented curve add up to zero.  Hence,
for a continuous function `τ` on such a curve, with compact preimage of `[a, b]` and strictly
monotone at the points of the fibres over `a` and `b`, the two fibres have the same number of
points counted with the directions of `τ`.  The curve is given by charts; no differentiable
structure and no classification of one-manifolds enters.

## Main definitions and results

* `Topology.IsOrientedCurve L R`: charts carry punctured one sided neighbourhoods to `L`, `R`.
* `Topology.IsOrientedCurve.finsum_jump_eq_zero`: the jumps add up to zero.
* `Topology.IsOrientedCurve.finsum_mem_fibre_eq`: the two signed counts agree.
-/

open Filter Set
open scoped Topology

namespace Topology

variable {Z : Type*} [TopologicalSpace Z] {L R : Z → Filter Z} {M : Type*} [AddCommGroup M]

/-- The space `Z` is a curve oriented by the one sided filters `L` and `R`: near every point a
chart from the line carries the punctured left neighbourhoods to `L` and the right ones to
`R`. -/
def IsOrientedCurve (L R : Z → Filter Z) : Prop :=
  ∀ z : Z, ∃ φ : OpenPartialHomeomorph ℝ Z, z ∈ φ.target ∧
    ∀ s ∈ φ.source, map φ (𝓝[<] s) = L (φ s) ∧ map φ (𝓝[>] s) = R (φ s)

theorem IsOrientedCurve.neBot (hZ : IsOrientedCurve L R) (z : Z) : (L z).NeBot ∧ (R z).NeBot := by
  obtain ⟨φ, hz, hφ⟩ := hZ z
  rw [← φ.right_inv hz]
  obtain ⟨hl, hr⟩ := hφ _ (φ.map_target hz)
  rw [← hl, ← hr]
  exact ⟨Filter.map_neBot, Filter.map_neBot⟩

theorem IsOrientedCurve.le_nhds (hZ : IsOrientedCurve L R) (z : Z) : L z ≤ 𝓝 z ∧ R z ≤ 𝓝 z := by
  obtain ⟨φ, hz, hφ⟩ := hZ z
  rw [← φ.right_inv hz]
  obtain ⟨hl, hr⟩ := hφ _ (φ.map_target hz)
  have h := φ.continuousAt (φ.map_target hz)
  rw [← hl, ← hr]
  exact ⟨(map_mono nhdsWithin_le_nhds).trans h, (map_mono nhdsWithin_le_nhds).trans h⟩

theorem IsOrientedCurve.hasJump_unique (hZ : IsOrientedCurve L R) {f : Z → M} {z : Z} {j j' : M}
    (h : HasJump L R f z j) (h' : HasJump L R f z j') : j = j' :=
  haveI := (hZ.neBot z).1
  haveI := (hZ.neBot z).2
  h.unique h'

theorem IsOrientedCurve.hasJump_zero_of_mem_nhds (hZ : IsOrientedCurve L R) {f : Z → M} {z : Z}
    {c : M} (h : ∀ᶠ y in 𝓝 z, f y = c) : HasJump L R f z 0 :=
  hasJump_zero_of_eventually_const (h.filter_mono (hZ.le_nhds z).1)
    (h.filter_mono (hZ.le_nhds z).2)

variable [T2Space Z]

/-- A step function cut down to an interval of a chart is a step function, and its jumps add up
to zero. -/
theorem IsOrientedCurve.exists_jump_indicator (hZ : IsOrientedCurve L R) {f : Z → M} {j : Z → M}
    (hf : ∀ z, HasJump L R f z (j z)) {φ : OpenPartialHomeomorph ℝ Z}
    (hφ : ∀ s ∈ φ.source, map φ (𝓝[<] s) = L (φ s) ∧ map φ (𝓝[>] s) = R (φ s)) {a b : ℝ}
    (hab : Icc a b ⊆ φ.source) :
    ∃ k : Z → M, (∀ z, HasJump L R ((φ '' Ioo a b).indicator f) z (k z)) ∧
      (Function.support k).Finite ∧ ∑ᶠ z, k z = 0 := by
  classical
  set A : Set Z := φ '' Ioo a b
  set h : ℝ → M := (Ioo a b).indicator (f ∘ φ) with hh
  have hAi : ∀ s ∈ φ.source, A.indicator f (φ s) = h s := by
    intro s hs
    by_cases hsI : s ∈ Ioo a b
    · rw [indicator_of_mem (mem_image_of_mem φ hsI), hh, indicator_of_mem hsI, Function.comp_apply]
    · rw [hh, indicator_of_notMem hsI, indicator_of_notMem]
      rintro ⟨w, hw, he⟩
      exact hsI (φ.injOn (hab (Ioo_subset_Icc_self hw)) hs he ▸ hw)
  -- the step function on the line
  have hstep : ∀ s ∈ φ.source, ∃ c, HasJump (fun x => 𝓝[<] x) (fun x => 𝓝[>] x) h s c := by
    intro s hs
    obtain ⟨l, r, hl, hr, -⟩ := hf (φ s)
    rw [← (hφ s hs).1, eventually_map] at hl
    rw [← (hφ s hs).2, eventually_map] at hr
    refine ⟨_, if a < s ∧ s ≤ b then l else 0, if a ≤ s ∧ s < b then r else 0, ?_, ?_, rfl⟩
    · split_ifs with hc
      · filter_upwards [hl, Ioo_mem_nhdsLT hc.1] with y hy hyI
        rw [hh, indicator_of_mem (show y ∈ Ioo a b from ⟨hyI.1, hyI.2.trans_le hc.2⟩),
          Function.comp_apply, hy]
      · rcases not_and_or.1 hc with hc | hc
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact indicator_of_notMem (fun hm => hc (hm.1.trans hy)) _
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 hc))] with y hy
          exact indicator_of_notMem (fun hm => lt_asymm hm.2 hy) _
    · split_ifs with hc
      · filter_upwards [hr, Ioo_mem_nhdsGT hc.2] with y hy hyI
        rw [hh, indicator_of_mem (show y ∈ Ioo a b from ⟨hc.1.trans_lt hyI.1, hyI.2⟩),
          Function.comp_apply, hy]
      · rcases not_and_or.1 hc with hc | hc
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 hc))] with y hy
          exact indicator_of_notMem (fun hm => lt_asymm hm.1 hy) _
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact indicator_of_notMem (fun hm => hc (hy.trans hm.2)) _
  have hline : ∀ s, ∃ c, HasJump (fun x => 𝓝[<] x) (fun x => 𝓝[>] x) h s c ∧
      (s ∉ Icc a b → c = 0) := by
    intro s
    by_cases hs : s ∈ Icc a b
    · obtain ⟨c, hc⟩ := hstep s (hab hs)
      exact ⟨c, hc, fun h => absurd hs h⟩
    · refine ⟨0, hasJump_zero_of_eventually_const (c := 0) ?_ ?_, fun _ => rfl⟩ <;>
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hs)]
          with y hy using indicator_of_notMem (fun hm => hy (Ioo_subset_Icc_self hm)) _
  choose c hc hc0 using hline
  obtain ⟨hcfin, hcsum⟩ := finsum_jump_real_eq_zero (a := a) (b := b)
    (fun x hx => indicator_of_notMem (fun hm => hx (Ioo_subset_Icc_self hm)) _) hc
  -- the jumps on the curve
  set k : Z → M := (φ '' Icc a b).indicator (c ∘ φ.symm) with hk
  have hKc : IsClosed (φ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (φ.continuousOn.mono hab)).isClosed
  refine ⟨k, fun z => ?_, ?_⟩
  · by_cases hz : z ∈ φ '' Icc a b
    · obtain ⟨s, hs, rfl⟩ := hz
      rw [hk, indicator_of_mem (mem_image_of_mem φ hs), Function.comp_apply, φ.left_inv (hab hs)]
      obtain ⟨l, r, hl, hr, e⟩ := hc s
      refine ⟨l, r, ?_, ?_, e⟩
      · rw [← (hφ s (hab hs)).1, eventually_map]
        filter_upwards [hl, nhdsWithin_le_nhds (φ.open_source.mem_nhds (hab hs))] with y hy hys
        rw [hAi y hys, hy]
      · rw [← (hφ s (hab hs)).2, eventually_map]
        filter_upwards [hr, nhdsWithin_le_nhds (φ.open_source.mem_nhds (hab hs))] with y hy hys
        rw [hAi y hys, hy]
    · rw [hk, indicator_of_notMem hz]
      refine hZ.hasJump_zero_of_mem_nhds (c := 0) ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hz] with y hy
      exact indicator_of_notMem (fun hm => hy (image_mono Ioo_subset_Icc_self hm)) _
  · have hsupp : Function.support k ⊆ φ '' (Function.support c ∩ Icc a b) := by
      intro z hz
      obtain ⟨hzK, hzc⟩ := (indicator_apply_ne_zero (s := φ '' Icc a b)).1 hz
      obtain ⟨s, hs, rfl⟩ := hzK
      rw [Function.mem_support, Function.comp_apply, φ.left_inv (hab hs)] at hzc
      exact ⟨s, ⟨hzc, hs⟩, rfl⟩
    refine ⟨((hcfin.inter_of_left _).image φ).subset hsupp, ?_⟩
    rw [hk, ← finsum_mem_def, finsum_mem_image (φ.injOn.mono hab), ← hcsum, finsum_mem_def]
    refine finsum_congr fun s => ?_
    by_cases hs : s ∈ Icc a b
    · rw [indicator_of_mem hs, Function.comp_apply, φ.left_inv (hab hs)]
    · rw [indicator_of_notMem hs, hc0 s hs]

/-- **Jumps on an oriented curve.**  The jumps of a step function which vanishes outside a
compact set are finitely many and add up to zero. -/
theorem IsOrientedCurve.finsum_jump_eq_zero (hZ : IsOrientedCurve L R) {C : Set Z}
    (hC : IsCompact C) {f : Z → M} (hsupp : ∀ z ∉ C, f z = 0) {j : Z → M}
    (hf : ∀ z, HasJump L R f z (j z)) : (Function.support j).Finite ∧ ∑ᶠ z, j z = 0 := by
  classical
  have hbox : ∀ z : Z, ∃ (φ : OpenPartialHomeomorph ℝ Z) (a b : ℝ),
      (∀ s ∈ φ.source, map φ (𝓝[<] s) = L (φ s) ∧ map φ (𝓝[>] s) = R (φ s)) ∧
      Icc a b ⊆ φ.source ∧ φ '' Ioo a b ∈ 𝓝 z := by
    intro z
    obtain ⟨φ, hz, hφ⟩ := hZ z
    obtain ⟨a, b, hmem, hnhds, hsub⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (φ.open_source.mem_nhds (φ.map_target hz))
    refine ⟨φ, a, b, hφ, hsub, ?_⟩
    have hint : φ.symm z ∈ Ioo a b := by
      rw [← interior_Icc]
      exact mem_interior_iff_mem_nhds.2 hnhds
    exact (φ.isOpen_image_of_subset_source isOpen_Ioo
      (Ioo_subset_Icc_self.trans hsub)).mem_nhds ⟨_, hint, φ.right_inv hz⟩
  choose φ a b hφ hab hnhds using hbox
  obtain ⟨t, -, hcov⟩ := hC.elim_nhds_subcover (fun z => φ z '' Ioo (a z) (b z))
    fun z _ => hnhds z
  have key : ∀ (t : Finset Z) (f : Z → M) (j : Z → M),
      (∀ z ∉ ⋃ i ∈ t, φ i '' Ioo (a i) (b i), f z = 0) → (∀ z, HasJump L R f z (j z)) →
      (Function.support j).Finite ∧ ∑ᶠ z, j z = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro f j h hj
      have h0 : j = 0 := funext fun z => hZ.hasJump_unique (hj z)
        (hZ.hasJump_zero_of_mem_nhds (c := 0) (Eventually.of_forall fun y => h y (by simp)))
      simp [h0]
    | @insert i t hi ih =>
      intro f j h hj
      obtain ⟨k, hk, hkfin, hksum⟩ := hZ.exists_jump_indicator hj (hφ i) (hab i)
      set A := φ i '' Ioo (a i) (b i)
      have hrest : ∀ z, HasJump L R (fun y => f y - A.indicator f y) z (j z - k z) := fun z => by
        obtain ⟨l, r, hl, hr, e⟩ := hj z
        obtain ⟨l', r', hl', hr', e'⟩ := hk z
        refine ⟨l - l', r - r', ?_, ?_, by rw [e, e']; abel⟩
        · filter_upwards [hl, hl'] with y h1 h2
          rw [h1, h2]
        · filter_upwards [hr, hr'] with y h1 h2
          rw [h1, h2]
      obtain ⟨hfin, hsum⟩ := ih _ _ (fun z hz => by
        by_cases hzA : z ∈ A
        · rw [indicator_of_mem hzA, sub_self]
        · rw [indicator_of_notMem hzA, sub_zero, h z (by simp [hzA, hz, A])]) hrest
      have hj' : j = k + fun z => j z - k z := funext fun z => by simp
      rw [hj']
      refine ⟨(hkfin.union hfin).subset (Function.support_add _ _), ?_⟩
      simp only [Pi.add_apply]
      rw [finsum_add_distrib hkfin hfin, hksum, hsum, add_zero]
  exact key t f j (fun z hz => hsupp z fun h => hz (hcov h)) hf

/-- **The signed count of a fibre.**  Let `τ` be continuous on an oriented curve, let the
preimage of `[a, b]`, `a < b`, be compact, and at each point `z` over an end let the sign `ε z`
be `1` if `τ` increases through `τ z` there and `-1` if it decreases.  Then the fibres over the
ends are finite and the two sums of signs agree. -/
theorem IsOrientedCurve.finsum_mem_fibre_eq (hZ : IsOrientedCurve L R) {τ : Z → ℝ}
    (hτ : Continuous τ) {a b : ℝ} (hab : a < b) (hC : IsCompact (τ ⁻¹' Icc a b)) {ε : Z → ℤ}
    (hε : ∀ z, τ z = a ∨ τ z = b →
      (ε z = 1 ∧ (∀ᶠ y in L z, τ y < τ z) ∧ ∀ᶠ y in R z, τ z < τ y) ∨
        (ε z = -1 ∧ (∀ᶠ y in L z, τ z < τ y) ∧ ∀ᶠ y in R z, τ y < τ z)) :
    (τ ⁻¹' {a}).Finite ∧ (τ ⁻¹' {b}).Finite ∧
      ∑ᶠ z ∈ τ ⁻¹' {a}, ε z = ∑ᶠ z ∈ τ ⁻¹' {b}, ε z := by
  classical
  set C := τ ⁻¹' Icc a b with hCdef
  set f : Z → ℤ := C.indicator 1 with hfdef
  set j : Z → ℤ := fun z => (τ ⁻¹' {a}).indicator ε z - (τ ⁻¹' {b}).indicator ε z with hjdef
  have hin : ∀ y, a ≤ τ y → τ y ≤ b → f y = 1 := fun y h1 h2 => by
    rw [hfdef, indicator_of_mem (show y ∈ C from ⟨h1, h2⟩), Pi.one_apply]
  have hout : ∀ y, τ y < a ∨ b < τ y → f y = 0 := fun y hy => by
    rw [hfdef, indicator_of_notMem]
    exact fun h : y ∈ C => hy.elim (not_lt.2 h.1) (not_lt.2 h.2)
  have hlow : ∀ z, τ z = a → ∀ᶠ y in 𝓝 z, τ y < b := fun z hz =>
    (hτ.tendsto z).eventually (Iio_mem_nhds (hz ▸ hab))
  have hhigh : ∀ z, τ z = b → ∀ᶠ y in 𝓝 z, a < τ y := fun z hz =>
    (hτ.tendsto z).eventually (Ioi_mem_nhds (hz ▸ hab))
  have hj : ∀ z, HasJump L R f z (j z) := by
    intro z
    by_cases ha : τ z = a
    · have hzb : z ∉ τ ⁻¹' {b} := fun h => hab.ne (ha.symm.trans h)
      simp only [hjdef, indicator_of_mem (show z ∈ τ ⁻¹' {a} from ha), indicator_of_notMem hzb,
        sub_zero]
      rcases hε z (Or.inl ha) with ⟨he, hl, hr⟩ | ⟨he, hl, hr⟩
      · refine ⟨0, 1, ?_, ?_, by rw [he]; ring⟩
        · filter_upwards [hl] with y hy using hout y (Or.inl (ha ▸ hy))
        · filter_upwards [hr, (hlow z ha).filter_mono (hZ.le_nhds z).2] with y hy hyb using
            hin y (ha ▸ hy.le) hyb.le
      · refine ⟨1, 0, ?_, ?_, by rw [he]; ring⟩
        · filter_upwards [hl, (hlow z ha).filter_mono (hZ.le_nhds z).1] with y hy hyb using
            hin y (ha ▸ hy.le) hyb.le
        · filter_upwards [hr] with y hy using hout y (Or.inl (ha ▸ hy))
    by_cases hb : τ z = b
    · simp only [hjdef, indicator_of_notMem (show z ∉ τ ⁻¹' {a} from ha),
        indicator_of_mem (show z ∈ τ ⁻¹' {b} from hb), zero_sub]
      rcases hε z (Or.inr hb) with ⟨he, hl, hr⟩ | ⟨he, hl, hr⟩
      · refine ⟨1, 0, ?_, ?_, by rw [he]; ring⟩
        · filter_upwards [hl, (hhigh z hb).filter_mono (hZ.le_nhds z).1] with y hy hya using
            hin y hya.le (hb ▸ hy.le)
        · filter_upwards [hr] with y hy using hout y (Or.inr (hb ▸ hy))
      · refine ⟨0, 1, ?_, ?_, by rw [he]; ring⟩
        · filter_upwards [hl] with y hy using hout y (Or.inr (hb ▸ hy))
        · filter_upwards [hr, (hhigh z hb).filter_mono (hZ.le_nhds z).2] with y hy hya using
            hin y hya.le (hb ▸ hy.le)
    have h0 : j z = 0 := by
      simp only [hjdef, indicator_of_notMem (show z ∉ τ ⁻¹' {a} from ha),
        indicator_of_notMem (show z ∉ τ ⁻¹' {b} from hb), sub_zero]
    rw [h0]
    by_cases hzI : τ z ∈ Ioo a b
    · refine hZ.hasJump_zero_of_mem_nhds (c := 1) ?_
      filter_upwards [(hτ.tendsto z).eventually (isOpen_Ioo.mem_nhds hzI)] with y hy using
        hin y hy.1.le hy.2.le
    · refine hZ.hasJump_zero_of_mem_nhds (c := 0) ?_
      have hzI' : z ∉ C := fun h => hzI ⟨lt_of_le_of_ne h.1 (Ne.symm ha), lt_of_le_of_ne h.2 hb⟩
      filter_upwards [(isClosed_Icc.preimage hτ).isOpen_compl.mem_nhds hzI'] with y hy
      exact indicator_of_notMem hy _
  obtain ⟨hfin, hsum⟩ := hZ.finsum_jump_eq_zero hC
    (fun z hz => indicator_of_notMem hz _) hj
  have hne : ∀ z, τ z = a ∨ τ z = b → ε z ≠ 0 := fun z hz => by
    rcases hε z hz with ⟨he, -⟩ | ⟨he, -⟩ <;> simp [he]
  have hA : (τ ⁻¹' {a}).Finite := hfin.subset fun z hz => by
    have hzb : z ∉ τ ⁻¹' {b} := fun h => hab.ne (hz.symm.trans h)
    simpa [hjdef, indicator_of_mem hz, indicator_of_notMem hzb] using hne z (Or.inl hz)
  have hB : (τ ⁻¹' {b}).Finite := hfin.subset fun z hz => by
    have hza : z ∉ τ ⁻¹' {a} := fun h => hab.ne (h.symm.trans hz)
    simpa [hjdef, indicator_of_mem hz, indicator_of_notMem hza] using hne z (Or.inr hz)
  refine ⟨hA, hB, ?_⟩
  rw [hjdef, finsum_sub_distrib (hA.subset (support_indicator_subset))
    (hB.subset (support_indicator_subset)), sub_eq_zero] at hsum
  rwa [finsum_mem_def, finsum_mem_def]

end Topology
