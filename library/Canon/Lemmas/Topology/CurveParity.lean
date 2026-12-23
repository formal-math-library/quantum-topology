/-
The parity of the fibres of a function on a curve.
-/
import Canon.Lemmas.Topology.OrientedCurveCount.Sum
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Data.ZMod.Basic

/-!
# The parity of the fibres of a function on a curve

On a Hausdorff space with charts from the line, a step function with values in `ZMod 2` has a jump
at every point, which does not depend on the direction of the chart.  If the function has compact
support, its jumps add up to zero.  Hence the two fibres of a continuous function `τ` over the ends
of an interval with compact preimage have the same number of points modulo two, if `τ` passes
through its value at each of them.  Nothing is oriented.

## Main definitions and results

* `Topology.IsIncreasingAt f s`: the function `f` increases through its value at `s`.
* `Topology.HasParityJump f z j`: read in any chart, the value of `f` jumps by `j` at `z`.
* `Topology.finsum_parityJump_eq_zero`: the jumps add up to zero.
* `Topology.ncard_fibre_modEq`: the parity of a fibre.
-/

open Filter Set
open scoped Topology

namespace Topology

variable {Z : Type*} [TopologicalSpace Z]

/-- A homeomorphism between open subsets of the line keeps or exchanges the two sides of a
point. -/
theorem tendsto_nhdsLT_nhdsGT_or (χ : OpenPartialHomeomorph ℝ ℝ) {t : ℝ} (ht : t ∈ χ.source) :
    (Tendsto χ (𝓝[<] t) (𝓝[<] (χ t)) ∧ Tendsto χ (𝓝[>] t) (𝓝[>] (χ t))) ∨
      (Tendsto χ (𝓝[<] t) (𝓝[>] (χ t)) ∧ Tendsto χ (𝓝[>] t) (𝓝[<] (χ t))) := by
  obtain ⟨a, b, hab, hnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (χ.open_source.mem_nhds ht)
  have hc := (χ.continuousAt ht).tendsto
  have hI := hc.mono_left (nhdsWithin_le_nhds (s := Iio t))
  have hI' := hc.mono_left (nhdsWithin_le_nhds (s := Ioi t))
  have hl : ∀ᶠ u in 𝓝[<] t, u ∈ Icc a b ∧ u < t :=
    inter_mem (nhdsWithin_le_nhds hnhds) self_mem_nhdsWithin
  have hr : ∀ᶠ u in 𝓝[>] t, u ∈ Icc a b ∧ t < u :=
    inter_mem (nhdsWithin_le_nhds hnhds) self_mem_nhdsWithin
  simp only [tendsto_nhdsWithin_iff, hI, hI', true_and, mem_Iio, mem_Ioi]
  refine ((χ.continuousOn.mono hsub).strictMonoOn_of_injOn_Icc' (hab.1.trans hab.2)
    (χ.injOn.mono hsub)).imp (fun h => ⟨?_, ?_⟩) fun h => ⟨?_, ?_⟩
  · exact hl.mono fun u hu => h hu.1 hab hu.2
  · exact hr.mono fun u hu => h hab hu.1 hu.2
  · exact hl.mono fun u hu => h hu.1 hab hu.2
  · exact hr.mono fun u hu => h hab hu.1 hu.2

/-- Read in any chart, the value of `f` jumps by `j` at `z`. -/
def HasParityJump (f : Z → ZMod 2) (z : Z) (j : ZMod 2) : Prop :=
  ∀ φ : OpenPartialHomeomorph ℝ Z, ∀ s ∈ φ.source, φ s = z →
    HasJump (fun x => 𝓝[<] x) (fun x => 𝓝[>] x) (f ∘ φ) s j

/-- One chart is enough. -/
theorem hasParityJump_of_hasJump {f : Z → ZMod 2} {φ : OpenPartialHomeomorph ℝ Z} {s : ℝ}
    {j : ZMod 2} (hs : s ∈ φ.source)
    (h : HasJump (fun x => 𝓝[<] x) (fun x => 𝓝[>] x) (f ∘ φ) s j) :
    HasParityJump f (φ s) j := by
  intro ψ t ht hts
  obtain ⟨l, r, hl, hr, rfl⟩ := h
  have hφ : ψ t ∈ φ.target := hts ▸ φ.map_source hs
  have hχ : t ∈ (ψ.trans φ.symm).source := by simpa using ⟨ht, hφ⟩
  have hχt : (ψ.trans φ.symm) t = s := by simp [hts, φ.left_inv hs]
  have he : ∀ᶠ u in 𝓝 t, φ ((ψ.trans φ.symm) u) = ψ u := by
    filter_upwards [(ψ.trans φ.symm).open_source.mem_nhds hχ] with u hu
    exact φ.right_inv (by simpa using hu.2)
  have hel := he.filter_mono (nhdsWithin_le_nhds (s := Iio t))
  have her := he.filter_mono (nhdsWithin_le_nhds (s := Ioi t))
  have h := tendsto_nhdsLT_nhdsGT_or _ hχ
  rw [hχt] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨l, r, ?_, ?_, rfl⟩
    · filter_upwards [h1.eventually hl, hel] with u hu hu'
      rw [← hu, Function.comp_apply, Function.comp_apply, hu']
    · filter_upwards [h2.eventually hr, her] with u hu hu'
      rw [← hu, Function.comp_apply, Function.comp_apply, hu']
  · refine ⟨r, l, ?_, ?_, by rw [← neg_sub, ZMod.neg_eq_self_mod_two]⟩
    · filter_upwards [h1.eventually hr, hel] with u hu hu'
      rw [← hu, Function.comp_apply, Function.comp_apply, hu']
    · filter_upwards [h2.eventually hl, her] with u hu hu'
      rw [← hu, Function.comp_apply, Function.comp_apply, hu']

theorem hasParityJump_zero_of_eventually {f : Z → ZMod 2} {z : Z} {c : ZMod 2}
    (h : ∀ᶠ y in 𝓝 z, f y = c) : HasParityJump f z 0 := by
  rintro φ s hs rfl
  have h' := (φ.continuousAt hs).eventually h
  exact hasJump_zero_of_eventually_const (h'.filter_mono nhdsWithin_le_nhds)
    (h'.filter_mono nhdsWithin_le_nhds)

variable [T2Space Z]

/-- A step function cut down to an interval of a chart is a step function, and its jumps add up
to zero. -/
theorem exists_parityJump_indicator {f : Z → ZMod 2} {j : Z → ZMod 2}
    (hf : ∀ z, HasParityJump f z (j z)) {φ : OpenPartialHomeomorph ℝ Z} (hφ : φ.source = univ)
    (a b : ℝ) :
    ∃ k : Z → ZMod 2, (∀ z, HasParityJump ((φ '' Ioo a b).indicator f) z (k z)) ∧
      (Function.support k).Finite ∧ ∑ᶠ z, k z = 0 := by
  have hR : IsOrientedCurve (fun x : ℝ => 𝓝[<] x) fun x => 𝓝[>] x := fun z =>
    ⟨OpenPartialHomeomorph.refl ℝ, mem_univ z, fun s _ => ⟨map_id, map_id⟩⟩
  have hs : ∀ s, s ∈ φ.source := fun s => hφ ▸ mem_univ s
  have hinj : Function.Injective φ := fun s t h => φ.injOn (hs s) (hs t) h
  obtain ⟨k, hk, hkfin, hksum⟩ := hR.exists_jump_indicator (f := f ∘ φ) (j := j ∘ φ)
    (fun s => hf (φ s) φ s (hs s) rfl) (φ := OpenPartialHomeomorph.refl ℝ)
    (fun s _ => ⟨map_id, map_id⟩) (subset_univ (Icc a b))
  refine ⟨(range φ).indicator (k ∘ φ.symm), fun z => ?_, ?_, ?_⟩
  · by_cases hz : z ∈ range φ
    · obtain ⟨s, rfl⟩ := hz
      rw [indicator_of_mem (mem_range_self s), Function.comp_apply, φ.left_inv (hs s)]
      refine hasParityJump_of_hasJump (hs s) ((hk s).congr ?_ ?_) <;>
        refine Eventually.of_forall fun u => ?_ <;>
        rw [Function.comp_apply, indicator_image hinj, OpenPartialHomeomorph.refl_apply, image_id]
    · rw [indicator_of_notMem hz]
      have hc : IsClosed (φ '' Icc a b) :=
        (isCompact_Icc.image_of_continuousOn (φ.continuousOn.mono fun s _ => hs s)).isClosed
      refine hasParityJump_zero_of_eventually (c := 0) ?_
      filter_upwards [hc.isOpen_compl.mem_nhds fun h => hz (image_subset_range _ _ h)] with y hy
      exact indicator_of_notMem (fun hm => hy (image_mono Ioo_subset_Icc_self hm)) _
  · refine (hkfin.image φ).subset fun z hz => ?_
    obtain ⟨⟨s, rfl⟩, hzc⟩ := indicator_apply_ne_zero.1 hz
    rw [Function.mem_support, Function.comp_apply, φ.left_inv (hs s)] at hzc
    exact ⟨s, hzc, rfl⟩
  · rw [← finsum_mem_def, finsum_mem_range hinj, ← hksum]
    exact finsum_congr fun s => by rw [Function.comp_apply, φ.left_inv (hs s)]

/-- **Jumps on a curve.**  The jumps of a step function which vanishes outside a compact set are
finitely many and add up to zero. -/
theorem finsum_parityJump_eq_zero (hZ : ∀ z : Z, ∃ φ : OpenPartialHomeomorph ℝ Z, z ∈ φ.target)
    {C : Set Z} (hC : IsCompact C) {f : Z → ZMod 2} (hsupp : ∀ z ∉ C, f z = 0) {j : Z → ZMod 2}
    (hf : ∀ z, HasParityJump f z (j z)) : (Function.support j).Finite ∧ ∑ᶠ z, j z = 0 := by
  classical
  have hbox : ∀ z : Z, ∃ φ : OpenPartialHomeomorph ℝ Z, φ.source = univ ∧ φ 0 = z := by
    intro z
    obtain ⟨φ, hz⟩ := hZ z
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 φ.open_source _ (φ.map_target hz)
    refine ⟨(OpenPartialHomeomorph.univBall (φ.symm z) r).trans φ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter,
        eq_univ_iff_forall]
      refine fun s => hsub ?_
      rw [← OpenPartialHomeomorph.univBall_target _ hr]
      exact OpenPartialHomeomorph.map_source _ (by simp)
    · simp [φ.right_inv hz]
  choose φ hφ hφ0 using hbox
  obtain ⟨t, -, hcov⟩ := hC.elim_nhds_subcover (fun z => φ z '' Ioo (-1) 1) fun z _ =>
    ((φ z).isOpen_image_of_subset_source isOpen_Ioo (hφ z ▸ subset_univ _)).mem_nhds
      ⟨0, by norm_num, hφ0 z⟩
  have key : ∀ (t : Finset Z) (f : Z → ZMod 2) (j : Z → ZMod 2),
      (∀ z ∉ ⋃ i ∈ t, φ i '' Ioo (-1) 1, f z = 0) → (∀ z, HasParityJump f z (j z)) →
      (Function.support j).Finite ∧ ∑ᶠ z, j z = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro f j h hj
      have h0 : j = 0 := funext fun z => (hj z (φ z) 0 (hφ z ▸ mem_univ 0) (hφ0 z)).unique
        (hasParityJump_zero_of_eventually (c := 0) (Eventually.of_forall fun y => h y (by simp))
          (φ z) 0 (hφ z ▸ mem_univ 0) (hφ0 z))
      simp [h0]
    | @insert i t hi ih =>
      intro f j h hj
      obtain ⟨k, hk, hkfin, hksum⟩ := exists_parityJump_indicator hj (hφ i) (-1) 1
      set A := φ i '' Ioo (-1) 1
      have hrest : ∀ z, HasParityJump (fun y => f y - A.indicator f y) z (j z - k z) := by
        intro z ψ s hs hz
        obtain ⟨l, r, hl, hr, e⟩ := hj z ψ s hs hz
        obtain ⟨l', r', hl', hr', e'⟩ := hk z ψ s hs hz
        refine ⟨l - l', r - r', ?_, ?_, by rw [e, e']; abel⟩
        · filter_upwards [hl, hl'] with y h1 h2 using congrArg₂ (· - ·) h1 h2
        · filter_upwards [hr, hr'] with y h1 h2 using congrArg₂ (· - ·) h1 h2
      obtain ⟨hfin, hsum⟩ := ih _ _ (fun z hz => by
        by_cases hzA : z ∈ A
        · rw [indicator_of_mem hzA, sub_self]
        · rw [indicator_of_notMem hzA, sub_zero, h z (by simp [hzA, hz, A])]) hrest
      have hj' : ∀ z, j z = k z + (j z - k z) := fun z => by simp
      refine ⟨(hkfin.union hfin).subset fun z hz => ?_, ?_⟩
      · by_contra h
        rw [mem_union, not_or, Function.notMem_support, Function.notMem_support] at h
        exact hz ((sub_eq_zero.1 h.2).trans h.1)
      · rw [finsum_congr hj', finsum_add_distrib hkfin hfin, hksum, hsum, add_zero]
  exact key t f j (fun z hz => hsupp z fun h => hz (hcov h)) hf

/-- The function `f` increases through its value at `s`. -/
def IsIncreasingAt (f : ℝ → ℝ) (s : ℝ) : Prop :=
  (∀ᶠ u in 𝓝[<] s, f u < f s) ∧ ∀ᶠ u in 𝓝[>] s, f s < f u

/-- **The parity of a fibre.**  If `τ` is continuous on a curve, the preimage of `[a, b]` is compact
and `τ` passes through its value at each point over an end, the fibres over the two ends are finite
and their numbers of points are congruent modulo two. -/
theorem ncard_fibre_modEq (hZ : ∀ z : Z, ∃ φ : OpenPartialHomeomorph ℝ Z, z ∈ φ.target) {τ : Z → ℝ}
    (hτ : Continuous τ) {a b : ℝ} (hab : a < b) (hC : IsCompact (τ ⁻¹' Icc a b))
    (hend : ∀ z, τ z = a ∨ τ z = b → ∃ φ : OpenPartialHomeomorph ℝ Z, ∃ s ∈ φ.source, φ s = z ∧
      (IsIncreasingAt (τ ∘ φ) s ∨ IsIncreasingAt (-(τ ∘ φ)) s)) :
    (τ ⁻¹' {a}).Finite ∧ (τ ⁻¹' {b}).Finite ∧
      (τ ⁻¹' {a}).ncard ≡ (τ ⁻¹' {b}).ncard [MOD 2] := by
  set C := τ ⁻¹' Icc a b
  set f : Z → ZMod 2 := C.indicator 1 with hfdef
  set E : Set Z := τ ⁻¹' {a} ∪ τ ⁻¹' {b}
  have hin : ∀ y, a ≤ τ y → τ y ≤ b → f y = 1 := fun y h1 h2 => by
    rw [hfdef, indicator_of_mem (show y ∈ C from ⟨h1, h2⟩), Pi.one_apply]
  have hout : ∀ y, τ y < a ∨ b < τ y → f y = 0 := fun y hy => by
    rw [hfdef, indicator_of_notMem]
    exact fun h : y ∈ C => hy.elim (not_lt.2 h.1) (not_lt.2 h.2)
  have hj : ∀ z, HasParityJump f z (E.indicator 1 z) := by
    intro z
    by_cases hz : z ∈ E
    · obtain ⟨c, d, hcd, hf⟩ : ∃ c d : ZMod 2, d - c = 1 ∧
          ∀ᶠ y in 𝓝 z, (τ y < τ z → f y = c) ∧ (τ z < τ y → f y = d) := by
        rcases hz with hz | hz <;> rw [mem_preimage, mem_singleton_iff] at hz <;> rw [hz]
        · refine ⟨0, 1, by decide, ?_⟩
          filter_upwards [(hτ.tendsto z).eventually (Iio_mem_nhds (hz ▸ hab))] with y hy using
            ⟨fun h => hout y (Or.inl h), fun h => hin y h.le hy.le⟩
        · refine ⟨1, 0, by decide, ?_⟩
          filter_upwards [(hτ.tendsto z).eventually (Ioi_mem_nhds (hz ▸ hab))] with y hy using
            ⟨fun h => hin y hy.le h.le, fun h => hout y (Or.inr h)⟩
      obtain ⟨φ, s, hs, rfl, h⟩ := hend z hz
      have hf' := (φ.continuousAt hs).eventually hf
      have hl := hf'.filter_mono (nhdsWithin_le_nhds (s := Iio s))
      have hr := hf'.filter_mono (nhdsWithin_le_nhds (s := Ioi s))
      rw [indicator_of_mem hz, Pi.one_apply]
      refine hasParityJump_of_hasJump hs ?_
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨c, d, ?_, ?_, hcd.symm⟩
        · filter_upwards [hl, h1] with u hu hu' using hu.1 hu'
        · filter_upwards [hr, h2] with u hu hu' using hu.2 hu'
      · refine ⟨d, c, ?_, ?_, by rw [← neg_sub, hcd]; decide⟩
        · filter_upwards [hl, h1] with u hu hu' using hu.2 (neg_lt_neg_iff.1 hu')
        · filter_upwards [hr, h2] with u hu hu' using hu.1 (neg_lt_neg_iff.1 hu')
    · rw [indicator_of_notMem hz]
      by_cases hzI : τ z ∈ Ioo a b
      · refine hasParityJump_zero_of_eventually (c := 1) ?_
        filter_upwards [(hτ.tendsto z).eventually (isOpen_Ioo.mem_nhds hzI)] with y hy using
          hin y hy.1.le hy.2.le
      · refine hasParityJump_zero_of_eventually (c := 0) ?_
        have hzC : z ∉ C := fun h => hzI ⟨lt_of_le_of_ne h.1 fun e => hz (Or.inl e.symm),
          lt_of_le_of_ne h.2 fun e => hz (Or.inr e)⟩
        filter_upwards [(isClosed_Icc.preimage hτ).isOpen_compl.mem_nhds hzC] with y hy using
          indicator_of_notMem hy _
  obtain ⟨hfin, hsum⟩ := finsum_parityJump_eq_zero hZ hC (fun z hz => indicator_of_notMem hz _) hj
  have hEfin : E.Finite := hfin.subset fun z hz => by
    rw [Function.mem_support, indicator_of_mem hz]
    exact one_ne_zero
  have hA := hEfin.subset subset_union_left
  have hB := hEfin.subset subset_union_right
  have hdisj : Disjoint (τ ⁻¹' {a}) (τ ⁻¹' {b}) :=
    (disjoint_singleton.2 hab.ne).preimage τ
  rw [← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ hEfin] at hsum
  simp only [Pi.one_apply, Finset.sum_const, nsmul_one] at hsum
  rw [← ncard_eq_toFinset_card E hEfin, ncard_union_eq hdisj hA hB, Nat.cast_add,
    CharTwo.add_eq_zero, ZMod.natCast_eq_natCast_iff] at hsum
  exact ⟨hA, hB, hsum⟩

end Topology
