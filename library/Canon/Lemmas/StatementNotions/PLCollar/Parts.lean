/-
Parts of closed manifolds.
-/
import Canon.Lemmas.StatementNotions.PLCollar.Products
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts

/-!
# Parts of closed manifolds

A manifold `Y` embedded in a closed manifold `N` of the same dimension and the closure `R` of its
complement, if that is a manifold, meet in the boundary of both.

## Main results

* `PLTopology.mem_nhdsWithin_iff_notMem_rimSet`: invariance of domain.
* `PLTopology.inter_eq_rimSet`, `PLTopology.inter_eq_rimSet_closure`.
-/

open Set Filter Topology PLBlob

namespace PLTopology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

/-- An interior point has the germ of a space. -/
theorem exists_sameGerm_univ {P : Set V} {x : V} (h : IsLocallyCube k P x) (hx : x ∈ P)
    (hr : x ∉ rimSet k P) : ∃ y, SameGerm P x (univ : Set (Fin k → ℝ)) y := by
  obtain ⟨y, hy⟩ := exists_sameGerm_orthant h hx
  rw [mem_rimSet_iff_of_sameGerm hy, not_exists] at hr
  refine ⟨y, hy.trans (sameGerm_of_eventually hy.symm.mem ?_)⟩
  have : ∀ᶠ z in 𝓝 y, ∀ i, 0 < z i := eventually_all.2 fun i =>
    (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds ((hy.symm.mem i).lt_of_ne (Ne.symm (hr i))))
  filter_upwards [this] with z hz
  exact iff_of_true trivial fun i => (hz i).le

theorem notMem_rimSet_of_sameGerm_univ {P : Set V} {x : V} {y : Fin k → ℝ}
    (h : SameGerm P x (univ : Set (Fin k → ℝ)) y) : x ∉ rimSet k P := by
  have h1 : SameGerm (univ : Set (Fin k → ℝ)) y (orthant k) 1 := by
    refine ⟨fun z => z + (1 - y), fun w => w - (1 - y), .of_affine trivial (by simp)
      ⟨univ, univ_mem, isPLOn_continuousAffineMap
        (ContinuousAffineMap.id ℝ _ + ContinuousAffineMap.const ℝ _ (1 - y)) univ⟩
      ⟨univ, univ_mem, isPLOn_continuousAffineMap
        (ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ (1 - y)) univ⟩ ?_
      (.of_forall fun w _ => ⟨trivial, by simp⟩)⟩
    have : ∀ᶠ z in 𝓝 y, ∀ i, y i - 1 < z i := eventually_all.2 fun i =>
      (continuous_apply i).continuousAt.eventually (lt_mem_nhds (sub_one_lt (y i)))
    filter_upwards [this] with z hz _
    refine ⟨fun i => ?_, by simp⟩
    have := hz i
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    linarith
  rw [mem_rimSet_iff_of_sameGerm (h.trans h1)]
  simp

omit [FiniteDimensional ℝ V] in
/-- **Invariance of domain** for piecewise-linear manifolds. -/
theorem mem_nhdsWithin_of_sameGerm_univ {P N : Set V} {x : V} (hPN : P ⊆ N) {y z : Fin k → ℝ}
    (hP : SameGerm P x (univ : Set (Fin k → ℝ)) y) (hN : SameGerm N x (univ : Set (Fin k → ℝ)) z) :
    P ∈ 𝓝[N] x := by
  obtain ⟨f, g, hf⟩ := hP
  obtain ⟨h, h', hh⟩ := hN
  obtain ⟨U, hU, hg⟩ := hf.right_affine
  obtain ⟨U', hU', hh'⟩ := hh.left_affine
  have hS : {v | v ∈ U' ∧ h' (h v) = v} ∈ 𝓝[N] x := by
    filter_upwards [hU', hh.left_inv] with v h1 h2 using ⟨h1, h2.2⟩
  have hT : {w | w ∈ U ∧ (g w ∈ P ∧ f (g w) = w) ∧ g w ∈ U' ∧ h' (h (g w)) = g w} ∈ 𝓝 y := by
    rw [nhdsWithin_univ] at hU
    filter_upwards [hU, nhdsWithin_univ y ▸ hf.right_inv,
      nhdsWithin_univ y ▸ hf.symm.tendsto (nhdsWithin_mono x hPN hS)] with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨O, hOT, hO, hyO⟩ := mem_nhds_iff.1 hT
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hO (f := h ∘ g)
    (hh'.1.comp (hg.1.mono fun w hw => (hOT hw).1) fun w hw => (hOT hw).2.2.1)
    fun w hw w' hw' he => by
      have h1 : g w = g w' := by
        rw [← (hOT hw).2.2.2, ← (hOT hw').2.2.2]
        exact congrArg h' he
      rw [← (hOT hw).2.1.2, h1, (hOT hw').2.1.2]
  have hmem : z ∈ h ∘ g '' O :=
    ⟨y, hyO, by rw [Function.comp_apply, hf.apply_eq_right, hh.apply_eq]⟩
  filter_upwards [hS, hh.tendsto (nhdsWithin_le_nhds (hopen.mem_nhds hmem))] with v hv ⟨w, hw, hwv⟩
  rw [← hv.2, ← hwv, Function.comp_apply, (hOT hw).2.2.2]
  exact (hOT hw).2.1.1

/-- An embedded manifold is a neighbourhood of its interior points in a closed manifold of the same
dimension. -/
theorem mem_nhdsWithin_iff_notMem_rimSet {P N : Set V} {x : V} (hPN : P ⊆ N) (hx : x ∈ P)
    (hP : IsLocallyCube k P x) {z : Fin k → ℝ} (hN : SameGerm N x (univ : Set (Fin k → ℝ)) z) :
    P ∈ 𝓝[N] x ↔ x ∉ rimSet k P := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine notMem_rimSet_of_sameGerm_univ ((sameGerm_of_eventually hx ?_).trans hN)
    filter_upwards [eventually_nhdsWithin_iff.1 h] with v hv using ⟨@hv, @hPN v⟩
  · obtain ⟨y, hy⟩ := exists_sameGerm_univ hP hx h
    exact mem_nhdsWithin_of_sameGerm_univ hPN hy hN

/-- Interior points are dense. -/
theorem frequently_notMem_rimSet {P : Set V} {x : V} (hx : x ∈ P) (hP : IsLocallyCube k P x) :
    ∃ᶠ z in 𝓝[P] x, z ∉ rimSet k P := by
  obtain ⟨y, f, g, hf⟩ := exists_sameGerm_orthant hP hx
  intro h
  have h1 : ∀ᶠ w in 𝓝[orthant k] y, ∃ i, w i = 0 := by
    filter_upwards [hf.symm.eventually, hf.symm.tendsto.eventually h] with w h1 h2
    exact (mem_rimSet_iff_of_sameGerm (.symm ⟨_, _, h1⟩)).1 (not_not.1 h2)
  have h2 : Tendsto (fun c : ℝ => y + fun _ => c) (𝓝[>] 0) (𝓝[orthant k] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun c : ℝ => y + fun _ => c := by fun_prop
      exact (this.tendsto' 0 y (by ext; simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c hc i
      exact add_nonneg (hf.mem_right i) (le_of_lt hc)
  obtain ⟨c, ⟨i, hi⟩, hc⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  exact (add_pos_of_nonneg_of_pos (hf.mem_right i) hc).ne' hi

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem mem_closure_diff_iff {N Y : Set V} {x : V} : x ∈ closure (N \ Y) ↔ Y ∉ 𝓝[N] x := by
  rw [mem_closure_iff_frequently, mem_nhdsWithin_iff_eventually, Filter.Frequently]
  simp only [Set.mem_sdiff, not_and, not_not]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem rimSet_subset (P : Set V) : rimSet k P ⊆ P := by
  cases k with
  | zero => exact empty_subset P
  | succ k => exact boundarySet_subset P

section Parts

variable {N Y R : Set V} (hN : ∀ x ∈ N, ∃ z, SameGerm N x (univ : Set (Fin k → ℝ)) z)
  (hNc : IsClosed N) (hYN : Y ⊆ N) (hYc : IsClosed Y) (hY : ∀ x ∈ Y, IsLocallyCube k Y x)
  (hR : ∀ x ∈ R, IsLocallyCube k R x) (hYR : R = closure (N \ Y))

include hN hYN hY hYR

/-- A part of a closed manifold meets the closure of its complement in its boundary. -/
theorem inter_eq_rimSet : Y ∩ R = rimSet k Y := by
  ext x
  rw [hYR, mem_inter_iff, mem_closure_diff_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, hz⟩ := hN x (hYN h.1)
    exact not_not.1 (mt (mem_nhdsWithin_iff_notMem_rimSet hYN h.1 (hY x h.1) hz).2 h.2)
  · have hx := rimSet_subset Y h
    obtain ⟨z, hz⟩ := hN x (hYN hx)
    exact ⟨hx, fun h' => (mem_nhdsWithin_iff_notMem_rimSet hYN hx (hY x hx) hz).1 h' h⟩

include hNc hYc hR

/-- The closure of the complement of a part of a closed manifold has the same boundary. -/
theorem inter_eq_rimSet_closure : Y ∩ R = rimSet k R := by
  have hRN : R ⊆ N := hYR ▸ closure_minimal sdiff_subset hNc
  ext x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, hz⟩ := hN x (hYN h.1)
    by_contra hx
    have h1 := (mem_nhdsWithin_iff_notMem_rimSet hRN h.2 (hR x h.2) hz).2 hx
    refine frequently_notMem_rimSet h.1 (hY x h.1) ?_
    filter_upwards [nhdsWithin_mono x hYN h1, self_mem_nhdsWithin] with v hv hvY
    rw [not_not, ← inter_eq_rimSet hN hYN hY hYR]
    exact ⟨hvY, hv⟩
  · have hx := rimSet_subset R h
    obtain ⟨z, hz⟩ := hN x (hRN hx)
    refine ⟨by_contra fun hxY => ?_, hx⟩
    refine (mem_nhdsWithin_iff_notMem_rimSet hRN hx (hR x hx) hz).1 ?_ h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hYc.isOpen_compl.mem_nhds hxY),
      self_mem_nhdsWithin] with v hv hvN
    exact hYR ▸ subset_closure ⟨hvN, hv⟩

end Parts

end PLTopology
