import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.ShellGenerators
import Mathlib.Topology.Instances.Int

/-!
# The cut shell is connected

If there are loops at height one half that cross the middle slice of one of some edges once and
those of the others not at all, then cutting the connected shell along these slices leaves it
connected: otherwise the indicator of a part, corrected by the angles of the crossings, would be
a real function with integral jumps that lifts a product of crossings, and the loops show that all
exponents of this product vanish.

## Main results

* `Canon.GraphThickening.isPathConnected_cutShell`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Real unitInterval

namespace Canon

/-- A continuous real function with integral values on a preconnected space is constant. -/
private theorem eq_of_forall_eq_intCast {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : Y → ℝ} (hf : Continuous f) (h : ∀ y, ∃ m : ℤ, f y = m) (a b : Y) : f a = f b := by
  choose g hg using h
  have hcast : ((↑) : ℤ → ℝ) ∘ g = f := funext fun y => (hg y).symm
  have : Continuous g :=
    Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 (hcast ▸ hf)
  rw [hg, hg, PreconnectedSpace.constant inferInstance this (x := a) (y := b)]

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] {T : GraphThickening X} {E : Finset (Fin T.edgeCount)}

open Classical in
/-- One on a part of the cut shell and on the slices whose near side meets it, zero elsewhere. -/
private def partCount (T : GraphThickening X) (E : Finset (Fin T.edgeCount)) (u : Set X) (x : X) :
    ℤ :=
  if (x ∈ T.cutShell (E : Set (Fin T.edgeCount)) ∧ x ∈ u) ∨
      ∃ k ∈ E, x ∈ T.midSlice k ∧ T.meridian k (sideProgress false) 0 ∈ u then 1 else 0

/-- The jump of the count across the slice of an edge. -/
private def jump (T : GraphThickening X) (E : Finset (Fin T.edgeCount)) (u : Set X)
    (i : Fin T.edgeCount) : ℤ :=
  partCount T E u (T.meridian i (sideProgress true) 0) -
    partCount T E u (T.meridian i (sideProgress false) 0)

/-- The count corrected by the angles of the crossings. -/
private def corrected (T : GraphThickening X) (E : Finset (Fin T.edgeCount)) (u : Set X) (x : X) :
    ℝ :=
  partCount T E u x +
    ∑ i ∈ E, (jump T E u i : ℝ) * (Complex.arg (T.crossingFun i x : ℂ) / (2 * π))

variable {u v : Set X}

/-- A point of the cut shell is on none of the slices. -/
private theorem partCount_of_mem {x : X} (hx : x ∈ T.cutShell (E : Set (Fin T.edgeCount))) :
    (x ∈ u → partCount T E u x = 1) ∧ (x ∉ u → partCount T E u x = 0) := by
  classical
  have : ∀ k ∈ E, x ∉ T.midSlice k := fun k hk hm => hx.2 (mem_biUnion hk hm)
  constructor <;> intro h
  · rw [partCount, if_pos (.inl ⟨hx, h⟩)]
  · rw [partCount, if_neg]
    rintro (h' | ⟨k, hk, hm, -⟩)
    exacts [h h'.2, this k hk hm]

/-- The count is constant near a point of the cut shell. -/
private theorem eventually_partCount_eq (hu : IsOpen u) (hv : IsOpen v)
    (hsub : T.cutShell (E : Set (Fin T.edgeCount)) ⊆ u ∪ v)
    (hdisj : ∀ x ∈ T.cutShell (E : Set (Fin T.edgeCount)), x ∈ u → x ∉ v) {x : X}
    (hx : x ∈ T.cutShell (E : Set (Fin T.edgeCount))) :
    ∀ᶠ y in 𝓝 x, partCount T E u y = partCount T E u x := by
  rcases hsub hx with h | h
  · filter_upwards [(T.isOpen_cutShell _).mem_nhds hx, hu.mem_nhds h] with y hy hy'
    rw [(partCount_of_mem hy).1 hy', (partCount_of_mem hx).1 h]
  · filter_upwards [(T.isOpen_cutShell _).mem_nhds hx, hv.mem_nhds h] with y hy hy'
    rw [(partCount_of_mem hy).2 fun h' => hdisj y hy h' hy',
      (partCount_of_mem hx).2 fun h' => hdisj x hx h' h]

/-- On a path connected part of the cut shell the count is constant. -/
private theorem partCount_eq_of_mem (hu : IsOpen u) (hv : IsOpen v)
    (hsub : T.cutShell (E : Set (Fin T.edgeCount)) ⊆ u ∪ v)
    (hdisj : ∀ x ∈ T.cutShell (E : Set (Fin T.edgeCount)), x ∈ u → x ∉ v) {S : Set X}
    (hS : IsPathConnected S) (hSC : S ⊆ T.cutShell (E : Set (Fin T.edgeCount))) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : partCount T E u x = partCount T E u y := by
  have := isPreconnected_iff_preconnectedSpace.1 hS.isConnected.isPreconnected
  refine PreconnectedSpace.constant inferInstance (f := fun z : S => partCount T E u z)
    (continuous_iff_continuousAt.2 fun z => ?_) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
  exact (continuousAt_const (y := partCount T E u z)).congr
    ((continuous_subtype_val.continuousAt (x := z)).eventually
      ((eventually_partCount_eq hu hv hsub hdisj (hSC z.2)).mono fun _ h => h.symm))

/-- The corrected count is continuous on the shell. -/
private theorem continuousOn_corrected (hu : IsOpen u) (hv : IsOpen v)
    (hsub : T.cutShell (E : Set (Fin T.edgeCount)) ⊆ u ∪ v)
    (hdisj : ∀ x ∈ T.cutShell (E : Set (Fin T.edgeCount)), x ∈ u → x ∉ v) :
    ContinuousOn (corrected T E u) T.shell := by
  classical
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hxC : x ∈ T.cutShell (E : Set (Fin T.edgeCount))
  · refine ((continuousAt_const (y := (partCount T E u x : ℝ))).congr ?_).add
      (tendsto_finsetSum _ fun i hi => ?_)
    · filter_upwards [eventually_partCount_eq hu hv hsub hdisj hxC] with y hy
      rw [hy]
    refine (ContinuousAt.div_const ?_ _).const_mul _
    refine ContinuousAt.comp (f := fun y => (T.crossingFun i y : ℂ)) (g := Complex.arg)
      (Complex.continuousAt_arg
        (crossing_mem_slitPlane (i := i) (x := ⟨x, hx⟩) fun h => hxC.2 (mem_biUnion hi h))) ?_
    have hlt : x ∈ T.height ⁻¹' Iio 1 := hx.2
    have := ((T.height.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds hlt)
    exact continuous_subtype_val.continuousAt.comp
      (((continuousOn_iff_continuous_domRestrict (s := T.height ⁻¹' Iio 1) (f := T.crossingFun i)).2
        (T.crossing i).continuous).continuousAt this)
  · obtain ⟨k, hk, hxk⟩ : ∃ k ∈ E, x ∈ T.midSlice k := by
      by_contra! h
      exact hxC ⟨hx, fun hm => by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hm
        exact h i hi hxi⟩
    have hxt := (mem_midSlice.1 hxk).1
    set c := partCount T E u (T.meridian k (sideProgress false) 0) with hc
    have hev : corrected T E u =ᶠ[𝓝 x]
        fun y => (c : ℝ) + (jump T E u k : ℝ) * T.progress k y := by
      filter_upwards [(T.tube k).open_target.mem_nhds hxt, T.isOpen_shell.mem_nhds hx] with y hy hys
      have hp := progress_mem_Ioo hy
      have hcr : T.crossingFun k y = Circle.exp (2 * π * T.progress k y) := if_pos hy
      have hother : ∀ i ∈ E, i ≠ k →
          (jump T E u i : ℝ) * (Complex.arg (T.crossingFun i y : ℂ) / (2 * π)) = 0 :=
        fun i _ hik => by
          rw [crossingFun, if_neg fun h => (T.disjoint_tube hik).notMem_of_mem_left h hy]
          simp
      rw [corrected, Finset.sum_eq_single k hother fun h => absurd hk h]
      have hπ := Real.pi_pos
      rcases lt_trichotomy (T.progress k y) (1 / 2) with h | h | h
      · have hJ : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 \ {1 / 2} := fun t ht =>
          ⟨⟨ht.1, by linarith [ht.2]⟩, ht.2.ne⟩
        rw [partCount_eq_of_mem hu hv hsub hdisj
          (isPathConnected_layer (convex_Ioo _ _) (hJ.trans sdiff_subset)
            (nonempty_Ioo.2 one_half_pos)) (layer_subset_cutShell hJ)
          ((mem_layer (hJ.trans sdiff_subset)).2 ⟨hy, hys, hp.1, h⟩)
          (meridian_mem_layer (i := k) (t := sideProgress false) (by norm_num [sideProgress]) 0),
          ← hc, hcr, Circle.arg_exp (by nlinarith [mul_pos hπ hp.1]) (by nlinarith [hp.2])]
        field_simp
      · have hym : y ∈ T.midSlice k := mem_midSlice.2 ⟨hy, h⟩
        have hyC : partCount T E u y = c := by
          have hside := meridian_side_mem_cutShell (T := T) (i := k)
            (E := (E : Set (Fin T.edgeCount))) false 0
          by_cases hu' : T.meridian k (sideProgress false) 0 ∈ u
          · rw [hc, (partCount_of_mem hside).1 hu', partCount, if_pos (.inr ⟨k, hk, hym, hu'⟩)]
          · rw [hc, (partCount_of_mem hside).2 hu', partCount, if_neg]
            rintro (h' | ⟨i, hi, him, hiu⟩)
            · exact h'.1.2 (mem_biUnion hk hym)
            · obtain rfl : i = k := by
                by_contra hne
                exact (T.disjoint_tube hne).notMem_of_mem_left (mem_midSlice.1 him).1 hy
              exact hu' hiu
        rw [hyC, hcr, Circle.arg_exp (by nlinarith [mul_pos hπ hp.1]) (by nlinarith [hp.2])]
        field_simp
      · have hJ : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 \ {1 / 2} := fun t ht =>
          ⟨⟨by linarith [ht.1], ht.2⟩, ht.1.ne'⟩
        have he : Circle.exp (2 * π * T.progress k y) =
            Circle.exp (2 * π * T.progress k y - 2 * π) := by
          rw [Circle.exp_sub, Circle.exp_two_pi, div_one]
        rw [partCount_eq_of_mem hu hv hsub hdisj
          (isPathConnected_layer (convex_Ioo _ _) (hJ.trans sdiff_subset)
            (nonempty_Ioo.2 one_half_lt_one)) (layer_subset_cutShell hJ)
          ((mem_layer (hJ.trans sdiff_subset)).2 ⟨hy, hys, h, hp.2⟩)
          (meridian_mem_layer (i := k) (t := sideProgress true) (by norm_num [sideProgress]) 0),
          hcr, he, Circle.arg_exp (by nlinarith [mul_pos hπ hp.1]) (by nlinarith [hp.2])]
        simp only [jump, hc, Int.cast_sub]
        field_simp
        ring
    exact (continuousAt_const.add (((T.continuousOn_progress k).continuousAt
      (((T.isOpen_star _).union (T.isOpen_star _)).mem_nhds
        (.inl (T.target_subset_star k hxt).1))).const_mul _)).congr hev.symm

/-- If loops at height one half cross each of the middle slices of some edges once and the others
not at all, the connected shell stays path connected when cut along these slices. -/
theorem isPathConnected_cutShell [LocallyPathConnectedSpace X] (hshell : IsConnected T.shell)
    (hloop : ∀ j ∈ E, ∃ (x₀ : T.height ⁻¹' Iio 1) (γ : Path x₀ x₀),
      (∀ t, T.height (γ t) = 1 / 2) ∧ ∀ i ∈ E, circleDegreeHom (T.crossing i) x₀
        (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd (if j = i then 1 else 0 : ℤ)) :
    IsPathConnected (T.cutShell (E : Set (Fin T.edgeCount))) := by
  classical
  refine (T.isOpen_cutShell _).isConnected_iff_isPathConnected.1 ⟨?_, ?_⟩
  · rcases E.eq_empty_or_nonempty with rfl | ⟨i, -⟩
    · obtain ⟨x, hx⟩ := hshell.nonempty
      exact ⟨x, hx, by simp⟩
    · exact ⟨_, meridian_side_mem_cutShell (i := i) false 0⟩
  intro u v hu hv hsub ⟨a, haC, hau⟩ ⟨b, hbC, hbv⟩
  by_contra hne
  have hdisj : ∀ x ∈ T.cutShell (E : Set (Fin T.edgeCount)), x ∈ u → x ∉ v :=
    fun x hx h h' => hne ⟨x, hx, h, h'⟩
  have hcont := continuousOn_corrected hu hv hsub hdisj
  -- the loops kill every jump
  have hzero : ∀ j ∈ E, jump T E u j = 0 := by
    intro j hj
    obtain ⟨x₀, γ, hγ, hdeg⟩ := hloop j hj
    have hmem : ∀ s, (γ s : X) ∈ T.shell := fun s => by
      change T.height (γ s) ∈ Ioo (0 : ℝ) 1
      rw [hγ s]
      norm_num
    choose L n hL hn using fun i => exists_loop_lift (T.crossing i) γ
    have hn' : ∀ i ∈ E, (n i : ℝ) = if j = i then 1 else 0 := fun i hi => by
      have := hdeg i hi
      rw [circleDegreeHom_of_lift _ (L i) (hL i) (hn i)] at this
      rw [Multiplicative.ofAdd.injective this]
      split_ifs <;> simp
    let D : I → ℝ := fun s =>
      corrected T E u (γ s) - ∑ i ∈ E, (jump T E u i : ℝ) * (L i s / (2 * π))
    have hD : Continuous D :=
      (hcont.comp_continuous (continuous_subtype_val.comp γ.continuous) hmem).sub
        (continuous_finsetSum _ fun i _ => continuous_const.mul ((L i).continuous.div_const _))
    have hint : ∀ s, ∃ m : ℤ, D s = m := fun s => by
      have : ∀ i, ∃ m : ℤ, L i s = Complex.arg (T.crossingFun i (γ s) : ℂ) + m * (2 * π) :=
        fun i => Circle.exp_eq_exp.1 ((hL i s).trans (Circle.exp_arg _).symm)
      choose m hm using this
      refine ⟨partCount T E u (γ s) - ∑ i ∈ E, jump T E u i * m i, ?_⟩
      simp only [D, corrected, hm, Int.cast_sub, Int.cast_sum, Int.cast_mul]
      rw [add_sub_assoc, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
      ring
    have h01 : D 0 = D 1 := eq_of_forall_eq_intCast hD hint 0 1
    simp only [D, γ.source, γ.target] at h01
    have hsum : ∑ i ∈ E, (jump T E u i : ℝ) * (n i : ℝ) = 0 := by
      have : ∑ i ∈ E, (jump T E u i : ℝ) * (n i : ℝ) =
          ∑ i ∈ E, (jump T E u i : ℝ) * (L i 1 / (2 * π)) -
            ∑ i ∈ E, (jump T E u i : ℝ) * (L i 0 / (2 * π)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, ← sub_div, hn i, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      linarith
    rw [Finset.sum_congr rfl fun i hi => by rw [hn' i hi]] at hsum
    simpa [hj] using hsum
  -- so the count is constant
  have := isPreconnected_iff_preconnectedSpace.1 hshell.isPreconnected
  have hcorr : ∀ x, corrected T E u x = partCount T E u x := fun x => by
    rw [corrected, Finset.sum_eq_zero fun i hi => by rw [hzero i hi]; simp, add_zero]
  have := eq_of_forall_eq_intCast (hcont.comp_continuous continuous_subtype_val fun z => z.2)
    (fun z => ⟨_, hcorr z⟩) (⟨a, haC.1⟩ : T.shell) ⟨b, hbC.1⟩
  rw [Function.comp_apply, Function.comp_apply, hcorr, hcorr, (partCount_of_mem haC).1 hau,
    (partCount_of_mem hbC).2 fun h => hdisj b hbC h hbv] at this
  norm_num at this

end GraphThickening

end Canon
