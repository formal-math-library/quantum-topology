/-
Forms in normal form near a part of the boundary.
-/
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryNeighbourhood

/-!
# Normal form near the boundary

Let `r` be a smooth map, defined near a part `R` of the boundary of a compact manifold, which
fixes the points of `R`; a retraction of a collar is one.  A smooth form whose differential near
`R` is that of its pull-back by `r` becomes the pull-back by `r` near `R` after subtraction of the
differential of a form vanishing tangentially on `R`.  So closed forms, and primitives of forms
in normal form, can be assumed constant along a collar.

## Main results

* `Manifold.LocalCohomology.mfderiv_apply_eq_self_of_forall_eq`: the differential of such a map
  fixes the vectors tangent to `R`.
* `Manifold.LocalCohomology.exists_extDeriv_add_eventuallyEq_pullback`: the normal form.
* `Manifold.LocalCohomology.eventually_eq_pullback_of_zero`: in degree zero there is nothing to
  subtract.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {R : Set M}
  (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R)

include hRb hRo in
omit [IsManifold (𝓡∂ n) ∞ M] in
/-- Points of the wall of the preferred chart at a point of `R`, near it, lie in `R`. -/
theorem eventually_symm_mem [IsManifold (𝓡∂ n) ∞ M] {x : M} (hx : x ∈ R)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, extChartAt (𝓡∂ n) x x + t • v ∈ (extChartAt (𝓡∂ n) x).target ∧
      (extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x + t • v) ∈ R := by
  set e := extChartAt (𝓡∂ n) x
  have hz0 : (e x) 0 = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source x)).1 (hRb hx)
  have hrange : ∀ t : ℝ, e x + t • v ∈ range (𝓡∂ n) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (e x + t • v) 0
    simp [hz0, hv]
  have htend : Tendsto (fun t : ℝ => e x + t • v) (𝓝 0) (𝓝[range (𝓡∂ n)] (e x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hrange⟩
    simpa using ((continuous_id.smul continuous_const).const_add (e x)).tendsto
      (f := fun t : ℝ => e x + t • v) 0
  have hsymm : Tendsto e.symm (𝓝[range (𝓡∂ n)] (e x)) (𝓝 x) := by
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ n) x).tendsto
    rw [extChartAt_to_inv] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually (extChartAt_target_mem_nhdsWithin x),
    (hsymm.comp htend).eventually (hRo x hx)] with t ht hR
  refine ⟨ht, hR ?_⟩
  show (𝓡∂ n).IsBoundaryPoint (e.symm (e x + t • v))
  rw [isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target ht), e.right_inv ht]
  simp [hz0, hv]

include hRb hRo in
/-- The differential of a map fixing the points of `R` fixes the vectors tangent to `R`. -/
theorem mfderiv_apply_eq_self_of_forall_eq {r : M → M} {x : M} (hx : x ∈ R)
    (hr : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) r x) (hid : ∀ y ∈ R, r y = y)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) : mfderiv (𝓡∂ n) (𝓡∂ n) r x v = v := by
  set e := extChartAt (𝓡∂ n) x
  set g := writtenInExtChartAt (𝓡∂ n) (𝓡∂ n) x r
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡∂ n) (𝓡∂ n) r x
  have hg : HasFDerivWithinAt g L (range (𝓡∂ n)) (e x) := hr.hasMFDerivAt.2
  have hev : ∀ᶠ t : ℝ in 𝓝 0, g (e x + t • v) = e x + t • v := by
    filter_upwards [eventually_symm_mem hRb hRo hx hv] with t ht
    show extChartAt (𝓡∂ n) (r x) (r (e.symm (e x + t • v))) = _
    rw [hid x hx, hid _ ht.2]
    exact e.right_inv ht.1
  have hrange : ∀ t : ℝ, e x + t • v ∈ range (𝓡∂ n) := fun t => by
    have hz0 : (e x) 0 = 0 :=
      (isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source x)).1 (hRb hx)
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (e x + t • v) 0
    simp [hz0, hv]
  have hline : HasDerivAt (fun t : ℝ => e x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e x)
  have hcomp : HasDerivAt (fun t : ℝ => g (e x + t • v)) (L v) 0 :=
    hg.comp_hasDerivAt_of_eq (0 : ℝ) hline (Eventually.of_forall hrange) (by simp)
  exact hcomp.unique (hline.congr_of_eventuallyEq hev)

include hRb hRo in
/-- A form and its pull-back by a map fixing the points of `R` agree on the vectors tangent to
`R`. -/
theorem sub_pullback_mem_tangentialZero {r : M → M} {x : M} (hx : x ∈ R)
    (hr : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) r x) (hid : ∀ y ∈ R, r y = y) {q : ℕ}
    (η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ) :
    (η - pullback (𝓡∂ n) (𝓡∂ n) r η) x ∈ tangentialZero R q x := fun _ v hv => by
  show η x v - pullback (𝓡∂ n) (𝓡∂ n) r η x v = 0
  refine sub_eq_zero.2 (Eq.symm ?_)
  refine (pullback_apply (I := 𝓡∂ n) (I' := 𝓡∂ n) r η x v).trans ?_
  rw [show (fun i => mfderiv (𝓡∂ n) (𝓡∂ n) r x (v i)) = v from
    funext fun i => mfderiv_apply_eq_self_of_forall_eq hRb hRo hx hr hid (hv i), hid x hx]

include hRb hRo in
/-- If the differential of a smooth form is near `R` that of its pull-back by `r`, the form minus
its pull-back is closed there and vanishes tangentially on `R`. -/
theorem sub_pullback_mem_cocyclesOn {r : M → M} {U : Set M} (hU : IsOpen U)
    (hr : ∀ x ∈ U, ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ r x) (hid : ∀ y ∈ R, r y = y) {q : ℕ}
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡∂ n) η)
    (hd : ∀ x ∈ U, Manifold.extDeriv (𝓡∂ n) η x =
      pullback (𝓡∂ n) (𝓡∂ n) r (Manifold.extDeriv (𝓡∂ n) η) x) :
    η - pullback (𝓡∂ n) (𝓡∂ n) r η ∈ cocyclesOn (I := 𝓡∂ n) (tangentialZero R) U q := by
  have hev : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ r y := fun x hx =>
    eventually_of_mem (hU.mem_nhds hx) hr
  have h1 : ∀ x ∈ U, ContDiffWithinAt ℝ ∞
      (formInChartB (𝓡∂ n) x (pullback (𝓡∂ n) (𝓡∂ n) r η)) (range (𝓡∂ n))
      (extChartAt (𝓡∂ n) x x) := fun x hx =>
    contDiffWithinAt_formInChart_pullback (hev x hx) (hη.contDiffWithinAt (r x))
  have heq : ∀ x, formInChartB (𝓡∂ n) x (η - pullback (𝓡∂ n) (𝓡∂ n) r η) =
      formInChartB (𝓡∂ n) x η - formInChartB (𝓡∂ n) x (pullback (𝓡∂ n) (𝓡∂ n) r η) := fun x => by
    funext z
    ext v
    rfl
  refine ⟨fun x hx => ⟨?_, fun hxR => sub_pullback_mem_tangentialZero hRb hRo hxR
    ((hr x hx).mdifferentiableAt (by simp)) hid η hxR⟩, fun x hx => ?_⟩
  · rw [heq]
    exact (hη.contDiffWithinAt x).sub (h1 x hx)
  · have h2 := extDeriv_add_apply (x := x) (η₁ := η - pullback (𝓡∂ n) (𝓡∂ n) r η)
      (η₂ := pullback (𝓡∂ n) (𝓡∂ n) r η) (by
        rw [heq]
        exact ((hη.contDiffWithinAt x).sub (h1 x hx)).differentiableWithinAt (by simp))
      ((h1 x hx).differentiableWithinAt (by simp))
    rw [sub_add_cancel, extDeriv_pullback_apply (hev x hx)
      ((hη.contDiffWithinAt (r x)).differentiableWithinAt (by simp)), ← hd x hx] at h2
    exact add_eq_right.1 h2.symm

variable [T2Space M] [CompactSpace M]

include hRc hRb hRo in
/-- In degree zero a form with the differential of its pull-back is that pull-back near `R`. -/
theorem eventually_eq_pullback_of_zero {r : M → M} {U : Set M} (hU : IsOpen U) (hRU : R ⊆ U)
    (hr : ∀ x ∈ U, ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ r x) (hid : ∀ y ∈ R, r y = y)
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin 0]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡∂ n) η)
    (hd : ∀ x ∈ U, Manifold.extDeriv (𝓡∂ n) η x =
      pullback (𝓡∂ n) (𝓡∂ n) r (Manifold.extDeriv (𝓡∂ n) η) x) :
    ∃ V, IsOpen V ∧ R ⊆ V ∧ V ⊆ U ∧ ∀ x ∈ V, η x = pullback (𝓡∂ n) (𝓡∂ n) r η x := by
  obtain ⟨V, hV, hRV, hVU, hle⟩ :=
    isAcyclicNear_tangentialZero hRc hRb hRo 0 U hU hRU
  exact ⟨V, hV, hRV, hVU, fun x hx =>
    sub_eq_zero.1 (hle (sub_pullback_mem_cocyclesOn hRb hRo hU hr hid hη hd) x hx)⟩

include hRc hRb hRo in
/-- **The normal form.**  A smooth form of positive degree whose differential near `R` is that of
its pull-back by `r` differs from the differential of a smooth form vanishing tangentially on
`R`, supported in the given neighbourhood, by a form which near `R` is the pull-back of the given
one by `r`. -/
theorem exists_extDeriv_add_eventuallyEq_pullback {r : M → M} {U : Set M} (hU : IsOpen U)
    (hRU : R ⊆ U) (hr : ∀ x ∈ U, ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ r x) (hid : ∀ y ∈ R, r y = y)
    {q : ℕ} {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ n) η)
    (hd : ∀ x ∈ U, Manifold.extDeriv (𝓡∂ n) η x =
      pullback (𝓡∂ n) (𝓡∂ n) r (Manifold.extDeriv (𝓡∂ n) η) x) :
    ∃ ν : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ n) ν ∧ (∀ x, ν x ∈ tangentialZero R q x) ∧ (∀ x ∉ U, ν x = 0) ∧
      ∃ V, IsOpen V ∧ R ⊆ V ∧ V ⊆ U ∧
        ∀ x ∈ V, η x = Manifold.extDeriv (𝓡∂ n) ν x + pullback (𝓡∂ n) (𝓡∂ n) r η x := by
  classical
  obtain ⟨W, hW, hRW, hWU, hle⟩ :=
    isAcyclicNear_tangentialZero hRc hRb hRo (q + 1) U hU hRU
  obtain ⟨α, hα, hαd⟩ := hle (sub_pullback_mem_cocyclesOn hRb hRo hU hr hid hη hd)
  -- cut the primitive off inside `W`
  have : LocallyCompactSpace (EuclideanHalfSpace n) := (𝓡∂ n).locallyCompactSpace
  have := Manifold.metrizableSpace (𝓡∂ n) M
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡∂ n)
    hW.isClosed_compl hRc (disjoint_left.2 fun x hx hx' => hx (hRW hx'))
  set ν : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ :=
    fun x => if x ∈ W then f x • α x else 0
  have hν : ν ∈ smoothFormsOn (tangentialZero R) univ q :=
    indicator_fun_smul_mem hW f.contMDiff hα fun x _ => by
      by_cases hx : x ∈ W
      · exact Or.inr hx
      · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf1 hx)
  refine ⟨ν, isSmoothForm_of_forall_contDiffWithinAt fun x => (hν x trivial).1,
    fun x => (hν x trivial).2, fun x hx => if_neg fun hxW => hx (hWU hxW), W ∩ interior {x | f x = 1}, hW.inter isOpen_interior,
    subset_inter hRW (subset_interior_iff_mem_nhdsSet.2 hf0), inter_subset_left.trans hWU,
    fun x hx => ?_⟩
  have hνα : ∀ᶠ y in 𝓝 x, ν y = α y := by
    filter_upwards [(hW.inter isOpen_interior).mem_nhds hx] with y hy
    have h1 : f y = 1 := interior_subset (s := {z | f z = 1}) hy.2
    show (if y ∈ W then f y • α y else 0) = α y
    rw [if_pos hy.1, h1, one_smul]
  rw [extDeriv_congr_of_eventuallyEq hνα, hαd x hx.1]
  exact (sub_add_cancel (η x) _).symm

end Manifold.LocalCohomology
