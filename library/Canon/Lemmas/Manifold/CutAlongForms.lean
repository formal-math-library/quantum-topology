/-
Forms on a manifold from forms on the manifold cut along a hypersurface.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.CutAlong

/-!
# Descending forms along a cut

Let `M'` be the manifold `M` cut along a hypersurface, with gluing map `π`.  The gluing map is a
local diffeomorphism away from the new boundary.  A smooth form on `M'` which over an open set
`U` containing the hypersurface is the pull-back by `π` of a form smooth on `U` is the pull-back
of a smooth form on `M`.

## Main results

* `Manifold.IsCutAlong.isLocalDiffeomorphAt`: the gluing map away from the hypersurface.
* `Manifold.IsCutAlong.exists_pullback_eq`: the descended form.
* `Manifold.IsCutAlong.pullback_injective`: it is unique.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace n) M']
  [IsManifold (𝓡∂ n) ∞ M']
  {e : Y → M} {π : M' → M} {jp jm : Y → M'} {q : ℕ}

namespace IsCutAlong

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ M'] in
/-- A form on the manifold is determined by its pull-back to the cut manifold. -/
theorem pullback_injective (h : IsCutAlong (𝓡∂ n) (𝓡∂ n) J e π jp jm)
    {η η' : (y : M) → TangentSpace (𝓡∂ n) y [⋀^Fin q]→L[ℝ] ℝ}
    (heq : pullback (𝓡∂ n) (𝓡∂ n) π η = pullback (𝓡∂ n) (𝓡∂ n) π η') : η = η' := by
  obtain ⟨-, -, -, -, -, ⟨-, -, hsurj, hbij⟩, -, -⟩ := h
  refine sub_eq_zero.1 (eq_zero_of_pullback_eq_zero hsurj (fun x => (hbij x).2) ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ η', pullback_add, pullback_smul, heq, neg_one_smul,
    add_neg_cancel]

/-- Away from the two copies of the hypersurface the gluing map is a local diffeomorphism, when
the hypersurface is closed. -/
theorem isLocalDiffeomorphAt (h : IsCutAlong (𝓡∂ n) (𝓡∂ n) J e π jp jm)
    (he : IsClosed (range e)) {x : M'} (hx : π x ∉ range e) :
    IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ π x := by
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, hbij⟩, ⟨-, -, hpre, -⟩, hbd⟩ := h
  by_cases hxb : (𝓡∂ n).IsBoundaryPoint x
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hπ (hbij x) ?_
    filter_upwards [(he.preimage hπ.continuous).isOpen_compl.mem_nhds hx] with y hy hyb
    rcases (Set.ext_iff.1 hbd y).1 hyb with hy' | hy'
    · exact hy'
    · exact absurd ((Set.ext_iff.1 hpre y).2 hy') hy
  · exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).2 hxb)
      (Eventually.of_forall fun y => hπ y) (hbij x)

open Classical in
/-- **Descent of forms.**  A smooth form on the cut manifold which over an open set containing
the hypersurface is the pull-back of a form smooth there is the pull-back of a smooth form. -/
theorem exists_pullback_eq (h : IsCutAlong (𝓡∂ n) (𝓡∂ n) J e π jp jm)
    (he : IsClosed (range e)) {θ' : (x : M') → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ' : IsSmoothForm (𝓡∂ n) θ') {U : Set M} (hU : IsOpen U) (heU : range e ⊆ U)
    {α : (y : M) → TangentSpace (𝓡∂ n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hα : ∀ y ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ n) y α) (range (𝓡∂ n))
      (extChartAt (𝓡∂ n) y y))
    (heq : ∀ x, π x ∈ U → θ' x = pullback (𝓡∂ n) (𝓡∂ n) π α x) :
    ∃ θ : (y : M) → TangentSpace (𝓡∂ n) y [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ n) θ ∧ pullback (𝓡∂ n) (𝓡∂ n) π θ = θ' ∧ ∀ y ∈ U, θ y = α y := by
  have hloc : ∀ x, π x ∉ range e → IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ π x :=
    fun x hx => h.isLocalDiffeomorphAt he hx
  obtain ⟨-, -, -, -, -, ⟨hπ, -, hsurj, hbij⟩, ⟨-, -, hpre, hinj⟩, -⟩ := h
  choose g hg using hsurj
  -- over `U` the form is `α`, elsewhere it is transported by the differential
  let D : (x : M') → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := fun x =>
    ContinuousLinearEquiv.ofBijective (mfderiv (𝓡∂ n) (𝓡∂ n) π x)
      (LinearMap.ker_eq_bot.2 (hbij x).1) (LinearMap.range_eq_top.2 (hbij x).2)
  let θ : (y : M) → TangentSpace (𝓡∂ n) y [⋀^Fin q]→L[ℝ] ℝ := fun y =>
    if y ∈ U then α y else
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from θ' (g y)).compContinuousLinearMap
        ((D (g y)).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hθU : ∀ y ∈ U, θ y = α y := fun y hy => if_pos hy
  have hpull : pullback (𝓡∂ n) (𝓡∂ n) π θ = θ' := by
    funext x
    by_cases hx : π x ∈ U
    · rw [heq x hx]
      ext v
      rw [pullback_apply, pullback_apply, hθU _ hx]
    · have hxe : π x ∉ range e := fun hc => hx (heU hc)
      have hgx : g (π x) = x :=
        hinj (show g (π x) ∈ (π ⁻¹' range e)ᶜ from fun hc => hxe (by rwa [mem_preimage, hg] at hc))
          hxe (hg _)
      ext v
      refine (pullback_apply (I := 𝓡∂ n) (I' := 𝓡∂ n) π θ x v).trans ?_
      have key : ∀ x₁ x₂ : M', x₁ = x₂ → ∀ w : Fin q → EuclideanSpace ℝ (Fin n),
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from θ' x₁)
              (fun i => (D x₁).symm (w i)) =
            (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from θ' x₂)
              (fun i => (D x₂).symm (w i)) := by
        rintro x₁ _ rfl w
        rfl
      show (if π x ∈ U then α (π x) else _) _ = _
      rw [if_neg hx]
      refine (key (g (π x)) x hgx _).trans ?_
      exact congrArg (θ' x) (funext fun i => (D x).symm_apply_apply (v i))
  refine ⟨θ, ?_, hpull, hθU⟩
  refine isSmoothForm_of_forall_contDiffWithinAt fun y => ?_
  by_cases hy : y ∈ U
  · have hev : formInChartB (𝓡∂ n) y θ =ᶠ[𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) y y)]
        formInChartB (𝓡∂ n) y α :=
      formInChart_eventuallyEq_of_eventuallyEq y (mem_extChartAt_target y)
        (by rw [extChartAt_to_inv]; exact eventually_of_mem (hU.mem_nhds hy) hθU)
    exact (hα y hy).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_range_self _))
  · -- locally the inverse of the gluing map
    have hye : π (g y) ∉ range e := by rw [hg]; exact fun hc => hy (heU hc)
    have hl := hloc (g y) hye
    have key : ∀ᶠ y' in 𝓝 (π (g y)), θ y' =
        pullback (𝓡∂ n) (𝓡∂ n) hl.localInverse θ' y' := by
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y' hy'
      have h1 : π (hl.localInverse y') = y' := hl.localInverse_right_inv hy'
      have hgd : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) hl.localInverse y' :=
        (hl.localInverse_contMDiffOn.contMDiffAt
          (hl.localInverse.open_source.mem_nhds hy')).mdifferentiableAt (by simp)
      have h4 : π ∘ hl.localInverse =ᶠ[𝓝 y'] id :=
        Filter.eventuallyEq_of_mem (hl.localInverse.open_source.mem_nhds hy')
          hl.localInverse_eqOn_right
      have h3 := mfderiv_comp y' ((hπ _).mdifferentiableAt (by simp)) hgd
      rw [h4.mfderiv_eq, mfderiv_id] at h3
      ext w
      rw [← hpull, pullback_apply, pullback_apply]
      have key2 : ∀ y₁ y₂ : M, y₁ = y₂ → ∀ w : Fin q → EuclideanSpace ℝ (Fin n),
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from θ y₁) w =
            (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from θ y₂) w := by
        rintro y₁ _ rfl w
        rfl
      refine (key2 y' (π (hl.localInverse y')) h1.symm w).trans ?_
      exact congrArg (θ (π (hl.localInverse y'))) (funext fun i =>
        (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T (w i)) h3 :))
    rw [hg] at key
    have hev : formInChartB (𝓡∂ n) y θ =ᶠ[𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) y y)]
        formInChartB (𝓡∂ n) y (pullback (𝓡∂ n) (𝓡∂ n) hl.localInverse θ') :=
      formInChart_eventuallyEq_of_eventuallyEq y (mem_extChartAt_target y)
        (by rw [extChartAt_to_inv]; exact key)
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev
      (hev.self_of_nhdsWithin (mem_range_self _))
    refine contDiffWithinAt_formInChart_pullback ?_ (hθ'.contDiffWithinAt _)
    have hsrc : hl.localInverse.source ∈ 𝓝 y :=
      hl.localInverse.open_source.mem_nhds
        ((congrArg (· ∈ hl.localInverse.source) (hg y)).mp hl.localInverse_mem_source)
    filter_upwards [eventually_mem_nhds_iff.2 hsrc] with y' hy'
    exact hl.localInverse_contMDiffOn.contMDiffAt hy'

end IsCutAlong

end Manifold
