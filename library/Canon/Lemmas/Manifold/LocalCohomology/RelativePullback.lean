/-
Pull-back of relative forms and classes along maps of manifolds with boundary.
-/
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryPullback

/-!
# Pull-back of relative cohomology

A smooth map which carries a part `s` of the boundary into a part `t` of the boundary of the
target pulls the forms with Dirichlet conditions on `t` back to those with Dirichlet conditions on
`s`, so it acts on the relative cohomology.

## Main results

* `Manifold.LocalCohomology.pullback_mem_relativeForms`
* `Manifold.LocalCohomology.exists_relativePullback`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {k d : ℕ}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
  [CompactSpace N']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (k + 1)) M']
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] [T2Space M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
  [IsManifold (𝓡∂ (d + 1)) ∞ M]
  {j' : N' → M'} {j : N → M} {f : M' → M} {s : Set N'} {t : Set N} {q : ℕ}

/-- A map carrying a clopen part of the boundary into a part of the boundary pulls the forms
vanishing on the latter back to forms vanishing on the former. -/
theorem pullback_mem_relativeForms (hj' : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j')
    (hb' : range j' = (𝓡∂ (k + 1)).boundary M')
    (hinj' : ∀ y, Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j' y)) (hje' : Injective j')
    (hs : IsOpen s)
    (hj : ContMDiff (𝓡 d) (𝓡∂ (d + 1)) ∞ j) (hb : range j ⊆ (𝓡∂ (d + 1)).boundary M)
    (hinj : ∀ y, Injective (mfderiv (𝓡 d) (𝓡∂ (d + 1)) j y))
    (hf : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) ∞ f) (hmap : ∀ z ∈ s, f (j' z) ∈ j '' t)
    {η : (x : M) → TangentSpace (𝓡∂ (d + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ relativeForms (𝓡∂ (d + 1)) M (𝓡 d) j t q) :
    pullback (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) f η ∈
      relativeForms (𝓡∂ (k + 1)) M' (𝓡 k) j' s q := by
  rw [mem_relativeForms_iff hj' hb'.subset hinj']
  refine fun x _ => ⟨(hη.1.pullback hf).contDiffWithinAt x, ?_⟩
  rintro ⟨z, hz, rfl⟩ v hv
  have ht := ((mem_relativeForms_iff hj hb hinj t).1 hη (f (j' z)) trivial).2 (hmap z hz)
  refine (pullback_apply (I := 𝓡∂ (k + 1)) (I' := 𝓡∂ (d + 1)) f η (j' z) v).trans ?_
  refine ht _ fun i => mfderiv_apply_zero_of_eventually_boundary
    ((hf _).mdifferentiableAt (by simp)) (hb' ▸ mem_range_self z) ?_ (hv i)
  have hcl : IsClosed (j' '' sᶜ) := (hs.isClosed_compl.isCompact.image hj'.continuous).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds fun h => by
    obtain ⟨z', hz', he⟩ := h
    exact hz' (hje' he ▸ hz)] with y hy hyb
  obtain ⟨z', rfl⟩ := hb'.symm.subset hyb
  have hz' : z' ∈ s := not_not.1 fun h => hy (mem_image_of_mem j' h)
  obtain ⟨w, -, hw⟩ := hmap z' hz'
  exact hb ⟨w, hw⟩

/-- The action on classes of such a map. -/
theorem exists_relativePullback (hj' : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j')
    (hb' : range j' = (𝓡∂ (k + 1)).boundary M')
    (hinj' : ∀ y, Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j' y)) (hje' : Injective j')
    (hs : IsOpen s)
    (hj : ContMDiff (𝓡 d) (𝓡∂ (d + 1)) ∞ j) (hb : range j ⊆ (𝓡∂ (d + 1)).boundary M)
    (hinj : ∀ y, Injective (mfderiv (𝓡 d) (𝓡∂ (d + 1)) j y))
    (hf : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) ∞ f) (hmap : ∀ z ∈ s, f (j' z) ∈ j '' t)
    (ht : IsOpen t) (q : ℕ) :
    ∃ (res : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (d + 1)) M (𝓡 d) j t q) →ₗ[ℝ]
        LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M' (𝓡 k) j' s q))
      (r : relativeDeRhamCohomology (𝓡∂ (d + 1)) M (𝓡 d) hj.toContMDiffMap ⟨t, ht⟩ q →ₗ[ℝ]
        relativeDeRhamCohomology (𝓡∂ (k + 1)) M' (𝓡 k) hj'.toContMDiffMap ⟨s, hs⟩ q),
      (∀ α, (res α).1.1 = pullback (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) f α.1.1) ∧
        ∀ α, r (relativeClass (𝓡∂ (d + 1)) M (𝓡 d) hj.toContMDiffMap ⟨t, ht⟩ q α) =
          relativeClass (𝓡∂ (k + 1)) M' (𝓡 k) hj'.toContMDiffMap ⟨s, hs⟩ q (res α) := by
  have hmem : ∀ {i : ℕ} {η : (x : M) → TangentSpace (𝓡∂ (d + 1)) x [⋀^Fin i]→L[ℝ] ℝ},
      η ∈ relativeForms (𝓡∂ (d + 1)) M (𝓡 d) j t i →
        pullback (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) f η ∈
          relativeForms (𝓡∂ (k + 1)) M' (𝓡 k) j' s i :=
    fun hη => pullback_mem_relativeForms hj' hb' hinj' hje' hs hj hb hinj hf hmap hη
  let P : relativeForms (𝓡∂ (d + 1)) M (𝓡 d) j t q →ₗ[ℝ]
      relativeForms (𝓡∂ (k + 1)) M' (𝓡 k) j' s q :=
    { toFun := fun η => ⟨_, hmem η.2⟩
      map_add' := fun η ζ => Subtype.ext (pullback_add f η.1 ζ.1)
      map_smul' := fun c η => Subtype.ext (pullback_smul f c η.1) }
  have hker : ∀ α : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (d + 1)) M (𝓡 d) j t q),
      P α.1 ∈ LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M' (𝓡 k) j' s q) := fun α => by
    have h0 : Manifold.extDeriv (𝓡∂ (d + 1)) α.1.1 = 0 := LinearMap.mem_ker.1 α.2
    show Manifold.extDeriv (𝓡∂ (k + 1)) (pullback (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) f α.1.1) = 0
    rw [extDeriv_pullback α.1.2.1 hf, h0, pullback_zero]
  let res := (P.comp (LinearMap.ker _).subtype).codRestrict _ hker
  refine ⟨res, Submodule.liftQ _
    ((relativeClass (𝓡∂ (k + 1)) M' (𝓡 k) hj'.toContMDiffMap ⟨s, hs⟩ q).comp res)
    (fun α hα => ?_), fun α => rfl, fun α => Submodule.liftQ_apply _ _ _⟩
  refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _ (x := res α)).2 ?_)
  show pullback (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) f α.1.1 ∈
    relativeExactForms (𝓡∂ (k + 1)) M' (𝓡 k) j' s q
  cases q with
  | zero =>
    rw [show α.1.1 = 0 from (Submodule.mem_bot ℝ).1 hα, pullback_zero]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨⟨ν, hν⟩, hd⟩ := hα
    refine ⟨⟨_, hmem hν⟩, ?_⟩
    show Manifold.extDeriv (𝓡∂ (k + 1)) (pullback (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) f ν) = _
    rw [extDeriv_pullback hν.1 hf, show Manifold.extDeriv (𝓡∂ (d + 1)) ν = α.1.1 from hd]

end Manifold.LocalCohomology
