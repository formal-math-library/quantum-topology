/-
A homeomorphism of manifolds made into a diffeomorphism by corrections in disjoint charts.
-/
import Canon.Lemmas.Logic.PartialEquivPatch
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# Correcting a homeomorphism in disjoint charts

Let `h : X ≃ₜ S` be a homeomorphism between two smooth manifolds with boundary of the same
dimension, smooth with bijective differential outside the sources of a finite family of charts
`ψ i` of `X` with pairwise disjoint sources, which take their values in a vector space and avoid
the boundary.  Suppose that, for bijections `J i` of the vector space preserving the targets of
the charts, each `h ∘ (ψ i)⁻¹ ∘ J i` is smooth with bijective differential on the target of
`ψ i`, and that `J i` does nothing outside a closed subset `C i` of `X` contained in the source
of `ψ i`.  Then `h` composed with the bijection of `X` which acts as `J i` in the chart `ψ i` is
a diffeomorphism, equal to `h` outside the sets `C i`.

## Main statements

* `Manifold.exists_diffeomorph_patch`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Manifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  [IsManifold (𝓡∂ n) ∞ S] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Type*} [Finite ι]

/-- **A homeomorphism corrected in disjoint charts is a diffeomorphism.**  Let `h : X ≃ₜ S` be
a homeomorphism of manifolds with boundary, `ψ i` a finite family of charts of `X` with
pairwise disjoint sources missing the boundary, `J i` bijections of the model preserving the
targets of the charts and acting trivially outside closed sets `C i` contained in the sources.
If `h` is smooth with bijective differential outside the sources and each `h ∘ (ψ i)⁻¹ ∘ J i` is
smooth with bijective differential on the target of `ψ i`, then `h` composed with the map of
`X` which acts as `J i` in the chart `ψ i` (`PartialEquiv.patch`) is a diffeomorphism of `X`
onto `S`; it agrees with `h` near every point outside the sets `C i`. -/
theorem exists_diffeomorph_patch (h : X ≃ₜ S)
    (ψ : ι → PartialDiffeomorph (𝓡∂ n) 𝓘(ℝ, P) X P ∞)
    (hψ : ∀ i j x, x ∈ (ψ i).source → x ∈ (ψ j).source → i = j)
    (J : ι → Equiv.Perm P) (hJ : ∀ i p, J i p ∈ (ψ i).target ↔ p ∈ (ψ i).target)
    (C : ι → Set X) (hC : ∀ i, IsClosed (C i)) (hCs : ∀ i, C i ⊆ (ψ i).source)
    (hJC : ∀ i, ∀ x ∈ (ψ i).source, x ∉ C i → J i (ψ i x) = ψ i x)
    (hin : ∀ i, ∀ p ∈ (ψ i).target,
      ContMDiffAt 𝓘(ℝ, P) (𝓡∂ n) ∞ (fun p => h ((ψ i).symm (J i p))) p ∧
        Bijective (mfderiv 𝓘(ℝ, P) (𝓡∂ n) (fun p => h ((ψ i).symm (J i p))) p))
    (hout : ∀ x, (∀ i, x ∉ (ψ i).source) →
      ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ h x ∧ Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) h x))
    (hbd : ∀ x ∈ (𝓡∂ n).boundary X, ∀ i, x ∉ (ψ i).source) :
    ∃ Θ : X ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ S,
      (∀ x, Θ x = h (PartialEquiv.patch (fun i => (ψ i).toPartialEquiv) (fun i => J i) x)) ∧
      ∀ x, (∀ i, x ∉ C i) → ∀ᶠ y in 𝓝 x, Θ y = h y := by
  have hψ' : ∀ i j x, x ∈ (ψ i).toPartialEquiv.source → x ∈ (ψ j).toPartialEquiv.source →
      i = j := hψ
  set Φ : Equiv.Perm X := PartialEquiv.patchEquiv (fun i => (ψ i).toPartialEquiv) hψ' J hJ
    with hΦ
  set Θ : X → S := fun x => h (Φ x) with hΘ
  have hbij : Bijective Θ := h.bijective.comp Φ.bijective
  -- the corrected map in a chart
  have hΘin : ∀ i, ∀ x ∈ (ψ i).source, Θ x = h ((ψ i).symm (J i (ψ i x))) := fun i x hx =>
    congrArg h (PartialEquiv.patch_of_mem hψ' (fun i => J i) hx)
  -- the corrected map outside the closed sets
  have hΘout : ∀ x, (∀ i, x ∉ C i) → Θ x = h x := by
    intro x hx
    by_cases hex : ∃ i, x ∈ (ψ i).source
    · obtain ⟨i, hi⟩ := hex
      rw [hΘin i x hi, hJC i x hi (hx i)]
      exact congrArg h ((ψ i).left_inv hi)
    · push Not at hex
      exact congrArg h (PartialEquiv.patch_of_forall_notMem (fun i => J i) hex)
  have hW : IsOpen {x | ∀ i, x ∉ C i} := by
    have : {x | ∀ i, x ∉ C i} = ⋂ i, (C i)ᶜ := by
      ext x
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => (hC i).isOpen_compl
  have hev : ∀ x, (∀ i, x ∉ C i) → Θ =ᶠ[𝓝 x] h := fun x hx => by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact hΘout y hy
  -- smoothness and bijectivity of the differential at every point
  have key : ∀ x, ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ Θ x ∧
      Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) Θ x) := by
    intro x
    by_cases hex : ∃ i, x ∈ (ψ i).source
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨h1, h2⟩ := hin i (ψ i x) ((ψ i).map_source hi)
      have hψx : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, P) ∞ (ψ i) x :=
        ((ψ i).contMDiffOn x hi).contMDiffAt ((ψ i).open_source.mem_nhds hi)
      have hevi : Θ =ᶠ[𝓝 x] (fun p => h ((ψ i).symm (J i p))) ∘ ψ i := by
        filter_upwards [(ψ i).open_source.mem_nhds hi] with y hy
        exact hΘin i y hy
      refine ⟨(h1.comp x hψx).congr_of_eventuallyEq hevi, ?_⟩
      rw [hevi.mfderiv_eq, mfderiv_comp x (h1.mdifferentiableAt (by simp))
        (hψx.mdifferentiableAt (by simp))]
      exact h2.comp
        (((ψ i).isLocalDiffeomorphAt _ _ _ hi).mfderivToContinuousLinearEquiv (by simp)).bijective
    · push Not at hex
      have hxC : ∀ i, x ∉ C i := fun i hxi => hex i (hCs i hxi)
      obtain ⟨h1, h2⟩ := hout x hex
      refine ⟨h1.congr_of_eventuallyEq (hev x hxC), ?_⟩
      rw [(hev x hxC).mfderiv_eq]
      exact h2
  -- the boundary goes to the boundary
  have hbdΘ : ∀ x, x ∈ (𝓡∂ n).boundary X → Θ x ∈ (𝓡∂ n).boundary S := by
    intro x hx
    have h1 : Θ x = h x :=
      congrArg h (PartialEquiv.patch_of_forall_notMem (fun i => J i) (hbd x hx))
    rw [h1]
    change (𝓡∂ n).IsBoundaryPoint (h x)
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ n) (𝓡∂ n) h.isOpenEmbedding,
      ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    exact hx
  have hloc : IsLocalDiffeomorph (𝓡∂ n) (𝓡∂ n) ∞ Θ := fun x =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary (fun y => (key y).1) (key x).2
      (Filter.Eventually.of_forall hbdΘ)
  exact ⟨hloc.diffeomorphOfBijective hbij, fun x => rfl, fun x hx => hev x hx⟩

end Manifold
