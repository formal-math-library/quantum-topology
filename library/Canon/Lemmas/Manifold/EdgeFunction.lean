/-
A smooth function that defines the boundary curve of a surface with boundary in a 3-manifold.
-/
import Canon.Lemmas.Analysis.StraightenCoordinate
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Edge charts and edge functions

Let `F` be a subset of a 3-manifold `M` and `C` a compact subset of `M`.  A chart `φ` of the
smooth structure of `M` is an *edge chart* of the pair `(F, C)` if it carries the part of `F` in
its domain onto the part of the half-plane `y₀ = 0`, `y₁ ≥ 0` in its range, and the part of `C`
onto the part of the edge `y₀ = y₁ = 0`.  If every point of `C` lies in the domain of an edge
chart, so that near `C` the set `F` is a smooth surface with boundary curve `C`, there is a smooth
function on `M` that is nonnegative on `F`, vanishes on `F` exactly at the points of `C`, and has
positive derivative in the inward direction of `F` along `C`, in every edge chart.

## Main definitions and results

* `Manifold.IsEdgeChart F C φ`: the chart `φ` is an edge chart of `(F, C)`.
* `Manifold.exists_edgeFunction`: the existence of the function described above.
* `Manifold.exists_edgeFunction_lt_one`: on a compact manifold its values can be taken less
  than `1`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The chart `φ` of the smooth structure of `M` is an edge chart of the pair `(F, C)`: it
carries the part of `F` in its domain onto the part of the half-plane `y₀ = 0`, `y₁ ≥ 0` in its
range, and the part of `C` in its domain onto the part of the line `y₀ = y₁ = 0` in its range. -/
def IsEdgeChart (F C : Set M) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
    φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1} ∧
    φ '' (φ.source ∩ C) = φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0}

namespace IsEdgeChart

variable {F C : Set M} {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

theorem apply_of_mem (h : IsEdgeChart F C φ) {x : M} (hx : x ∈ φ.source) (hF : x ∈ F) :
    (φ x) 0 = 0 ∧ 0 ≤ (φ x) 1 := by
  have : φ x ∈ φ.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1} := h.2.1 ▸ Set.mem_image_of_mem φ ⟨hx, hF⟩
  exact this.2

theorem apply_of_mem_edge (h : IsEdgeChart F C φ) {x : M} (hx : x ∈ φ.source) (hC : x ∈ C) :
    (φ x) 0 = 0 ∧ (φ x) 1 = 0 := by
  have : φ x ∈ φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0} := h.2.2 ▸ Set.mem_image_of_mem φ ⟨hx, hC⟩
  exact this.2

theorem symm_mem (h : IsEdgeChart F C φ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ φ.target)
    (h0 : y 0 = 0) (h1 : 0 ≤ y 1) : φ.symm y ∈ F := by
  have : y ∈ φ '' (φ.source ∩ F) := h.2.1 ▸ ⟨hy, h0, h1⟩
  obtain ⟨x, ⟨hx, hxF⟩, rfl⟩ := this
  rwa [φ.left_inv hx]

theorem symm_mem_edge (h : IsEdgeChart F C φ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ φ.target)
    (h0 : y 0 = 0) (h1 : y 1 = 0) : φ.symm y ∈ C := by
  have : y ∈ φ '' (φ.source ∩ C) := h.2.2 ▸ ⟨hy, h0, h1⟩
  obtain ⟨x, ⟨hx, hxC⟩, rfl⟩ := this
  rwa [φ.left_inv hx]

theorem mem_of_apply (h : IsEdgeChart F C φ) {x : M} (hx : x ∈ φ.source) (h0 : (φ x) 0 = 0)
    (h1 : 0 ≤ (φ x) 1) : x ∈ F := by
  have := h.symm_mem (φ.map_source hx) h0 h1
  rwa [φ.left_inv hx] at this

theorem mem_edge_of_apply (h : IsEdgeChart F C φ) {x : M} (hx : x ∈ φ.source)
    (h0 : (φ x) 0 = 0) (h1 : (φ x) 1 = 0) : x ∈ C := by
  have := h.symm_mem_edge (φ.map_source hx) h0 h1
  rwa [φ.left_inv hx] at this

theorem mem_of_mem_edge (h : IsEdgeChart F C φ) {x : M} (hx : x ∈ φ.source) (hC : x ∈ C) :
    x ∈ F :=
  h.mem_of_apply hx (h.apply_of_mem_edge hx hC).1 (h.apply_of_mem_edge hx hC).2.ge

/-- In an edge chart `φ`, the inward coordinate of a second edge chart `ψ` grows at a positive
rate along the inward coordinate line of `φ` through a point of the edge. -/
theorem exists_hasDerivAt_pos (hφ : IsEdgeChart F C φ) (hψ : IsEdgeChart F C ψ) {p : M}
    (hp : p ∈ C) (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt
      (fun t : ℝ => (ψ (φ.symm (φ p + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))) 1) d 0 := by
  have h0 := (hφ.apply_of_mem_edge hpφ hp).1
  have h1 := (hφ.apply_of_mem_edge hpφ hp).2
  have hy : φ p ∈ φ.target := φ.map_source hpφ
  -- the transition map and its inverse are differentiable
  have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ φ.symm (φ p) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ.1).contMDiffAt (φ.open_target.mem_nhds hy)
  have hψat : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ψ (φ.symm (φ p)) := by
    rw [φ.left_inv hpφ]
    exact contMDiffAt_of_mem_maximalAtlas hψ.1 hpψ
  have hτ : DifferentiableAt ℝ (fun y => ψ (φ.symm y)) (φ p) :=
    (contMDiffAt_iff_contDiffAt.1 (hψat.comp (φ p) hsymm)).differentiableAt (by simp)
  have hsymm' : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ψ.symm (ψ p) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hψ.1).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hpψ))
  have hφat : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ (ψ.symm (ψ p)) := by
    rw [ψ.left_inv hpψ]
    exact contMDiffAt_of_mem_maximalAtlas hφ.1 hpφ
  have hσ : DifferentiableAt ℝ (fun y => φ (ψ.symm y)) (ψ (φ.symm (φ p))) := by
    rw [φ.left_inv hpφ]
    exact (contMDiffAt_iff_contDiffAt.1 (hφat.comp (ψ p) hsymm')).differentiableAt (by simp)
  -- a neighbourhood of `φ p` on which the transition map is well behaved
  have hN : φ.target ∩ φ.symm ⁻¹' ψ.source ∈ nhds (φ p) :=
    (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target ψ.open_source).mem_nhds
      ⟨hy, by simpa [φ.left_inv hpφ] using hpψ⟩
  have hinj : Function.Injective (fderiv ℝ (fun y => ψ (φ.symm y)) (φ p)) := by
    have hid : (fun y => φ (ψ.symm (ψ (φ.symm y)))) =ᶠ[nhds (φ p)] fun y => y := by
      filter_upwards [hN] with y hy
      rw [ψ.left_inv hy.2, φ.right_inv hy.1]
    have hcomp := hσ.hasFDerivAt.comp (φ p) hτ.hasFDerivAt
    have hid' := (hasFDerivAt_id (𝕜 := ℝ) (φ p)).congr_of_eventuallyEq hid
    have heq := hcomp.unique hid'
    intro v w hvw
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) heq
    have hw := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
    rw [← hv, ← hw, hvw]
  have hhalf : ∀ᶠ y in nhds (φ p), y 0 = 0 → 0 ≤ y 1 →
      (ψ (φ.symm y)) 0 = 0 ∧ 0 ≤ (ψ (φ.symm y)) 1 := by
    filter_upwards [hN] with y hy e0 e1
    exact hψ.apply_of_mem hy.2 (hφ.symm_mem hy.1 e0 e1)
  have hedge : ∀ᶠ y in nhds (φ p), y 0 = 0 → y 1 = 0 →
      (ψ (φ.symm y)) 0 = 0 ∧ (ψ (φ.symm y)) 1 = 0 := by
    filter_upwards [hN] with y hy e0 e1
    exact hψ.apply_of_mem_edge hy.2 (hφ.symm_mem_edge hy.1 e0 e1)
  refine ⟨_, StraightenCoordinate.fderiv_single_one_pos_of_maps_halfPlane h0 h1 hτ hinj hhalf
    hedge, ?_⟩
  have hline : HasDerivAt (fun t : ℝ => φ p + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add (φ p)
  have hτ' : HasFDerivAt (fun y => ψ (φ.symm y)) (fderiv ℝ (fun y => ψ (φ.symm y)) (φ p))
      (φ p + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
    simpa using hτ.hasFDerivAt
  have hcomp := hτ'.comp_hasDerivAt (0 : ℝ) hline
  exact ((EuclideanSpace.proj (1 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcomp

end IsEdgeChart

/-- **Edge functions.**  Let `C` be a compact subset of a 3-manifold `M` and `F` a subset of `M`
such that every point of `C` lies in the domain of an edge chart of `(F, C)`.  Then there is a
smooth function `h` on `M` that is nonnegative on `F`, vanishes on `C`, vanishes at no other
point of `F`, and whose expression in any edge chart has positive derivative, at the points of
the edge, in the direction of the inward coordinate. -/
theorem exists_edgeFunction [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {F C : Set M} (hC : IsCompact C)
    (hedge : ∀ p ∈ C, ∃ φ, IsEdgeChart F C φ ∧ p ∈ φ.source) :
    ∃ h : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ x ∈ F, 0 ≤ h x) ∧ (∀ x ∈ C, h x = 0) ∧
      (∀ x ∈ F, h x = 0 → x ∈ C) ∧
      ∀ p ∈ C, ∀ φ, IsEdgeChart F C φ → p ∈ φ.source →
        0 < fderiv ℝ (h ∘ φ.symm) (φ p) (EuclideanSpace.single 1 1) := by
  classical
  -- finitely many edge charts cover `C`
  have hedge' : ∀ p : C, ∃ φ, IsEdgeChart F C φ ∧ (p : M) ∈ φ.source := fun p => hedge p p.2
  choose φ hφ hpφ using hedge'
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun p : C => (φ p).source)
    (fun p => (φ p).open_source)
    (fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, hpφ ⟨p, hp⟩⟩)
  -- the open cover of `M` by the complement of `C` and the domains of these charts
  let U : Option t → Set M := fun i => Option.elim i Cᶜ (fun p => (φ p).source)
  have hUo : ∀ i, IsOpen (U i) := by
    intro i
    cases i with
    | none => exact hC.isClosed.isOpen_compl
    | some p => exact (φ p).open_source
  have hUc : (Set.univ : Set M) ⊆ ⋃ i, U i := by
    intro x _
    by_cases hx : x ∈ C
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.1 (ht hx)
      obtain ⟨hpt, hxp⟩ := Set.mem_iUnion.1 hp
      exact Set.mem_iUnion.2 ⟨some ⟨p, hpt⟩, hxp⟩
    · exact Set.mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ U hUo hUc
  -- the local functions: `1` off `C`, the inward coordinate in the charts
  let g : Option t → M → ℝ := fun i => Option.elim i (fun _ => 1) (fun p x => (φ p x) 1)
  have hchart : ∀ p : t, IsEdgeChart F C (φ p) := fun p => hφ p
  have hg : ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g i) (U i) := by
    intro i
    cases i with
    | none => exact contMDiffOn_const
    | some p =>
      exact (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn
          (contMDiffOn_of_mem_maximalAtlas (hchart p).1)
  have hzero : ∀ i x, x ∉ U i → f i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hf i h))
  have hsum : ∀ x, ∑ i, f i x = 1 := by
    intro x
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (Set.mem_univ x)
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ∑ i, f i x * g i x := by
    have := hf.contMDiff_finsum_smul (n := (⊤ : ℕ∞)) hUo hg
    simpa only [finsum_eq_sum_of_fintype, smul_eq_mul] using this
  -- each term is nonnegative on `F`
  have hterm : ∀ x ∈ F, ∀ i, 0 ≤ f i x * g i x := by
    intro x hx i
    by_cases hxi : x ∈ U i
    · refine mul_nonneg (f.nonneg i x) ?_
      cases i with
      | none => exact zero_le_one
      | some p => exact ((hchart p).apply_of_mem hxi hx).2
    · rw [hzero i x hxi, zero_mul]
  refine ⟨fun x => ∑ i, f i x * g i x, hsmooth,
    fun x hx => Finset.sum_nonneg fun i _ => hterm x hx i, ?_, ?_, ?_⟩
  · -- zero on `C`
    intro x hx
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hxi : x ∈ U i
    · cases i with
      | none => exact absurd hx hxi
      | some p =>
        have : g (some p) x = 0 := ((hchart p).apply_of_mem_edge hxi hx).2
        rw [this, mul_zero]
    · rw [hzero i x hxi, zero_mul]
  · -- zero on `F` only at the points of `C`
    intro x hx hx0
    have hall : ∀ i, f i x * g i x = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm x hx i).1 hx0 i (Finset.mem_univ i)
    obtain ⟨i, hi⟩ : ∃ i, f i x ≠ 0 := by
      by_contra hcon
      rw [not_exists] at hcon
      have := hsum x
      rw [Finset.sum_eq_zero fun i _ => not_not.1 (hcon i)] at this
      exact zero_ne_one this
    have hxi : x ∈ U i := by
      by_contra hxi
      exact hi (hzero i x hxi)
    have hgi : g i x = 0 := (mul_eq_zero.1 (hall i)).resolve_left hi
    cases i with
    | none => exact absurd hgi one_ne_zero
    | some p => exact (hchart p).mem_edge_of_apply hxi ((hchart p).apply_of_mem hxi hx).1 hgi
  · -- positive inward derivative along `C`
    intro p hp ψ hψ hpψ
    have hy : ψ p ∈ ψ.target := ψ.map_source hpψ
    have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ψ.symm (ψ p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hψ.1).contMDiffAt (ψ.open_target.mem_nhds hy)
    have hG : DifferentiableAt ℝ ((fun x => ∑ i, f i x * g i x) ∘ ψ.symm) (ψ p) :=
      (contMDiffAt_iff_contDiffAt.1 (hsmooth.contMDiffAt.comp (ψ p) hsymm)).differentiableAt
        (by simp)
    have hline : HasDerivAt (fun t : ℝ => ψ p + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add (ψ p)
    have hG' : HasFDerivAt ((fun x => ∑ i, f i x * g i x) ∘ ψ.symm)
        (fderiv ℝ ((fun x => ∑ i, f i x * g i x) ∘ ψ.symm) (ψ p))
        (ψ p + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
      simpa using hG.hasFDerivAt
    have hγ := hG'.comp_hasDerivAt (0 : ℝ) hline
    have hγ0 : ((fun x => ∑ i, f i x * g i x) ∘ ψ.symm ∘
        fun t : ℝ => ψ p + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = 0 := by
      simp only [Function.comp_apply, zero_smul, add_zero, ψ.left_inv hpψ]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hxi : p ∈ U i
      · cases i with
        | none => exact absurd hp hxi
        | some q =>
          have : g (some q) p = 0 := ((hchart q).apply_of_mem_edge hxi hp).2
          rw [this, mul_zero]
      · rw [hzero i p hxi, zero_mul]
    -- the curve `x_t` in `M` and its basic properties
    have htend : Filter.Tendsto
        (fun t : ℝ => ψ.symm (ψ p + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
        (nhds 0) (nhds p) := by
      have h1 : Filter.Tendsto (fun t : ℝ => ψ p + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
          (nhds 0) (nhds (ψ p)) := by
        simpa using hline.continuousAt.tendsto
      have h2 : Filter.Tendsto ψ.symm (nhds (ψ p)) (nhds p) := by
        simpa [ψ.left_inv hpψ] using (ψ.continuousAt_symm hy).tendsto
      exact h2.comp h1
    have h0 := (hψ.apply_of_mem_edge hpψ hp).1
    have h1 := (hψ.apply_of_mem_edge hpψ hp).2
    -- for every index a positive rate
    have hrate : ∀ i : Option t, ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ici 0),
        f i (ψ.symm (ψ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) * (c * s) ≤
          f i (ψ.symm (ψ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) *
            g i (ψ.symm (ψ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) := by
      intro i
      by_cases hpi : p ∈ U i
      · cases i with
        | none => exact absurd hp hpi
        | some q =>
          obtain ⟨d, hd, hder⟩ := hψ.exists_hasDerivAt_pos (hchart q) hp hpψ hpi
          have hq0 : (φ q (ψ.symm (ψ p + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))) 1
              = 0 := by
            simpa [ψ.left_inv hpψ] using ((hchart q).apply_of_mem_edge hpi hp).2
          have := StraightenCoordinate.eventually_mul_le_of_hasDerivAt_pos hder hq0 hd
          refine ⟨d / 2, half_pos hd, ?_⟩
          filter_upwards [this] with s hs
          exact mul_le_mul_of_nonneg_left hs (f.nonneg _ _)
      · refine ⟨1, one_pos, ?_⟩
        have hopen : IsOpen (tsupport (f i))ᶜ := (isClosed_tsupport _).isOpen_compl
        have hmem : p ∈ (tsupport (f i))ᶜ := fun h => hpi (hf i h)
        have := nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)) (htend.eventually (hopen.mem_nhds hmem))
        filter_upwards [this] with s hs
        rw [image_eq_zero_of_notMem_tsupport hs, zero_mul, zero_mul]
    choose c hc hcev using hrate
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min c
    have hmain : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ici 0), c i₀ * s ≤
        ((fun x => ∑ i, f i x * g i x) ∘ ψ.symm ∘
          fun t : ℝ => ψ p + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) s := by
      filter_upwards [Filter.eventually_all.2 hcev, self_mem_nhdsWithin] with s hs hs0
      have hs0' : (0 : ℝ) ≤ s := hs0
      simp only [Function.comp_apply]
      calc c i₀ * s
          = ∑ i, f i (ψ.symm (ψ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) *
              (c i₀ * s) := by
            rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ ∑ i, f i (ψ.symm (ψ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) *
              (c i * s) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hi₀ i) hs0') (f.nonneg _ _)
        _ ≤ _ := Finset.sum_le_sum fun i _ => hs i
    exact lt_of_lt_of_le (hc i₀)
      (StraightenCoordinate.le_of_eventually_mul_le_of_hasDerivAt hγ hγ0 hmain)

/-- **Edge functions on a compact manifold.**  On a compact 3-manifold the function of
`Manifold.exists_edgeFunction` can be taken with all its values less than `1`. -/
theorem exists_edgeFunction_lt_one [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {F C : Set M} (hC : IsCompact C)
    (hedge : ∀ p ∈ C, ∃ φ, IsEdgeChart F C φ ∧ p ∈ φ.source) :
    ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, g x < 1) ∧ (∀ x ∈ F, 0 ≤ g x) ∧
      (∀ x ∈ C, g x = 0) ∧ (∀ x ∈ F, g x = 0 → x ∈ C) ∧
      ∀ p ∈ C, ∀ φ, IsEdgeChart F C φ → p ∈ φ.source →
        0 < fderiv ℝ (g ∘ φ.symm) (φ p) (EuclideanSpace.single 1 1) := by
  obtain ⟨h, hs, h0, hC0, hF0, hd⟩ := exists_edgeFunction hC hedge
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, h x ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range hs.continuous).bddAbove
    exact ⟨B, fun x => hB (Set.mem_range_self x)⟩
  have hpos : 0 < |B| + 1 := by positivity
  have hε : 0 < (|B| + 1)⁻¹ := inv_pos.2 hpos
  refine ⟨fun x => (|B| + 1)⁻¹ * h x, contMDiff_const.mul hs, fun x => ?_,
    fun x hx => mul_nonneg hε.le (h0 x hx), fun x hx => by simp only [hC0 x hx, mul_zero],
    fun x hx hx0 => hF0 x hx ((mul_eq_zero.1 hx0).resolve_left hε.ne'), ?_⟩
  · show (|B| + 1)⁻¹ * h x < 1
    rw [inv_mul_lt_iff₀ hpos, mul_one]
    exact lt_of_le_of_lt ((hB x).trans (le_abs_self B)) (lt_add_one _)
  · intro p hp φ hφ hpφ
    have hy : φ p ∈ φ.target := φ.map_source hpφ
    have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ φ.symm (φ p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ.1).contMDiffAt (φ.open_target.mem_nhds hy)
    have hdiff : DifferentiableAt ℝ (h ∘ φ.symm) (φ p) :=
      (contMDiffAt_iff_contDiffAt.1 (hs.contMDiffAt.comp (φ p) hsymm)).differentiableAt
        (by simp)
    have heq : (fun x => (|B| + 1)⁻¹ * h x) ∘ φ.symm = fun y => (|B| + 1)⁻¹ * (h ∘ φ.symm) y :=
      rfl
    rw [heq, fderiv_const_mul hdiff]
    exact mul_pos hε (hd p hp φ hφ hpφ)

end Manifold
