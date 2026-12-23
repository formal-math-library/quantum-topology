import Canon.Geometry.Manifold.Bordism.Embedded
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Embedding
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ImmersionFactor

/-!
# The two ends of a proper submanifold of `V × [0, 1]`

The ends of a member of `Sub(V)` are closed submanifolds of `V`, of one dimension less: they are
the parts of its boundary at the heights `0` and `1`.

## Main results

* `Manifold.range_mem_closedSubmanifolds`: the image of an embedded closed manifold is in
  `Sub₀(V)`.
* `Manifold.preimage_ends_eq_boundary`: for an embedding with image in `Sub(V)`, the points that
  go to the two ends are the boundary points.
* `Manifold.endSlice_mem_closedSubmanifolds`: the end slices of a member of `Sub(V)` are in
  `Sub₀(V)`.
-/

universe u v

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} [NeZero n]

/-- The image of a smooth embedding of a compact `(n-1)`-manifold without boundary in `V` lies
in `Sub₀(V)`. -/
theorem range_mem_closedSubmanifolds {N : Type v} [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) N] [IsManifold (𝓡 (n - 1)) ∞ N] {g : N → V}
    (hg : IsSmoothEmbedding (𝓡 (n - 1)) 𝓘(ℝ, V) ∞ g) : range g ∈ closedSubmanifolds V n := by
  have hK : IsCompact (range g) := isCompact_range hg.contMDiff.continuous
  let e : range g ≃ₜ N := hg.isEmbedding.toHomeomorph.symm
  let _ := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin (n - 1)))
  have := e.isManifold_pullback (𝓡 (n - 1)) ∞
  have hval : ∀ z : range g, (z : V) = g (e z) := fun z => by
    conv_lhs => rw [← e.symm_apply_apply z]
    rfl
  obtain ⟨F, _, _, hF⟩ := hg.isImmersion
  refine ⟨⟨hK.isClosed, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty], _, inferInstance,
    ⟨F, inferInstance, inferInstance, fun y => ?_⟩, IsEmbedding.subtypeVal⟩, hK⟩
  have h := hF (e y)
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt h.equiv
    (e.toOpenPartialHomeomorph ≫ₕ h.domChart) h.codChart ?_ ?_ ?_ h.codChart_mem_maximalAtlas ?_
  · simpa [mfld_simps] using h.mem_domChart_source
  · rw [hval]
    exact h.mem_codChart_source
  · rintro _ ⟨c, hc, rfl⟩
    have key : ∀ φ c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin (n - 1))),
        φ.symm ≫ₕ c ≈ (e.toOpenPartialHomeomorph ≫ₕ φ).symm ≫ₕ (e.toOpenPartialHomeomorph ≫ₕ c) :=
      fun φ c => ⟨by ext z; simp, fun z _ => by simp⟩
    have hd := h.domChart_mem_maximalAtlas c hc
    exact ⟨StructureGroupoid.mem_of_eqOnSource _ hd.1 (Setoid.symm (key _ _)),
      StructureGroupoid.mem_of_eqOnSource _ hd.2 (Setoid.symm (key _ _))⟩
  · intro u hu
    have hu' : u ∈ (h.domChart.extend (𝓡 (n - 1))).target := by
      simp only [mfld_simps] at hu ⊢
      exact hu
    have hw := h.writtenInCharts hu'
    simp only [Function.comp_apply, mfld_simps] at hw ⊢
    simpa [hval] using hw

variable [FiniteDimensional ℝ V] {M : Type v} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {f : M → V × ℝ}

/-- If a compact manifold `M` is embedded with image in `Sub(V)`, the points that go to the two
ends `V × {0}` and `V × {1}` are exactly the boundary points of `M`. -/
theorem preimage_ends_eq_boundary (hf : IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, V × ℝ) ∞ f)
    (h : range f ∈ properSubmanifolds V n) :
    f ⁻¹' {p | p.2 = 0 ∨ p.2 = 1} = (𝓡∂ n).boundary M := by
  obtain ⟨hK, -, cs, hP, hval, hb⟩ := h
  have : CompactSpace (range f) := isCompact_iff_compactSpace.1 hK
  have hd (x : M) := (hf.isImmersion.isImmersionAt x).mfderiv_injective (k := ∞) (by simp)
  have hd' (y : range f) :=
    (hval.isImmersion.isImmersionAt y).mfderiv_injective (k := ∞) (by simp)
  let e : M ≃ range f := Equiv.ofInjective f hf.isEmbedding.injective
  let Φ : M ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ range f :=
    { toEquiv := e
      contMDiff_toFun := contMDiff_of_comp_eq_of_injective_mfderiv hval.contMDiff
        Subtype.val_injective hd' hf.contMDiff fun _ => rfl
      contMDiff_invFun := contMDiff_of_comp_eq_of_injective_mfderiv hf.contMDiff
        hf.isEmbedding.injective hd hval.contMDiff fun y =>
          Equiv.apply_ofInjective_symm hf.isEmbedding.injective y }
  rw [← Φ.preimage_boundary (by simp)]
  ext x
  have hx := Set.ext_iff.1 hb (f x)
  constructor
  · intro hfx
    obtain ⟨z, hz, hzx⟩ := hx.2 ⟨⟨x, rfl⟩, hfx⟩
    obtain rfl : z = Φ x := Subtype.ext hzx
    exact hz
  · intro hΦ
    exact (hx.1 ⟨Φ x, hΦ, rfl⟩).2

variable (f) in
/-- The boundary points of `M` that `f` sends into the end `V × {c}`. -/
def endPoints (c : ℝ) : Set ((𝓡∂ n).boundary M) := {x | (f x.1).2 = c}

/-- An end consists of whole components of the boundary, so it is open in it. -/
theorem isOpen_endPoints (hf : IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, V × ℝ) ∞ f)
    (h : range f ∈ properSubmanifolds V n) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    IsOpen (endPoints (n := n) f c) := by
  have hcont : Continuous fun x : (𝓡∂ n).boundary M => (f x.1).2 :=
    continuous_snd.comp (hf.contMDiff.continuous.comp continuous_subtype_val)
  convert (isOpen_Ioo (a := c - 1) (b := c + 1)).preimage hcont using 1
  ext x
  have hx : (f x.1).2 = 0 ∨ (f x.1).2 = 1 := (preimage_ends_eq_boundary hf h).symm.subset x.2
  simp only [endPoints, mem_ofPred_eq, mem_preimage, mem_Ioo]
  constructor
  · rintro rfl; constructor <;> linarith
  · intro hI
    rcases hc with rfl | rfl <;> rcases hx with hx | hx <;> rw [hx] at hI ⊢ <;>
      linarith [hI.1, hI.2]

/-- An end of an embedded proper manifold is the image of a smooth embedding of the open and
closed part of its boundary that goes there. -/
theorem isSmoothEmbedding_endPoints (hf : IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, V × ℝ) ∞ f)
    (h : range f ∈ properSubmanifolds V n) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    letI := BoundaryChart.boundaryChartedSpace n M
    let U : TopologicalSpace.Opens ((𝓡∂ n).boundary M) := ⟨_, isOpen_endPoints hf h hc⟩
    IsSmoothEmbedding (𝓡 (n - 1)) 𝓘(ℝ, V) ∞ (fun x : U => (f x.1.1).1) ∧
      CompactSpace U ∧ range (fun x : U => (f x.1.1).1) = {v | (v, c) ∈ range f} := by
  let _ := BoundaryChart.boundaryChartedSpace n M
  intro U
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace n M
  have := BoundaryChart.isManifold_boundary n M
  have : CompactSpace U := by
    have : CompactSpace ((𝓡∂ n).boundary M) :=
      isCompact_iff_compactSpace.1 (((𝓡∂ n).isClosed_boundary (n := ∞) (by simp)).isCompact)
    have hU : IsClosed (U : Set ((𝓡∂ n).boundary M)) := isClosed_eq
      (continuous_snd.comp (hf.contMDiff.continuous.comp continuous_subtype_val)) continuous_const
    exact isCompact_iff_compactSpace.1 hU.isCompact
  have hι := BoundaryChart.isSmoothEmbedding_subtypeVal (M := M) _ hcs
  have hU : IsSmoothEmbedding (𝓡 (n - 1)) (𝓡 (n - 1)) ∞
      (Subtype.val : U → (𝓡∂ n).boundary M) := IsSmoothEmbedding.of_opens U
  let j : U → V × ℝ := fun x => f x.1.1
  have hj : ContMDiff (𝓡 (n - 1)) 𝓘(ℝ, V × ℝ) ∞ j :=
    hf.contMDiff.comp (hι.contMDiff.comp hU.contMDiff)
  have hg : ContMDiff (𝓡 (n - 1)) 𝓘(ℝ, V) ∞ fun x : U => (j x).1 :=
    (ContinuousLinearMap.fst ℝ V ℝ).contMDiff.comp hj
  refine ⟨isSmoothEmbedding_of_injective_mfderiv (by simp) hg (fun x y hxy => ?_) fun x => ?_,
    ‹_›, ?_⟩
  · exact Subtype.ext (Subtype.ext (hf.isEmbedding.injective (Prod.ext hxy (x.2.trans y.2.symm))))
  · have hd : mfderiv (𝓡 (n - 1)) 𝓘(ℝ, V × ℝ) j x =
        (mfderiv (𝓡∂ n) 𝓘(ℝ, V × ℝ) f x.1.1).comp
          ((mfderiv (𝓡 (n - 1)) (𝓡∂ n) (Subtype.val : (𝓡∂ n).boundary M → M) x.1).comp
            (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) (Subtype.val : U → (𝓡∂ n).boundary M) x)) := by
      rw [show j = f ∘ (Subtype.val ∘ Subtype.val) from rfl,
        mfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp))
          ((hι.contMDiff.comp hU.contMDiff).mdifferentiableAt (by simp)),
        mfderiv_comp x (hι.contMDiff.mdifferentiableAt (by simp))
          (hU.contMDiff.mdifferentiableAt (by simp))]
      rfl
    have hinj : Injective (mfderiv (𝓡 (n - 1)) 𝓘(ℝ, V × ℝ) j x) := by
      rw [hd]
      exact ((hf.isImmersion.isImmersionAt _).mfderiv_injective (k := ∞) (by simp)).comp
        (((hι.isImmersion.isImmersionAt _).mfderiv_injective (k := ∞) (by simp)).comp
          ((hU.isImmersion.isImmersionAt _).mfderiv_injective (k := ∞) (by simp)))
    have hje : j = (fun v : V => (v, c)) ∘ fun x : U => (j x).1 :=
      funext fun y => Prod.ext rfl y.2
    have hl : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V × ℝ) ∞ fun v : V => (v, c) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    rw [hje, mfderiv_comp x (hl.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))] at hinj
    exact Injective.of_comp hinj
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1.1, Prod.ext rfl x.2⟩
    · rintro ⟨x, hx⟩
      have hxb : x ∈ (𝓡∂ n).boundary M := (preimage_ends_eq_boundary hf h).subset
        (by rw [mem_preimage, hx]; exact hc)
      exact ⟨⟨⟨x, hxb⟩, congrArg Prod.snd hx⟩, congrArg Prod.fst hx⟩

omit M f in
/-- The two end slices of a member of `Sub(V)` lie in `Sub₀(V)`. -/
theorem endSlice_mem_closedSubmanifolds {P : Set (V × ℝ)} (h : P ∈ properSubmanifolds V n)
    {c : ℝ} (hc : c = 0 ∨ c = 1) : {v | (v, c) ∈ P} ∈ closedSubmanifolds V n := by
  obtain ⟨hK, hsub, cs, hP, hval, hb⟩ := h
  have : CompactSpace P := isCompact_iff_compactSpace.1 hK
  have h' : range (Subtype.val : P → V × ℝ) ∈ properSubmanifolds V n := by
    rw [Subtype.range_coe]
    exact ⟨hK, hsub, cs, hP, hval, hb⟩
  let _ := BoundaryChart.boundaryChartedSpace n P
  have := BoundaryChart.isManifold_boundary n P
  obtain ⟨hg, hU, hr⟩ := isSmoothEmbedding_endPoints hval h' hc
  have := hU
  have hmem := range_mem_closedSubmanifolds hg
  rwa [hr, Subtype.range_coe] at hmem

end Manifold
