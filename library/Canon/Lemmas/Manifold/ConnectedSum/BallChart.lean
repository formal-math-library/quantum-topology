/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ConnectedSum.ProductHalfModel
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Ball charts of a manifold over the model `ℝⁿ × [0, ∞)`

A *ball chart* of a manifold `W` of dimension `n + 1` is a smooth embedding of `ℝⁿ⁺¹` into `W`
with open range.  For `W` charted over the product model `ℝⁿ × [0, ∞)` of the cobordisms, this
file gives a criterion that avoids all charts: a smooth map `f : ℝⁿ⁺¹ → W` with a smooth inverse
`g` on an open set `U` of `W`, onto which `f` maps, is a smooth embedding with range `U`.

It also shows that ball charts may be changed by diffeomorphisms of `ℝⁿ⁺¹` in a gluing of two
manifolds along punctured balls.

## Main statements

* `Manifold.isSmoothEmbedding_of_leftInverse`: the criterion.
* `Manifold.range_eq_of_leftInverse`: the range of such a map is `U`.
* `Manifold.IsSmoothEmbedding.comp_diffeomorph`: a smooth embedding precomposed with a
  diffeomorphism of its source is a smooth embedding.
* `Manifold.IsSmoothEmbedding.diffeomorph_comp`: a smooth embedding followed by a diffeomorphism
  of its target is a smooth embedding.
* `Manifold.ballCharts_reparam`: in a gluing of two manifolds along punctured balls, the two ball
  charts may be precomposed with diffeomorphisms of `ℝⁿ⁺¹` that fix the origin and turn one
  gluing map into another.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

/-- The open embedding of `ℝⁿ⁺¹` onto the open half-space `{v | 0 < v 0}` that applies the
exponential to the coordinate `0`. -/
def expCoordinate (n : ℕ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))) where
  toFun u := WithLp.toLp 2 (Fin.cons (Real.exp (u.ofLp 0)) (Fin.tail u.ofLp))
  invFun v := WithLp.toLp 2 (Fin.cons (Real.log (v.ofLp 0)) (Fin.tail v.ofLp))
  source := univ
  target := {v | 0 < v.ofLp 0}
  map_source' u _ := by
    simpa using Real.exp_pos (u.ofLp 0)
  map_target' _ _ := mem_univ _
  left_inv' u _ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.tail]
  right_inv' v hv := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using Real.exp_log hv
    · simp [Fin.tail]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  continuousOn_toFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousOn
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0)
    · simp only [Fin.cons_succ, Fin.tail]
      exact PiLp.continuous_apply 2 _ j.succ
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact Real.continuousOn_log.comp (PiLp.continuous_apply 2 _ 0).continuousOn
        fun v hv => ne_of_gt hv
    · simp only [Fin.cons_succ, Fin.tail]
      exact (PiLp.continuous_apply 2 _ j.succ).continuousOn

/-- `expCoordinate n` is a chart of the smooth structure of `ℝⁿ⁺¹`. -/
theorem expCoordinate_mem_maximalAtlas (n : ℕ) :
    expCoordinate n ∈
      IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1))) := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · refine contMDiffOn_iff_contDiffOn.2 (ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_))
    refine Fin.cases ?_ (fun j => ?_) i
    · change ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin (n + 1)) => Real.exp (u.ofLp 0)
      exact Real.contDiff_exp.comp (contDiff_piLp_apply 2 (i := 0))
    · change ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin (n + 1)) => u.ofLp j.succ
      exact contDiff_piLp_apply 2 (i := j.succ)
  · refine contMDiffOn_iff_contDiffOn.2 (contDiffOn_piLp' 2 fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · change ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n + 1)) => Real.log (v.ofLp 0))
        {v | 0 < v.ofLp 0}
      exact (contDiff_piLp_apply 2 (i := (0 : Fin (n + 1)))).contDiffOn.log
        fun v hv => ne_of_gt hv
    · change ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v.ofLp j.succ)
        {v | 0 < v.ofLp 0}
      exact (contDiff_piLp_apply 2 (i := j.succ)).contDiffOn

/-- The range of a map with an inverse on the set `U`, onto which it maps, is `U`. -/
theorem range_eq_of_leftInverse {E W : Type*} {f : E → W} {g : W → E} {U : Set W}
    (hfU : ∀ u, f u ∈ U) (hfg : ∀ w ∈ U, f (g w) = w) : range f = U := by
  ext w
  exact ⟨fun ⟨u, hu⟩ => hu ▸ hfU u, fun hw => ⟨g w, hfg w hw⟩⟩

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]

/-- A smooth map `f` from `ℝⁿ⁺¹` into a manifold over the product model `ℝⁿ × [0, ∞)`, with a
smooth inverse `g` on an open set `U` onto which `f` maps, is a smooth embedding: `f` is a
diffeomorphism of `ℝⁿ⁺¹` onto the open set `U`. -/
theorem isSmoothEmbedding_of_leftInverse [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W]
    {f : EuclideanSpace ℝ (Fin (n + 1)) → W} {g : W → EuclideanSpace ℝ (Fin (n + 1))} {U : Set W}
    (hU : IsOpen U) (hf : ContMDiff (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ f)
    (hg : ContMDiffOn ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + 1)) ∞ g U) (hfU : ∀ u, f u ∈ U)
    (hgf : ∀ u, g (f u) = u) (hfg : ∀ w ∈ U, f (g w) = w) :
    IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ f := by
  -- the chart of `W` that reads `U` through `g`
  let G : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin (n + 1))) :=
    { toFun := g
      invFun := f
      source := U
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun u _ => hfU u
      left_inv' := hfg
      right_inv' := fun u _ => hgf u
      open_source := hU
      open_target := isOpen_univ
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := hf.continuous.continuousOn }
  let c : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :=
    G ≫ₕ euclideanProdHalf n
  have hcs : c.source = U := by
    change U ∩ g ⁻¹' univ = U
    rw [preimage_univ, inter_univ]
  have hc : c ∈ IsManifold.maximalAtlas ((𝓡 n).prod (𝓡∂ 1)) ∞ W := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · rw [hcs]
      exact (contMDiffOn_euclideanProdHalf n ∞).comp hg fun _ _ => mem_univ _
    · exact hf.comp_contMDiffOn
        ((contMDiffOn_euclideanProdHalf_symm n ∞).mono fun p hp => hp.1)
  refine ⟨⟨PUnit, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuous.continuousAt
      ((ContinuousLinearEquiv.prodUnique ℝ _ PUnit).trans (euclideanProdLine n))
      (expCoordinate n) c (mem_univ _) (by rw [hcs]; exact hfU x)
      (expCoordinate_mem_maximalAtlas n) hc ?_
    intro v hv
    have hv' : 0 < v.ofLp 0 := by
      simpa [OpenPartialHomeomorph.extend, expCoordinate] using hv
    have h1 : ((expCoordinate n).extend (𝓡 (n + 1))).symm v =
        WithLp.toLp 2 (Fin.cons (Real.log (v.ofLp 0)) (Fin.tail v.ofLp)) := rfl
    have h2 : ∀ u, (c.extend ((𝓡 n).prod (𝓡∂ 1))) (f u) =
        ((WithLp.toLp 2 (Fin.tail u.ofLp) : EuclideanSpace ℝ (Fin n)),
          (WithLp.toLp 2 fun _ => Real.exp (u.ofLp 0) : EuclideanSpace ℝ (Fin 1))) := by
      intro u
      change ((𝓡 n).prod (𝓡∂ 1)) (euclideanProdHalf n (g (f u))) = _
      rw [hgf]
      rfl
    simp only [Function.comp_apply, h1, h2, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodUnique_apply, euclideanProdLine_apply]
    refine Prod.ext ?_ ?_
    · ext j
      simp [Fin.tail]
    · ext i
      rw [Subsingleton.elim i 0]
      simpa using Real.exp_log hv'
  · -- `f` is a topological embedding: it has the continuous inverse `g` on its range
    have hfc : Continuous f := hf.continuous
    let f' : EuclideanSpace ℝ (Fin (n + 1)) → U := fun u => ⟨f u, hfU u⟩
    have hf' : Continuous f' := hfc.subtype_mk _
    have hg' : Continuous fun w : U => g w := hg.continuousOn.domRestrict
    have hemb : Topology.IsEmbedding f' :=
      Function.LeftInverse.isEmbedding (f := fun w : U => g w) (fun u => hgf u) hg' hf'
    exact Topology.IsEmbedding.subtypeVal.comp hemb

section Precomposition

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H G : Type*}
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners 𝕜 E H}
  {J : ModelWithCorners 𝕜 E' G} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {k : WithTop ℕ∞}

/-- A smooth embedding precomposed with a diffeomorphism of its source is a smooth embedding:
the charts of the source are read through the diffeomorphism. -/
theorem IsSmoothEmbedding.comp_diffeomorph [IsManifold I k M] [IsManifold I k M'] {f : M → N}
    (hf : IsSmoothEmbedding I J k f) (φ : Diffeomorph I I M' M k) :
    IsSmoothEmbedding I J k (f ∘ φ) := by
  obtain ⟨F, _, _, hF⟩ := hf.isImmersion
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩,
    hf.isEmbedding.comp φ.toHomeomorph.isEmbedding⟩
  have h := hF (φ x)
  have hc : φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ h.domChart ∈
      IsManifold.maximalAtlas I k M' := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
        φ.contMDiff.contMDiffOn fun y hy => by simpa using hy
    · exact φ.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono
          fun y hy => by simpa using hy.1)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (hf.isEmbedding.continuous.comp φ.continuous).continuousAt h.equiv
    (φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ h.domChart) h.codChart
    (by simpa using h.mem_domChart_source) h.mem_codChart_source hc h.codChart_mem_maximalAtlas ?_
  intro z hz
  have hz' : z ∈ (h.domChart.extend I).target := by simpa using hz
  have h1 := h.writtenInCharts hz'
  simp only [Function.comp_apply] at h1 ⊢
  rw [← h1]
  simp

/-- A smooth embedding followed by a diffeomorphism of its target is a smooth embedding: the
charts of the target are read through the inverse of the diffeomorphism. -/
theorem IsSmoothEmbedding.diffeomorph_comp {N' : Type*} [TopologicalSpace N'] [ChartedSpace G N']
    [IsManifold J k N] [IsManifold J k N'] {f : M → N} (hf : IsSmoothEmbedding I J k f)
    (φ : Diffeomorph J J N N' k) : IsSmoothEmbedding I J k (φ ∘ f) := by
  obtain ⟨F, _, _, hF⟩ := hf.isImmersion
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩,
    φ.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
  have h := hF x
  have hc : φ.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ h.codChart ∈
      IsManifold.maximalAtlas J k N' := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        φ.symm.contMDiff.contMDiffOn fun y hy => by simpa using hy
    · exact φ.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono
          fun y hy => by simpa using hy.1)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (φ.continuous.comp hf.isEmbedding.continuous).continuousAt h.equiv h.domChart
    (φ.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ h.codChart) h.mem_domChart_source
    (by simpa using h.mem_codChart_source) h.domChart_mem_maximalAtlas hc ?_
  intro z hz
  have h1 := h.writtenInCharts hz
  simp only [Function.comp_apply] at h1 ⊢
  rw [← h1]
  simp

end Precomposition

section Reparametrisation

open TopologicalSpace

variable {n : ℕ} {W W' K : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W] [T1Space W]
  [TopologicalSpace W']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W'] [T1Space W']
  [TopologicalSpace K] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) K]

/-- Change of the ball charts in a gluing of two manifolds along punctured balls.  Let `β`, `β'`
be ball charts of `W`, `W'` and let `e`, `e'` map `W`, `W'` to `K`, embedding the complements of
the centres, covering `K`, meeting in the image of the punctured ball and agreeing there through
the gluing map `κ`: `e (β x) = e' (β' (κ x))`.  If diffeomorphisms `ψ`, `ψ'` of `ℝⁿ⁺¹` fix the
origin and turn a second gluing map `κ'` into `κ`, in that `ψ' (κ' x) = κ (ψ x)`, then the ball
charts `β ∘ ψ`, `β' ∘ ψ'` have the same properties with the gluing map `κ'` and the same maps
`e`, `e'`.  A further condition `P` that does not mention the charts is carried along. -/
theorem ballCharts_reparam {β : EuclideanSpace ℝ (Fin (n + 1)) → W}
    {β' : EuclideanSpace ℝ (Fin (n + 1)) → W'} {e : W → K} {e' : W' → K}
    {κ κ' : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {P : Prop}
    (ψ ψ' : Diffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    (hψ : ψ 0 = 0) (hψ' : ψ' 0 = 0) (hκ : ∀ x ≠ 0, ψ' (κ' x) = κ (ψ x))
    (h : IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ β ∧ IsOpen (range β) ∧
      IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ β' ∧ IsOpen (range β') ∧
      IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (fun x : (⟨{β 0}ᶜ, isOpen_compl_singleton⟩ : Opens W) => e x) ∧
      IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (fun x : (⟨{β' 0}ᶜ, isOpen_compl_singleton⟩ : Opens W') => e' x) ∧
      e '' {β 0}ᶜ ∪ e' '' {β' 0}ᶜ = univ ∧ e '' {β 0}ᶜ ∩ e' '' {β' 0}ᶜ = e '' (β '' {0}ᶜ) ∧
      (∀ x ≠ 0, e (β x) = e' (β' (κ x))) ∧ P) :
    IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (β ∘ ψ) ∧ IsOpen (range (β ∘ ψ)) ∧
      IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (β' ∘ ψ') ∧ IsOpen (range (β' ∘ ψ')) ∧
      IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (fun x : (⟨{(β ∘ ψ) 0}ᶜ, isOpen_compl_singleton⟩ : Opens W) => e x) ∧
      IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (fun x : (⟨{(β' ∘ ψ') 0}ᶜ, isOpen_compl_singleton⟩ : Opens W') => e' x) ∧
      e '' {(β ∘ ψ) 0}ᶜ ∪ e' '' {(β' ∘ ψ') 0}ᶜ = univ ∧
      e '' {(β ∘ ψ) 0}ᶜ ∩ e' '' {(β' ∘ ψ') 0}ᶜ = e '' ((β ∘ ψ) '' {0}ᶜ) ∧
      (∀ x ≠ 0, e ((β ∘ ψ) x) = e' ((β' ∘ ψ') (κ' x))) ∧ P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hP⟩ := h
  have h0 : (β ∘ ψ) 0 = β 0 := congrArg β hψ
  have h0' : (β' ∘ ψ') 0 = β' 0 := congrArg β' hψ'
  have hbij : Function.Bijective ψ := ψ.bijective
  have hsurj' : Function.Surjective ψ' := ψ'.surjective
  have himg : ψ '' {0}ᶜ = {0}ᶜ := by
    rw [image_compl_eq hbij, image_singleton, hψ]
  -- the complements of the centres, with any name for the centre
  have key : ∀ p, p = β 0 → IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (fun x : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens W) => e x) := by
    rintro p rfl
    exact h5
  have key' : ∀ p, p = β' 0 → IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (fun x : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens W') => e' x) := by
    rintro p rfl
    exact h6
  refine ⟨h1.comp_diffeomorph ψ, ?_, h3.comp_diffeomorph ψ', ?_, key _ h0, key' _ h0', ?_, ?_,
    fun x hx => ?_, hP⟩
  · rwa [hbij.surjective.range_comp]
  · rwa [hsurj'.range_comp]
  · rw [h0, h0']
    exact h7
  · rw [h0, h0', image_comp, himg]
    exact h8
  · have hx' : ψ x ≠ 0 := fun h => hx (hbij.injective (h.trans hψ.symm))
    rw [Function.comp_apply, Function.comp_apply, hκ x hx]
    exact h9 (ψ x) hx'

end Reparametrisation

end Manifold
