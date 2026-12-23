import Canon.Lemmas.Manifold.CodimensionZero
import Canon.Manifold.ModelChange
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Local diffeomorphisms between manifolds over different models are immersions

Mathlib defines an immersion by a linear normal form in charts. A local diffeomorphism has this
normal form at the interior points, also when the two manifolds have different models with corners.

## Main results

* `AdditionalLemmas.modelMap`: an affine isomorphism of the model vector spaces, read in the interiors of
  the two models;
* `AdditionalLemmas.isImmersionAtOfComplement_of_isLocalDiffeomorphAt`: the normal form;
* `AdditionalLemmas.isImmersionAtOfComplement_of_comp_eq`: an immersion stays one when source and target
  are replaced by locally diffeomorphic manifolds over vector spaces.
-/

open Set Manifold Module
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']

/-- The affine isomorphism `v ↦ A v + c`, read in the interiors of two models with corners. -/
@[simps apply symm_apply source target]
def modelMap (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (A : E ≃L[ℝ] E') (c : E') :
    OpenPartialHomeomorph H H' where
  toFun p := J.symm (A (I p) + c)
  invFun q := I.symm (A.symm (J q - c))
  source := {p | I p ∈ interior (range I) ∧ A (I p) + c ∈ interior (range J)}
  target := {q | J q ∈ interior (range J) ∧ A.symm (J q - c) ∈ interior (range I)}
  map_source' p hp := by
    simp only [mem_ofPred_eq, J.right_inv (interior_subset hp.2)]
    exact ⟨hp.2, by simpa using hp.1⟩
  map_target' q hq := by
    simp only [mem_ofPred_eq, I.right_inv (interior_subset hq.2)]
    exact ⟨hq.2, by simpa using hq.1⟩
  left_inv' p hp := by simp [J.right_inv (interior_subset hp.2)]
  right_inv' q hq := by
    rw [I.right_inv (interior_subset hq.2)]
    simp
  open_source := (isOpen_interior.preimage I.continuous).inter
    (isOpen_interior.preimage (by fun_prop))
  open_target := (isOpen_interior.preimage J.continuous).inter
    (isOpen_interior.preimage (by fun_prop))
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}

/-- The map `modelMap` of model spaces, read in the vector spaces. -/
theorem model_modelMap (A : E ≃L[ℝ] E') (c : E') {p : H} (hp : p ∈ (modelMap I J A c).source) :
    J (modelMap I J A c p) = A (I p) + c :=
  J.right_inv (interior_subset hp.2)

/-- `modelMap` is smooth. -/
theorem contMDiffOn_modelMap (A : E ≃L[ℝ] E') (c : E') (n : WithTop ℕ∞) :
    ContMDiffOn I J n (modelMap I J A c) (modelMap I J A c).source :=
  contMDiffOn_of_model_eq (modelMap I J A c).continuousOn
    (A.contDiff.add contDiff_const).contDiffOn (subset_univ _) fun _ hp => model_modelMap A c hp

/-- The inverse of `modelMap` is smooth. -/
theorem contMDiffOn_modelMap_symm (A : E ≃L[ℝ] E') (c : E') (n : WithTop ℕ∞) :
    ContMDiffOn J I n (modelMap I J A c).symm (modelMap I J A c).target :=
  contMDiffOn_of_model_eq (modelMap I J A c).continuousOn_symm
    (A.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn (subset_univ _)
    fun _ hq => I.right_inv (interior_subset hq.2)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
  [ChartedSpace H' N] {n : WithTop ℕ∞}

/-- A local diffeomorphism has the linear normal form of an immersion at an interior point, if a
linear isomorphism of the model vector spaces joins interior points of the two models. -/
theorem isImmersionAtOfComplement_of_isLocalDiffeomorphAt [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt I J n f x) (hx : I.IsInteriorPoint x) {e : E}
    {L : E ≃L[ℝ] E'} (he : e ∈ interior (range I)) (hL : L e ∈ interior (range J)) :
    IsImmersionAtOfComplement Unit I J n f x := by
  obtain ⟨Φ, hΦx, hfΦ⟩ := hf
  let c := chartAt H x ≫ₕ modelMap I I (.refl ℝ E) (e - I (chartAt H x x))
  let σ := modelMap I J L 0
  have hu : I (chartAt H x x) ∈ interior (range I) := by
    simpa [ModelWithCorners.IsInteriorPoint, extChartAt] using hx
  have hxc : x ∈ c.source := ⟨mem_chart_source H x, hu, by simpa using he⟩
  have hcx : c x = I.symm e := by simp [c]
  have hxσ : c x ∈ σ.source := by
    rw [hcx]
    exact ⟨by rwa [I.right_inv (interior_subset he)], by
      simpa [I.right_inv (interior_subset he)] using hL⟩
  have hc : ContMDiffOn I I n c c.source :=
    (contMDiffOn_modelMap _ _ n).comp (contMDiffOn_chart.mono inter_subset_left) fun y hy => hy.2
  have hc' : ContMDiffOn I I n c.symm c.target :=
    contMDiffOn_chart_symm.comp ((contMDiffOn_modelMap_symm _ _ n).mono inter_subset_left)
      fun y hy => hy.2
  let d := Φ.toOpenPartialHomeomorph.symm ≫ₕ c ≫ₕ σ
  have hd : ContMDiffOn J J n d d.source :=
    (contMDiffOn_modelMap L 0 n).comp (hc.comp (Φ.symm.contMDiffOn.mono inter_subset_left)
      fun y hy => hy.2.1) fun y hy => hy.2.2
  have hd' : ContMDiffOn J J n d.symm d.target :=
    Φ.contMDiffOn.comp (hc'.comp ((contMDiffOn_modelMap_symm L 0 n).mono fun y hy => hy.1.1)
      fun y hy => hy.1.2) fun y hy => hy.2
  have hs : IsOpen ((c ≫ₕ σ).source ∩ Φ.source) := (c ≫ₕ σ).open_source.inter Φ.open_source
  refine IsImmersionAtOfComplement.mk_of_continuousAt ?_
    ((ContinuousLinearEquiv.prodUnique ℝ E Unit).trans L) (c.restr ((c ≫ₕ σ).source ∩ Φ.source)) d
    ?_ ?_ ?_ (d.mem_maximalAtlas_of_contMDiffOn hd hd') ?_
  · exact IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hΦx, hfΦ⟩ |>.continuousAt
  · rw [c.restr_source, hs.interior_eq]
    exact ⟨hxc, ⟨hxc, hxσ⟩, hΦx⟩
  · rw [hfΦ hΦx]
    refine ⟨Φ.map_source hΦx, ?_⟩
    have hinv : Φ.toOpenPartialHomeomorph.symm (Φ x) = x := Φ.left_inv hΦx
    change Φ.toOpenPartialHomeomorph.symm (Φ x) ∈ (c ≫ₕ σ).source
    rw [hinv]
    exact ⟨hxc, hxσ⟩
  · exact restr_mem_maximalAtlas _ (c.mem_maximalAtlas_of_contMDiffOn hc hc') hs
  · intro z hz
    rw [OpenPartialHomeomorph.extend_target, c.restr_target, hs.interior_eq] at hz
    obtain ⟨⟨hz, hz'⟩, p, rfl⟩ := hz
    simp only [mem_preimage, I.left_inv] at hz hz'
    have hΦ : Φ.toOpenPartialHomeomorph.symm (f (c.symm p)) = c.symm p := by
      rw [hfΦ hz'.2]
      exact Φ.left_inv hz'.2
    have hp : c (c.symm p) = p := c.right_inv hz
    have hσ : p ∈ σ.source := hp ▸ hz'.1.2
    change J (σ (c (Φ.toOpenPartialHomeomorph.symm (f (c.symm (I.symm (I p))))))) = L (I p)
    rw [I.left_inv, hΦ, hp, model_modelMap L 0 hσ, add_zero]

/-- Nonempty open sets of vector spaces of the same finite dimension are joined by a linear
isomorphism at some point. -/
theorem exists_mem_apply_mem [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hE : finrank ℝ E = finrank ℝ E') {U : Set E} {V : Set E'} (hU : IsOpen U) (hV : IsOpen V)
    (hU' : U.Nonempty) (hV' : V.Nonempty) : ∃ e ∈ U, ∃ L : E ≃L[ℝ] E', L e ∈ V := by
  let L₀ : E ≃L[ℝ] E' := .ofFinrankEq hE
  rcases subsingleton_or_nontrivial E with h | h
  · obtain ⟨e, he⟩ := hU'
    obtain ⟨e', he'⟩ := hV'
    have := L₀.symm.toEquiv.subsingleton
    exact ⟨e, he, L₀, Subsingleton.elim e' (L₀ e) ▸ he'⟩
  · have := L₀.symm.toEquiv.nontrivial
    have := Module.punctured_nhds_neBot ℝ E 0
    have := Module.punctured_nhds_neBot ℝ E' 0
    obtain ⟨e, he, h0⟩ := (dense_compl_singleton (0 : E)).inter_open_nonempty _ hU hU'
    obtain ⟨e', he', h0'⟩ := (dense_compl_singleton (0 : E')).inter_open_nonempty _ hV hV'
    obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      ((map_ne_zero_iff L₀ L₀.injective).2 h0) h0'
    exact ⟨e, he, L₀.trans A, hA.symm ▸ he'⟩

/-- An injective local diffeomorphism between the interiors of two manifolds of the same dimension
is a smooth embedding. -/
theorem isSmoothEmbedding_of_isLocalDiffeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold I n M] [IsManifold J n N] (hE : finrank ℝ E = finrank ℝ E') {f : M → N}
    (hf : IsLocalDiffeomorph I J n f) (hi : Function.Injective f)
    (hM : ∀ x : M, I.IsInteriorPoint x)
    (hN : ∀ x, J.IsInteriorPoint (f x)) : IsSmoothEmbedding I J n f := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := Unit) fun x => ?_,
    (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hi).isEmbedding⟩
  obtain ⟨e, he, L, hL⟩ := exists_mem_apply_mem hE isOpen_interior isOpen_interior
    ⟨_, hM x⟩ ⟨_, hN x⟩
  exact isImmersionAtOfComplement_of_isLocalDiffeomorphAt (hf x) (hM x) he hL

/-- Every chart of the maximal atlas sends an interior point into the interior of the model. -/
theorem mem_interior_range_of_mem_maximalAtlas [IsManifold I n M] (hn : n ≠ 0)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M) {p : M}
    (hp : p ∈ e.source) (hi : I.IsInteriorPoint p) : I (e p) ∈ interior (range I) :=
  interior_mono e.extend_target_subset_range
    (mem_interior_extend_target_of_mem_maximalAtlas hn (IsManifold.chart_mem_maximalAtlas p)
      he (mem_chart_source _ p) hp (ModelWithCorners.isInteriorPoint_iff.1 hi))

/-- An immersion stays one when source and target are replaced by manifolds over vector spaces that
are locally diffeomorphic to them. -/
theorem isImmersionAtOfComplement_of_comp_eq {F E₁ E₂ M' N' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace M'] [ChartedSpace E₁ M'] [TopologicalSpace N']
    [ChartedSpace E₂ N'] [IsManifold I n M] [IsManifold J n N] [IsManifold 𝓘(ℝ, E₁) n M']
    [IsManifold 𝓘(ℝ, E₂) n N'] (hn : n ≠ 0) {f : M → N} {f' : M' → N'} {a : M' → M} {b : N' → N}
    {x : M'} (h : IsImmersionAtOfComplement F I J n f (a x))
    (ha : IsLocalDiffeomorphAt 𝓘(ℝ, E₁) I n a x) (hb : IsLocalDiffeomorphAt 𝓘(ℝ, E₂) J n b (f' x))
    (hf' : ContinuousAt f' x) (hab : ∀ᶠ y in 𝓝 x, b (f' y) = f (a y)) (A : E ≃L[ℝ] E₁)
    (B : E' ≃L[ℝ] E₂) : IsImmersionAtOfComplement F 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) n f' x := by
  have hxI : I.IsInteriorPoint (a x) :=
    (ha.isInteriorPoint_iff hn).1 BoundarylessManifold.isInteriorPoint
  have hxJ : J.IsInteriorPoint (b (f' x)) :=
    (hb.isInteriorPoint_iff hn).1 BoundarylessManifold.isInteriorPoint
  obtain ⟨Φ, hΦx, haΦ⟩ := ha
  obtain ⟨Ψ, hΨx, hbΨ⟩ := hb
  have hx := hab.self_of_nhds
  let c := Φ.toOpenPartialHomeomorph ≫ₕ h.domChart ≫ₕ modelMap I 𝓘(ℝ, E₁) A 0
  let d := Ψ.toOpenPartialHomeomorph ≫ₕ h.codChart ≫ₕ modelMap J 𝓘(ℝ, E₂) B 0
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E₁) n M' := by
    refine c.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_modelMap A 0 n).comp
        ((contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
          (Φ.contMDiffOn.mono inter_subset_left) fun y hy => hy.2.1) fun y hy => hy.2.2)
      (Φ.symm.contMDiffOn.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
          ((contMDiffOn_modelMap_symm A 0 n).mono fun y hy => hy.1.1) fun y hy => hy.1.2)
        fun y hy => hy.2)
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, E₂) n N' := by
    refine d.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_modelMap B 0 n).comp
        ((contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
          (Ψ.contMDiffOn.mono inter_subset_left) fun y hy => hy.2.1) fun y hy => hy.2.2)
      (Ψ.symm.contMDiffOn.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
          ((contMDiffOn_modelMap_symm B 0 n).mono fun y hy => hy.1.1) fun y hy => hy.1.2)
        fun y hy => hy.2)
  have hxc : x ∈ c.source := by
    refine ⟨hΦx, ?_, ?_, ?_⟩
    · change Φ x ∈ h.domChart.source
      rw [← haΦ hΦx]
      exact h.mem_domChart_source
    · change I (h.domChart (Φ x)) ∈ _
      rw [← haΦ hΦx]
      exact mem_interior_range_of_mem_maximalAtlas hn h.domChart_mem_maximalAtlas
        h.mem_domChart_source hxI
    · simp
  have hxd : f' x ∈ d.source := by
    refine ⟨hΨx, ?_, ?_, ?_⟩
    · change Ψ (f' x) ∈ h.codChart.source
      rw [← hbΨ hΨx, hx]
      exact h.mem_codChart_source
    · change J (h.codChart (Ψ (f' x))) ∈ _
      rw [← hbΨ hΨx]
      exact mem_interior_range_of_mem_maximalAtlas hn h.codChart_mem_maximalAtlas
        (hx ▸ h.mem_codChart_source) hxJ
    · simp
  obtain ⟨s, hs, hso, hxs⟩ := mem_nhds_iff.1
    (hab.and (hf'.preimage_mem_nhds (Ψ.open_source.mem_nhds hΨx)))
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf'
    (((A.symm.prodCongr (.refl ℝ F)).trans h.equiv).trans B) (c.restr s) d
    ⟨hxc, by rwa [hso.interior_eq]⟩ hxd (restr_mem_maximalAtlas _ hc hso) hd ?_
  intro z hz
  rw [OpenPartialHomeomorph.extend_target, c.restr_target, hso.interior_eq] at hz
  obtain ⟨⟨hz, hz'⟩, -⟩ := hz
  let y := c.symm z
  obtain ⟨hzb, hzΨ⟩ : b (f' y) = f (a y) ∧ f' y ∈ Ψ.source := hs hz'
  have hyc : y ∈ c.source := c.map_target hz
  have hcz : c y = z := c.right_inv hz
  have hp : Φ y ∈ (h.domChart.extend I).source := by
    rw [h.domChart.extend_source]
    exact hyc.2.1
  have key := h.writtenInCharts ((h.domChart.extend I).map_source hp)
  simp only [Function.comp_apply, (h.domChart.extend I).left_inv hp] at key
  have hz₁ : A (h.domChart.extend I (Φ y)) = z := by
    rw [← hcz]
    exact (add_zero _).symm
  change B (h.codChart.extend J (Ψ (f' y))) + 0 = B (h.equiv (A.symm z, 0))
  rw [add_zero, ← hbΨ hzΨ, hzb, haΦ hyc.1, key, ← hz₁, A.symm_apply_apply]

end AdditionalLemmas
