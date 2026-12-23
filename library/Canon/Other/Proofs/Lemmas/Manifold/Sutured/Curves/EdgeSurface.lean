import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# A regular zero set as a smooth surface

The zeros of a smooth function on a three-manifold without critical zeros carry the structure of a
smooth surface, immersed by the inclusion, into which a map is smooth when it is smooth in the
manifold. The differential of a restriction is onto exactly when the differential of the function
together with the equation of the surface is.

## Main definitions

* `Canon.Sutured.IsSurfaceIn`: a smooth surface embedded in a three-manifold with local smooth
  retractions.

## Main results

* `Canon.Sutured.exists_isSurfaceIn_zeros`: regular zero sets.
* `Canon.Sutured.IsSurfaceIn.surjective_mfderiv_comp_iff`: restrictions of functions.
* `Canon.Sutured.exists_chart_eqOn`: two functions with independent differentials are coordinates.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]

/-- A smooth surface embedded in a three-manifold: near each point of it a smooth map of the
manifold retracts onto it. -/
structure IsSurfaceIn (ι : Z → N) : Prop where
  isManifold : IsManifold (𝓡 2) ∞ Z
  isEmbedding : IsEmbedding ι
  contMDiff : ContMDiff (𝓡 2) (𝓡 3) ∞ ι
  exists_retraction : ∀ z, ∃ (O : Set N) (r : N → Z), IsOpen O ∧ ι z ∈ O ∧
    ContMDiffOn (𝓡 3) (𝓡 2) ∞ r O ∧ ∀ w, ι w ∈ O → r (ι w) = w

namespace IsSurfaceIn

variable {ι : Z → N}

/-- A map into the surface is smooth where it is smooth in the manifold. -/
theorem contMDiffAt_of_comp_o (hι : IsSurfaceIn ι) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] {g : P → Z} {a : P}
    (hg : ContMDiffAt J (𝓡 3) ∞ (ι ∘ g) a) : ContMDiffAt J (𝓡 2) ∞ g a := by
  obtain ⟨O, r, hO, ha, hr, hrι⟩ := hι.exists_retraction (g a)
  refine ((hr.contMDiffAt (hO.mem_nhds ha)).comp a hg).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds (hO.mem_nhds ha)] with b hb
  exact (hrι (g b) hb).symm

/-- The inclusion is an immersion. -/
theorem injective_mfderiv (hι : IsSurfaceIn ι) (z : Z) :
    Injective (mfderiv (𝓡 2) (𝓡 3) ι z) := by
  obtain ⟨O, r, hO, hz, hr, hrι⟩ := hι.exists_retraction z
  have h1 : HasMFDerivAt (𝓡 2) (𝓡 2) (r ∘ ι) z
      ((mfderiv (𝓡 3) (𝓡 2) r (ι z)).comp (mfderiv (𝓡 2) (𝓡 3) ι z)) :=
    ((hr.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((hι.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : (fun w => w) =ᶠ[𝓝 z] r ∘ ι := by
    filter_upwards [hι.contMDiff.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hz)]
      with w hw
    exact (hrι w hw).symm
  have h2 := (h1.congr_of_eventuallyEq he).mfderiv.symm.trans mfderiv_id
  intro u v huv
  exact (DFunLike.congr_fun h2 u).symm.trans
    ((congrArg (mfderiv (𝓡 3) (𝓡 2) r (ι z)) huv).trans (DFunLike.congr_fun h2 v))

/-- The restriction of a function to a surface on which `h` vanishes has onto differential exactly
where the function together with `h` has. -/
theorem surjective_mfderiv_comp_iff (hι : IsSurfaceIn ι) {h : N → ℝ} {z : Z}
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (ι z)) (hh0 : ∀ w, h (ι w) = 0)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ι z) ≠ 0)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : N → V}
    (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) q (ι z)) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, V) (q ∘ ι) z) ↔
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (h y, q y)) (ι z)) := by
  have hιd := ((hι.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) ι z
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ι z)
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] V := mfderiv (𝓡 3) 𝓘(ℝ, V) q (ι z)
  have hpair : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (h y, q y)) (ι z) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × V) = A.prod B :=
    (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (h y, q y)) (ι z) (A.prod B) from
      ⟨hh.hasMFDerivAt.1.prodMk hq.hasMFDerivAt.1,
        hh.hasMFDerivAt.2.prodMk hq.hasMFDerivAt.2⟩).mfderiv
  have hcomp : (mfderiv (𝓡 2) 𝓘(ℝ, V) (q ∘ ι) z : EuclideanSpace ℝ (Fin 2) →L[ℝ] V) = B.comp T :=
    (hq.hasMFDerivAt.comp z hιd).mfderiv
  have hAT : A.comp T = 0 :=
    ((hh.hasMFDerivAt.comp z hιd).mfderiv.symm.trans
      (by rw [show h ∘ ι = fun _ => (0 : ℝ) from funext hh0]; exact mfderiv_const))
  have hker : LinearMap.range T.toLinearMap = LinearMap.ker A.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact DFunLike.congr_fun hAT u
    · have hA : A.toLinearMap ≠ 0 := fun e =>
        hd (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)
      have h1 := A.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective hA), finrank_top, Module.finrank_self,
        finrank_euclideanSpace_fin] at h1
      rw [LinearMap.finrank_range_of_inj (f := T.toLinearMap) (hι.injective_mfderiv z),
        finrank_euclideanSpace_fin]
      omega
  rw [show Surjective (mfderiv (𝓡 2) 𝓘(ℝ, V) (q ∘ ι) z) ↔ Surjective (B.comp T) from hcomp ▸ .rfl,
    show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (h y, q y)) (ι z)) ↔
      Surjective (A.prod B) from hpair ▸ .rfl]
  constructor
  · intro hs p
    obtain ⟨u, hu⟩ := LinearMap.surjective (f := A.toLinearMap)
      (fun e => hd (ContinuousLinearMap.ext fun w => LinearMap.congr_fun e w)) p.1
    obtain ⟨a, ha⟩ := hs (p.2 - B u)
    refine ⟨u + T a, Prod.ext ?_ ?_⟩
    · show A (u + T a) = p.1
      rw [map_add, show A (T a) = 0 from DFunLike.congr_fun hAT a, add_zero]
      exact hu
    · show B (u + T a) = p.2
      rw [map_add, show B (T a) = p.2 - B u from ha, add_sub_cancel]
  · intro hs v
    obtain ⟨u, hu⟩ := hs (0, v)
    have : u ∈ LinearMap.range T.toLinearMap := by
      rw [hker]
      exact congrArg Prod.fst hu
    obtain ⟨a, rfl⟩ := this
    exact ⟨a, congrArg Prod.snd hu⟩

end IsSurfaceIn

/-- The zeros of a function without critical zeros are a smooth surface in the manifold. -/
theorem exists_isSurfaceIn_zeros [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {x // h x = 0},
      IsSurfaceIn (Subtype.val : {x // h x = 0} → N) := by
  classical
  have hex : ∀ z : {x // h x = 0}, ∃ ψ : OpenPartialHomeomorph N (ℂ × ℝ), z.1 ∈ ψ.source ∧
      (∀ x ∈ ψ.source, (ψ x).2 = h x) ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ψ.symm ψ.target := fun z => by
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h z v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hreg z z.2 (ContinuousLinearMap.ext hall)
    obtain ⟨ψ, h1, -, h2, h3, h4⟩ :=
      Chartwise.exists_levelCoordinates isOpen_univ hh.contMDiffOn (mem_univ z.1) hv
    exact ⟨ψ, h1, h2, h3, h4⟩
  choose ψ hψz hψh hψs hψs' using hex
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Complex.finrank_real_complex]; simp)
  -- the points of the coordinate plane, as points of the zero set
  have hzero : ∀ (z : {x // h x = 0}) w, (L.symm w, (0 : ℝ)) ∈ (ψ z).target →
      h ((ψ z).symm (L.symm w, 0)) = 0 := fun z w hw => by
    rw [← hψh z _ ((ψ z).map_target hw), (ψ z).right_inv hw]
  let g : {x // h x = 0} → EuclideanSpace ℝ (Fin 2) → {x // h x = 0} := fun z w =>
    if hw : h ((ψ z).symm (L.symm w, 0)) = 0 then ⟨_, hw⟩ else z
  have hg : ∀ (z : {x // h x = 0}) w, (L.symm w, (0 : ℝ)) ∈ (ψ z).target →
      (g z w : N) = (ψ z).symm (L.symm w, 0) := fun z w hw => by
    simp only [g, dif_pos (hzero z w hw)]
  have hflat : ∀ (z : {x // h x = 0}) (y : {x // h x = 0}), y.1 ∈ (ψ z).source →
      (L.symm (L (ψ z y.1).1), (0 : ℝ)) = ψ z y.1 := fun z y hy => by
    refine Prod.ext (L.symm_apply_apply _) ?_
    rw [hψh z _ hy]
    exact y.2.symm
  have hT : ∀ z : {x // h x = 0},
      IsOpen {w : EuclideanSpace ℝ (Fin 2) | (L.symm w, (0 : ℝ)) ∈ (ψ z).target} := fun z =>
    (ψ z).open_target.preimage (L.symm.continuous.prodMk continuous_const)
  let c : {x // h x = 0} → OpenPartialHomeomorph {x // h x = 0} (EuclideanSpace ℝ (Fin 2)) :=
    fun z =>
    { toFun := fun y => L (ψ z y.1).1
      invFun := g z
      source := Subtype.val ⁻¹' (ψ z).source
      target := {w | (L.symm w, (0 : ℝ)) ∈ (ψ z).target}
      map_source' := fun y hy => by
        show _ ∈ (ψ z).target
        rw [hflat z y hy]
        exact (ψ z).map_source hy
      map_target' := fun w hw => by
        show (g z w : N) ∈ (ψ z).source
        rw [hg z w hw]
        exact (ψ z).map_target hw
      left_inv' := fun y hy => Subtype.ext (by
        rw [hg z _ (by rw [hflat z y hy]; exact (ψ z).map_source hy), hflat z y hy,
          (ψ z).left_inv hy])
      right_inv' := fun w hw => by
        rw [hg z w hw, (ψ z).right_inv hw, L.apply_symm_apply]
      open_source := (ψ z).open_source.preimage continuous_subtype_val
      open_target := hT z
      continuousOn_toFun := L.continuous.comp_continuousOn (continuous_fst.comp_continuousOn
        ((ψ z).continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy))
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        (((ψ z).continuousOn_symm.comp (L.symm.continuous.prodMk continuous_const).continuousOn
          fun _ hw => hw).congr fun w hw => hg z w hw) }
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {x // h x = 0} :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hψz
      chart_mem_atlas := mem_range_self }
  have hplane : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ × ℝ) ∞
      fun w : EuclideanSpace ℝ (Fin 2) => (L.symm w, (0 : ℝ)) :=
    (L.symm.contDiff.prodMk contDiff_const).contMDiff
  have hfst : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 2) ∞ fun p : ℂ × ℝ => L p.1 :=
    (L.contDiff.comp contDiff_fst).contMDiff
  have hM : IsManifold (𝓡 2) ∞ {x // h x = 0} := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id, comp_id, id_comp]
    refine contMDiffOn_iff_contDiffOn.1 ((hfst.comp_contMDiffOn ((hψs b).comp
      ((hψs' a).comp hplane.contMDiffOn fun w hw => hw.1) fun w hw => ?_)).congr fun w hw => ?_)
    · show (ψ a).symm (L.symm w, 0) ∈ (ψ b).source
      rw [← hg a w hw.1]
      exact hw.2
    · show L (ψ b (g a w : N)).1 = L (ψ b ((ψ a).symm (L.symm w, 0))).1
      rw [hg a w hw.1]
  have hc : ∀ (z : {x // h x = 0}) (w : {x // h x = 0}), w.1 ∈ (ψ z).source →
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ (c z) w := fun z w hw =>
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (show c z ∈ atlas _ _ from mem_range_self z)) hw
  refine ⟨cs, hM, IsEmbedding.subtypeVal, fun z => ?_, fun z => ?_⟩
  · refine ((((hψs' z).contMDiffAt
      ((ψ z).open_target.mem_nhds ((ψ z).map_source (hψz z)))).comp_of_eq
      ((hplane _).comp z (hc z z (hψz z))) (hflat z z (hψz z)))).congr_of_eventuallyEq ?_
    filter_upwards [(c z).open_source.mem_nhds (hψz z)] with y hy
    show y.1 = (ψ z).symm (L.symm (L (ψ z y.1).1), 0)
    rw [hflat z y hy, (ψ z).left_inv hy]
  · have hO := ((hψs z).continuousOn.isOpen_inter_preimage (ψ z).open_source
      ((hT z).preimage hfst.continuous))
    refine ⟨_, fun x => (c z).symm (L (ψ z x).1), hO, ⟨hψz z, ?_⟩, fun x hx => ?_,
      fun w hw => (c z).left_inv hw.1⟩
    · exact (c z).map_source (hψz z)
    · refine ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (show c z ∈ atlas _ _ from mem_range_self z))).contMDiffAt
        ((c z).open_target.mem_nhds hx.2)).comp x ?_ |>.contMDiffWithinAt
      exact (hfst _).comp x ((hψs z).contMDiffAt ((ψ z).open_source.mem_nhds hx.1))

/-- A smooth map of a surface to the plane is, where its differential is onto, a chart. -/
theorem exists_chart_eqOn [IsManifold (𝓡 2) ∞ Z] {f : Z → EuclideanSpace ℝ (Fin 2)} {U : Set Z}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U) {z : Z} (hz : z ∈ U)
    (hd : Surjective (mfderiv (𝓡 2) (𝓡 2) f z)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Z, z ∈ e.source ∧ e.source ⊆ U ∧ EqOn e f e.source := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) f z
  obtain ⟨Φ, hzΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hU hf hz
    (show Bijective D from ⟨(LinearMap.injective_iff_surjective (f := D.toLinearMap)).2 hd, hd⟩)
  exact ⟨Φ.toOpenPartialHomeomorph.restrOpen U hU,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (Φ.contMDiffOn.mono fun y hy => hy.1) (Φ.contMDiffOn_invFun.mono fun y hy => hy.1),
    ⟨hzΦ, hz⟩, fun y hy => hy.2, fun y hy => (hΦ hy.1).symm⟩

end Canon.Sutured

end
