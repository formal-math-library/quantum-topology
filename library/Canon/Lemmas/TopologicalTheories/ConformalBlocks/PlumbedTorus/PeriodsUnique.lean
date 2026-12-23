/-
The periods of all holomorphic forms of a complex torus along all dual loops.
-/
import Canon.Lemmas.Covering.FlatTorusMaximalAbelian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Periods
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Mathlib.Analysis.Complex.Liouville

/-!
# Uniqueness of the periods of the torus

By Liouville every holomorphic form of the torus with the coordinate `ℓ t + 2 π i (s + k β t)` is a
multiple of its differential.  A loop dual to a class `a` lifts to a path of the plane whose ends
differ by the values of the winding classes on the dual of `a`, so its period is one fixed number
for all these loops.

## Main results

* `FarTopology.PlumbedTorus.exists_eq_smul_differential`: the forms are multiples of the
  differential.
* `FarTopology.PlumbedTorus.pathIntegral_dualLoop`: the periods along dual loops.
-/

open Set Filter CategoryTheory AlgebraicTopology SingularSimplex SingularCochain
  FarTopology.ConformalBlocks
open Manifold (FlatTorus)
open Manifold.FlatTorus (pt projMap periodOne periodTwo windingCocycleOne windingCocycleTwo
  windingClassOne windingClassTwo)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarTopology.PlumbedTorus

variable {k : ℤ}

/-- The form along the velocity of the image of a path is the velocity of the coordinate. -/
theorem differential_velocity {l : ℝ → EuclideanSpace ℝ (Fin 2)} (hl : ContDiff ℝ ∞ l) (t : ℝ) :
    differential k (FlatTorus.proj (l t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (FlatTorus.proj ∘ l) t (1 : ℝ)) = deriv (cylinder k ∘ l) t := by
  have hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (FlatTorus.proj ∘ l) :=
    (FlatTorus.contMDiff_proj ∞).comp hl.contMDiff
  have hs := proj_mem_torusChart_source (k := k) (l t)
  rw [differential_eq hs]
  have h := mfderiv_comp_apply t (g := torusChart k (l t))
    (mdifferentiableAt_torusChart hs) (hp.mdifferentiableAt (by simp)) (1 : ℝ)
  refine h.symm.trans ?_
  rw [mfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
  refine congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [hl.continuous.continuousAt.eventually (eventually_torusChart hs)] with s hs'
  simpa [torusChart_proj] using hs'

/-- A form holomorphic on a set is continuous along a smooth path in it. -/
theorem continuous_apply_velocity {U : Set (FlatTorus 2)} {η : CovectorField (FlatTorus 2)}
    (hη : letI := chartedSpace k; IsHolomorphicFormOn η U) (hU : IsOpen U)
    {l : ℝ → EuclideanSpace ℝ (Fin 2)} (hl : ContDiff ℝ ∞ l) (hmem : ∀ t, FlatTorus.proj (l t) ∈ U) :
    Continuous fun t => η (FlatTorus.proj (l t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (FlatTorus.proj ∘ l) t (1 : ℝ)) := by
  let := chartedSpace k
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  set e := torusChart k (l t₀)
  obtain ⟨f, hf, hfη⟩ := hη e (mem_maximalAtlas _)
  have hp := (FlatTorus.continuous_proj.comp hl.continuous).continuousAt (x := t₀)
  have hs : FlatTorus.proj (l t₀) ∈ e.source := proj_mem_torusChart_source _
  have hd : ContinuousAt f (e (FlatTorus.proj (l t₀))) :=
    (hf.differentiableAt ((e.isOpen_image_of_subset_source (e.open_source.inter hU)
      inter_subset_left).mem_nhds (mem_image_of_mem _ ⟨hs, hmem t₀⟩))).continuousAt
  have hv : ContinuousAt (deriv (cylinder k ∘ l)) t₀ :=
    ((contDiff_cylinder.comp hl).continuous_deriv (by simp)).continuousAt
  refine ((hd.comp_of_eq ((e.continuousAt hs).comp_of_eq hp rfl) rfl).mul hv).congr ?_
  filter_upwards [hp.eventually (e.open_source.mem_nhds hs)] with t ht
  simp only [Function.comp_apply, Pi.mul_apply] at ht ⊢
  rw [hfη _ ⟨ht, hmem t⟩, ← differential_eq ht, differential_velocity hl]

/-- The form vanishes at no point. -/
theorem exists_differential_ne_zero (k : ℤ) (q : FlatTorus 2) : ∃ v, differential k q v ≠ 0 := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  let l : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => z + t • pt 0 1
  have hl : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc : HasDerivAt (cylinder k ∘ l) (2 * (π : ℂ) * Complex.I) 0 := by
    have e : cylinder k ∘ l = fun t : ℝ => cylinder k z + (t : ℂ) * (2 * (π : ℂ) * Complex.I) := by
      funext t
      simp only [Function.comp_apply, cylinder_apply, l]
      simp [pt]
      ring
    rw [e]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (2 * (π : ℂ) * Complex.I)).const_add (cylinder k z)
  have h := differential_velocity (k := k) hl 0
  rw [hc.deriv, show l 0 = z by simp [l]] at h
  exact ⟨_, h.trans_ne (by simp [Real.pi_ne_zero])⟩

/-- **Liouville**: a holomorphic form of the torus is a multiple of the differential of the
coordinate. -/
theorem exists_eq_smul_differential {η : CovectorField (FlatTorus 2)}
    (hη : letI := chartedSpace k; η ∈ holomorphicForms (FlatTorus 2)) :
    ∃ c : ℂ, η = c • differential k := by
  let := chartedSpace k
  choose f hf hfη using fun z => hη (torusChart k z) (mem_maximalAtlas z)
  set F : FlatTorus 2 → ℂ := fun q => f (FlatTorus.lift q) (torusChart k (FlatTorus.lift q) q)
  have hlift : ∀ q : FlatTorus 2, q ∈ (torusChart k (FlatTorus.lift q)).source := fun q => by
    simpa only [FlatTorus.proj_lift] using proj_mem_torusChart_source (FlatTorus.lift q)
  have hF : ∀ z q, q ∈ (torusChart k z).source → F q = f z (torusChart k z q) := by
    intro z q hq
    obtain ⟨v, hv⟩ := exists_differential_ne_zero k q
    have e := hfη _ q ⟨hlift q, mem_univ _⟩ v
    rw [← differential_eq (hlift q) v, hfη z q ⟨hq, mem_univ _⟩ v, ← differential_eq hq v] at e
    exact (mul_right_cancel₀ hv e).symm
  -- read in the coordinate of the plane the coefficient is entire
  have hG : Differentiable ℂ fun w => F (FlatTorus.proj ((cylinder k).symm w)) := by
    intro w
    set z := (cylinder k).symm w
    have hsrc := proj_mem_torusChart_source (k := k) z
    have hzw : torusChart k z (FlatTorus.proj z) = w := by
      rw [torusChart_proj, Homeomorph.apply_symm_apply]
    have himg : torusChart k z '' ((torusChart k z).source ∩ univ) ∈ 𝓝 w := by
      rw [inter_univ, (torusChart k z).image_source_eq_target, ← hzw]
      exact (torusChart k z).open_target.mem_nhds ((torusChart k z).map_source hsrc)
    refine ((hf z).differentiableAt himg).congr_of_eventuallyEq ?_
    have h1 := ((cylinder k).symm.continuous.continuousAt (x := w)).eventually
      (eventually_torusChart (k := k) hsrc)
    have h2 := ((cylinder k).symm.continuous.continuousAt (x := w)).eventually
      ((FlatTorus.continuous_proj.continuousAt (x := z)).eventually
        ((torusChart k z).open_source.mem_nhds hsrc))
    filter_upwards [h1, h2] with u hu hu'
    rw [hF z _ hu', hu]
    simp [torusChart_proj, z]
  -- and bounded, the torus being compact
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have hs := hlift q
    have hd : DifferentiableAt ℂ (f (FlatTorus.lift q)) (torusChart k (FlatTorus.lift q) q) :=
      (hf _).differentiableAt (by
        rw [inter_univ, (torusChart k _).image_source_eq_target]
        exact (torusChart k _).open_target.mem_nhds ((torusChart k _).map_source hs))
    refine (hd.continuousAt.comp ((torusChart k _).continuousAt hs)).congr ?_
    filter_upwards [(torusChart k _).open_source.mem_nhds hs] with x hx
    exact (hF _ x hx).symm
  have hb : Bornology.IsBounded (range fun w => F (FlatTorus.proj ((cylinder k).symm w))) :=
    ((isCompact_range hcont).isBounded).subset (range_subset_iff.2 fun w => mem_range_self _)
  obtain ⟨c, hc⟩ := hG.exists_const_forall_eq_of_bounded hb
  refine ⟨c, funext fun q => ContinuousLinearMap.ext fun v => ?_⟩
  have e : F q = c := by
    simpa [FlatTorus.proj_lift] using hc (cylinder k (FlatTorus.lift q))
  show η q v = c * differential k q v
  rw [hfη _ q ⟨hlift q, mem_univ _⟩ v, ← differential_eq (hlift q) v, ← e]

/-- A singular one-cocycle kills the boundary of a triangle. -/
theorem mem_oneCocycles_of_mem_singularCocycles {X : Type} [TopologicalSpace X]
    (φ : singularCocyclesB ℤ X ℤ 1) : φ.1 ∈ oneCocycles X ℤ := by
  refine mem_oneCocycles.2 fun σ => ?_
  have h := congrFun (mem_singularCocycles.1 φ.2) σ
  rw [singularCoboundary_apply, Fin.sum_univ_three] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow, Pi.zero_apply] at h
  linarith

/-- A cocycle of the torus takes on a closed path with the lift `l` the value of the straight
side from `0` to the difference of the ends of `l`. -/
theorem cocycle_lift (φ : singularCocyclesB ℤ (FlatTorus 2) ℤ 1)
    {l : C(ℝ, EuclideanSpace ℝ (Fin 2))} {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ∀ i, ∃ m : ℤ, n i = m) (hl : l 1 = l 0 + n) :
    φ.1 (seg ((projMap 2).comp l) 0 1) = φ.1 (seg (projMap 2) (pt 0 0) n) := by
  have hφ := mem_oneCocycles_of_mem_singularCocycles φ
  -- the square between the straight path and the lift, with constant right side
  let G : C(ℝ × ℝ, FlatTorus 2) := (projMap 2).comp
    ⟨fun p => (1 - p.1) • (l 0 + p.2 • n) + p.1 • l p.2, by fun_prop⟩
  have e1 : seg G (0, 0) (0, 1) = seg (projMap 2) (l 0) (l 0 + n) := by
    refine ext_toMap fun s => ?_
    rw [seg, affineSimplex, toMap_ofMap, seg, affineSimplex, toMap_ofMap]
    change projMap 2 _ = projMap 2 _
    rw [affine_pair, affine_pair]
    congr 1
    simp [smul_add]
    module
  have e2 : seg G (1, 0) (1, 1) = seg ((projMap 2).comp l) 0 1 := by
    refine ext_toMap fun s => ?_
    rw [seg, affineSimplex, toMap_ofMap, seg, affineSimplex, toMap_ofMap]
    change projMap 2 _ = projMap 2 (l _)
    rw [affine_pair, affine_pair]
    congr 1
    simp
  have e3 : φ.1 (seg G (0, 1) (1, 1)) = 0 := by
    have hconst : seg G (0, 1) (1, 1) = seg G (0, 1) (0, 1) := by
      refine ext_toMap fun s => ?_
      rw [seg, affineSimplex, toMap_ofMap, seg, affineSimplex, toMap_ofMap]
      change projMap 2 _ = projMap 2 _
      rw [affine_pair, affine_pair]
      congr 1
      simp [hl]
      module
    rw [hconst]
    exact map_seg_self hφ G _
  have e4 : φ.1 (seg G (0, 0) (1, 0)) = 0 := by
    have hconst : seg G (0, 0) (1, 0) = seg G (0, 0) (0, 0) := by
      refine ext_toMap fun s => ?_
      rw [seg, affineSimplex, toMap_ofMap, seg, affineSimplex, toMap_ofMap]
      change projMap 2 _ = projMap 2 _
      rw [affine_pair, affine_pair]
      congr 1
      simp
      module
    rw [hconst]
    exact map_seg_self hφ G _
  have h1 := map_seg_add hφ G (0, 0) (0, 1) (1, 1)
  have h2 := map_seg_add hφ G (0, 0) (1, 0) (1, 1)
  -- and the straight path is a translate of the side from `0`
  have e5 : seg (projMap 2) n (l 0 + n) = seg (projMap 2) (pt 0 0) (l 0) := by
    refine ext_toMap fun s => ?_
    rw [seg, affineSimplex, toMap_ofMap, seg, affineSimplex, toMap_ofMap]
    change FlatTorus.proj _ = FlatTorus.proj _
    rw [affine_pair, affine_pair]
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    obtain ⟨m, hm⟩ := hn i
    refine ⟨-m, ?_⟩
    fin_cases i <;> simp [pt] at hm ⊢ <;> rw [hm] <;> ring
  have h3 := map_seg_add hφ (projMap 2) (pt 0 0) (l 0) (l 0 + n)
  have h4 := map_seg_add hφ (projMap 2) (pt 0 0) n (l 0 + n)
  rw [e5] at h4
  rw [← e2, ← e1] at *
  linarith

/-- A smooth closed curve of the torus has a smooth lift, whose ends differ by the values of the
winding classes on the class of the curve. -/
theorem exists_lift {γ : C(ℝ, FlatTorus 2)} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hper : γ 1 = γ 0) :
    ∃ l : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ l ∧ (∀ t, γ t = FlatTorus.proj (l t)) ∧
      ∀ i, l 1 i - l 0 i = ((![(Manifold.FlatTorus.windingValues
        (loopHomologyClass BordismB.flatTorus γ)).1, (Manifold.FlatTorus.windingValues
        (loopHomologyClass BordismB.flatTorus γ)).2] i : ℤ) : ℝ) := by
  obtain ⟨z, hz⟩ := FlatTorus.proj_surjective (γ 0)
  obtain ⟨l, ⟨-, hl⟩, -⟩ :=
    Manifold.FlatTorus.isCoveringMap_proj.existsUnique_continuousMap_lifts γ 0 z hz
  have hl' : ∀ t, γ t = FlatTorus.proj (l t) := fun t => (congrFun hl t).symm
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ l := by
    intro t
    set h := Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)
    have hs : γ t ∈ (h.localInverseAt (l t)).source :=
      hl' t ▸ h.apply_self_mem_localInverseAt_source
    refine ((((h.contMDiffOn_localInverseAt FlatTorus.proj_lift rfl (FlatTorus.exists_deck ∞)
      (l t)).contMDiffAt ((h.localInverseAt (l t)).open_source.mem_nhds hs))).comp t
        hγ.contMDiffAt).congr_of_eventuallyEq ?_
    have hev := h.localInverseAt_comp_eventuallyEq (x := l t) (y := l t) (φ := id) continuousAt_id
      rfl (Eventually.of_forall fun _ => rfl) (h.localInverseAt_apply_self (x := l t) ▸
        (h.localInverseAt (l t)).map_source h.apply_self_mem_localInverseAt_source)
    filter_upwards [l.continuous.continuousAt.eventually hev] with s hs'
    show l s = h.localInverseAt (l t) (γ s)
    rw [hl', hs']
    rfl
  refine ⟨l, contMDiff_iff_contDiff.1 hsmooth, hl', fun i => ?_⟩
  -- the class of the curve is that of the simplex of the lift
  have hn : ∀ j, ∃ m : ℤ, (l 1 - l 0) j = m := fun j => by
    obtain ⟨m, hm⟩ := FlatTorus.proj_eq_proj_iff.1 ((hl' 1).symm.trans (hper.trans (hl' 0))) j
    exact ⟨-m, by push_cast; simp only [PiLp.sub_apply]; linarith⟩
  set σ := seg ((projMap 2).comp l) 0 1
  have hσ : singularChainComplexB.ofSimplex ℤ 1 (γ.comp simplexParameter) =
      (singularChainLinearEquivFinsupp ℤ (FlatTorus 2) 1).symm (Finsupp.single σ 1) := by
    refine (LinearEquiv.eq_symm_apply _).2
      ((singularChainLinearEquivFinsupp_ofSimplex _ _ _).trans ?_)
    refine congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (congrArg _ (ContinuousMap.ext fun s => ?_))
    show γ (s.1 1) = FlatTorus.proj (l (affine ![(0 : ℝ), 1] s))
    rw [affine_pair, hl']
    simp
    rfl
  have hcyc : singularChainBoundary (FlatTorus 2) 1 (Finsupp.single σ 1) = 0 := by
    rw [singularChainBoundary_single_eq_sum_single, Fin.sum_univ_two]
    have e : (TopCat.toSSet.obj (TopCat.of (FlatTorus 2))).δ 0 σ =
        (TopCat.toSSet.obj (TopCat.of (FlatTorus 2))).δ 1 σ := by
      refine (δ_zero_seg _ _ _).trans (Eq.trans ?_ (δ_one_seg _ _ _).symm)
      refine ext_toMap fun s => ?_
      rw [point, affineSimplex, toMap_ofMap, point, affineSimplex, toMap_ofMap]
      change FlatTorus.proj (l _) = FlatTorus.proj (l _)
      simp [affine_apply, ← hl', hper]
    rw [e]
    simp
  have hval : ∀ φ : singularCocyclesB ℤ (FlatTorus 2) ℤ 1,
      singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (Submodule.Quotient.mk φ)
        (loopHomologyClass BordismB.flatTorus γ) = φ.1 (seg (projMap 2) (pt 0 0) (l 1 - l 0)) := by
    intro φ
    refine (congrArg (singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (Submodule.Quotient.mk φ))
      (congrArg (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1) hσ)).trans ?_
    rw [kronecker_mk_cycleClass_symm φ _ hcyc, Finsupp.linearCombination_single, one_smul]
    exact cocycle_lift φ hn (by abel)
  have h1 : ((Manifold.FlatTorus.windingValues (loopHomologyClass BordismB.flatTorus γ)).1 : ℝ) =
      (l 1 - l 0) 0 := by
    obtain ⟨m, hm⟩ := hn 0
    have e : (Manifold.FlatTorus.windingValues (loopHomologyClass BordismB.flatTorus γ)).1 = m := by
      refine (hval (windingCocycleOne ℤ)).trans ?_
      rw [Manifold.FlatTorus.windingCocycleOne_seg]
      simpa using TorusCup.windCochainOne_seg (pt 0 0 0, pt 0 0 1) ((l 1 - l 0) 0, (l 1 - l 0) 1)
        (by simp [pt, TorusCup.cover, TorusCup.base])
        (by obtain ⟨m', hm'⟩ := hn 1
            simp only [PiLp.sub_apply] at hm hm' ⊢
            simp [TorusCup.cover, TorusCup.base, hm, hm'])
        m (by simpa [pt] using hm)
    rw [e, hm]
  have h2 : ((Manifold.FlatTorus.windingValues (loopHomologyClass BordismB.flatTorus γ)).2 : ℝ) =
      (l 1 - l 0) 1 := by
    obtain ⟨m, hm⟩ := hn 1
    have e : (Manifold.FlatTorus.windingValues (loopHomologyClass BordismB.flatTorus γ)).2 = m := by
      refine (hval (windingCocycleTwo ℤ)).trans ?_
      rw [Manifold.FlatTorus.windingCocycleTwo_seg]
      simpa using TorusCup.windCochainTwo_seg (pt 0 0 0, pt 0 0 1) ((l 1 - l 0) 0, (l 1 - l 0) 1)
        (by simp [pt, TorusCup.cover, TorusCup.base])
        (by obtain ⟨m', hm'⟩ := hn 0
            simp only [PiLp.sub_apply] at hm hm' ⊢
            simp [TorusCup.cover, TorusCup.base, hm, hm'])
        m (by simpa [pt] using hm)
    rw [e, hm]
  fin_cases i
  · simpa using h1.symm
  · simpa using h2.symm

/-- **The periods of the torus**: every loop dual to `a` gives the form the same period. -/
theorem pathIntegral_dualLoop (k : ℤ) {a : singularCohomologyB ℤ BordismB.flatTorus.carrier ℤ 1}
    {γ : ℝ → BordismB.flatTorus.carrier} (h : IsDualLoop BordismB.flatTorus a γ) (c : ℂ) :
    pathIntegral (c • differential k : CovectorField (FlatTorus 2)) γ =
      c * ((periodTwo ℤ a : ℂ) * ((period : ℂ) + 2 * π * Complex.I * k) -
        (periodOne ℤ a : ℂ) * (2 * π * Complex.I)) := by
  obtain ⟨hs, hper, hγ, hd⟩ := h
  obtain ⟨l, hl, hlift, hends⟩ := exists_lift (γ := ⟨γ, hγ⟩) hs
    (show γ 1 = γ 0 by simpa using hper 0)
  have hcls : loopHomologyClass BordismB.flatTorus ⟨γ, hγ⟩ = Manifold.FlatTorus.dualMap a :=
    hd.eq (BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap _)
  have hv : Manifold.FlatTorus.windingValues (loopHomologyClass BordismB.flatTorus ⟨γ, hγ⟩) =
      (periodTwo ℤ a, -periodOne ℤ a) :=
    (congrArg Manifold.FlatTorus.windingValues hcls).trans (Prod.ext
      (Manifold.FlatTorus.kronecker_windingClassOne_dualMap a)
      (Manifold.FlatTorus.kronecker_windingClassTwo_dualMap a))
  have h0 : l 1 0 - l 0 0 = ((periodTwo ℤ a : ℤ) : ℝ) :=
    (hends 0).trans (congrArg (fun p : ℤ × ℤ => (p.1 : ℝ)) hv)
  have h1 : l 1 1 - l 0 1 = ((-periodOne ℤ a : ℤ) : ℝ) :=
    (hends 1).trans (congrArg (fun p : ℤ × ℤ => (p.2 : ℝ)) hv)
  have hint : pathIntegral (c • differential k : CovectorField (FlatTorus 2)) γ =
      c * pathIntegral (differential k) γ := intervalIntegral.integral_const_mul _ _
  have hγl : (γ : ℝ → FlatTorus 2) = FlatTorus.proj ∘ l := funext hlift
  rw [hint]
  refine congrArg (c * ·) (((congrArg (pathIntegral (differential k)) hγl).trans
    (pathIntegral_differential hl)).trans ?_)
  rw [cylinder_apply, cylinder_apply, show l 1 0 = l 0 0 + (periodTwo ℤ a : ℤ) by linarith,
    show l 1 1 = l 0 1 + ((-periodOne ℤ a : ℤ) : ℝ) by linarith, potential_add_intCast,
    twist_add_intCast]
  push_cast
  ring

end FarTopology.PlumbedTorus

end
