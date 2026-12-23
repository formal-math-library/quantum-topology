/-
The families of image and direct edges as pull-backs read in straightened coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.EdgeFamily

/-!
# Edge families and pull-backs in coordinates

In straightened coordinates at a seam the family of image edges at a width is the family of image
forms at the logarithm of the width, and the direct edge is the pull-back of the angular form by
the difference of the immersion, both read in the coordinates of the two points.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.imageFamily_eq_familyPullback`
* `QuantisationTheory.BVBFV.ClusterLimit.directFamily_eq_angularPullback`
-/

open Set Filter AngularForm
open scoped Manifold ContDiff Topology
open BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation
open FieldTheoryResults.BVBFV (angularPullback mapDifference)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {W : Set P.M}
  (h : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (z₀ : P.M)
  {ψ : Coord (n + 2) → Coord (n + 2)} {U : Set (Coord (n + 2))} (hU : IsOpen U)
  (hψ : ContDiffOn ℝ ∞ ψ U) (hinj : ∀ x ∈ U, Function.Injective (fderiv ℝ ψ x))
  (hψt : MapsTo ψ U (interior (extChartAt (𝓡∂ (n + 2)) z₀).target))
  (hψW : MapsTo ((extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) U W) {ℓ : Coord (n + 2) →L[ℝ] ℝ}
  (hℓ : ∀ x ∈ U, t ((extChartAt (𝓡∂ (n + 2)) z₀).symm (ψ x)) = ℓ x)
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {pu pv : Z →L[ℝ] Coord (n + 2)}

include h heW hU hψ hinj hψt hψW hℓ

/-- **The image family is the family of image forms** at the logarithm of the width. -/
theorem imageFamily_eq_familyPullback (hs : ∀ x, A.s x = 0) {τ : ℝ} (hτ : 0 < τ) {w : Z}
    (hu : pu w ∈ U) (hv : pv w ∈ U) (u : Fin (n + 1) → Z × ℝ) :
    imageFamily (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ)
        (fderiv ℝ (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ)) ℓ ν
        (fieldAngular A.g U (straightSign A z₀ ψ)
          (seamDeriv (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ)) pu pv τ w u =
      Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((z₀, z₀), (0 : ℝ))
        (familyPullback es t ν A.angular) ((ψ (pu w), ψ (pv w)), Real.log τ)
        (fun i => ((fderiv ℝ ψ (pu w) (pu (u i).1), fderiv ℝ ψ (pv w) (pv (u i).1)),
          (u i).2 / τ)) := by
  have key := scaledEdge_eq_familyPullback h heW z₀ hU hψ hinj hψt hψW hℓ hs one_pos hτ
    (map_zero ℓ) (ya := pu w) (yb := pv w) (by simpa using hu) (by simpa using hv)
    (fun i => (0, pu (u i).1, pv (u i).1, (u i).2)) fun _ => map_zero ℓ
  simp only [zero_add, one_smul, one_mul] at key
  exact key

/-- **The direct family is the angular form pulled back** by the difference of the immersion. -/
theorem directFamily_eq_angularPullback (hs : ∀ x, A.s x = 0) (τ : ℝ) {w : Z} (hu : pu w ∈ U)
    (hv : pv w ∈ U)
    (hne : A.proj ((extChartAt (𝓡∂ (n + 2)) z₀).symm (ψ (pv w)))
      (A.e ((extChartAt (𝓡∂ (n + 2)) z₀).symm (ψ (pu w))) -
        A.e ((extChartAt (𝓡∂ (n + 2)) z₀).symm (ψ (pv w)))) ≠ 0)
    (u : Fin (n + 1) → Z × ℝ) :
    directFamily (seamMap (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ)
        (seamDeriv (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ)
        (fieldAngular A.g U (straightSign A z₀ ψ)
          (seamDeriv (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ)) pu pv τ w u =
      Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (z₀, z₀)
        (angularPullback A A.e A.e) (ψ (pu w), ψ (pv w))
        (fun i => (fderiv ℝ ψ (pu w) (pu (u i).1), fderiv ℝ ψ (pv w) (pv (u i).1))) := by
  set I := 𝓡∂ (n + 2)
  set φ := extChartAt I z₀
  set II := I.prod I
  set IF := I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  set G := es ∘ φ.symm ∘ ψ
  set a := pu w
  set b := pv w
  have hF := isSeamChart_straightened h heW z₀ hU hψ hinj hψt hψW hℓ
  have hab : a ≠ b := fun h0 => hne (by
    rw [show φ.symm (ψ (pu w)) = φ.symm (ψ (pv w)) from congrArg (φ.symm ∘ ψ) h0, sub_self,
      map_zero])
  have hval : ∀ x ∈ U, A.e (φ.symm (ψ x)) = seamMap G ν ℓ x := fun x hx => by
    rw [heW (φ.symm (ψ x)) (hψW hx)]
    show es (φ.symm (ψ x)) + t (φ.symm (ψ x)) • ν = es (φ.symm (ψ x)) + ℓ x • ν
    rw [hℓ x hx]
  have hE : ∀ x ∈ U, HasFDerivAt (seamMap G ν ℓ) (seamDeriv G ν ℓ x) x := fun x hx =>
    (((hF.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.add
      (ℓ.hasFDerivAt.smul_const ν))
  have hψd : ∀ x ∈ U, HasFDerivAt ψ (fderiv ℝ ψ x) x := fun x hx =>
    ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  let g : Coord (n + 2) × Coord (n + 2) → Coord (n + 2) × Coord N := fun q =>
    (ψ q.2, seamMap G ν ℓ q.1 - seamMap G ν ℓ q.2)
  let Ψ : Coord (n + 2) × Coord (n + 2) → Coord (n + 2) × Coord (n + 2) := Prod.map ψ ψ
  set F := extChartAt IF (z₀, (0 : EuclideanSpace ℝ (Fin N))) ∘ mapDifference A.e A.e ∘
    (extChartAt II (z₀, z₀)).symm
  have hev : F ∘ Ψ =ᶠ[𝓝 (a, b)] g := by
    filter_upwards [prod_mem_nhds (hU.mem_nhds hu) (hU.mem_nhds hv)] with q hq
    simp only [F, Ψ, Function.comp_apply, II, IF, extChartAt_prod, PartialEquiv.prod_coe,
      PartialEquiv.prod_coe_symm, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      mapDifference, g, Prod.map_fst, Prod.map_snd, id_eq]
    exact Prod.ext (φ.right_inv (interior_subset (hψt hq.2)))
      (congrArg₂ (· - ·) (hval _ hq.1) (hval _ hq.2))
  have hg : HasFDerivAt g _ (a, b) :=
    ((hψd b hv).comp (f := Prod.snd) (a, b) hasFDerivAt_snd).prodMk
      (((hE a hu).comp (f := Prod.fst) (a, b) hasFDerivAt_fst).sub
        ((hE b hv).comp (f := Prod.snd) (a, b) hasFDerivAt_snd))
  have hΨ : HasFDerivAt Ψ ((fderiv ℝ ψ a).prodMap (fderiv ℝ ψ b)) (a, b) :=
    ((hψd a hu).comp (f := Prod.fst) (a, b) hasFDerivAt_fst).prodMk
      ((hψd b hv).comp (f := Prod.snd) (a, b) hasFDerivAt_snd)
  have htar : Ψ (a, b) ∈ (extChartAt II (z₀, z₀)).target := by
    simp only [Ψ, II, extChartAt_prod, PartialEquiv.prod_target, mem_prod]
    exact ⟨interior_subset (hψt hu), interior_subset (hψt hv)⟩
  have hfz : mapDifference A.e A.e ((extChartAt II (z₀, z₀)).symm (Ψ (a, b))) ∈
      (extChartAt IF (z₀, (0 : EuclideanSpace ℝ (Fin N)))).source := by
    simp only [Ψ, II, IF, extChartAt_prod, PartialEquiv.prod_source, PartialEquiv.prod_coe_symm,
      mapDifference, mem_prod]
    exact ⟨φ.map_target (interior_subset (hψt hv)), by simp [chartAt_self_eq]⟩
  have hopen : interior φ.target ×ˢ interior φ.target ∈ 𝓝 (Ψ (a, b)) :=
    (isOpen_interior.prod isOpen_interior).mem_nhds ⟨hψt hu, hψt hv⟩
  have hrange : range II ∈ 𝓝 (Ψ (a, b)) := by
    refine mem_of_superset hopen ?_
    simp only [II, ModelWithCorners.range_prod]
    exact prod_mono (interior_subset.trans (extChartAt_target_subset_range z₀))
      (interior_subset.trans (extChartAt_target_subset_range z₀))
  have hFd : DifferentiableAt ℝ F (Ψ (a, b)) := by
    refine (((contMDiff_iff.1 (FieldTheoryResults.BVBFV.contMDiff_mapDifference A.contMDiff_e
      A.contMDiff_e)).2 (z₀, z₀) (z₀, (0 : EuclideanSpace ℝ (Fin N)))).contDiffAt
        ?_).differentiableAt (by simp)
    refine mem_of_superset hopen fun q hq => ⟨?_, ?_⟩
    · simp only [extChartAt_prod, PartialEquiv.prod_target, mem_prod]
      exact ⟨interior_subset hq.1, interior_subset hq.2⟩
    · simp only [mem_preimage, extChartAt_prod, PartialEquiv.prod_source,
        PartialEquiv.prod_coe_symm, mapDifference, mem_prod]
      exact ⟨φ.map_target (interior_subset hq.2), by simp [chartAt_self_eq]⟩
  have hFval : F (Ψ (a, b)) = g (a, b) := hev.eq_of_nhds
  have hder : ∀ x, fderiv ℝ F (Ψ (a, b)) ((fderiv ℝ ψ a).prodMap (fderiv ℝ ψ b) x) =
      fderiv ℝ g (a, b) x := fun x =>
    DFunLike.congr_fun (((hFd.hasFDerivAt.comp _ hΨ).fderiv).symm.trans hev.fderiv_eq) x
  have hne' : rangeProj (seamDeriv G ν ℓ b) (g (a, b)).2 ≠ 0 := by
    rw [rangeProj_straightened h heW z₀ hU hψ hinj hψt hψW hℓ hv,
      A.rangeProj_derivIn (interior_subset (hψt hv))]
    show A.proj _ (seamMap G ν ℓ a - seamMap G ν ℓ b) ≠ 0
    rwa [← hval a hu, ← hval b hv]
  show _ = Manifold.formInChartB II _ _ (Ψ (a, b)) _
  rw [angularPullback, formInChartB_pullback_apply_eq (I := II) (I' := IF)
    (y₀ := (z₀, (0 : EuclideanSpace ℝ (Fin N)))) htar hfz
    ((FieldTheoryResults.BVBFV.contMDiff_mapDifference A.contMDiff_e A.contMDiff_e
      _).mdifferentiableAt (by simp)) A.angular, fderivWithin_of_mem_nhds hrange]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  refine Eq.trans ?_ (congrArg₂ (fun p q => Manifold.formInChartB IF
    (z₀, (0 : EuclideanSpace ℝ (Fin N))) A.angular p q) hFval
      (funext fun i => hder (pu (u i).1, pv (u i).1))).symm
  refine Eq.trans ?_ ((DFunLike.congr_fun (formInChart_angular_straightened h heW z₀ hU hψ hinj
    hψt hψW hℓ hs 0 hv hne') fun i => (pv (u i).1,
      (fderiv ℝ g (a, b) (pu (u i).1, pv (u i).1)).2)).symm.trans ?_)
  · rw [directFamily, if_neg hab, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      scaledDirect_apply, hg.fderiv]
    simp [g, a, b]
    rfl
  · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg₂ (fun p q => Manifold.formInChartB IF _ A.angular p q) rfl
      (funext fun i => Prod.ext ?_ rfl)
    rw [hg.fderiv]
    rfl

end QuantisationTheory.BVBFV.ClusterLimit

end
