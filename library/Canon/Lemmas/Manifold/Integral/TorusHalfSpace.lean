/-
Integration on the flat torus charted over the half-space.
-/
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.TorusFrameHalfSpace
import Canon.Manifold.Integral

/-!
# Integration on the flat torus charted over the half-space

Closed three-manifolds are charted over the half-space, and the flat torus in that form is
`Manifold.OverHalfSpace m (Manifold.FlatTorus m)`: the same space, each chart being followed by
a diffeomorphism onto the open half-space.  The identity map `Φ` is a diffeomorphism from the
flat torus.  This file computes integrals on it.

## Main results

* `Manifold.chartSum_overHalfSpace_flatTorus`: a sum of chart integrals of a form of top degree
  is the Lebesgue integral over the unit cube of its coefficient on the images of the standard
  basis under the differential of `Φ`.
* `Manifold.continuousInCharts_overHalfSpace_flatTorus`: a form is continuous in charts as soon
  as its pull-back to `ℝᵐ` is continuous.
* `Manifold.integral_overHalfSpace_flatTorus`: the integral of a form is the integral over the
  flat torus of its pull-back along `Φ`.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Integration on the flat torus charted over the half-space.**  For a form `α` of top degree
on the torus `ℝᵐ / ℤᵐ` charted over the half-space, which is continuous in charts, the sum of
the chart integrals of `α` over any partition of unity subordinate to the charts is the Lebesgue
integral over the unit cube `[0, 1)ᵐ` of the coefficient of `α` on the images of the standard
basis under the differential of the identity map from the flat torus. -/
theorem chartSum_overHalfSpace_flatTorus (m : ℕ) [NeZero m]
    {α : (x : OverHalfSpace m (FlatTorus m)) → TangentSpace (𝓡∂ m) x [⋀^Fin m]→L[ℝ] F}
    (hα : ContinuousInCharts (𝓡∂ m) α)
    (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)))
    {ι : Type*} (ρ : PartitionOfUnity ι (OverHalfSpace m (FlatTorus m)))
    (c : ι → OverHalfSpace m (FlatTorus m))
    (hρ : ρ.IsSubordinate fun i => (extChartAt (𝓡∂ m) (c i)).source) :
    chartSum (𝓡∂ m) (OverHalfSpace.orientation m (FlatTorus.orientation m)) α
        finrank_euclideanSpace_fin.symm b' b'.addHaar (fun i => ⇑(ρ i)) c =
      ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        α (OverHalfSpace.diffeomorph m (FlatTorus m) ∞ (FlatTorus.proj z))
          (fun i => mfderiv (𝓡 m) (𝓡∂ m) (OverHalfSpace.diffeomorph m (FlatTorus m) ∞)
            (FlatTorus.proj z) (EuclideanSpace.single i (1 : ℝ))) := by
  have hm : m = finrank ℝ (EuclideanSpace ℝ (Fin m)) := finrank_euclideanSpace_fin.symm
  set Φ := OverHalfSpace.diffeomorph m (FlatTorus m) ∞ with hΦ
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex (finCongr hm) with hb
  have hvol : b.addHaar = volume := by
    rw [hb, Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin m) ℝ).addHaar_eq_volume
  have hor : (Orientation.euclidean m).toFun 0 = b.orientation := by
    rw [hb, Basis.orientation_reindex]
    rfl
  have hΦd : ∀ q : FlatTorus m, MDifferentiableAt (𝓡 m) (𝓡∂ m) Φ q := fun q =>
    Φ.mdifferentiable (by simp) q
  have hpd : ∀ z : EuclideanSpace ℝ (Fin m),
      MDifferentiableAt (𝓡 m) (𝓡 m) (FlatTorus.proj : EuclideanSpace ℝ (Fin m) → FlatTorus m) z :=
    fun z => (FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero
  rw [chartSum_basis (𝓡∂ m) _ α hm b b']
  rw [chartSum_eq_setIntegral_of_parametrization (𝓡∂ m)
    (OverHalfSpace.orientation m (FlatTorus.orientation m))
    hα isClosed_closure.isCompact hm b ρ c hρ
    (g := Φ ∘ FlatTorus.proj) (measurableSet_unitCube m)
    (fun z _ => (hΦd _).comp z (hpd z))
    (Φ.injective.comp_injOn (FlatTorus.injOn_proj_unitCube m))
    (fun x => by
      refine measure_mono_null ?_ (measure_empty (μ := b.addHaar))
      rintro y ⟨-, hy'⟩
      refine hy' ⟨FlatTorus.lift (Φ.symm ((extChartAt (𝓡∂ m) x).symm y)),
        FlatTorus.lift_mem_unitCube _, ?_⟩
      show Φ (FlatTorus.proj (FlatTorus.lift (Φ.symm ((extChartAt (𝓡∂ m) x).symm y)))) = _
      rw [FlatTorus.proj_lift, Φ.apply_symm_apply])]
  rw [hvol]
  refine setIntegral_congr_fun (measurableSet_unitCube m) fun z _ => ?_
  have hcomp : mfderiv (𝓡 m) (𝓡∂ m) (Φ ∘ FlatTorus.proj) z =
      mfderiv (𝓡 m) (𝓡∂ m) Φ (FlatTorus.proj z) := by
    rw [mfderiv_comp z (hΦd _) (hpd z), FlatTorus.mfderiv_proj]
    rfl
  have hv : (fun i => b (Fin.cast hm i)) = fun i : Fin m => EuclideanSpace.single i (1 : ℝ) := by
    funext i
    rw [hb, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have hs : frameSign ((OverHalfSpace.orientation m (FlatTorus.orientation m)).toFun
      (Φ (FlatTorus.proj z)))
      (fun i => mfderiv (𝓡 m) (𝓡∂ m) Φ (FlatTorus.proj z) (b i)) = 1 := by
    obtain ⟨A, hA, hAo⟩ := (ModelChange.preserves_equiv (contMDiffOn_expChart m 1)
      (contMDiffOn_expChart_symm m 1) (FlatTorus.orientation m)) (FlatTorus.proj z)
    have h1 : (fun i => mfderiv (𝓡 m) (𝓡∂ m) Φ (FlatTorus.proj z) (b i)) = ⇑A ∘ ⇑b := by
      funext i
      exact (hA (b i)).symm
    have h2 : frameSign ((FlatTorus.orientation m).toFun (FlatTorus.proj z)) ⇑b = 1 :=
      frameSign_basis_of_eq hor.symm
    rw [h1]
    refine Eq.trans ?_ ((frameSign_map A _ ⇑b).trans h2)
    exact congrArg (fun o => frameSign o (⇑A ∘ ⇑b)) hAo.symm
  show frameSign _ (fun i => mfderiv (𝓡 m) (𝓡∂ m) (Φ ∘ FlatTorus.proj) z (b i)) •
    α (Φ (FlatTorus.proj z)) (fun i => mfderiv (𝓡 m) (𝓡∂ m) (Φ ∘ FlatTorus.proj) z
      (b (Fin.cast hm i))) = _
  rw [hcomp]
  exact ((congrArg (fun t : ℝ => t • α (Φ (FlatTorus.proj z)) (fun i =>
    mfderiv (𝓡 m) (𝓡∂ m) Φ (FlatTorus.proj z) (b (Fin.cast hm i)))) hs).trans
      (one_smul ℝ _)).trans (congrArg (fun v : Fin m → EuclideanSpace ℝ (Fin m) =>
        α (Φ (FlatTorus.proj z)) fun i => mfderiv (𝓡 m) (𝓡∂ m) Φ (FlatTorus.proj z) (v i)) hv)

/-- A form of top degree on the flat torus charted over the half-space is continuous in charts
as soon as the pull-back to `ℝᵐ` of its pull-back to the flat torus is continuous. -/
theorem continuousInCharts_overHalfSpace_flatTorus (m : ℕ) [NeZero m]
    {α : (x : OverHalfSpace m (FlatTorus m)) → TangentSpace (𝓡∂ m) x [⋀^Fin m]→L[ℝ] F}
    (hc : Continuous (FlatTorus.pullback
      (pullback (𝓡 m) (𝓡∂ m) (OverHalfSpace.diffeomorph m (FlatTorus m) ∞) α))) :
    ContinuousInCharts (𝓡∂ m) α := by
  set Φ := OverHalfSpace.diffeomorph m (FlatTorus m) ∞ with hΦ
  have he := FlatTorus.isLocalFrameOn_halfSpaceFrame m
  refine continuousInCharts_of_frame (𝓡∂ m) (fun x => he.toBasisAt (mem_univ x))
    (fun i => ?_) ?_
  · have h1 : Continuous fun x : OverHalfSpace m (FlatTorus m) =>
        (⟨x, FlatTorus.halfSpaceFrame m i x⟩ :
          TangentBundle (𝓡∂ m) (OverHalfSpace m (FlatTorus m))) :=
      continuousOn_univ.1 (he.contMDiffOn i).continuousOn
    refine h1.congr fun x => ?_
    rw [IsLocalFrameOn.toBasisAt_coe]
  · have h2 : (fun x : OverHalfSpace m (FlatTorus m) => α x (he.toBasisAt (mem_univ x))) ∘ Φ ∘
        FlatTorus.proj = fun z => FlatTorus.pullback (pullback (𝓡 m) (𝓡∂ m) Φ α) z
          (fun i => EuclideanSpace.single i (1 : ℝ)) := by
      funext z
      show α (Φ (FlatTorus.proj z)) (he.toBasisAt (mem_univ (Φ (FlatTorus.proj z)))) = _
      have h3 : ⇑(he.toBasisAt (mem_univ (Φ (FlatTorus.proj z)))) = fun i =>
          mfderiv (𝓡 m) (𝓡∂ m) Φ (FlatTorus.proj z) (EuclideanSpace.single i (1 : ℝ)) := by
        funext i
        rw [IsLocalFrameOn.toBasisAt_coe]
        exact pushFrame_apply Φ FlatTorus.torusFrame i (FlatTorus.proj z)
      rw [h3]
      rfl
    have h4 : Continuous ((fun x : OverHalfSpace m (FlatTorus m) =>
        α x (he.toBasisAt (mem_univ x))) ∘ Φ ∘ FlatTorus.proj) := by
      rw [h2]
      exact (continuous_eval_const _).comp hc
    exact Φ.toHomeomorph.isQuotientMap.continuous_iff.2
      (FlatTorus.isQuotientMap_proj.continuous_iff.2 h4)

/-- **Integration on the flat torus charted over the half-space.**  The integral of a form of
top degree over the torus `ℝᵐ / ℤᵐ` charted over the half-space, with the orientation that
corresponds to the standard one, is the integral over the flat torus of its pull-back along the
identity map, when the pull-back to `ℝᵐ` of the latter is continuous. -/
theorem integral_overHalfSpace_flatTorus (m : ℕ) [NeZero m]
    {α : (x : OverHalfSpace m (FlatTorus m)) → TangentSpace (𝓡∂ m) x [⋀^Fin m]→L[ℝ] F}
    (hc : Continuous (FlatTorus.pullback
      (pullback (𝓡 m) (𝓡∂ m) (OverHalfSpace.diffeomorph m (FlatTorus m) ∞) α))) :
    integral (𝓡∂ m) (OverHalfSpace.orientation m (FlatTorus.orientation m)) α =
      integral (𝓡 m) (FlatTorus.orientation m)
        (pullback (𝓡 m) (𝓡∂ m) (OverHalfSpace.diffeomorph m (FlatTorus m) ∞) α) := by
  have h1 : integral (𝓡∂ m) (OverHalfSpace.orientation m (FlatTorus.orientation m)) α =
      ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        α (OverHalfSpace.diffeomorph m (FlatTorus m) ∞ (FlatTorus.proj z))
          (fun i => mfderiv (𝓡 m) (𝓡∂ m) (OverHalfSpace.diffeomorph m (FlatTorus m) ∞)
            (FlatTorus.proj z) (EuclideanSpace.single i (1 : ℝ))) := by
    unfold integral
    rw [dif_pos finrank_euclideanSpace_fin.symm]
    exact chartSum_overHalfSpace_flatTorus m (continuousInCharts_overHalfSpace_flatTorus m hc)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin m)))
      (chartPartition (𝓡∂ m) (OverHalfSpace m (FlatTorus m))).1.toPartitionOfUnity id
      (chartPartition_isSubordinate (𝓡∂ m))
  have h2 : integral (𝓡 m) (FlatTorus.orientation m)
      (pullback (𝓡 m) (𝓡∂ m) (OverHalfSpace.diffeomorph m (FlatTorus m) ∞) α) =
      ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        FlatTorus.pullback
          (pullback (𝓡 m) (𝓡∂ m) (OverHalfSpace.diffeomorph m (FlatTorus m) ∞) α) z
          (fun i => EuclideanSpace.single i (1 : ℝ)) := by
    unfold integral
    rw [dif_pos finrank_euclideanSpace_fin.symm]
    exact chartSum_flatTorus m hc (Module.finBasis ℝ (EuclideanSpace ℝ (Fin m)))
      (chartPartition (𝓡 m) (FlatTorus m)).1.toPartitionOfUnity id
      (chartPartition_isSubordinate (𝓡 m))
  rw [h1, h2]
  rfl

end Manifold
