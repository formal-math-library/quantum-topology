/-
The four-chain of a brane near its boundary lies in thin cones round the rays.
-/
import Canon.Lemmas.Manifold.BoundaryQuotient
import Canon.Lemmas.Manifold.CovectorInChart
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.SkeinCount.SingularBrane.ThinCones
import Canon.Lemmas.SkeinCount.SingularBrane.TubeDerivative

/-!
# The chain of a brane in thin cones

The four-chain of a brane starts at the Lagrangian along the rays of a vector field `ξ`.  So near
its boundary it lies in every open cone of covectors that contains the duals of `ξ` and `-ξ`.

## Main results

* `SkeinsOnBranes.CotangentTube.eventually_mem_cone`: maps that leave the Lagrangian along a
  covector.
* `SkeinsOnBranes.BraneFamily.eventually_mem_cone`: the four-chain of a brane.
-/

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X} (T : CotangentTube σ IM i)

/-- The form pairs the vectors tangent to the Lagrangian with the derivative of a cotangent
neighbourhood as the covectors do. -/
theorem CotangentTube.pairing_mfderiv (hi : σ.IsLagrangianEmbedding IM i) (m : M) (w u : F)
    (β : F →L[ℝ] ℝ) : σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m w,
      mfderiv (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) T.toFun ⟨m, 0⟩ (u, β)] = β w :=
  pairing_mfderiv_of_dual hi ((T.isLocalDiffeomorphOn ⟨_, T.zero_mem_domain m⟩).mdifferentiableAt
    (by simp)) T.apply_zero (T.pairing m) w u β

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
  [IsManifold (𝓡∂ n) ∞ W]

/-- **A chain near its boundary lies in thin cones**: a map of a manifold with boundary that sends
the boundary to the Lagrangian, and leaves it along the covector `β`, has its values in a given cone
round `β`, near a boundary point. -/
theorem CotangentTube.eventually_mem_cone (hi : σ.IsLagrangianEmbedding IM i) {f : W → X} {p : W}
    {m : M} (hp : (𝓡∂ n).IsBoundaryPoint p) (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, E) ∞ f)
    (hfp : f p = i m) (hb : ∀ w, (𝓡∂ n).IsBoundaryPoint w → f w ∈ range i)
    {β : F →L[ℝ] ℝ} (hβ : ∀ w : F, σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m w,
      mfderiv (𝓡∂ n) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ))] = β w)
    {V : Set (CotangentBundle IM M)} (hV : IsOpen V) (hV' : IsCone V) (hβV : ⟨m, β⟩ ∈ V) :
    ∀ᶠ w in 𝓝 p, ¬(𝓡∂ n).IsBoundaryPoint w → ∃ q ∈ T.domain ∩ V, T.toFun q = f w := by
  let J := IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)
  let z : CotangentBundle IM M := ⟨m, 0⟩
  have hT : IsLocalDiffeomorphAt J 𝓘(ℝ, E) ∞ T.toFun z :=
    T.isLocalDiffeomorphOn ⟨_, T.zero_mem_domain m⟩
  let P (w : W) : CotangentBundle IM M := hT.localInverse (f w)
  have hfz : f p = T.toFun z := hfp.trans (T.apply_zero m).symm
  have hPp : P p = z := (congrArg _ hfz).trans (hT.localInverse_left_inv hT.localInverse_mem_target)
  have hP : ∀ᶠ w in 𝓝 p, ContMDiffAt (𝓡∂ n) J ∞ P w ∧ T.toFun (P w) = f w := by
    filter_upwards [hf.continuous.continuousAt.eventually (hT.localInverse.open_source.mem_nhds
      (hfz ▸ hT.localInverse_mem_source))] with w hw
    exact ⟨(hT.localInverse_contMDiffOn.contMDiffAt
      (hT.localInverse.open_source.mem_nhds hw)).comp w (hf w), hT.localInverse_right_inv hw⟩
  have hPc : Tendsto P (𝓝 p) (𝓝 z) := hPp ▸ hP.self_of_nhds.1.continuousAt
  have hPd : ∀ᶠ w in 𝓝 p, P w ∈ T.domain ∧ (P w).1 ∈ (chartAt HM m).source :=
    (hPc.eventually (T.isOpen_domain.mem_nhds (T.zero_mem_domain m))).and
      (((FiberBundle.continuous_proj _ _).continuousAt.tendsto.comp hPc).eventually
        (chart_source_mem_nhds HM m))
  -- the fibre coordinate
  let h (w : W) : F →L[ℝ] ℝ := covectorInChart IM m (P w)
  have hh : ∀ᶠ w in 𝓝 p, ContMDiffAt (𝓡∂ n) 𝓘(ℝ, F →L[ℝ] ℝ) ∞ h w := by
    filter_upwards [hP, hPd] with w hw hw'
    exact (contMDiffAt_covectorInChart hw'.2).comp w hw.1
  have h0 : ∀ᶠ w in 𝓝 p, (𝓡∂ n).IsBoundaryPoint w → h w = 0 := by
    filter_upwards [hP, hPd] with w hw hw' hwb
    obtain ⟨m', hm'⟩ := hb w hwb
    have h1 : P w = ⟨m', 0⟩ := T.injOn hw'.1 (T.zero_mem_domain m')
      (hw.2.trans (hm'.symm.trans (T.apply_zero m').symm))
    have h2 := hw'.2
    simp only [h, h1] at h2 ⊢
    have h3 := covectorInChart_smul h2 (0 : TangentSpace IM m' →L[ℝ] ℝ) 0
    rwa [smul_zero, zero_smul] at h3
  have hd : mfderiv (𝓡∂ n) 𝓘(ℝ, F →L[ℝ] ℝ) h p (EuclideanSpace.single 0 (1 : ℝ)) = β := by
    let dP : EuclideanSpace ℝ (Fin n) →L[ℝ] F × (F →L[ℝ] ℝ) := mfderiv (𝓡∂ n) J P p
    have h1 : HasMFDerivAt (𝓡∂ n) J P p dP :=
      (hP.self_of_nhds.1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt J 𝓘(ℝ, F →L[ℝ] ℝ) (covectorInChart IM m) (P p)
        (ContinuousLinearMap.snd ℝ F (F →L[ℝ] ℝ)) := by
      rw [hPp]
      exact hasMFDerivAt_covectorInChart m 0
    let D : F × (F →L[ℝ] ℝ) →L[ℝ] E := mfderiv J 𝓘(ℝ, E) T.toFun z
    have h3 : HasMFDerivAt J 𝓘(ℝ, E) T.toFun (P p) D := by
      rw [hPp]
      exact (hT.mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : mfderiv (𝓡∂ n) 𝓘(ℝ, E) f p = D.comp dP :=
      ((h3.comp p h1).congr_of_eventuallyEq (hP.mono fun w hw => hw.2.symm)).mfderiv
    refine (DFunLike.congr_fun (h2.comp p h1).mfderiv _).trans (ContinuousLinearMap.ext fun w => ?_)
    refine Eq.trans ?_ (hβ w)
    rw [h4]
    exact (T.pairing_mfderiv hi m w (dP (EuclideanSpace.single 0 1)).1 _).symm
  have hlim := tendsto_inv_smul_boundary hp hh h0
  rw [hd] at hlim
  let t (w : W) : ℝ := extChartAt (𝓡∂ n) p w 0
  let q (w : W) : CotangentBundle IM M := ⟨(P w).1, (t w)⁻¹ • (P w).2⟩
  let N : Set W := {w | ¬(𝓡∂ n).IsBoundaryPoint w}
  have hq : Tendsto q (𝓝[N] p) (𝓝 ⟨m, β⟩) := by
    let c := chartAt (ModelProd HM (F →L[ℝ] ℝ)) z
    have hc (x : M) (v : TangentSpace IM x →L[ℝ] ℝ) : c ⟨x, v⟩ =
      (chartAt HM m x, covectorInChart IM m (⟨x, v⟩ : CotangentBundle IM M)) := rfl
    have hcs {r : CotangentBundle IM M} (hr : r.1 ∈ (chartAt HM m).source) : r ∈ c.source :=
      (ComplementaryLemmas.mem_chartAt_cotangentBundle_source IM).2 hr
    have hcβ : c ⟨m, β⟩ = (chartAt HM m m, β) :=
      (hc m β).trans (congrArg (Prod.mk _) (ComplementaryLemmas.covectorInChart_self m β))
    have h1 : Tendsto (fun w => c (q w)) (𝓝[N] p) (𝓝 (c ⟨m, β⟩)) := by
      refine Tendsto.mono_right ?_ (congrArg 𝓝 hcβ).ge
      refine (((((chartAt HM m).continuousAt (mem_chart_source HM m)).tendsto.comp
        ((FiberBundle.continuous_proj _ _).continuousAt.tendsto.comp hPc)).mono_left
          nhdsWithin_le_nhds).prodMk_nhds hlim).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hPd] with w hw
      exact congrArg (Prod.mk _) (covectorInChart_smul hw.2 _ _).symm
    have hmβ : ⟨m, β⟩ ∈ c.source := hcs (r := ⟨m, β⟩) (mem_chart_source HM m)
    have h2 := (c.continuousAt_symm (c.map_source hmβ)).tendsto.comp h1
    rw [c.left_inv hmβ] at h2
    refine h2.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hPd] with w hw
    exact c.left_inv (hcs (r := q w) hw.2)
  have h1 : ∀ᶠ w in 𝓝[N] p, q w ∈ V := hq.eventually (hV.mem_nhds hβV)
  filter_upwards [eventually_nhdsWithin_iff.1 h1, hP, hPd, extChartAt_source_mem_nhds (I := 𝓡∂ n) p]
    with w hw hw1 hw2 hws hwb
  refine ⟨P w, ⟨hw2.1, ?_⟩, hw1.2⟩
  have ht : 0 < t w := by
    have h2 : extChartAt (𝓡∂ n) p w ∈ range (𝓡∂ n) := mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at h2
    exact lt_of_le_of_ne' h2 ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (by rwa [← extChartAt_source (𝓡∂ n)])).not.1 hwb)
  have h2 := hV' _ (hw hwb) _ ht
  simpa [q, smul_smul, mul_inv_cancel₀ ht.ne'] using h2

/-- **The chain of a brane near its boundary** lies in every open cone round the rays. -/
theorem BraneFamily.eventually_mem_cone (B : BraneFamily (fun _ : Unit => σ) IM M)
    (hi : B.map () = i) {V : Set (CotangentBundle IM M)} (hV : IsOpen V) (hV' : IsCone V)
    (b : M ⊕ M) (hb : ⟨Sum.elim id id b, sheetSign b •
      (B.metric ()).inner (Sum.elim id id b) (B.vectorField () (Sum.elim id id b))⟩ ∈ V) :
    ∀ᶠ w in 𝓝 (B.boundaryParam b), w ∉ range B.boundaryParam →
      ∃ q ∈ T.domain ∩ V, T.toFun q = B.chainMap () w := by
  subst hi
  have hr : range B.boundaryParam = (𝓡∂ 4).boundary B.Chain := B.isBoundary.2.2.1
  have hp : (𝓡∂ 4).IsBoundaryPoint (B.boundaryParam b) :=
    (hr ▸ mem_range_self b : B.boundaryParam b ∈ (𝓡∂ 4).boundary B.Chain)
  obtain ⟨r, hr0, hrν⟩ := B.startsAlongCovectors () b (-EuclideanSpace.single 0 (1 : ℝ))
    ((isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hp, by simp⟩)
  refine (T.eventually_mem_cone (B.isLagrangian ()) hp
    (B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id))
    (B.chainMap_boundaryParam () b) (fun w hw => ?_) (β := r • sheetSign b •
      (B.metric ()).inner (Sum.elim id id b) (B.vectorField () (Sum.elim id id b))) (fun w => ?_) hV
    hV' (hV' _ hb r hr0)).mono fun w hw hw' => hw fun h => hw' (hr ▸ h)
  · obtain ⟨b', rfl⟩ := (hr ▸ hw : w ∈ range B.boundaryParam)
    exact ⟨_, (B.chainMap_boundaryParam () b').symm⟩
  · let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap ())
      (B.boundaryParam b)
    have h1 : -D (-EuclideanSpace.single 0 1) = D (EuclideanSpace.single 0 1) := by simp
    refine (congrArg (fun v : E => σ.toFun (B.map () (Sum.elim id id b)) ![mfderiv IM 𝓘(ℝ, E)
      (B.map ()) (Sum.elim id id b) w, v]) h1.symm).trans ((hrν w).trans ?_)
    exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

end SkeinsOnBranes
