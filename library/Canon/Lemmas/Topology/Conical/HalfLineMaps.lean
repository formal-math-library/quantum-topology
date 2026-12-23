/-
Conically smooth functions to the half-line.
-/
import Canon.Lemmas.Topology.Conical.BasicSpace
import Canon.Lemmas.Topology.Conical.Examples
import Canon.Lemmas.Topology.Conical.LocusCover
import Canon.Lemmas.Topology.Conical.RadialLimits

/-!
# Conically smooth functions to the half-line

The half-line is the cone on a point. A stratified map `τ` to it is conically smooth as soon as it
has, near every point, a radial derivative in one chart and is smooth along the cone-locus there.
Where `τ` is positive the logarithm gives a chart of the half-line.

## Main results

* `Topology.isConicallySmoothMap_halfLine`.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology

/-- If multiples of differences converge, so do those of the values of a strictly differentiable
map. -/
theorem tendsto_smul_image_sub {G H α : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {f : G → H} {f' : G →L[ℝ] H}
    {x v : G} (hf : HasStrictFDerivAt f f' x) {l : Filter α} {c : α → ℝ} {a b : α → G}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x))
    (hab : Tendsto (fun i => c i • (a i - b i)) l (𝓝 v)) :
    Tendsto (fun i => c i • (f (a i) - f (b i))) l (𝓝 (f' v)) := by
  have h1 := (Asymptotics.isBigO_refl c l).smul_isLittleO
    (hf.isLittleO.comp_tendsto (ha.prodMk_nhds hb))
  have h2 := (Asymptotics.isLittleO_one_iff ℝ).1 (h1.trans_isBigO (hab.isBigO_one ℝ))
  refine (zero_add (f' v) ▸ h2.add ((f'.continuous.tendsto v).comp hab)).congr fun i => ?_
  simp only [Function.comp_apply, map_smul, ← smul_add, sub_add_cancel]

open Conical

/-- **Conically smooth functions to the half-line.** A stratified map `τ` to the half-line is
conically smooth if near every point, in a chart with this point on the cone-locus, it has a radial
derivative and is smooth along the cone-locus. -/
theorem isConicallySmoothMap_halfLine {X : ConicallySmoothStratifiedSpace}
    {a : ConicallySmoothStructure (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1)))}
    (ha : (⟨0, finiteStratifiedSpace (Fin 1), (finiteSet (Fin 1)).str, id⟩ :
      BasicChart ConicallySmoothStructure
        (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1)))) ∈ a.charts)
    {τ : X.carrier → ℝ≥0}
    (F : StratifiedHom X.toStratifiedSpace.strat
      (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1))).strat)
    (hF : ∀ x, F.toContinuousMap x = (0, OpenCone.mk (τ x) 0))
    (h : ∀ x, ∃ φ ∈ X.charts, ∃ p W D, φ.map (p, OpenCone.apex) = x ∧ IsOpen W ∧
      (p, OpenCone.apex) ∈ W ∧ HasRadialDeriv W (fun z => (τ (φ.map z) : ℝ)) D ∧
        ContDiffOn ℝ ∞ (fun q => (τ (φ.map (q, OpenCone.apex)) : ℝ))
          {q | (q, OpenCone.apex) ∈ W}) :
    @IsConicallySmoothMap X ⟨_, a⟩ fun x => (0, OpenCone.mk (τ x) 0) := by
  have hτ : Continuous τ := by
    have h1 : Continuous fun x => OpenCone.radius (F.toContinuousMap x).2 :=
      OpenCone.continuous_radius.comp (continuous_snd.comp F.toContinuousMap.continuous)
    simpa only [hF, OpenCone.radius_mk] using h1
  refine isConicallySmoothMap_of_locus_cover (Y := ⟨_, a⟩) F (funext hF) fun x => ?_
  obtain ⟨φ, hφ, p, W, D, hpx, hW, hpW, hD, hs⟩ := h x
  have := X.str.compactSpace_link hφ
  have hφc := (X.str.isOpenEmbedding_map hφ).continuous
  rcases eq_or_ne (τ x) 0 with hx | hx
  · refine ⟨φ, hφ, _, ha, p, W, fun z => (0, OpenCone.mk (τ (φ.map z)) 0), hW, hpW, hpx, ?_,
      fun z _ => rfl, ?_⟩
    · show OpenCone.mk (τ (φ.map (p, OpenCone.apex))) 0 = OpenCone.apex
      rw [hpx, hx, OpenCone.mk_zero]
    have h0 (q) : τ (φ.map (q, OpenCone.apex)) = 0 := by
      obtain ⟨-, T, hT, -⟩ := X.str.isStratifiedOpenEmbedding_map hφ
      have h1 : X.toStratifiedSpace.strat (φ.map (q, OpenCone.apex)) =
          X.toStratifiedSpace.strat (φ.map (p, OpenCone.apex)) := by
        rw [← hT]
        exact (T.comm (q, OpenCone.apex)).trans (T.comm (p, OpenCone.apex)).symm
      have h2 := (F.comm _).trans ((congrArg F.base h1).trans (F.comm _).symm)
      rw [hF (φ.map (p, _)), hpx, hx, OpenCone.mk_zero] at h2
      have h3 := (a.isStratifiedOpenEmbedding_map ha).snd_eq_apex h2
      rwa [hF, OpenCone.mk_eq_apex_iff] at h3
    have hc : Continuous fun z => ((0 : EuclideanSpace ℝ (Fin 0)),
        OpenCone.mk (τ (φ.map z)) (0 : Fin 1)) :=
      continuous_const.prodMk (OpenCone.continuous_mk.comp ((hτ.comp hφc).prodMk continuous_const))
    refine ConicallyContDiffAlong.of_tendsto hW hc.continuousOn contDiffOn_const
      (fun q _ => by rw [h0, OpenCone.mk_zero]) fun y hy => ?_
    refine ⟨(0, OpenCone.mk (Real.toNNReal (D y.1.1 (y.1.2, y.2))) 0), ?_⟩
    refine Tendsto.congr (fun q => ?_) (tendsto_const_nhds.prodMk_nhds
      ((OpenCone.continuous_mk.comp (continuous_real_toNNReal.prodMk continuous_const)).tendsto _
        |>.comp (hD y hy)))
    refine Prod.ext (Subsingleton.elim _ _) ?_
    simp only [Function.comp_apply, h0, coneQuotient, OpenCone.scale_mk, NNReal.coe_zero, sub_zero,
      smul_eq_mul]
    rw [← NNReal.coe_inv, ← NNReal.coe_mul, Real.toNNReal_coe]
  · obtain ⟨η, hη, -⟩ := (finiteSet (Fin 1)).str.exists_locus_chart (0 : Fin 1)
    have := isEmpty_link_of_mem hη
    obtain ⟨n, e, he⟩ := a.exists_coneChart_mem_charts ha hη
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := e.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))
    have hLe (r) : e (L r) = (0, r, 0) := e.apply_symm_apply _
    let V : Set (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
      W ∩ {z | τ (φ.map z) = 0}ᶜ
    have hV : IsOpen V := hW.inter (isClosed_singleton.preimage (hτ.comp hφc)).isOpen_compl
    refine ⟨φ, hφ, _, he, p, V, fun z => (L (Real.log (τ (φ.map z))), OpenCone.apex), hV,
      ⟨hpW, fun h => hx (hpx ▸ h)⟩, hpx, rfl, fun z hz => ?_, ?_⟩
    · show η.coneChart _ (e (L (Real.log (τ (φ.map z)))), OpenCone.apex) = _
      rw [hLe]
      refine Prod.ext rfl (congrArg₂ OpenCone.mk ?_ (Subsingleton.elim (α := Fin 1) _ _))
      show Real.toNNReal (Real.exp (Real.log (τ (φ.map z)))) = _
      rw [Real.exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hz.2)), Real.toNNReal_coe]
    · refine ConicallyContDiffAlong.of_tendsto hV ?_ (L.contDiff.comp_contDiffOn
        ((hs.mono fun q hq => hq.1).log fun q hq => NNReal.coe_ne_zero.2 hq.2)) (fun _ _ => rfl)
          fun y hy => ?_
      · exact (L.continuous.comp_continuousOn ((NNReal.continuous_coe.comp
          (hτ.comp hφc)).continuousOn.log fun z hz => NNReal.coe_ne_zero.2 hz.2)).prodMk
            continuousOn_const
      · have hr := (hτ.comp hφc).tendsto (y.1.1, OpenCone.apex)
        have hVW : quotientDomain V ⊆ quotientDomain W := quotientDomain_mono inter_subset_left
        have h1 := tendsto_smul_image_sub (L.hasStrictFDerivAt.comp _ (Real.hasStrictDerivAt_log
          (NNReal.coe_ne_zero.2 hy.2)).hasStrictFDerivAt)
            (NNReal.tendsto_coe.2 ((hr.comp (tendsto_coneRay y)).mono_left nhdsWithin_le_nhds))
            (NNReal.tendsto_coe.2 ((hr.comp ((continuous_snd.fst.fst.prodMk
              continuous_const).tendsto' (0, y) _ rfl)).mono_left nhdsWithin_le_nhds))
            ((hD y hy.1).mono_left (nhdsWithin_mono _ hVW))
        exact ⟨_, h1.prodMk_nhds (tendsto_const_nhds.congr fun q => (OpenCone.scale_apex _).symm)⟩

end Topology
