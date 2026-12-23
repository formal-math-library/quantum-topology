/-
The integral of a form of top degree against the volume measure of a metric.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Riemannian.Global.Integral
import Canon.Manifold.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Forms of top degree and the volume measure

A form of top degree whose value on every positively oriented basis is `√(det g_ij) f`, that is
`f` times the volume form, has the integral `∫ f` for the volume measure.

## Main results

* `Riemannian.apply_eq_frameSign_mul`: the value on an arbitrary basis.
* `Riemannian.integral_eq_integral_volumeMeasure`: the integral.
-/

open Module MeasureTheory Set Function
open scoped Manifold ContDiff Topology Bundle

noncomputable section

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)
  {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin n]→L[ℝ] ℝ} {f : M → ℝ}

/-- If a form of top degree is `√(det g_ij) f` on positive bases, then on every basis it is this
times the sign of the basis. -/
theorem apply_eq_frameSign_mul [NeZero n] {x : M}
    (h : ∀ d : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
      (d.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x →
        α x d = √(Matrix.of fun i j => g.inner x (d i) (d j)).det * f x)
    (d : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)) :
    α x d = Manifold.frameSign (o.toFun x)
        (d.reindex (finCongr finrank_euclideanSpace_fin.symm)) *
      (√(Matrix.of fun i j => g.inner x (d i) (d j)).det * f x) := by
  classical
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  by_cases hd : (d.reindex σ).orientation = o.toFun x
  · rw [h d hd, show Manifold.frameSign (o.toFun x) (d.reindex σ) = 1 from
      if_pos ⟨_, rfl, hd⟩, one_mul]
  · let u : Fin n → ℝˣ := Function.update 1 0 (-1)
    have hu : (d.unitsSMul u).reindex σ =
        (d.reindex σ).unitsSMul (Function.update 1 (σ 0) (-1)) :=
      Basis.eq_of_apply_eq fun i => by
        obtain ⟨k, rfl⟩ := σ.surjective i
        by_cases hk : k = 0 <;> simp [u, Basis.unitsSMul_apply, hk]
    have hd' : ((d.unitsSMul u).reindex σ).orientation = o.toFun x := by
      rw [hu, Basis.orientation_neg_single]
      exact ((Basis.orientation_eq_or_eq_neg (d.reindex σ) (o.toFun x)).resolve_left
        fun hh => hd hh.symm).symm
    have h1 := h _ hd'
    have hval : α x (d.unitsSMul u) = -α x d := by
      have hs : (d.unitsSMul u : Fin n → TangentSpace (𝓡 n) x) =
          fun k => (u k : ℝ) • d k := funext fun k => by
        rw [Basis.unitsSMul_apply]; rfl
      rw [hs, ContinuousAlternatingMap.map_smul_univ, smul_eq_mul,
        show (∏ k, ((u k : ℝˣ) : ℝ)) = -1 by
          rw [Finset.prod_eq_single 0 (fun k _ hk => by simp [u, hk]) (by simp)]
          simp [u]]
      ring
    have hdet : (Matrix.of fun i j =>
        g.inner x (d.unitsSMul u i) (d.unitsSMul u j)).det =
        (Matrix.of fun i j => g.inner x (d i) (d j)).det := by
      have hm : (Matrix.of fun i j => g.inner x (d.unitsSMul u i) (d.unitsSMul u j)) =
          Matrix.diagonal (fun k => ((u k : ℝˣ) : ℝ)) *
            (Matrix.of fun i j => g.inner x (d i) (d j)) *
            Matrix.diagonal (fun k => ((u k : ℝˣ) : ℝ)) := by
        ext i j
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
          Basis.unitsSMul_apply, Units.smul_def, map_smul, smul_eq_mul,
          smul_apply]
        ring
      rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
        show (∏ k, ((u k : ℝˣ) : ℝ)) = -1 by
          rw [Finset.prod_eq_single 0 (fun k _ hk => by simp [u, hk]) (by simp)]
          simp [u]]
      ring
    rw [hval, hdet] at h1
    rw [show Manifold.frameSign (o.toFun x) (d.reindex σ) = -1 from if_neg ?_, ← h1]
    · ring
    · rintro ⟨b, hb, hbo⟩
      exact hd ((show b = d.reindex σ from Basis.eq_of_apply_eq (congrFun hb)) ▸ hbo)

variable [MeasurableSpace M] [BorelSpace M]

/-- **The integral of a multiple of the volume form.** -/
theorem integral_eq_integral_volumeMeasure [NeZero n] [T2Space M] [CompactSpace M]
    (hf : Continuous f)
    (h : ∀ x (d : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)),
      (d.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x →
        α x d = √(Matrix.of fun i j => g.inner x (d i) (d j)).det * f x) :
    Manifold.integral (𝓡 n) o α = ∫ x, f x ∂Riemannian.volumeMeasure g := by
  classical
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm with hσ
  have hn : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  set bb := (EuclideanSpace.basisFun (Fin n) ℝ).reindex σ with hbb
  set b := bb.toBasis with hb
  have hμ : b.addHaar = (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    bb.addHaar_eq_volume
  set ρ := (Manifold.chartPartition (𝓡 n) M).1 with hρ
  have hsub : ∀ c, tsupport (ρ c) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) c).source :=
    (Manifold.chartPartition (𝓡 n) M).2
  -- the frame of a chart and the density of the volume
  have hpiece : ∀ (c : M), ∀ y ∈ (extChartAt (𝓡 n) c).target,
      Manifold.frameSign (o.toFun ((extChartAt (𝓡 n) c).symm y)) (fun j =>
          tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm y)
            ((extChartAt (𝓡 n) c).symm y) (b j)) *
        α ((extChartAt (𝓡 n) c).symm y) (fun j =>
          tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm y)
            ((extChartAt (𝓡 n) c).symm y) (b (Fin.cast hn j))) =
      Coord.volDensity (AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) c)) y *
        f ((extChartAt (𝓡 n) c).symm y) := by
    intro c y hy
    set x := (extChartAt (𝓡 n) c).symm y with hx
    have hxs : x ∈ (extChartAt (𝓡 n) c).source := (extChartAt (𝓡 n) c).map_target hy
    have hxx := mem_extChartAt_source (I := 𝓡 n) x
    let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x :=
      LinearEquiv.ofBijective (tangentCoordChange (𝓡 n) c x x :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        (Function.bijective_iff_has_inverse.2 ⟨tangentCoordChange (𝓡 n) x c x,
          fun v => (tangentCoordChange_comp ⟨⟨hxs, hxx⟩, hxs⟩).trans (tangentCoordChange_self hxs),
          fun v => (tangentCoordChange_comp ⟨⟨hxx, hxs⟩, hxx⟩).trans (tangentCoordChange_self hxx)⟩)
    set d : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map T with hd
    have hdv : ∀ i, d i = tangentCoordChange (𝓡 n) c x x (EuclideanSpace.single i 1) :=
      fun i => by
        rw [hd, Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        rfl
    have hv : (fun j => (tangentCoordChange (𝓡 n) c x x (b j) : TangentSpace (𝓡 n) x)) =
        ⇑(d.reindex σ) := funext fun j => by
      rw [Basis.reindex_apply, hdv]
      simp [b, bb]
    have hw : (fun j => (tangentCoordChange (𝓡 n) c x x (b (Fin.cast hn j)) :
        TangentSpace (𝓡 n) x)) = ⇑d := funext fun j => by
      rw [hdv]
      simp [b, bb, σ]
    have hvol : √(Matrix.of fun i j => g.inner x (d i) (d j)).det =
        Coord.volDensity (AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) c)) y := by
      have hT : ∀ v, mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) c).symm y v =
          tangentCoordChange (𝓡 n) c x x v := fun v => by
        have h1 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n)
          (x₀ := c) (x := x) ((extChartAt_source (𝓡 n) c) ▸ hxs)
        rw [hx, (extChartAt (𝓡 n) c).right_inv hy] at h1
        simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h1
        exact DFunLike.congr_fun h1 v
      rw [Coord.volDensity]
      congr 2
      ext i j
      rw [Matrix.of_apply, hdv, hdv]
      exact (congrArg₂ (fun a b => g.inner x a b) (hT _) (hT _)).symm
    rw [hv, hw, apply_eq_frameSign_mul g o (h x) d, hvol, ← mul_assoc,
      show ∀ v, Manifold.frameSign (o.toFun x) v * Manifold.frameSign (o.toFun x) v = (1 : ℝ) from
        fun v => by unfold Manifold.frameSign; split_ifs <;> norm_num, one_mul]
  -- only finitely many functions of the partition of unity do not vanish
  have hfin : {c | (support (ρ c) ∩ univ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  have hsupp : ∀ c, c ∉ hfin.toFinset → ∀ x, ρ c x = 0 := fun c hc x => by
    by_contra hne
    exact hc (hfin.mem_toFinset.2 ⟨x, hne, mem_univ x⟩)
  have hint : ∀ c, Integrable (fun x => ρ c x * f x) (Riemannian.volumeMeasure g) := fun c =>
    Global.integrable_of_continuous g ((ρ c).contMDiff.continuous.mul hf)
  unfold Manifold.integral
  rw [dif_pos hn]
  refine (Manifold.chartSum_basis (𝓡 n) o α hn b (finBasis ℝ _) (fun c => ⇑(ρ c)) id).trans ?_
  unfold Manifold.chartSum
  rw [hμ]
  have hterm : ∀ c, ∫ y in (extChartAt (𝓡 n) (id c)).target,
      (ρ c ((extChartAt (𝓡 n) (id c)).symm y) *
          Manifold.frameSign (o.toFun ((extChartAt (𝓡 n) (id c)).symm y)) (fun j =>
            tangentCoordChange (𝓡 n) (id c) ((extChartAt (𝓡 n) (id c)).symm y)
              ((extChartAt (𝓡 n) (id c)).symm y) (b j))) •
        α ((extChartAt (𝓡 n) (id c)).symm y) (fun j =>
          tangentCoordChange (𝓡 n) (id c) ((extChartAt (𝓡 n) (id c)).symm y)
            ((extChartAt (𝓡 n) (id c)).symm y) (b (Fin.cast hn j))) =
      ∫ x, ρ c x * f x ∂Riemannian.volumeMeasure g := fun c => by
    rw [Global.integral_eq_setIntegral_chart g (chart_mem_atlas _ c)
      (f := fun x => ρ c x * f x) ((ρ c).contMDiff.continuous.mul hf) fun x hx => hsub c
        (subset_tsupport _ (left_ne_zero_of_mul hx))]
    simp only [id]
    rw [show (chartAt (EuclideanSpace ℝ (Fin n)) c).target = (extChartAt (𝓡 n) c).target by simp]
    refine setIntegral_congr_fun (isOpen_extChartAt_target c).measurableSet fun y hy => ?_
    show (_ * _) • _ = _ * (ρ c ((extChartAt (𝓡 n) c).symm y) * f ((extChartAt (𝓡 n) c).symm y))
    rw [smul_eq_mul, mul_assoc, hpiece c y hy]
    ring
  simp only [hterm]
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
      by_contra hcn
      refine hc ?_
      simp [hsupp c hcn],
    ← integral_finsetSum _ fun c _ => hint c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∑ c ∈ hfin.toFinset, ρ c x * f x = f x
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
      by_contra hcn
      exact hc (hsupp c hcn x),
    ρ.sum_eq_one (mem_univ x), one_mul]

end Riemannian

end
