/-
Integrals over configurations of two bulk points as integrals over pairs of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.State.ChartBridge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction
import Canon.Lemmas.Supplements.BVBFV.EdgeFactors
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.BulkFubini

/-!
# Two bulk points

The configurations of two bulk points fill the product of the manifold with itself up to a null set,
so the integral over them of a smooth form on pairs of points is its integral over this product.

## Main results

* `Supplements.configurationIntegral_twoBulkPoints`: a form on pairs of points.
* `Supplements.configurationIntegral_edgeFactors`: one edge with a form at each of its points.
-/

open MeasureTheory Module Set BVBFV
open Manifold (IsSmoothForm frameSign)
open Manifold.LocalCohomology (externalWedge pairing)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n : ℕ} {P : PolarisedManifold n}

/-- Frames have the same sign if a map of orientations relates them with positive determinant. -/
private theorem frameSign_eq_of_det {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {o o' : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    (b : Basis (Fin (finrank ℝ V)) ℝ V) (f g A : V ≃ₗ[ℝ] V)
    (hA : _root_.Orientation.map (Fin (finrank ℝ V)) A o = o') (D D' : V →ₗ[ℝ] V)
    (hD : ∀ v, A (f v) = D v) (hD' : ∀ v, g v = D' v)
    (h : 0 < LinearMap.det D * LinearMap.det D') :
    frameSign o (b.map f) = frameSign o' (b.map g) := by
  have hfs : ∀ (o : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
      (b : Basis (Fin (finrank ℝ V)) ℝ V),
      (b.orientation = o → frameSign o b = 1) ∧ (b.orientation ≠ o → frameSign o b = -1) := by
    intro o b
    first
      | (constructor <;> intro h <;> simp [frameSign, DFunLike.coe_fn_eq, h]; done)
      | (have hφ := (Module.Ray.someVector o).eq_smul_basis_det b
         have hn : Module.Ray.someVector o b ≠ 0 := fun h =>
           Module.Ray.someVector_ne_zero o (hφ.trans (by rw [h, zero_smul]))
         have hr := Module.Ray.someVector_ray o
         have hp : 0 < Module.Ray.someVector o b ↔ b.orientation = o := by
           rw [← sameRay_smul_left_iff_of_ne b.det_ne_zero hn, ← hφ]
           exact ⟨fun h => ((ray_eq_iff b.det_ne_zero
               (Module.Ray.someVector_ne_zero o)).2 h.symm).trans hr,
             fun h => ((ray_eq_iff b.det_ne_zero
               (Module.Ray.someVector_ne_zero o)).1 (h.trans hr.symm)).symm⟩
         constructor
         · intro h
           have h' := hp.2 h
           simp [frameSign, h', sign_pos h', Real.sign_of_pos h']
         · intro h
           have h' := lt_of_le_of_ne (not_lt.1 fun h' => h (hp.1 h')) hn
           simp [frameSign, h', h'.le, h'.not_gt, sign_neg h', Real.sign_of_neg h'])
      | (unfold frameSign; assumption)
  obtain rfl : ((f.trans A : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = D := LinearMap.ext hD
  obtain rfl : (g : V →ₗ[ℝ] V) = D' := LinearMap.ext hD'
  subst hA
  have hfg : ((b.map f).map A).orientation = (b.map g).orientation := by
    refine Eq.trans (b.orientation_map (f.trans A)) (Eq.trans ?_ (b.orientation_map g).symm)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ((_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 h1).trans
        ((_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 h2).symm
    · exact ((_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).2 h1).trans
        ((_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).2 h2).symm
  have hiff : (b.map f).orientation = o ↔
      (b.map g).orientation = _root_.Orientation.map (Fin (finrank ℝ V)) A o := by
    rw [← hfg, (b.map f).orientation_map A]
    exact (_root_.Orientation.map (Fin (finrank ℝ V)) A).injective.eq_iff.symm
  by_cases hb : (b.map f).orientation = o
  · exact ((hfs _ _).1 hb).trans ((hfs _ _).1 (hiff.1 hb)).symm
  · exact ((hfs _ _).2 hb).trans ((hfs _ _).2 fun h' => hb (hiff.2 h')).symm

/-- The sign of the standard frame of a product of two charts. -/
theorem frameSign_bulkPair {c x c' y : P.M} (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) c).source)
    (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) c').source) :
    frameSign ((P.orientation.prod P.orientation).toFun (x, y))
        (fun a => (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, c') (x, y) (x, y)
          (pairBasis (n + 1) a) : TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, y))) =
      frameSign (P.orientation.toFun x) (fun a =>
          tangentCoordChange (𝓡∂ (n + 1)) c x x (powerStandardBasis (n + 1) a)) *
        frameSign (P.orientation.toFun y) fun a =>
          tangentCoordChange (𝓡∂ (n + 1)) c' y y (powerStandardBasis (n + 1) a) := by
  let A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearMap.equivOfDetNeZero (tangentCoordChange (𝓡∂ (n + 1)) c x x : _ →ₗ[ℝ] _)
      (Manifold.det_tangentCoordChange_ne_zero' (𝓡∂ (n + 1)) hx (mem_extChartAt_source x))
  let A' : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearMap.equivOfDetNeZero (tangentCoordChange (𝓡∂ (n + 1)) c' y y : _ →ₗ[ℝ] _)
      (Manifold.det_tangentCoordChange_ne_zero' (𝓡∂ (n + 1)) hy (mem_extChartAt_source y))
  have hb : (fun a => (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, c') (x, y) (x, y)
        (pairBasis (n + 1) a) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) =
      ⇑((((powerStandardBasis (n + 1)).map A).prod ((powerStandardBasis (n + 1)).map A')).reindex
        (_root_.Orientation.finSumFinrankEquiv ℝ _ _)) := by
    funext a
    rw [tangentCoordChange_prod (p := (c, c')) (q := (x, y)) (z := (x, y))
      ⟨hx, mem_extChartAt_source x⟩ ⟨hy, mem_extChartAt_source y⟩]
    simp only [pairBasis, Basis.reindex_apply]
    rcases (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)))).symm a with v | v <;>
      simp [A, A']
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (n + 1))))
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) y) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (n + 1))))
  refine Eq.trans ?_ ((Manifold.frameSign_prod (V := TangentSpace (𝓡∂ (n + 1)) x)
    (W := TangentSpace (𝓡∂ (n + 1)) y) (P.orientation.toFun x) (P.orientation.toFun y)
    ((powerStandardBasis (n + 1)).map A) ((powerStandardBasis (n + 1)).map A')).trans ?_)
  · exact congrArg _ hb
  · rfl

/-- The point and the coordinate of a coordinate of bulk points, by its number. -/
theorem val_coordinateIndex_symm_inl {k m : ℕ} (v : Fin k) (r : Fin (n + 1)) :
    (((coordinateIndex n k m).symm (Sum.inl (v, r)) : Fin (k * (n + 1) + m * n)) : ℕ) =
      r + (n + 1) * v := by
  simp [coordinateIndex]

/-- The frame of two bulk points is the frame of the product of their charts. -/
theorem configurationFrame_two {c x : Fin 2 → P.M} {e y : Fin 0 → P.N}
    (h0 : x 0 ∈ (extChartAt (𝓡∂ (n + 1)) (c 0)).source)
    (h1 : x 1 ∈ (extChartAt (𝓡∂ (n + 1)) (c 1)).source)
    (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) =
      2 * (n + 1) + 0 * n) :
    ((configurationFrame c x e y (Fin.cast h a)).1 0,
        (configurationFrame c x e y (Fin.cast h a)).1 1) =
      tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c 0, c 1) (x 0, x 1) (x 0, x 1)
        (pairBasis (n + 1) a) := by
  obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    (EuclideanSpace ℝ (Fin (n + 1)))).surjective a
  rw [tangentCoordChange_prod (p := (c 0, c 1)) (q := (x 0, x 1)) (z := (x 0, x 1))
    ⟨h0, mem_extChartAt_source _⟩ ⟨h1, mem_extChartAt_source _⟩, pairBasis,
    Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases s with v | v
  · have hx : coordinateIndex n 2 0 (Fin.cast h (_root_.Orientation.finSumFinrankEquiv ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))) (Sum.inl v))) =
        Sum.inl (0, Fin.cast finrank_euclideanSpace_fin v) := by
      rw [← Equiv.eq_symm_apply]
      exact Fin.ext (by simp [val_coordinateIndex_symm_inl, _root_.Orientation.finSumFinrankEquiv])
    simp [configurationFrame, hx, powerStandardBasis_apply]
  · have hx : coordinateIndex n 2 0 (Fin.cast h (_root_.Orientation.finSumFinrankEquiv ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))) (Sum.inr v))) =
        Sum.inl (1, Fin.cast finrank_euclideanSpace_fin v) := by
      rw [← Equiv.eq_symm_apply]
      exact Fin.ext (by simp [val_coordinateIndex_symm_inl, _root_.Orientation.finSumFinrankEquiv])
    simp [configurationFrame, hx, powerStandardBasis_apply]

/-- **Two bulk points**: the integral over their configurations of a form on pairs of points is its
integral over the product of the manifold with itself. -/
theorem configurationIntegral_twoBulkPoints {d : ℕ}
    {α : (z : P.M × P.M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin d]→L[ℝ] ℝ}
    (hα : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) α) (hd : d = 2 * (n + 1) + 0 * n) :
    configurationIntegral (k := 2) (m := 0) P.orientation P.boundaryOrientation (fun x _ w =>
        (((show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin d]→L[ℝ] ℝ
          from α (x 0, x 1)) fun a =>
            ((w (Fin.cast hd a)).1 0, (w (Fin.cast hd a)).1 1) : ℝ) : ℂ)) =
      ((Manifold.integral ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (P.orientation.prod P.orientation) α : ℝ) : ℂ) := by
  have hdeg : d = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) := by
    simp [hd, two_mul]
  set ρ := (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1
  set W := Manifold.prodPartition ρ.toPartitionOfUnity ρ.toPartitionOfUnity
  have h1 : Manifold.integral ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (P.orientation.prod P.orientation) α =
      Manifold.chartSum ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.orientation.prod P.orientation) α
        hdeg (pairBasis (n + 1)) (pairBasis (n + 1)).addHaar (fun c => ⇑(W c)) id := by
    rw [← Manifold.chartSum_basis ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) _ α hdeg (pairBasis (n + 1))
      (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))))]
    refine Eq.trans ?_ (Manifold.chartSum_eq_of_partition ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) _
      (hα.continuousInCharts _) isClosed_closure.isCompact hdeg _
      (Manifold.chartPartition ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M)).1.toPartitionOfUnity id
      (Manifold.chartPartition_isSubordinate _) _ id Manifold.prodPartition_isSubordinate)
    rw [Manifold.integral, dif_pos hdeg]
    rfl
  let e : P.M × P.M ≃ (Fin 2 → P.M) × (Fin 0 → P.N) :=
    ⟨fun c => (![c.1, c.2], Fin.elim0), fun p => (p.1 0, p.1 1), fun _ => rfl,
      fun p => Prod.ext (funext fun i => by fin_cases i <;> rfl) (Subsingleton.elim _ _)⟩
  let π : ((Fin 2 → EuclideanSpace ℝ (Fin (n + 1))) × (Fin 0 → EuclideanSpace ℝ (Fin n))) ≃ᵐ
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun u => (u.1 0, u.1 1)
      invFun := fun z => (MeasurableEquiv.finTwoArrow.symm z, Fin.elim0)
      left_inv := fun u => Prod.ext (MeasurableEquiv.finTwoArrow.symm_apply_apply u.1)
        (Subsingleton.elim _ _)
      right_inv := fun z => MeasurableEquiv.finTwoArrow.apply_symm_apply z
      measurable_toFun := MeasurableEquiv.finTwoArrow.measurable.comp measurable_fst
      measurable_invFun := MeasurableEquiv.finTwoArrow.symm.measurable.prodMk measurable_const }
  have hπ : MeasurePreserving π volume volume := by
    have h1 : MeasurePreserving (Prod.fst :
        (Fin 2 → EuclideanSpace ℝ (Fin (n + 1))) × (Fin 0 → EuclideanSpace ℝ (Fin n)) → _)
        volume volume := by
      refine ⟨measurable_fst, ?_⟩
      rw [Measure.volume_eq_prod, Measure.map_fst_prod]
      simp [volume_pi]
    have : SigmaFinite (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := inferInstance
    exact (volume_preserving_finTwoArrow (EuclideanSpace ℝ (Fin (n + 1)))).comp h1
  let F : (Fin 2 → P.M) → (Fin 0 → P.N) →
      (Fin (2 * (n + 1) + 0 * n) → ConfigurationVector n 2 0) → ℂ := fun x _ w =>
    (((show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin d]→L[ℝ] ℝ
      from α (x 0, x 1)) fun a =>
        ((w (Fin.cast hd a)).1 0, (w (Fin.cast hd a)).1 1) : ℝ) : ℂ)
  let φ : P.M × P.M → P.M × P.M → ℝ := fun c z =>
    (W c z * frameSign ((P.orientation.prod P.orientation).toFun z) (fun j =>
      tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c z z (pairBasis (n + 1) j))) •
    α z (fun j => tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c z z
      (pairBasis (n + 1) (Fin.cast hdeg j)))
  have hset : ∀ c : P.M × P.M, configurationTarget (e c).1 (e c).2 =ᵐ[volume]
      π ⁻¹' (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target := by
    intro c
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (Fin 2 → EuclideanSpace ℝ (Fin (n + 1)))))
      (ν := (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin n))))).ae
      (QuantisationTheory.BVBFV.ae_injective_interior (Q := P) (e c).1)] with u hu
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · show π u ∈ _
      rw [extChartAt_prod]
      exact ⟨h.1 0, h.1 1⟩
    · have h' : π u ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target := h
      rw [extChartAt_prod] at h'
      have hv : ∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) ((e c).1 v)).target :=
        Fin.forall_fin_two.2 h'
      exact ⟨hv, fun v => v.elim0, (hu fun v _ => hv v).1, Function.injective_of_subsingleton _⟩
  have hmeas : ∀ c : P.M × P.M,
      MeasurableSet (π ⁻¹' (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target) := fun c =>
    (Manifold.measurableSet_extChartAt_target _ _).preimage π.measurable
  have hval : ∀ (c : P.M × P.M) (u),
      u ∈ π ⁻¹' (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target →
      configurationIntegrand P.orientation P.boundaryOrientation F (e c).1 (e c).2 u =
        ((φ c ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm (π u)) : ℝ) : ℂ) := by
    intro c u hu
    have hu' : ∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) ((e c).1 v)).target := by
      have h' : π u ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target := hu
      rw [extChartAt_prod] at h'
      exact Fin.forall_fin_two.2 h'
    set x : Fin 2 → P.M := fun v => (extChartAt (𝓡∂ (n + 1)) ((e c).1 v)).symm (u.1 v)
    have hx : ∀ v, x v ∈ (extChartAt (𝓡∂ (n + 1)) ((e c).1 v)).source := fun v =>
      (extChartAt (𝓡∂ (n + 1)) _).map_target (hu' v)
    have hsymm : (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm (π u) = (x 0, x 1) := by
      rw [extChartAt_prod]
      rfl
    refine Eq.trans ?_ (congrArg (fun z : P.M × P.M => ((φ c z : ℝ) : ℂ)) hsymm).symm
    refine Eq.trans ?_ (congrArg (fun s : ℝ => (((W c (x 0, x 1) * s) •
      α (x 0, x 1) (fun j => tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c (x 0, x 1)
        (x 0, x 1) (pairBasis (n + 1) (Fin.cast hdeg j))) : ℝ) : ℂ))
      (frameSign_bulkPair (P := P) (hx 0) (hx 1))).symm
    have hfr : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) =
        2 * (n + 1) + 0 * n := hdeg.symm.trans hd
    simp only [configurationIntegrand, configurationSign, Fin.prod_univ_two, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, F]
    refine (Complex.ofReal_mul _ _).symm.trans (congrArg Complex.ofReal (congrArg₂ (· * ·) ?_ ?_))
    · simp only [powerStandardBasis_apply]
      rfl
    · refine congrArg (α (x 0, x 1)) (funext fun a => ?_)
      exact configurationFrame_two (hx 0) (hx 1) (Fin.cast hdeg a) hfr
  have hint : ∀ c : P.M × P.M, IntegrableOn
      (fun z => φ c ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm z))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target volume := by
    intro c
    have hsub : tsupport ⇑(W c) ⊆ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).source := by
      first
        | exact Manifold.prodPartition_isSubordinate c
        | (rw [extChartAt_source]; exact Manifold.prodPartition_isSubordinate c)
    have hframe : ContinuousOn (fun p : P.M × P.M =>
        frameSign ((P.orientation.prod P.orientation).toFun p) (fun j =>
          tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p p (pairBasis (n + 1) j)))
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).source := by
      have ho := (P.orientation.prod P.orientation).2
      intro p₀ hp₀
      let f : ∀ p : P.M × P.M, p ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).source →
          ((EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ≃ₗ[ℝ]
            (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) := fun p hp =>
        LinearMap.equivOfDetNeZero
          (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p p : _ →ₗ[ℝ] _)
          (Manifold.det_tangentCoordChange_ne_zero' ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) hp
            (mem_extChartAt_source p))
      have hdet : ContinuousAt (fun p : P.M × P.M =>
          (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p₀ p).det *
            (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p₀ p₀).det) p₀ :=
        ((ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_tangentCoordChange
          (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p₀)).continuousAt (Filter.inter_mem
            (extChartAt_source_mem_nhds' (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) hp₀)
            (extChartAt_source_mem_nhds (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p₀))).mul
          continuousAt_const
      have h0 : 0 < (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p₀ p₀).det *
          (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p₀ p₀).det :=
        mul_self_pos.2 (Manifold.det_tangentCoordChange_ne_zero'
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) hp₀ (mem_extChartAt_source p₀))
      refine ContinuousAt.continuousWithinAt (Filter.Tendsto.congr' ?_ tendsto_const_nhds)
      filter_upwards [ho p₀,
        extChartAt_source_mem_nhds' (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) hp₀,
        extChartAt_source_mem_nhds (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p₀,
        hdet.preimage_mem_nhds (Ioi_mem_nhds h0)] with p hpA hp hp' hpos
      obtain ⟨A, hA, hAo⟩ := hpA
      have hcomp : ∀ v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
          tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p p₀ p
            (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p p v) =
          tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p₀ p v := fun v =>
        tangentCoordChange_comp (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ⟨⟨hp, mem_extChartAt_source p⟩, hp'⟩
      exact (frameSign_eq_of_det (pairBasis (n + 1)) (f p hp) (f p₀ hp₀) A hAo
        (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p₀ p).toLinearMap
        (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p₀ p₀).toLinearMap
        (fun v => (hA (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p p v)).trans
          (hcomp v))
        (fun _ => rfl) hpos).symm
    have hsign : ContinuousOn (fun z => (fun p : P.M × P.M =>
        frameSign ((P.orientation.prod P.orientation).toFun p) (fun j =>
          tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p p (pairBasis (n + 1) j)))
        ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm z))
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target :=
      hframe.comp (continuousOn_extChartAt_symm (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c)
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm_mapsTo
    have hcoef : ContinuousOn (fun z => (fun p : P.M × P.M =>
        α p (fun j => tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c p p
          (pairBasis (n + 1) (Fin.cast hdeg j))))
        ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm z))
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target := by
      have hk := hα.continuousInCharts
      have hs := hα
      unfold IsSmoothForm at hs
      first
        | exact (continuous_eval_const (fun j => pairBasis (n + 1)
            (Fin.cast hdeg j))).comp_continuousOn (hk c)
        | exact (continuous_eval_const (fun j => pairBasis (n + 1)
            (Fin.cast hdeg j))).comp_continuousOn (hk _ c)
        | exact (continuous_eval_const (fun j => pairBasis (n + 1)
            (Fin.cast hdeg j))).comp_continuousOn (hs c).continuousOn
        | apply hs
    have hcont : ContinuousOn
        (fun z => φ c ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm z))
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target := by
      have h := (((W c).continuous.comp_continuousOn
        (continuousOn_extChartAt_symm (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c)).mul hsign).smul
        hcoef
      exact h
    have hK : IsCompact (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c '' tsupport ⇑(W c)) :=
      (isClosed_tsupport _).isCompact.image_of_continuousOn
        ((continuousOn_extChartAt (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).mono hsub)
    have hKt : extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c '' tsupport ⇑(W c) ⊆
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).target := by
      rintro _ ⟨p, hp, rfl⟩
      exact (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).map_source (hsub hp)
    have : IsFiniteMeasureOnCompacts (volume :
        Measure (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [Measure.volume_eq_prod]
      infer_instance
    refine ((hcont.mono hKt).integrableOn_compact hK).of_forall_diff_eq_zero
      (Manifold.measurableSet_extChartAt_target _ _) fun z hz => ?_
    have h0 : W c ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hz.2
        ⟨_, h, (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).right_inv hz.1⟩
    show (W c ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm z) * _) • _ = (0 : ℝ)
    rw [h0, zero_mul, zero_smul]
  have hform : ∀ (D : ℕ) (hD : d = D)
      (η : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin d]→L[ℝ] ℝ),
      ∃ Ω : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin D]→L[ℝ] ℝ,
        ∀ w : Fin D → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
          η (fun a => w (Fin.cast hD a)) = Ω w := by
    intro D hD η
    subst hD
    exact ⟨η, fun _ => rfl⟩
  have hF : IsConfigurationIntegrable P.orientation P.boundaryOrientation F := by
    constructor
    · intro x y _ _ _
      obtain ⟨Ω, hΩ⟩ := hform _ hd (show (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin d]→L[ℝ] ℝ from α (x 0, x 1))
      let A : ConfigurationVector n 2 0 →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
        ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ _ _))
      let Ω' := Complex.ofRealCLM.compContinuousAlternatingMap (Ω.compContinuousLinearMap A)
      first
        | exact ⟨Ω', fun w => congrArg Complex.ofReal (hΩ fun i => ((w i).1 0, (w i).1 1))⟩
        | exact ⟨Ω'.toAlternatingMap, fun w =>
            congrArg Complex.ofReal (hΩ fun i => ((w i).1 0, (w i).1 1))⟩
    · intro c' e'
      obtain ⟨c, hc⟩ := e.surjective (c', e')
      obtain rfl : (e c).1 = c' := congrArg Prod.fst hc
      obtain rfl : (e c).2 = e' := Subsingleton.elim _ _
      refine (integrableOn_congr_set_ae (hset c)).2 ?_
      refine IntegrableOn.congr_fun (f := fun u =>
        ((φ c ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c).symm (π u)) : ℝ) : ℂ)) ?_
        (fun u hu => (hval c u hu).symm) (hmeas c)
      have h3 := (hπ.integrableOn_comp_preimage π.measurableEmbedding).2 (hint c)
      have h4 := Complex.ofRealCLM.integrable_comp h3
      exact h4
  change configurationIntegral P.orientation P.boundaryOrientation F = _
  rw [h1, Manifold.chartSum, addHaar_pairBasis, configurationIntegral, if_pos hF,
    ← finsum_comp_equiv e, ← Complex.ofRealHom_eq_coe,
    show ∀ r : ℝ, Complex.ofRealHom r = Complex.ofRealHom.toAddMonoidHom r from fun _ => rfl,
    AddMonoidHom.map_finsum_of_injective _ Complex.ofReal_injective]
  refine finsum_congr fun c => ?_
  rw [setIntegral_congr_set (hset c)]
  refine Eq.trans ?_ integral_ofReal
  refine Eq.trans ?_ (hπ.setIntegral_preimage_emb π.measurableEmbedding _ _)
  refine setIntegral_congr_fun (hmeas c) fun u hu => ?_
  exact hval c u hu

/-- The product of a form on two bulk points and forms at each of them. -/
theorem wedgeValue_edgeFactors {k q p : ℕ} {κ : P.PairForm k}
    {u : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {v : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} (G : GaugeData n P.M P.N)
    (hd : k + (q + p) = 2 * (n + 1) + 0 * n) (x : Fin 2 → P.M) (y : Fin 0 → P.N)
    (w : Fin (2 * (n + 1) + 0 * n) → ConfigurationVector n 2 0) :
    wedgeValue (valueList G (edgeFactors κ u v) x y) w =
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin (k + (q + p))]→L[ℝ] ℝ from
        Manifold.wedgeForms κ (externalWedge u v) (x 0, x 1))
        fun a => ((w (Fin.cast hd a)).1 0, (w (Fin.cast hd a)).1 1) := by
  let A : ConfigurationVector n 2 0 →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
    ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ _ _))
  let l : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) :=
    [⟨q, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from
        u (x 0)).compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩,
      ⟨p, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from
        v (x 1)).compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _)⟩]
  have h := wedgeValue_map_comp (⟨k, κ (x 0, x 1)⟩ :: l) A w
  refine Eq.trans ?_ (h.trans ((wedgeValue_cons_wedgeForm _ _ (M := q + p) rfl hd _).trans ?_))
  · rfl
  · rw [show wedgeForm (q + p) l = externalWedge u v (x 0, x 1) from ?_]
    · rfl
    · refine ContinuousAlternatingMap.ext fun z => ?_
      refine ((wedgeForm_apply _ _).trans (wedgeValue_pair _ _ rfl _)).trans ?_
      simp only [externalWedge, Manifold.wedgeForms, Manifold.pullback, mfderiv_fst, mfderiv_snd]
      rfl

/-- **One edge between two bulk points**: the integral over configurations is the integral over the
product of the manifold with itself. -/
theorem configurationIntegral_edgeFactors {k q p : ℕ} {κ : P.PairForm k}
    {u : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {v : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hκ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) κ) (hu : IsSmoothForm (𝓡∂ (n + 1)) u)
    (hv : IsSmoothForm (𝓡∂ (n + 1)) v) (G : GaugeData n P.M P.N) :
    configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        (wedgeValue (valueList G (edgeFactors κ u v) x y) w : ℂ)) =
      (pairing (P.orientation.prod P.orientation) κ (externalWedge u v) : ℂ) := by
  by_cases hd : k + (q + p) = 2 * (n + 1) + 0 * n
  · refine Eq.trans ?_ (configurationIntegral_twoBulkPoints (α := Manifold.wedgeForms κ
      (externalWedge u v)) (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hκ
        (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms (hu.pullback contMDiff_fst)
          (hv.pullback contMDiff_snd))) hd)
    exact congrArg _ (funext fun x => funext fun y => funext fun w => congrArg Complex.ofReal
      (wedgeValue_edgeFactors G hd x y w))
  · have h : ∀ x y w, wedgeValue (valueList G (edgeFactors κ u v) x y)
        (N := 2 * (n + 1) + 0 * n) w = 0 := fun x y w => dif_neg hd
    rw [pairing, Manifold.integral, dif_neg (by simpa [two_mul] using hd)]
    simp [h, configurationIntegral, configurationIntegrand]

end Supplements

end
