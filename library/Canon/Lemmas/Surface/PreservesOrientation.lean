/-
Maps of the plane to a surface which preserve orientation: germs, composites and summands.
-/
import Canon.Surface.PieceChart
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# Orientation-preserving maps of the plane to surfaces

* `Surface.PreservesOrientationAt.congr`: only the germ at the point matters.
* `Surface.PreservesOrientationAt.comp_right`: a map of the plane of local degree one may be
  put before.
* `Surface.PreservesOrientationAt.inl`, `.inr`: inclusion of a summand of a disjoint union.
* `Surface.PreservesOrientationAt.comp_homeomorph`: an orientation-preserving homeomorphism may
  be put after.
-/

open scoped Manifold ContDiff Topology
open Metric Set Module

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I S'}
  {φ ψ : ℂ → S} {z : ℂ}

omit [FiniteDimensional ℝ E] in
/-- Only the germ at the point matters. -/
theorem PreservesOrientationAt.congr (h : PreservesOrientationAt o φ z) (he : φ =ᶠ[𝓝 z] ψ) :
    PreservesOrientationAt o ψ z := by
  suffices ∀ p, p = φ z → ∃ A : ℂ ≃ₗ[ℝ] TangentSpace I p,
      _root_.Orientation.reindex ℝ (TangentSpace I p)
          ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
          (_root_.Orientation.map (Fin 2) A Complex.orientation) = o.toFun p ∧
        IsOrientationPreservingAt (fun w => A.symm (extChartAt I p (ψ w))) z from
    this (ψ z) he.eq_of_nhds.symm
  rintro _ rfl
  obtain ⟨A, hA, hd⟩ := h
  exact ⟨A, hA, hd.congr (he.mono fun w hw => congrArg _ (congrArg _ hw))⟩

omit [FiniteDimensional ℝ E] in
/-- A map of the plane of local degree one may be put before. -/
theorem PreservesOrientationAt.comp_right {g : ℂ → ℂ} (h : PreservesOrientationAt o φ (g z))
    (hg : IsOrientationPreservingAt g z) : PreservesOrientationAt o (φ ∘ g) z := by
  obtain ⟨A, hA, hd⟩ := h
  exact ⟨A, hA, IsOrientationPreservingAt.comp hd hg⟩

omit [FiniteDimensional ℝ E] in
/-- A map into the left summand of a disjoint union. -/
theorem PreservesOrientationAt.inl [IsManifold I 1 S] [IsManifold I 1 S']
    (h : PreservesOrientationAt o φ z) :
    PreservesOrientationAt (o.sum o') (Sum.inl ∘ φ) z := by
  obtain ⟨A, hA, hd⟩ := h
  refine ⟨A, hA, hd.congr (Filter.Eventually.of_forall fun w => ?_)⟩
  exact congrArg _ extChartAt_inl_apply.symm

omit [FiniteDimensional ℝ E] in
/-- A map into the right summand of a disjoint union. -/
theorem PreservesOrientationAt.inr [IsManifold I 1 S] [IsManifold I 1 S'] {φ' : ℂ → S'}
    (h : PreservesOrientationAt o' φ' z) :
    PreservesOrientationAt (o.sum o') (Sum.inr ∘ φ') z := by
  obtain ⟨A, hA, hd⟩ := h
  refine ⟨A, hA, hd.congr (Filter.Eventually.of_forall fun w => ?_)⟩
  exact congrArg _ extChartAt_inr_apply.symm

variable [I.Boundaryless]

/-- An orientation-preserving homeomorphism may be put after. -/
theorem PreservesOrientationAt.comp_homeomorph {h : S ≃ₜ S'}
    (hφ : PreservesOrientationAt o φ z) (hc : ContinuousAt φ z)
    (hh : o.HomeomorphPreserves o' h) : PreservesOrientationAt o' (h ∘ φ) z := by
  obtain ⟨A₀, hA₀, hd⟩ := hφ
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
    Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.1 hh (φ z)
      BoundarylessManifold.isInteriorPoint
  refine ⟨A₀.trans A, ?_, ?_⟩
  · refine Eq.trans ?_ hA
    rw [← hA₀]
    exact Manifold.Orientation.PreservesAt.reindex_map_trans A₀ A
      (Complex.finrank_real_complex.symm.trans A₀.finrank_eq) A.finrank_eq
      (Complex.finrank_real_complex.symm.trans (A₀.trans A).finrank_eq) Complex.orientation
  · set p : E := extChartAt I (φ z) (φ z)
    set q : E := extChartAt I (h (φ z)) (h (φ z)) with hq
    let A₁ : ℂ ≃ₗ[ℝ] E := A₀
    let A₂ : E ≃ₗ[ℝ] E := A
    let C : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap ((A₁.trans A₂).symm : E →ₗ[ℝ] ℂ)
    let k : ℂ → ℂ := fun u =>
      C (extChartAt I (h (φ z)) (h ((extChartAt I (φ z)).symm (A₁ u))))
    change IsOrientationPreservingAt (fun w => C (extChartAt I (h (φ z)) (h (φ w)))) z
    have hA₁ : Continuous A₁ := A₁.toContinuousLinearEquiv.continuous
    have hgz : A₁ (A₁.symm p) = p := A₁.apply_symm_apply p
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hA₁.continuousAt.preimage_mem_nhds (x := A₁.symm p) (by rwa [hgz]))
    have hH : ContinuousOn (fun x : ℝ × ℂ => C (G (A₁ x.2, x.1) - q))
        (Icc (0 : ℝ) 1 ×ˢ ball (A₁.symm p) δ) :=
      C.continuous.comp_continuousOn ((hG.comp
        ((hA₁.comp continuous_snd).prodMk continuous_fst).continuousOn
          fun x hx => ⟨hball hx.2, hx.1⟩).sub continuousOn_const)
    have hk0 : ∀ u ∈ ball (A₁.symm p) δ, k u = C (G (A₁ u, 0)) := fun u hu => by
      rw [(hv _ (hball hu)).1]
    have hkp : k (A₁.symm p) = C q := by
      simp only [k, hgz, p, (extChartAt I (φ z)).left_inv (mem_extChartAt_source (φ z)), hq]
    have hkc : ContinuousAt k (A₁.symm p) := by
      have h1 : ContinuousOn (fun u : ℂ => C (G (A₁ u, 0) - q) + C q) (ball (A₁.symm p) δ) :=
        (hH.comp (continuous_const.prodMk continuous_id).continuousOn
          fun u hu => ⟨left_mem_Icc.2 zero_le_one, hu⟩).add continuousOn_const
      refine (h1.continuousAt (ball_mem_nhds _ hδ)).congr ?_
      filter_upwards [ball_mem_nhds _ hδ] with u hu
      rw [hk0 u hu, ← map_add, sub_add_cancel]
    have hk : IsOrientationPreservingAt k (A₁.symm p) := by
      refine isOrientationPreservingAt_of_homotopy hkc hδ
        (fun t u => C (G (A₁ u, t) - q)) (hH.mono (prod_mono Subset.rfl sdiff_subset))
        (fun u hu => by rw [hk0 u hu.1, hkp, map_sub]) (fun u hu => ?_)
        fun t ht u hu h0 => hu.2 ?_
      · have e : G (A₁ u, 1) - q = A₂ (A₁ u - p) := (hv _ (hball hu.1)).2.1
        rw [e]
        refine (A₁.trans A₂).injective ?_
        refine ((A₁.trans A₂).apply_symm_apply _).trans ?_
        simp [hgz]
      · have e : G (A₁ u, t) = q := sub_eq_zero.1 ((A₁.trans A₂).symm.map_eq_zero_iff.1 h0)
        exact A₁.injective (((hv _ (hball hu.1)).2.2 t ht).1 e |>.trans hgz.symm)
    refine (IsOrientationPreservingAt.comp
      (g := fun w => A₁.symm (extChartAt I (φ z) (φ w))) hk hd).congr ?_
    filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (φ z))] with w hw
    simp only [Function.comp_apply, k, A₁.apply_symm_apply,
      (extChartAt I (φ z)).left_inv hw]

end Surface
