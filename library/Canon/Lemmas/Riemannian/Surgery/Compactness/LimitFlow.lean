/-
The Ricci flow on a manifold given by compatible flows in coordinates.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LimitMetric
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.PositiveRicci.Setting

/-!
# The limit flow

Ricci flows in coordinates on the domains of parametrisations of a manifold, compatible on the
overlaps at each time, are the expressions of one Ricci flow of the manifold. Only the charts of
the parametrisations are needed: smoothness in the other charts of the atlas follows by the
changes of coordinates.

* `Riemannian.exists_isRicciFlowOn_of_charts`: the flow from its expressions.
-/

open Filter Set Bundle
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] {κ : Type*}
  {P : κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) H} {I : Set ℝ}

/-- **The flow of compatible coordinate flows.** Ricci flows in coordinates on the domains of
parametrisations in the atlas that are pulled back to one another by the changes of
parametrisation are the expressions of a Ricci flow. -/
theorem exists_isRicciFlowOn_of_charts
    (hatlas : ∀ a, (P a).symm ∈ atlas (EuclideanSpace ℝ (Fin n)) H)
    (hcov : (⋃ a, (P a).target) = univ)
    (G : κ → ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hG : ∀ a, Coord.IsFlowOn (G a) I (P a).source)
    (hcompat : ∀ t ∈ I, ∀ a b, ∀ y ∈ (P a).source, P a y ∈ (P b).target →
      PullsBackNear (G a t) (G b t) ((P b).symm ∘ P a) y) :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : H => TangentSpace (𝓡 n) x),
      IsRicciFlowOn g I ∧
        ∀ t ∈ I, ∀ a, ∀ y ∈ (P a).source, chartMetric (g t).inner (P a).symm y = G a t y := by
  classical
  choose g₁ hg₁ using fun t (ht : t ∈ I) => exists_metric_of_charts hatlas hcov (fun a => G a t)
    (fun a => (hG a).isMetricOn t) (hcompat t ht)
  obtain ⟨t₀, ht₀⟩ := hI'.nonempty
  set g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x) :=
    fun t => if ht : t ∈ I then g₁ t ht else g₁ t₀ ht₀ with hgdef
  have hgG : ∀ t ∈ I, ∀ a, ∀ y ∈ (P a).source, chartMetric (g t).inner (P a).symm y = G a t y :=
    fun t ht a y hy => by simpa [hgdef, dif_pos ht] using hg₁ t ht a y hy
  refine ⟨g, .of_hasDerivWithinAt hI hI' (fun e he => ?_) (fun t ht x v w => ?_), hgG⟩
  · refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.ge (mem_univ (e.symm p.2)))
    set W : Set (EuclideanSpace ℝ (Fin n)) := e.target ∩ e.symm ⁻¹' (P a).target with hW
    have hWo : IsOpen W := e.isOpen_inter_preimage_symm (P a).open_target
    set σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := (P a).symm ∘ e.symm
    have hσ : ContDiffOn ℝ ∞ σ W :=
      (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (hatlas a))).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).mono
            inter_subset_left) fun z hz => hz.2))
    have hdσ : ContDiffOn ℝ ∞ (fderiv ℝ σ) W := hσ.fderiv_of_isOpen hWo (by simp)
    have hG' : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => G a q.1 (σ q.2))
        (I ×ˢ W) :=
      (hG a).contDiffOn.comp
        (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) => (q.1, σ q.2))
        (contDiff_fst.contDiffOn.prodMk (hσ.comp contDiff_snd.contDiffOn fun q hq => hq.2))
        fun q hq => ⟨hq.1, (P a).map_target hq.2.2⟩
    have hd : ∀ u, ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ σ q.2 u)
        (I ×ˢ W) := fun u =>
      (hdσ.comp contDiff_snd.contDiffOn fun q hq => hq.2).clm_apply contDiffOn_const
    refine ⟨univ ×ˢ W, isOpen_univ.prod hWo, ⟨mem_univ _, hp.2, ha⟩, ?_⟩
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun u' => ?_
    refine (((hG'.clm_apply (hd u)).clm_apply (hd u')).congr_mono (fun q hq => ?_)
      (fun q hq => ⟨hq.1.1, hq.2.2⟩))
    refine ((pullsBackNear_chartMetric (g q.1) he (hatlas a) hq.1.2
      hq.2.2.2).self_of_nhds u u').trans ?_
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      L (fderiv ℝ σ q.2 u) (fderiv ℝ σ q.2 u'))
      (hgG q.1 hq.1.1 a _ ((P a).map_target hq.2.2.2))
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
    set y := (P a).symm x
    let v' : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) (P a).symm x v
    let w' : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) (P a).symm x w
    have hy : y ∈ (P a).source := (P a).map_target ha
    have hev : chartMetric (g t).inner (P a).symm =ᶠ[𝓝 y] G a t := by
      filter_upwards [(P a).open_source.mem_nhds hy] with z hz
      exact hgG t ht a z hz
    have hm := isMetricOn_chartMetric (g t) (hatlas a)
    have hr : ricciTensor (g t) x v w = ∑ i, ∑ j,
        v' i * w' j * Coord.ric (G a t) i j y := by
      refine (ricciTensor_eq_ricci (g t) (hatlas a) ha v w).trans ?_
      refine Eq.trans ?_ (Coord.ricci_eq_sum_ric ((hG a).isMetricOn t) hy _ _)
      refine (ricci_pullback (τ := id) hm ((hG a).isMetricOn t) (y := y) hy hy contDiffAt_id
        ?_ _ _).symm.trans ?_
      · filter_upwards [hev] with z hz u u'
        simp [fderiv_id, hz]
      · simp only [fderiv_id]; rfl
    have hval : ∀ s ∈ I, (g s).inner x v w = ∑ i, ∑ j,
        v' i * w' j * Coord.gram (G a s) y i j := fun s hs => by
      refine (chartMetric_form_mfderiv (g s).inner (hatlas a) ha v w).symm.trans ?_
      refine Eq.trans (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v' w') (hgG s hs a y hy)) ?_
      rw [Coord.bilin_eq_sum (G a s y) v' w']
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← Coord.sum_smul_vec w']
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rfl
    have hd : HasDerivWithinAt (fun s => ∑ i, ∑ j,
        v' i * w' j * Coord.gram (G a s) y i j)
        (∑ i, ∑ j, v' i * w' j * (-2 * Coord.ric (G a t) i j y)) I t :=
      HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
        ((hG a).hasDerivWithinAt t ht y hy i j).const_mul _
    refine (hd.congr hval (hval t ht)).congr_deriv ?_
    rw [hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

end Riemannian
