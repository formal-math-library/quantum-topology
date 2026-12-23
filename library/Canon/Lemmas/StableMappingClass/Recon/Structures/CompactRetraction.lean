/-
Neighbourhoods of compact sets of manifolds as smooth retracts.
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Retract
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Smooth retractions near compact sets

In a Hausdorff manifold without boundary, compact or not, every compact set has an open
neighbourhood that is a smooth retract of an open set of a Euclidean space: finitely many bump
functions give a map that embeds a compact neighbourhood, and the map to the nearest point of its
image is smooth near the interior.

## Main results

* `StableMappingClass.Recon.exists_smooth_retraction_near_compact`: the neighbourhood, embedding
  and retraction.
-/

open Set Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- A compact set is embedded in a Euclidean space by a smooth map of the manifold. -/
theorem exists_smooth_embedding_on_compact {C : Set M} (hC : IsCompact C) :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)), ContMDiff (𝓡 n) (𝓡 N) ∞ e ∧ InjOn e C ∧
      ∀ x ∈ C, Injective (mfderiv (𝓡 n) (𝓡 N) e x) := by
  classical
  let f : ∀ x : M, SmoothBumpFunction (𝓡 n) x := fun _ => Classical.choice inferInstance
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (fun x => {y | (f x : M → ℝ) =ᶠ[𝓝 y] 1})
    fun x _ => (f x).eventuallyEq_one.eventuallyEq_nhds
  let W := {x // x ∈ t} → EuclideanSpace ℝ (Fin n) × ℝ
  let e₀ : M → W := fun y i => (f i.1 y • extChartAt (𝓡 n) i.1 y, f i.1 y)
  have he₀ : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e₀ := contMDiff_pi_space.2 fun i =>
    ((f i.1).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (f i.1).contMDiff
  let L : W ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) := toEuclidean
  have hL : ContMDiff (𝓡 n) (𝓡 (Module.finrank ℝ W)) ∞ (L ∘ e₀) :=
    L.toContinuousLinearMap.contMDiff.comp he₀
  refine ⟨_, L ∘ e₀, hL, fun y hy z _ h => ?_,
    fun y hy => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
    have h' := congrFun (L.injective h) ⟨x, hx⟩
    simp only [e₀, Prod.mk.injEq] at h'
    obtain ⟨h₁, h₂⟩ := h'
    have h1 : f x y = 1 := hxy.self_of_nhds
    rw [← h₂, h1, one_smul, one_smul] at h₁
    have hsrc : ∀ w, f x w = 1 → w ∈ (extChartAt (𝓡 n) x).source := fun w hw => by
      rw [extChartAt_source]
      exact (f x).support_subset_source (by rw [mem_support, hw]; exact one_ne_zero)
    exact (extChartAt (𝓡 n) x).injOn (hsrc y h1) (hsrc z (h₂ ▸ h1)) h₁
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
    have hys : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source :=
      (f x).support_subset_source (by rw [mem_support, hxy.self_of_nhds]; exact one_ne_zero)
    let π : W →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.proj ⟨x, hx⟩)
    let P : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      π.comp L.symm.toContinuousLinearMap
    have heq : P ∘ (L ∘ e₀) =ᶠ[𝓝 y] extChartAt (𝓡 n) x := by
      filter_upwards [hxy] with w hw
      change π (L.symm (L (e₀ w))) = _
      rw [L.symm_apply_apply]
      change f x w • extChartAt (𝓡 n) x w = _
      rw [hw, Pi.one_apply, one_smul]
    have hc := mfderiv_comp (I' := 𝓡 (Module.finrank ℝ W)) y
      P.differentiableAt.mdifferentiableAt (hL.mdifferentiableAt (by simp))
    rw [heq.mfderiv_eq] at hc
    intro a b hab
    refine (isInvertible_mfderiv_extChartAt (I := 𝓡 n)
      (by rwa [extChartAt_source])).injective ?_
    rw [hc]
    exact congrArg (mfderiv (𝓡 (Module.finrank ℝ W)) (𝓡 n) P ((L ∘ e₀) y)) hab

/-- **A nonempty compact set has a neighbourhood that is a smooth retract** of an open set of a
Euclidean space. -/
theorem exists_smooth_retraction_near_compact {K : Set M} (hK : IsCompact K)
    (hne : K.Nonempty) :
    ∃ M' : Opens M, K ⊆ M' ∧ ∃ (N : ℕ) (ι : M' → EuclideanSpace ℝ (Fin N))
      (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → M'),
      ContMDiff (𝓡 n) (𝓡 N) ∞ ι ∧ IsOpen U ∧ ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U ∧
        (∀ x, ι x ∈ U) ∧ ∀ x, r (ι x) = x := by
  classical
  have := _root_.Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 n)
  obtain ⟨C, hC, hKC⟩ := exists_compact_superset hK
  obtain ⟨N, e, he, hinj, hd⟩ := exists_smooth_embedding_on_compact (n := n) hC
  have hCne : C.Nonempty := hne.mono (hKC.trans interior_subset)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : Nonempty C := hCne.to_subtype
  have hmin : ∀ x, ∃ y : C, ∀ y' : C, ‖x - e y‖ ≤ ‖x - e y'‖ := fun x => by
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (f := fun y : C => ‖x - e y‖)
      (continuous_const.sub (he.continuous.comp continuous_subtype_val)).norm.continuousOn
    exact ⟨y, fun y' => hy (mem_univ y')⟩
  choose r hr using hmin
  let M' : Opens M := ⟨interior C, isOpen_interior⟩
  have hloc : ∀ y₀ : M', ∀ᶠ x in 𝓝 (e y₀.1),
      ContMDiffAt (𝓡 N) (𝓡 n) ∞ (fun x => (r x : M)) x ∧ (r x : M) ∈ M' := by
    intro y₀
    set c := extChartAt (𝓡 n) y₀.1
    let T : Set (EuclideanSpace ℝ (Fin n)) := c.target ∩ c.symm ⁻¹' interior C
    have hT : IsOpen T := (continuousOn_extChartAt_symm y₀.1).isOpen_inter_preimage
      (isOpen_extChartAt_target y₀.1) isOpen_interior
    have hu₀ : c y₀.1 ∈ T := ⟨mem_extChartAt_target y₀.1, by
      change c.symm (c y₀.1) ∈ interior C
      rw [c.left_inv (mem_extChartAt_source y₀.1)]
      exact y₀.2⟩
    have hφ : ContDiffOn ℝ ∞ (e ∘ c.symm) T :=
      (contMDiffOn_iff_contDiffOn.1
        (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀.1))).mono inter_subset_left
    have hA : Injective (fderiv ℝ (e ∘ c.symm) (c y₀.1)) := by
      have h := hd y₀.1 (interior_subset y₀.2)
      rw [(he.mdifferentiableAt (by simp)).mfderiv] at h
      simp [writtenInExtChartAt, chartAt_self_eq] at h
      exact h
    obtain ⟨V, B, hV, hB, hy₀V, hy₀B, hBT, σ, hσ⟩ :=
      BordismConstruction.NearestPoint.analytic _ _ hT _ hu₀ hφ hA
    obtain ⟨δ, hδ, hnear⟩ := BordismConstruction.NearestPoint.near (fun y : C => e y)
      (he.continuous.comp continuous_subtype_val) (fun y y' h => Subtype.ext (hinj y.2 y'.2 h))
      ⟨y₀.1, interior_subset y₀.2⟩ _
      (((continuousOn_extChartAt y₀.1).isOpen_inter_preimage
        (isOpen_extChartAt_source y₀.1) hB).preimage continuous_subtype_val)
      ⟨mem_extChartAt_source y₀.1, hy₀B⟩
    have hgood : ∀ x ∈ V ∩ Metric.ball (e y₀.1) δ,
        (r x : M) = c.symm (σ x) ∧ ContDiffAt ℝ ∞ σ x ∧ σ x ∈ T := by
      intro x hx
      obtain ⟨hs, hB'⟩ := hnear x hx.2 (r x) (hr x)
      obtain ⟨h1, h2⟩ := hσ x hx.1 _ hB'
        (BordismConstruction.NearestPoint.grad_eq_zero _ _ hT x _ (hBT hB')
          ((hφ.contDiffAt (hT.mem_nhds (hBT hB'))).differentiableAt (by simp)) fun v hv => by
            simp only [Function.comp_apply]
            rw [c.left_inv hs]
            exact hr x ⟨c.symm v, interior_subset hv.2⟩)
      rw [h1, c.left_inv hs]
      exact ⟨rfl, h2, hBT hB'⟩
    have hnhds : V ∩ Metric.ball (e y₀.1) δ ∈ 𝓝 (e y₀.1) := by
      refine (hV.inter Metric.isOpen_ball).mem_nhds ⟨?_, Metric.mem_ball_self hδ⟩
      have h : c.symm (c y₀.1) = y₀.1 := c.left_inv (mem_extChartAt_source y₀.1)
      simpa only [Function.comp_apply, h] using hy₀V
    filter_upwards [hnhds] with x hx
    obtain ⟨hrx, hσx, hσT⟩ := hgood x hx
    refine ⟨((((contMDiffOn_extChartAt_symm y₀.1).mono inter_subset_left).contMDiffAt
      (hT.mem_nhds hσT)).comp x hσx.contMDiffAt).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [(hV.inter Metric.isOpen_ball).mem_nhds hx] with z hz
      exact (hgood z hz).1
    · rw [hrx]
      exact hσT.2
  obtain ⟨p, hp⟩ := hne
  let p₀ : M' := ⟨p, hKC hp⟩
  refine ⟨M', hKC, N, fun y => e y.1,
    interior {x | ContMDiffAt (𝓡 N) (𝓡 n) ∞ (fun x => (r x : M)) x ∧ (r x : M) ∈ M'},
    fun x => if h : (r x : M) ∈ M' then ⟨r x, h⟩ else p₀, he.comp contMDiff_subtype_val,
    isOpen_interior, fun x hx => ?_, fun y => mem_interior_iff_mem_nhds.2 (hloc y), fun y => ?_⟩
  · have hx' := interior_subset hx
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
      (hx'.1.contMDiffWithinAt.congr (fun z hz => ?_) ?_)
    · simp only [Function.comp_apply, dif_pos (interior_subset hz).2]
    · simp only [Function.comp_apply, dif_pos hx'.2]
  · have h := hr (e y.1) ⟨y.1, interior_subset y.2⟩
    rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero, eq_comm] at h
    have hy : (r (e y.1) : M) = y.1 := hinj (r (e y.1)).2 (interior_subset y.2) h
    change (if h : (r (e y.1) : M) ∈ M' then ⟨r (e y.1), h⟩ else p₀) = y
    rw [dif_pos (by rw [hy]; exact y.2)]
    exact Subtype.ext hy

end StableMappingClass.Recon
