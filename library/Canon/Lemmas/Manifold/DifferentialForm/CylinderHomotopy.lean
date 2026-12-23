/-
The homotopy formula on the cylinder over a manifold with boundary or corners.
-/
import Canon.Lemmas.Analysis.TranslationPrimitive
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Port.Notions.Manifold.ProductOrientation

/-!
# The homotopy formula with boundary and corners

`Manifold.exists_cylinderPrimitive`: for a closed form `σ` of positive degree on `M × ℝ`, where
`M` may have boundary and corners, the difference of the slices at `1` and `0` is the exterior
derivative of a smooth form, which vanishes on those vectors on which all the values
`σ (x, t) (∂ₜ, ·)` vanish.  In each product chart it is the translation primitive of `σ` along
the time.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ}

/-- A form on the cylinder over a manifold with corners read in a product chart. -/
theorem formInChartB_cylinder_corners
    (σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin q]→L[ℝ] ℝ) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) (t : ℝ) (v : Fin q → E × ℝ) :
    formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ (z, t) v =
      σ ((extChartAt I x₀).symm z, t) fun i =>
        ((tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) (v i).1,
          (v i).2) : E × ℝ) := by
  have hsymm : (extChartAt (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ))).symm (z, t) =
      ((extChartAt I x₀).symm z, t) := by
    rw [extChartAt_cylinder]
    rfl
  rw [formInChartB, hsymm]
  refine congrArg (σ ((extChartAt I x₀).symm z, t)) (funext fun i => ?_)
  set p := (extChartAt I x₀).symm z
  have hp : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hd : HasFDerivWithinAt (extChartAt I p ∘ (extChartAt I x₀).symm)
      (tangentCoordChange I x₀ p p) (range I) (extChartAt I x₀ p) :=
    hasFDerivWithinAt_tangentCoordChange ⟨hp, mem_extChartAt_source p⟩
  have hprod : HasFDerivWithinAt
      (Prod.map (extChartAt I p ∘ (extChartAt I x₀).symm) (id : ℝ → ℝ))
      ((tangentCoordChange I x₀ p p).prodMap (ContinuousLinearMap.id ℝ ℝ))
      (range I ×ˢ (univ : Set ℝ)) (extChartAt I x₀ p, t) :=
    (hd.comp (extChartAt I x₀ p, t) hasFDerivWithinAt_fst mapsTo_fst_prod).prodMk
      hasFDerivWithinAt_snd
  have hfun : ((extChartAt (I.prod 𝓘(ℝ)) (p, t)) ∘
        (extChartAt (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ))).symm : E × ℝ → E × ℝ) =
      Prod.map (extChartAt I p ∘ (extChartAt I x₀).symm) id := by
    rw [extChartAt_cylinder, extChartAt_cylinder]
    rfl
  have hpt : extChartAt (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) (p, t) =
      ((extChartAt I x₀ p, t) : E × ℝ) := by
    rw [extChartAt_cylinder]
    rfl
  have hr : range (I.prod 𝓘(ℝ)) = range I ×ˢ (univ : Set ℝ) := by
    rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
  show tangentCoordChange (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) (p, t) (p, t) (v i) = _
  rw [tangentCoordChange_def, hfun, hpt, hr, hprod.fderivWithin (UniqueDiffWithinAt.prod
    (I.uniqueDiffOn _ (extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hp)))
    uniqueDiffWithinAt_univ)]
  rfl

/-- **The homotopy formula.**  For a closed form of positive degree on the cylinder over a
manifold with boundary or corners the difference of the slices at `1` and `0` is the exterior
derivative of a form which vanishes on the vectors on which, at all times, the form with the time
direction inserted first does. -/
theorem exists_cylinderPrimitive
    {σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hσ : IsSmoothForm (I.prod 𝓘(ℝ)) σ) (hd : extDeriv (I.prod 𝓘(ℝ)) σ = 0) :
    ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm I ζ ∧
      extDeriv I ζ = pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, (1 : ℝ))) σ -
        pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, (0 : ℝ))) σ ∧
      ∀ (x : M) (v : Fin q → E),
        (∀ t : ℝ, σ (x, t) (Fin.cons (0, 1) fun i => ((v i, 0) : E × ℝ)) = 0) → ζ x v = 0 := by
  set u : E × ℝ := (0, 1) with hu_def
  set β : M → E × ℝ → (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
    fun x₀ => formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ with hβ_def
  set F : M → E → E [⋀^Fin q]→L[ℝ] ℝ := fun x₀ z =>
    (ConvexPrimitive.translationPrimitive u (β x₀) (z, 0)).compContinuousLinearMap
      (ContinuousLinearMap.inl ℝ E ℝ) with hF_def
  set ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ := fun x =>
    show E [⋀^Fin q]→L[ℝ] ℝ from F x (extChartAt I x x) with hζ_def
  have hsm : ∀ x₀ : M, ContDiffOn ℝ ∞ (β x₀) ((extChartAt I x₀).target ×ˢ univ) := fun x₀ => by
    have h := hσ (x₀, (0 : ℝ))
    rwa [extChartAt_cylinder_target] at h
  have hshift : ∀ {S : Set E}, ∀ y ∈ S ×ˢ (univ : Set ℝ), y + u ∈ S ×ˢ (univ : Set ℝ) :=
    fun y hy => ⟨by simpa [hu_def] using hy.1, mem_univ _⟩
  -- the value of the primitive on vectors
  have hval : ∀ (x₀ : M) {z : E}, z ∈ (extChartAt I x₀).target → ∀ w : Fin q → E,
      F x₀ z w = ∫ t in (0 : ℝ)..1, σ ((extChartAt I x₀).symm z, t) (Fin.cons (0, 1) fun i =>
        ((tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) (w i),
          0) : E × ℝ)) := fun x₀ z hz w => by
    refine (ConvexPrimitive.translationPrimitive_apply (S := {z} ×ˢ (univ : Set ℝ))
      ((convex_singleton z).prod convex_univ) hshift
      ((hsm x₀).mono (prod_mono (singleton_subset_iff.2 hz) subset_rfl))
      (x := ((z, 0) : E × ℝ)) ⟨rfl, mem_univ _⟩ _).trans ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show ((z, 0) : E × ℝ) + t • u = (z, t) by simp [hu_def]]
    refine (formInChartB_cylinder_corners σ x₀ hz t _).trans ?_
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Prod.ext (map_zero _) rfl
    · rfl
  have hchart : ∀ (x₀ : M) {z : E}, z ∈ (extChartAt I x₀).target →
      formInChartB I x₀ ζ z = F x₀ z := fun x₀ z hz => by
    ext w
    rw [hval x₀ hz, formInChart_apply]
    refine (hval _ (mem_extChartAt_target ((extChartAt I x₀).symm z)) _).trans ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [extChartAt_to_inv]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Prod.ext (tangentCoordChange_self (mem_extChartAt_source _)) rfl
  -- a convex piece of the range around the coordinates of a point
  have hloc : ∀ x : M, ∃ C : Set E, Convex ℝ C ∧ UniqueDiffOn ℝ C ∧ extChartAt I x x ∈ C ∧
      C ∈ 𝓝[range I] (extChartAt I x x) ∧ C ⊆ range I ∧ C ⊆ (extChartAt I x).target ∧
      extChartAt I x x ∈ closure (interior C) := fun x => by
    obtain ⟨δ, hδ, hsub⟩ :=
      Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
    refine ⟨ball (extChartAt I x x) δ ∩ range I, (convex_ball _ _).inter I.convex_range, ?_,
      ⟨mem_ball_self hδ, mem_range_self _⟩,
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin,
      inter_subset_right, hsub, ?_⟩
    · rw [inter_comm]
      exact I.uniqueDiffOn.inter isOpen_ball
    · rw [interior_inter, isOpen_ball.interior_eq]
      exact isOpen_ball.inter_closure
        ⟨mem_ball_self hδ, I.range_subset_closure_interior (mem_range_self _)⟩
  have hF : ∀ x : M, ∀ C : Set E, Convex ℝ C → UniqueDiffOn ℝ C →
      C ⊆ (extChartAt I x).target → ContDiffOn ℝ ∞ (F x) C := fun x C hC hu hCt => by
    have hP := ConvexPrimitive.contDiffOn_translationPrimitive (hC.prod convex_univ)
      (hu.prod uniqueDiffOn_univ) hshift ((hsm x).mono (prod_mono hCt subset_rfl))
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp_contDiffOn
        (hP.comp (f := fun z : E => ((z, 0) : E × ℝ))
          ((contDiff_id.prodMk contDiff_const).contDiffOn) fun z hz => ⟨hz, mem_univ _⟩)
  refine ⟨ζ, isSmoothForm_of_forall_contDiffWithinAt fun x => ?_, funext fun x => ?_,
    fun x v hv => ?_⟩
  · obtain ⟨C, hC, hu, hxC, hCn, -, hCt, -⟩ := hloc x
    exact ((hF x C hC hu hCt _ hxC).congr (fun z hz => hchart x (hCt hz))
      (hchart x (hCt hxC))).mono_of_mem_nhdsWithin hCn
  · obtain ⟨C, hC, hu, hxC, hCn, hCr, hCt, hcl⟩ := hloc x
    set z₀ := extChartAt I x x with hz₀
    set S : Set (E × ℝ) := C ×ˢ univ
    have huS : UniqueDiffOn ℝ S := hu.prod uniqueDiffOn_univ
    have hr : range (I.prod 𝓘(ℝ)) = range I ×ˢ (univ : Set ℝ) := by
      rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
    have hβC : ContDiffOn ℝ ∞ (β x) S := (hsm x).mono (prod_mono hCt subset_rfl)
    have hclosed : ∀ y ∈ S, extDerivWithin (β x) S y = 0 := by
      rintro ⟨z, t⟩ hy
      have htar : ((z, t) : E × ℝ) ∈ (extChartAt (I.prod 𝓘(ℝ)) (x, (0 : ℝ))).target := by
        rw [extChartAt_cylinder_target]
        exact ⟨hCt hy.1, mem_univ t⟩
      have h : extDerivWithin (β x) (range (I.prod 𝓘(ℝ))) (z, t) = 0 := by
        rw [hβ_def, ← formInChart_extDeriv hσ (x, (0 : ℝ)) htar, hd, formInChart_zero]
        rfl
      have hd' : DifferentiableWithinAt ℝ (β x) (range (I.prod 𝓘(ℝ))) (z, t) :=
        (contDiffWithinAt_formInChart (x, (0 : ℝ)) htar
          (hσ.contDiffWithinAt _)).differentiableWithinAt (by simp)
      rw [extDerivWithin, fderivWithin_subset (hr ▸ prod_mono hCr subset_rfl) (huS _ hy) hd']
      exact h
    have hP := ConvexPrimitive.contDiffOn_translationPrimitive (hC.prod convex_univ) huS
      hshift hβC
    have hmain := ConvexPrimitive.extDerivWithin_translationPrimitive (hC.prod convex_univ) huS
      hshift hβC hclosed (x := ((z₀, 0) : E × ℝ)) ⟨hxC, mem_univ _⟩
    have hf : ∀ z ∈ C, fderivWithin ℝ (fun z : E => ((z, 0) : E × ℝ)) C z =
        ContinuousLinearMap.inl ℝ E ℝ := fun z hz =>
      (hasFDerivAt_prodMk_left z (0 : ℝ)).hasFDerivWithinAt.fderivWithin (hu z hz)
    have hpull := extDerivWithin_pullback (𝕜 := ℝ) (r := (∞ : WithTop ℕ∞))
      (f := fun z : E => ((z, 0) : E × ℝ))
      (s := C) (t := S) (x := z₀)
      (hP.differentiableOn (by simp) _ ⟨hxC, mem_univ _⟩)
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) hu
      hcl hxC
      fun z hz => ⟨hz, mem_univ _⟩
    have hlhs : extDeriv I ζ x = extDerivWithin (F x) C z₀ := by
      show extDerivWithin (formInChartB I x ζ) (range I) z₀ = _
      have he : formInChartB I x ζ =ᶠ[𝓝[range I] z₀] F x :=
        eventually_of_mem hCn fun z hz => hchart x (hCt hz)
      rw [he.extDerivWithin_eq_of_mem (mem_range_self _), extDerivWithin, extDerivWithin,
        fderivWithin_of_mem_nhdsWithin hCn (I.uniqueDiffOn z₀ (mem_range_self _))
          ((hF x C hC hu hCt).differentiableOn (by simp) z₀ hxC)]
    have hFeq : extDerivWithin (F x) C z₀ = extDerivWithin
        (fun z => (ConvexPrimitive.translationPrimitive u (β x) (z, 0)).compContinuousLinearMap
          (fderivWithin ℝ (fun z : E => ((z, 0) : E × ℝ)) C z)) C z₀ :=
      extDerivWithin_congr' (fun z hz => by simp only [hF_def, hf z hz]) hxC
    rw [hlhs, hFeq, hpull, hmain, hf z₀ hxC]
    ext v
    have hpt : ∀ t : ℝ, β x (z₀, t) (fun i => ((v i, 0) : E × ℝ)) =
        σ (x, t) fun i => ((v i, 0) : E × ℝ) := fun t => by
      refine (formInChartB_cylinder_corners σ x (mem_extChartAt_target x) t _).trans ?_
      rw [extChartAt_to_inv]
      congr 1
      funext i
      exact Prod.ext (tangentCoordChange_self (mem_extChartAt_source x)) rfl
    show β x ((z₀, 0) + u) (fun i => ((v i, 0) : E × ℝ)) -
      β x (z₀, 0) (fun i => ((v i, 0) : E × ℝ)) = _
    rw [show ((z₀, 0) : E × ℝ) + u = (z₀, 1) by simp [hu_def], hpt, hpt]
    refine Eq.trans ?_ (ContinuousAlternatingMap.sub_apply _ _ _).symm
    exact congrArg₂ (· - ·) (pullback_slice_apply σ 1 x v).symm (pullback_slice_apply σ 0 x v).symm
  · refine (hval x (mem_extChartAt_target x) v).trans ?_
    rw [show (fun t : ℝ => σ ((extChartAt I x).symm (extChartAt I x x), t)
      (Fin.cons (0, 1) fun i => ((tangentCoordChange I x ((extChartAt I x).symm (extChartAt I x x))
        ((extChartAt I x).symm (extChartAt I x x)) (v i), 0) : E × ℝ))) = fun _ => 0 from
      funext fun t => by
        rw [extChartAt_to_inv]
        refine Eq.trans (congrArg (σ (x, t)) (funext fun i => ?_)) (hv t)
        refine Fin.cases rfl (fun j => ?_) i
        exact Prod.ext (tangentCoordChange_self (mem_extChartAt_source x)) rfl]
    simp

end Manifold
