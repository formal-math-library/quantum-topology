/-
The part outside the plug is a ball.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereCurve
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereBox
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Time

/-!
# The ball outside the plug

Outside the plug a three-manifold is a three-sphere without a box, so it is a ball.

## Main results

* `SeibergWitten.HeegaardPlug.isChartBall_compl`: the sphere without a ball is a ball.
* `SeibergWitten.HeegaardPlug.Plug.exists_isChartBall`: the part outside the plug.
-/

open Complex Filter Function HeegaardFloer Manifold Metric Module Set Topology
open HeegaardFloer.IsGeneratorSpinClass
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The three-sphere without a ball is a ball. -/
theorem isChartBall_compl
    {i : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hinj : Injective i) :
    IsChartBall (i '' ball 0 1)ᶜ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set e := stereographic' 3 v
  have he : IsSmoothChart (𝓡 3) (𝓡 3) e.symm := by
    have h : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      IsManifold.subset_maximalAtlas ⟨v, rfl⟩
    exact ⟨contMDiffOn_symm_of_mem_maximalAtlas h, contMDiffOn_of_mem_maximalAtlas h⟩
  have het : e.target = univ := stereographic'_target v
  have hsub (y) : y ∈ e.symm.source := het.ge (mem_univ y)
  obtain ⟨g, -, hg, -⟩ := exists_diffeomorph_sphere_eqOn_ball hi hinj (i' := e.symm)
    (fun y => he.isLocalDiffeomorphAt (hsub y)) fun y y' h => e.symm.injOn (hsub y) (hsub y') h
  have hv (y : EuclideanSpace ℝ (Fin 3)) :
      ⟪(v : EuclideanSpace ℝ (Fin 4)), e.symm y⟫_ℝ = (‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4) := by
    have h := stereographic'_symm_apply v y
    simp only at h
    rw [h, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, Submodule.norm_coe,
      LinearIsometryEquiv.norm_map,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (Submodule.coe_mem _)]
    ring
  have hcap : (i '' ball 0 1)ᶜ =
      g.symm '' {q | ⟪((-v :) : EuclideanSpace ℝ (Fin 4)), q⟫_ℝ ≤ 3 / 5} := by
    ext x
    have h1 : x ∈ (i '' ball 0 1)ᶜ ↔ ⟪-(v : EuclideanSpace ℝ (Fin 4)), g x⟫_ℝ ≤ 3 / 5 := ?_
    · exact h1.trans ⟨fun h => ⟨g x, h, g.symm_apply_apply x⟩, fun ⟨q, hq, h⟩ => by
        rw [← h, g.apply_symm_apply]
        exact hq⟩
    rw [mem_compl_iff, not_iff_comm, inner_neg_left, not_le, lt_neg]
    constructor
    · intro h
      have hx : g x ∈ e.source := by
        rw [stereographic'_source]
        intro h1
        rw [mem_singleton_iff.1 h1, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v] at h
        norm_num at h
      have h1 := hv (e (g x))
      rw [e.left_inv hx] at h1
      rw [h1, div_lt_iff₀ (by positivity)] at h
      have h2 : ‖e (g x)‖ < 1 := by nlinarith [norm_nonneg (e (g x))]
      refine ⟨e (g x), by simpa using h2, g.injective ?_⟩
      exact (hg _ (by simpa using h2.le)).trans (e.left_inv hx)
    · rintro ⟨y, hy, rfl⟩
      rw [hg y (ball_subset_closedBall hy), hv, div_lt_iff₀ (by positivity)]
      have h2 := mem_ball_zero_iff.1 hy
      nlinarith [norm_nonneg y]
  rw [hcap]
  exact FloerAnalysis.isChartBall_image g.symm
    (FloerAnalysis.SphereVectorField.isChartBall_cap (-v) (by norm_num) (by norm_num))

variable {M S : Type*} {X : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- The image of a ball. -/
theorem IsSmoothChart.isChartBall_image {f : OpenPartialHomeomorph X M}
    (hf : IsSmoothChart (𝓡 3) (𝓡 3) f) {B : Set X} (hB : IsChartBall B) (hBf : B ⊆ f.source) :
    IsChartBall (f '' B) := by
  obtain ⟨e, he, c, r, hr, hball, rfl⟩ := hB
  have h : IsSmoothChart (𝓡 3) (𝓡 3) (f.symm.trans e) :=
    IsSmoothChart.trans ⟨hf.contMDiffOn_symm, hf.contMDiffOn⟩
      ⟨contMDiffOn_of_mem_maximalAtlas he, contMDiffOn_symm_of_mem_maximalAtlas he⟩
  refine ⟨f.symm.trans e, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ h.contMDiffOn
    h.contMDiffOn_symm, c, r, hr, fun y hy => ⟨hball hy, hBf (mem_image_of_mem _ hy)⟩, ?_⟩
  rw [image_image]
  rfl

variable [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) X}

/-- **The part outside the plug** lies in a ball. -/
theorem Plug.exists_isChartBall [T2Space M] [CompactSpace X] [T2Space X] (P : Plug o ι a b c μ β)
    (hX : Nonempty (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β) (hβs : cylinder 1 0 3 ⊆ β.source) :
    ∃ B : Set M, IsChartBall B ∧ B ⊆ P.outer.target ∧
      (interior (core β P.outer))ᶜ ⊆ interior B := by
  obtain ⟨Φ⟩ := hX
  obtain ⟨κ, hκ, hκi, hκU, hκc⟩ := exists_box (r := 1 / 2) (s := 1 / 2) (t := 5 / 2) (by norm_num)
    (by norm_num) (isOpen_ball.prod isOpen_Ioo : IsOpen (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 3))
    (prod_mono (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by norm_num) (by norm_num)))
  have hκs (v) : κ v ∈ β.source :=
    hβs (prod_mono ball_subset_closedBall Ioo_subset_Icc_self (hκU v))
  set i : EuclideanSpace ℝ (Fin 3) → X := fun v => β (κ v)
  have hi : Continuous i := continuous_iff_continuousAt.2 fun v =>
    (β.continuousAt (hκs v)).comp (hκ v).contMDiffAt.continuousAt
  have hD : IsChartBall (i '' ball 0 1)ᶜ := by
    have h := FloerAnalysis.isChartBall_image Φ.symm (isChartBall_compl (i := Φ ∘ i)
      (fun v => ((hκ v).comp _ _ (hβ.isLocalDiffeomorphAt (hκs v))).comp _ _
        (Φ.isLocalDiffeomorph _))
      (Φ.injective.comp fun v w h => hκi (β.injOn (hκs v) (hκs w) h)))
    have h1 (A : Set X) : Φ.symm '' (Φ '' A)ᶜ = Aᶜ := by
      rw [← image_compl_eq (f := Φ) Φ.bijective, image_image]
      exact (image_congr fun x _ => Φ.symm_apply_apply x).trans (image_id' _)
    rwa [image_comp, h1] at h
  have hDs : (i '' ball 0 1)ᶜ ⊆ P.outer.source := by
    rw [P.outer_source, compl_subset_compl, ← image_image β κ]
    exact image_mono hκc
  have hO : IsOpen (i '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall 0 1).image hi).isClosed.isOpen_compl
  have hOD : (i '' closedBall 0 1)ᶜ ⊆ (i '' ball 0 1)ᶜ :=
    compl_subset_compl.2 (image_mono ball_subset_closedBall)
  refine ⟨_, P.isSmoothChart_outer.isChartBall_image hD hDs, ?_, fun y hy => ?_⟩
  · rw [← P.outer.image_source_eq_target]
    exact image_mono hDs
  · obtain ⟨x, -, hx, rfl⟩ := P.exists_of_notMem_interior_core hβs hy
    refine interior_maximal (image_mono hOD)
      (P.outer.isOpen_image_of_subset_source hO (hOD.trans hDs)) (mem_image_of_mem _ ?_)
    rintro ⟨v, -, rfl⟩
    exact hx (mem_image_of_mem _ (hκU v))

end SeibergWitten.HeegaardPlug
