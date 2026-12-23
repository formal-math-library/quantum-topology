/-
The field of a plug in the pages is a gradient.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.GaugeClutch
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField

/-!
# The field in the pages

Where the function `height` of a plug is zero, its field is the gradient of the time on the lines
through the pages. So we know the exterior derivatives of its multiples.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.field_eq_frameDeriv`: the field is a gradient.
* `SeibergWitten.HeegaardPlug.PlugField.frameCurl_smul_field`: its multiples.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The scalar product with the field on the lines, where the height is zero. -/
theorem ExactField.IsProductAt.dotProduct_coord {F : ExactField o} {h : S → ℝ} {f : S × ℝ → M}
    {q : S × ℝ} (hf : F.IsProductAt h f q) (h0 : h =ᶠ[𝓝 q.1] fun _ => 0)
    (h1 : F.field (f q) ⬝ᵥ F.field (f q) = 1) (v : ℂ × ℝ) :
    F.field (f q) ⬝ᵥ F.coord (f q) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q v) = v.2 := by
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q
  let C : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ := (F.coord (f q)).toLinearMap
  have h2 (w : ℂ) : (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h q.1 w) = 0 := by
    rw [h0.mfderiv_eq, mfderiv_const]
    rfl
  have h3 : F.field (f q) ⬝ᵥ C (D (v.1, 0)) = 0 := by
    have h3 := congrArg Prod.fst (hf.leftMul_apply v.1)
    rw [ExactField.leftMul_eq] at h3
    simp only [h2] at h3
    exact neg_eq_zero.1 (h3.trans neg_zero)
  have h4 : C (D (0, 1)) = F.field (f q) :=
    (congrArg C hf.mfderiv_apply).trans (F.coord_vector _ _)
  have h5 : v = (v.1, 0) + v.2 • ((0, 1) : ℂ × ℝ) := by simp
  change F.field (f q) ⬝ᵥ C (D v) = v.2
  rw [h5, map_add, map_smul, map_add, map_smul, h4, dotProduct_add, dotProduct_smul, h3, h1]
  simp

variable {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : Set (S × ℝ)} {T L : ℝ} (F : PlugField o ι a b c thin T L) {x : S × ℝ}

/-- **The field in the pages** is the gradient of the time, where the height is zero. -/
theorem PlugField.field_eq_frameDeriv (hx : x ∈ F.page.source)
    (hF : F.toExactField.IsProductAt F.height F.page x)
    (h1 : F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) (h0 : F.height =ᶠ[𝓝 x.1] fun _ => 0)
    (k : Fin 3) : F.field (F.page x) k =
      frameDeriv F.frame k (fun y => (F.page.symm y).2) (F.page x) := by
  have hy := F.page.map_source hx
  have hd := F.isSmoothChart_page.mdifferentiable
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ :=
    mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) F.page.symm (F.page x)
  let A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page x
  have h2 : frameDeriv F.frame k (fun y => (F.page.symm y).2) (F.page x) =
      (B (F.frame k (F.page x))).2 := by
    have h3 := ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) (F.page.symm (F.page x))).comp _
      (hd.symm.mdifferentiableAt hy).hasMFDerivAt).mfderiv
    exact DFunLike.congr_fun h3 (F.frame k (F.page x))
  have h3 : A (B (F.frame k (F.page x))) = F.frame k (F.page x) := by
    have h4 := DFunLike.congr_fun (hd.comp_symm_deriv hy) (F.frame k (F.page x))
    rw [F.page.left_inv hx] at h4
    exact h4
  have h4 := hF.dotProduct_coord h0 h1 (B (F.frame k (F.page x)))
  have h5 : F.coord (F.page x) (F.frame k (F.page x)) = Pi.single k 1 := by
    rw [← F.coord_vector (F.page x) (Pi.single k 1)]
    simp [ExactField.vector, Pi.single_apply]
  rw [h2, ← h4]
  refine Eq.trans ?_ (congrArg (fun w => F.field (F.page x) ⬝ᵥ F.coord (F.page x) w) h3).symm
  rw [h5, dotProduct_single_one]

/-- **The exterior derivative** of a multiple of the field in the pages, in a frame that agrees with
the one of the plug. -/
theorem PlugField.frameCurl_smul_field [T2Space M] [SigmaCompactSpace M]
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hx : x ∈ F.page.source)
    (hF : ∀ᶠ y in 𝓝 x, F.toExactField.IsProductAt F.height F.page y ∧
      F.field (F.page y) ⬝ᵥ F.field (F.page y) = 1) (h0 : F.height =ᶠ[𝓝 x.1] fun _ => 0)
    (hee : ∀ᶠ y in 𝓝 (F.page x), ∀ k, e k y = F.frame k y) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (F.page x)) :
    (fun k => frameCurl he (fun i y => (f y • F.field y) i) k (F.page x)) =
      (fun k => frameDeriv e k f (F.page x)) ⨯₃ F.field (F.page x) := by
  have hy := F.page.map_source hx
  obtain ⟨t, ht, ht'⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) (f := fun y => (F.page.symm y).2)
    (x := F.page x) (eventually_of_mem (F.page.open_target.mem_nhds hy) fun y hy =>
      ((F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt (F.page.open_target.mem_nhds hy))).snd)
  have h1 (k : Fin 3) : (fun y => F.field y k) =ᶠ[𝓝 (F.page x)] frameDeriv e k t := by
    have h2 : ContinuousAt F.page.symm (F.page x) := F.page.continuousAt_symm hy
    have h3 : Tendsto F.page.symm (𝓝 (F.page x)) (𝓝 x) := by
      simpa only [ContinuousAt, F.page.left_inv hx] using h2
    filter_upwards [F.page.open_target.mem_nhds hy, h3.eventually hF, hee,
      h3.fst_nhds.eventually h0.eventuallyEq_nhds, ht'.eventuallyEq_nhds] with y h4 h5 h6 h7 h8
    have h9 := F.field_eq_frameDeriv (F.page.map_target h4) h5.1 h5.2 h7 k
    rw [F.page.right_inv h4] at h9
    rw [h9, frameDeriv, frameDeriv, h6, h8.mfderiv_eq]
    rfl
  have h2 (k : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (frameDeriv e k t) (F.page x) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) ht).mdifferentiableAt
      (by simp)
  have h3 (k : Fin 3) := HeegaardFloer.frameCurl_mul he hf h2 k
  have h4 : F.field (F.page x) = fun k => frameDeriv e k t (F.page x) :=
    funext fun k => (h1 k).self_of_nhds
  funext k
  refine (frameCurl_congr he (μ' := fun l y => f y * frameDeriv e l t y)
    (fun l => (h1 l).mono fun y hy => congrArg (f y * ·) hy) k).trans ?_
  rw [h3, frameCurl_frameDeriv he ht, h4, mul_zero, zero_add, cross_apply]
  fin_cases k <;> rfl

end SeibergWitten.HeegaardPlug
