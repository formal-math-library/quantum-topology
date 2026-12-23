/-
Contact forms and their derivatives in a frame.
-/
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord
import Canon.Lemmas.Manifold.FormAlongMap
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.Chambers.OrthonormalFrame
import Canon.Lemmas.SeibergWitten.LargeField.ChangedFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.AdjustedFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord.Basic

/-!
# One-forms in a frame

A one-form on a three-manifold and its derivative have components in every frame.  From them we
construct orthonormal frames of contact forms near a given frame.

## Main definitions

* `SeibergWitten.VortexSurface.formField e β`, `SeibergWitten.VortexSurface.curlField e β`: the
  components.
* `SeibergWitten.VortexSurface.frameState he e' β`: the components of `β` and of the frame `e'`.

## Main results

* `SeibergWitten.VortexSurface.exists_isReebFrame_adjust`: the adjusted frame is orthonormal.
* `SeibergWitten.VortexSurface.codifferential_curlField`: derivatives have no divergence.
* `SeibergWitten.VortexSurface.IsReebFrame.adjust_frameState`: orthonormal frames are not changed.
-/

open Manifold Manifold3 MeasureTheory Module Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A one-form on three vectors. -/
theorem oneForm_sum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E [⋀^Fin 1]→L[ℝ] ℝ) (b : Fin 3 → E) (a : Fin 3 → ℝ) :
    η (fun _ => ∑ k, a k • b k) = (fun k => η fun _ => b k) ⬝ᵥ a := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℝ, ∀ w, η (fun _ => w) = L w :=
    ⟨(ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm η, fun w => rfl⟩
  simp only [hL, map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]

/-- A two-form in three vectors. -/
theorem twoForm_sum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E [⋀^Fin 2]→L[ℝ] ℝ) (b : Fin 3 → E) (a c : Fin 3 → ℝ) :
    η ![∑ k, a k • b k, ∑ k, c k • b k] =
      (fun k => η ![b (k + 1), b (k + 2)]) ⬝ᵥ (a ⨯₃ c) := by
  obtain ⟨B, hB⟩ := EmbeddedContact.exists_pairing (E := E)
  have hs (u v : E) : B η u v = -B η v u := by rw [hB, hB, EmbeddedContact.form_swap]
  have h0 (u : E) : B η u u = 0 := by linarith [hs u u]
  simp only [← hB, Fin.sum_univ_three, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h0,
    hs (b 1) (b 0), hs (b 2) (b 1), hs (b 0) (b 2), cross_apply, Matrix.vec3_dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add, Fin.reduceAdd]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The values of a one-form on the fields of a frame. -/
def formField (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) (k : Fin 3) : ℝ :=
  β x fun _ => e k x

/-- The values of the derivative of a one-form on the fields of a frame. -/
def curlField (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) (k : Fin 3) : ℝ :=
  extDeriv (𝓡 3) β x ![e (k + 1) x, e (k + 2) x]

theorem contMDiff_formField (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hβ : IsSmoothForm (𝓡 3) β) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField e β) :=
  contMDiff_pi_space.2 fun k x => hβ.contMDiffAt_along (f := id) contMDiffAt_id fun _ =>
    contMDiffOn_univ.1 (he.contMDiffOn k) x

theorem contMDiff_curlField (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hβ : IsSmoothForm (𝓡 3) β) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (curlField e β) :=
  contMDiff_pi_space.2 fun k x => hβ.extDeriv.contMDiffAt_along (f := id) contMDiffAt_id fun i => by
    fin_cases i
    exacts [contMDiffOn_univ.1 (he.contMDiffOn (k + 1)) x,
      contMDiffOn_univ.1 (he.contMDiffOn (k + 2)) x]

/-- The components of the derivative of a one-form, from its values on all vectors. -/
theorem curlField_eq_of_extDeriv_apply {v : M → Fin 3 → ℝ}
    (h : ∀ (x : M) (a b : Fin 3 → ℝ), extDeriv (𝓡 3) β x
      ![∑ k, a k • e k x, ∑ k, b k • e k x] = v x ⬝ᵥ (a ⨯₃ b)) : curlField e β = v := by
  funext x k
  have h1 := h x (Pi.single (k + 1) 1) (Pi.single (k + 2) 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h1
  refine h1.trans ?_
  fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]

/-- The Reeb field in an orthonormal frame. -/
theorem IsReebFrame.curlField_eq {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {v : M → Fin 3 → ℝ} (h : IsReebFrame o he β v) : curlField e β = v :=
  curlField_eq_of_extDeriv_apply h.extDeriv_apply

/-- The one-form is one on the Reeb field. -/
theorem IsReebFrame.formField_dotProduct
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
    (h : IsReebFrame o he β v) (x : M) : formField e β x ⬝ᵥ v x = 1 :=
  (oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (β x) (fun k => e k x) (v x)).symm.trans
    (h.form_apply x)

/-- The components, in the frame `e`, of the derivative of the one-form `β`, of the one-form, and of
the frame `e'`. -/
def frameState (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  (curlField e β x, formField e β x, frameMatrix he e' x)

/-- The components of a one-form and its derivative in a frame, from those in another frame. -/
theorem frameData_frameMatrix (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {x : M}
    (h : frameMatrix he e' x 0 ⬝ᵥ (frameMatrix he e' x 1 ⨯₃ frameMatrix he e' x 2) ≠ 0) :
    frameData (frameMatrix he e' x) (curlField e' β x) (formField e' β x) =
      frameState he e' β x := by
  have h1 (k : Fin 3) := (sum_frameMatrix_smul he e' k x).symm
  have h2 : curlField e' β x = areaField (curlField e β x) (frameMatrix he e' x) :=
    funext fun k => by
      rw [curlField, h1, h1]
      exact twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) β x)
        (fun k => e k x) _ _
  have h3 : formField e' β x = fun k => formField e β x ⬝ᵥ frameMatrix he e' x k :=
    funext fun k => by
      rw [formField, h1]
      exact oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (β x) (fun k => e k x) _
  rw [h2, h3]
  exact frameData_eq h

/-- **Adjusted frames** are orthonormal frames of the one-form. -/
theorem exists_isReebFrame_adjust
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hβ : IsSmoothForm (𝓡 3) β) {u : M → Fin 3 → Fin 3 → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ u)
    (h1 : ∀ x, areaField (curlField e β x) (u x) ≠ 0)
    (h2 : ∀ x, formField e β x ⬝ᵥ curlField e β x ≠ 0)
    (h3 : ∀ x, 0 < (Matrix.of (adjust (curlField e β x, formField e β x, u x)).2).det) :
    ∃ he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun k x => ∑ j,
        (adjust (curlField e β x, formField e β x, u x)).2 k j • e j x) univ,
      IsReebFrame o he' β fun x => (adjust (curlField e β x, formField e β x, u x)).1 := by
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ∞ fun x =>
      adjust (curlField e β x, formField e β x, u x) := fun x =>
    (contDiffAt_adjust (q := (curlField e β x, formField e β x, u x)) (h1 x)
      (h2 x)).contMDiffAt.comp x (f := fun x => (curlField e β x, formField e β x, u x))
        ((contMDiff_curlField he hβ x).prodMk_space
          ((contMDiff_formField he hβ x).prodMk_space (hu x)))
  have h6 := contDiff_snd.comp_contMDiff h4
  have he' := SeibergWitten.isLocalFrameOn_sum_smul he
    (P := fun x => .of (adjust (curlField e β x, formField e β x, u x)).2)
    (fun i j => contMDiff_pi_space.1 (contMDiff_pi_space.1 h6 i) j) fun x => (h3 x).ne'.isUnit
  have h7 (x : M) (a : Fin 3 → ℝ) : ∑ k, a k • ∑ j,
      adjustedFrame (curlField e β x) (formField e β x) (u x) k j • e j x =
        ∑ j, (∑ k, a k • adjustedFrame (curlField e β x) (formField e β x) (u x) k) j • e j x := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨he', fun x => ?_, hβ, contDiff_fst.comp_contMDiff h4, fun x =>
    dotProduct_unitField (h1 x), fun x => ?_, fun x a b => ?_⟩
  · refine (orientation_eq_of_det_frameMatrix_pos _ he he' ?_).trans (ho x)
    rw [SeibergWitten.frameMatrix_eq_of_forall_eq_sum_smul he fun i => rfl]
    exact h3 x
  · simp only [adjust]
    rw [h7, sum_unitField_smul (h1 x)]
    refine (oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (β x) (fun k => e k x) _).trans ?_
    exact (dotProduct_smul _ _ _).trans (inv_mul_cancel₀ (h2 x))
  · simp only [adjust]
    rw [h7, h7]
    exact (twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) β x)
      (fun k => e k x) _ _).trans
      (dotProduct_cross_adjustedFrame a b)

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {v : M → Fin 3 → ℝ}

/-- The components of the derivative of a one-form. -/
theorem frameCurl_formField (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (k : Fin 3) (x : M) :
    Manifold.frameCurl he (fun k x => formField e α x k) k x = curlField e α x k := by
  have h1 : Manifold.ofFrame he (fun k x => formField e α x k) = α := funext fun x => by
    refine Manifold.FrameHodge.form_ext_frame he fun w => ?_
    have hw : (fun i => e (w i) x) = ![e (w 0) x] := funext fun i => by fin_cases i; rfl
    rw [hw, Manifold.ofFrame_apply_frame]
    exact congrArg (α x) (Matrix.vec_single_eq_const _).symm
  have h2 := Manifold.extDeriv_ofFrame_apply he
    (contMDiff_pi_space.1 (contMDiff_formField he hα)) (k + 1) (k + 2) x
  rw [h1] at h2
  exact h2.symm

/-- The derivative of a one-form has no divergence. -/
theorem codifferential_curlField [CompactSpace M] [T2Space M]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (x : M) :
    Manifold.FrameHodge.codifferential he (fun k x => curlField e α x k) x = 0 := by
  borelize M
  have h1 := Manifold.FrameHodge.codifferential_frameCurl he (contMDiff_formField he hα) x
  simpa only [frameCurl_formField he hα] using h1

/-- The components of a contact form, from those in an orthonormal frame. -/
theorem IsReebFrame.frameState_eq (h : IsReebFrame o he' α v)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x : M) :
    frameState he e' α x = frameData (Manifold.frameMatrix he e' x) (v x) (formField e' α x) := by
  rw [← h.curlField_eq]
  exact (frameData_frameMatrix he ((LargeField.triple_product_matrix _).trans_ne
    (Manifold.isUnit_det_frameMatrix he he' x).ne_zero)).symm

/-- Orthonormal frames are not changed. -/
theorem IsReebFrame.adjust_frameState (h : IsReebFrame o he' α v)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x : M) :
    adjust (frameState he e' α x) = (v x, Manifold.frameMatrix he e' x) := by
  have h1 := adjustedFrame_frameData ((LargeField.triple_product_matrix _).trans_ne
    (Manifold.isUnit_det_frameMatrix he he' x).ne_zero) (h.dotProduct_self x)
      (h.formField_dotProduct x)
  rw [h.frameState_eq he]
  exact Prod.ext h1.1 h1.2

theorem contMDiff_frameState (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) :
    ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ∞
      (frameState he e' α) :=
  (contMDiff_curlField he hα).prodMk_space ((contMDiff_formField he hα).prodMk_space
    (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      Manifold.contMDiff_frameMatrix he he' i j))

end SeibergWitten.VortexSurface
