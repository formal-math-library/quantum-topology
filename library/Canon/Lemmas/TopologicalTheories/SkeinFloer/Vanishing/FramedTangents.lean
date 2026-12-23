/-
The tangent frames of the values of words and the form on them.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.ChartMorse
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.WordVolume
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Tangent frames of the values of words

When words `w` undo words `v` which kill the relator, `wordFrame v w x` parametrises the tangent
space of the values of `v` at `x`, continuously in `x`; it is Lagrangian for the form, and the
volume read through `w` does not vanish on it.

## Main results

* `FarTopology.SkeinFloer.tangentConeAt_wordImage`: the tangent space.
* `FarTopology.SkeinFloer.twistedSurfaceForm_wordFrame`,
  `FarTopology.SkeinFloer.leftTangent_mem_range_wordFrame`: it is Lagrangian.
* `FarTopology.SkeinFloer.continuousAt_twistedSurfaceForm`: the form is continuous.
-/

open Matrix Filter Topology Set

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} (v : Fin g ⊕ Fin g → FreeGroup (Fin g)) (w : Fin g → FreeGroup (Fin g ⊕ Fin g))

/-- The frame of the tangent space of the values of the words at a point. -/
def wordFrame (x : SurfaceTuple g) : (Fin (g * 3) → ℂ) →L[ℂ] SurfaceTuple g :=
  (leftTangent x).comp (wordTangent v w x)

/-- The frame is continuous in the point. -/
theorem continuous_wordFrame : Continuous (wordFrame v w) := by
  refine continuous_clm_apply.2 fun a => ?_
  have h : Continuous fun x : SurfaceTuple g => wordTangent v w x a :=
    (continuous_iff_continuousAt.2 fun x => ((analyticAt_wordDifferential v _).comp
      (analyticAt_wordMap w x)).continuousAt).clm_apply continuous_const
  refine continuous_pi fun s => continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun x : SurfaceTuple g =>
    (Matrix.of (x s) * Matrix.of (tracelessArray (wordTangent v w x a s))) i j
  exact (Continuous.matrix_mul (A := fun x : SurfaceTuple g => Matrix.of (x s))
    (B := fun x => Matrix.of (tracelessArray (wordTangent v w x a s))) (continuous_apply s)
    (tracelessArray.continuous.comp ((continuous_apply s).comp h))).matrix_elem i j

/-- The form is continuous in the point and the vectors where the slice is defined. -/
theorem continuousAt_twistedSurfaceForm {P : Type*} [TopologicalSpace P]
    {x u u' : P → SurfaceTuple g} {p : P} (hx : ContinuousAt x p) (hu : ContinuousAt u p)
    (hu' : ContinuousAt u' p) (hC : commutatorProduct (x p) ∈ sliceDomain) :
    ContinuousAt (fun q => twistedSurfaceForm stabilise (x q) (u q) (u' q)) p := by
  have hd : ∀ (j : ℕ) {z : P → SurfaceTuple g}, ContinuousAt z p →
      ContinuousAt (fun q => prefixDeriv j (x q) (z q)) p := fun j z hz => by
    have h₁ : ContinuousAt (fun q => fderiv ℂ (prefixArray j) (x q) (z q)) p :=
      ((analyticAt_prefixArray hC j).fderiv.continuousAt.comp hx).clm_apply hz
    have h₂ : ContinuousAt (fun q => (Matrix.of (prefixArray j (x q))).adjugate) p :=
      (continuous_id.matrix_adjugate.continuousAt.comp
        ((analyticAt_prefixArray hC j).continuousAt.comp hx) :)
    exact ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (f := fun q => (Matrix.of (fderiv ℂ (prefixArray j) (x q) (z q)),
        (Matrix.of (prefixArray j (x q))).adjugate)) (h₁.prodMk h₂) :)
  have he : ∀ (i j : ℕ) {z z' : P → SurfaceTuple g}, ContinuousAt z p → ContinuousAt z' p →
      ContinuousAt (fun q => matrixTrace (prefixDeriv i (x q) (z q) *
        prefixDeriv j (x q) (z' q))) p := fun i j _ _ hz hz' =>
    ((continuous_fst.matrix_mul continuous_snd).matrix_trace.continuousAt.comp
      ((hd i hz).prodMk (hd j hz')) :)
  have hev : ∀ᶠ q in 𝓝 p, commutatorProduct (x q) ∈ sliceDomain :=
    ((continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (analyticAt_commutatorProduct (x p) i j).continuousAt :
        ContinuousAt (commutatorProduct (g := g)) (x p)).comp hx).preimage_mem_nhds
      (sliceDomain_mem_nhds hC)
  exact ContinuousAt.congr (continuousAt_const.mul (tendsto_finsetSum _ fun j _ =>
    (he j (j + 1) hu hu').sub (he j (j + 1) hu' hu)))
    (hev.mono fun q hq => (twistedSurfaceForm_eq_sum_edgeForm hq (u q) (u' q)).symm)

variable {v w} (hv : FreeGroup.lift v (Surface.surfaceRelator g) = 1)
  (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j) {x : SurfaceTuple g} (hx : x ∈ wordImage v)

include hw hx in
/-- The frame is the derivative of the germ. -/
theorem wordFrame_eq_fderiv : wordFrame v w x = fderiv ℂ (wordGerm v w x) 0 :=
  ContinuousLinearMap.ext fun b => (fderiv_wordGerm hw hx b).symm

include hw hx in
/-- **The tangent space of the values is the range of the frame.** -/
theorem tangentConeAt_wordImage :
    tangentConeAt ℂ (wordImage v) x = range (wordFrame v w x) := by
  rw [wordFrame_eq_fderiv hw hx]
  refine Subset.antisymm (fun u hu => exists_fderiv_wordGerm_eq hw hx hu) ?_
  rintro _ ⟨b, rfl⟩
  have hline : HasDerivAt (fun t : ℂ => t • b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const b
  have hg := (zero_smul ℂ b).symm ▸ (analyticAt_wordGerm v w x).differentiableAt.hasFDerivAt
  have h := mem_tangentConeAt_of_curve (hg.comp_hasDerivAt (0 : ℂ) hline)
    ((hline.continuousAt.tendsto.congr fun _ => rfl).eventually
      ((zero_smul ℂ b).symm ▸ eventually_wordGerm_mem hw hx))
  simpa [wordGerm_zero hw hx] using h

include hv hw hx in
/-- The frame is isotropic. -/
theorem twistedSurfaceForm_wordFrame (a b : Fin (g * 3) → ℂ) :
    twistedSurfaceForm stabilise x (wordFrame v w x a) (wordFrame v w x b) = 0 := by
  obtain ⟨hdet, hx'⟩ := det_wordMap_of_mem hw hx
  have hd : DifferentiableAt ℂ (fun b => translate (wordMap w x) (blockEquiv g b)) 0 :=
    DifferentiableAt.comp (g := translate (wordMap w x)) (0 : Fin (g * 3) → ℂ)
      ((map_zero (blockEquiv g)).symm ▸ (hasFDerivAt_translate (wordMap w x)).differentiableAt)
      (blockEquiv g).differentiableAt
  have h := twistedSurfaceForm_fderiv_wordMap hv hw hd
    (eventually_det_translate (y := fun _ => wordMap w x) (blockEquiv g).continuous.continuousAt
      (map_zero _) (Eventually.of_forall fun _ => hdet)) a b
  rw [map_zero, translate_zero, hx'] at h
  rw [wordFrame_eq_fderiv hw hx]
  exact h

include hw hx in
/-- The volume read through the inverse words does not vanish on the frame. -/
theorem wordVolume_wordFrame_ne_zero :
    wordVolume w x (fun j => wordFrame v w x (Pi.single j 1)) ≠ 0 := by
  have h := (eventually_wordVolume_wordGerm_ne_zero hw hx).self_of_nhds
  rwa [wordGerm_zero hw hx, ← wordFrame_eq_fderiv hw hx] at h

include hv hw hx in
/-- **The frame spans its orthogonal.** -/
theorem leftTangent_mem_range_wordFrame {η : Fin g ⊕ Fin g → Fin 3 → ℂ}
    (h : ∀ a, twistedSurfaceForm stabilise x (wordFrame v w x a) (leftTangent x η) = 0) :
    leftTangent x η ∈ range (wordFrame v w x) := by
  obtain ⟨hdetw, hx'⟩ := det_wordMap_of_mem hw hx
  have hdet : ∀ s, (Matrix.of (x s)).det = 1 := fun s => hx' ▸ det_wordMap hdetw s
  have hC : commutatorProduct x = 1 := hx' ▸ commutatorProduct_wordMap hv hdetw
  let T := (leftTangent x).toLinearMap
  let B : LinearMap.BilinForm ℂ (Fin g ⊕ Fin g → Fin 3 → ℂ) :=
    (twistedSurfaceForm stabilise x).compl₁₂ T T
  have halt : B.IsAlt := fun ξ => twistedSurfaceForm_isAlt stabilise x (T ξ)
  have htr : ∀ (δ : SurfaceTuple g) s, (letterVariation x δ s).trace =
      ((Matrix.of (x s)).adjugate * Matrix.of (δ s)).trace := fun δ s =>
    Matrix.trace_mul_comm _ _
  have hnd : B.Nondegenerate := halt.isRefl.nondegenerate_iff_separatingLeft.2 fun ξ hξ => by
    have hu : ∀ s, (letterVariation x (leftTangent x ξ) s).trace = 0 := fun s => by
      rw [htr, leftTangent_apply, ← Matrix.mul_assoc, adjugate_mul, hdet s, one_smul,
        Matrix.one_mul, trace_tracelessArray]
    have h0 := eq_zero_of_twistedSurfaceForm_eq_zero hdet hC hu fun δ hδ => by
      rw [← leftTangent_leftCoord hdet (δ := δ) fun s => by rw [← htr]; exact hδ s]
      exact hξ _
    rw [← leftCoord_leftTangent hdet ξ, h0, map_zero]
  let W := LinearMap.range (wordTangent v w x).toLinearMap
  have hinj : Function.Injective (wordTangent v w x) := fun a b hab =>
    (blockEquiv g).injective <| by
      have h' := congrArg (wordDifferential w (wordMap v (wordMap w x))) hab
      simpa [wordTangent, wordDifferential_leftInverse hw hdetw] using h'
  have hle : W ≤ B.orthogonal W := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact twistedSurfaceForm_wordFrame hv hw hx b a
  have hWo : W = B.orthogonal W := Submodule.eq_of_le_of_finrank_le hle <| by
    rw [LinearMap.BilinForm.finrank_orthogonal hnd W,
      show Module.finrank ℂ W = _ from LinearMap.finrank_range_of_inj hinj]
    simp [Module.finrank_pi_fintype]
    omega
  obtain ⟨a, ha⟩ : η ∈ W := by
    rw [hWo]
    rintro _ ⟨a, rfl⟩
    exact h a
  exact ⟨a, congrArg (leftTangent x) ha⟩

end FarTopology.SkeinFloer

end
