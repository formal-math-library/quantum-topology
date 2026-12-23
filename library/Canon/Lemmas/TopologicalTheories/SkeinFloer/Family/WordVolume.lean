/-
The invariant volume form does not vanish on the germ of the values of words.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.WordImage

/-!
# The volume on the germ

When words `w` undo words `v`, the volume form read through `w` does not vanish on the tangent
frame of the germ of the values of `v`: the logarithmic derivatives of `w` along it are the
adjoint action of the tuple.

## Main results

* `FarTopology.SkeinFloer.eventually_wordVolume_wordGerm_ne_zero`
-/

open Matrix Filter Topology Set

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} {v : Fin g ⊕ Fin g → FreeGroup (Fin g)} {w : Fin g → FreeGroup (Fin g ⊕ Fin g)}
  (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j) {x : SurfaceTuple g} (hx : x ∈ wordImage v)

include hw hx in
/-- The logarithmic derivatives of the inverse words along the germ. -/
theorem wordDeriv_fderiv_wordGerm (a : Fin (g * 3) → ℂ) (r : Fin (g * 3)) :
    wordDeriv w x (fderiv ℂ (wordGerm v w x) 0 a) r =
      tracelessCoord (Matrix.of (leftTangent (wordMap w x) (blockEquiv g a)
        (finProdFinEquiv.symm r).1) * (Matrix.of (wordMap w x (finProdFinEquiv.symm r).1)).adjugate)
        (finProdFinEquiv.symm r).2 := by
  obtain ⟨hdet, -⟩ := det_wordMap_of_mem hw hx
  set j := (finProdFinEquiv.symm r).1
  set y := wordMap w x
  have hwj : HasFDerivAt (wordArray (w j)) (fderiv ℂ (wordArray (w j)) x) x :=
    ((analyticAt_pi_iff.1 (analyticAt_wordMap w x) j).differentiableAt :
      DifferentiableAt ℂ (wordArray (w j)) x).hasFDerivAt
  have hev : (fun b => wordArray (w j) (wordGerm v w x b)) =ᶠ[𝓝 0]
      fun b => translate y (blockEquiv g b) j :=
    (eventually_det_translate (y := fun _ : Fin (g * 3) → ℂ => y) (a := fun b => blockEquiv g b)
      (blockEquiv g).continuous.continuousAt (map_zero _)
      (Eventually.of_forall fun _ => hdet)).mono
      fun b hb => congrFun (wordMap_wordMap hw hb) j
  have hleft : HasFDerivAt (fun b => wordArray (w j) (wordGerm v w x b))
      ((fderiv ℂ (wordArray (w j)) x).comp (fderiv ℂ (wordGerm v w x) 0)) 0 :=
    HasFDerivAt.comp (g := wordArray (w j)) 0 ((wordGerm_zero hw hx).symm ▸ hwj)
      (analyticAt_wordGerm v w x).differentiableAt.hasFDerivAt
  have hright : HasFDerivAt (fun b : Fin (g * 3) → ℂ => translate y (blockEquiv g b) j)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => Fin 2 → Fin 2 → ℂ) j).comp
        ((leftTangent y).comp (blockEquiv g).toContinuousLinearMap)) 0 := by
    have h := HasFDerivAt.comp (g := translate y) (0 : Fin (g * 3) → ℂ)
      ((map_zero (blockEquiv g)).symm ▸ hasFDerivAt_translate y :
        HasFDerivAt (translate y) (leftTangent y) (blockEquiv g (0 : Fin (g * 3) → ℂ)))
      (blockEquiv g).hasFDerivAt
    exact hasFDerivAt_pi'.1 h j
  have hd := DFunLike.congr_fun (hleft.unique (hright.congr_of_eventuallyEq hev)) a
  change tracelessCoord (Matrix.of (fderiv ℂ (wordArray (w j)) x
    (fderiv ℂ (wordGerm v w x) 0 a)) * (Matrix.of (wordArray (w j) x)).adjugate) _ = _
  rw [show fderiv ℂ (wordArray (w j)) x (fderiv ℂ (wordGerm v w x) 0 a) = _ from hd]
  rfl

include hw hx in
/-- **The volume does not vanish on the germ.** -/
theorem eventually_wordVolume_wordGerm_ne_zero :
    ∀ᶠ b in 𝓝 0, wordVolume w (wordGerm v w x b)
      (fun j => fderiv ℂ (wordGerm v w x) b (Pi.single j 1)) ≠ 0 := by
  obtain ⟨hdet, -⟩ := det_wordMap_of_mem hw hx
  have hcont : ContinuousAt (fun b => wordVolume w (wordGerm v w x b)
      fun j => fderiv ℂ (wordGerm v w x) b (Pi.single j 1)) 0 :=
    (continuous_wordVolume w).continuousAt.comp (f := fun b => (wordGerm v w x b,
      fun j => fderiv ℂ (wordGerm v w x) b (Pi.single j 1)))
      ((analyticAt_wordGerm v w x).continuousAt.prodMk (continuousAt_pi.2 fun j =>
        (analyticAt_wordGerm v w x).fderiv.continuousAt.clm_apply continuousAt_const))
  refine hcont.eventually_ne ?_
  rw [wordGerm_zero hw hx]
  intro h0
  change Matrix.det (Matrix.of fun c : Fin (g * 3) =>
    wordDeriv w x (fderiv ℂ (wordGerm v w x) 0 (Pi.single c 1))) = 0 at h0
  obtain ⟨a, ha, ha0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  let L := wordDeriv w x ∘ₗ (fderiv ℂ (wordGerm v w x) 0).toLinearMap
  have hsum : L a = ∑ c, a c • L (Pi.single c 1) := by
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    simp only [map_smul]
  have hL : L a = 0 := by
    rw [hsum, ← ha0]
    ext r
    simp [Matrix.vecMul, dotProduct, L, Finset.sum_apply]
  refine ha ((blockEquiv g).map_eq_zero_iff.1 (funext fun j => ?_))
  set y := wordMap w x
  set Z := Matrix.of (tracelessArray (blockEquiv g a j))
  have hcoord : tracelessCoord (Matrix.of (y j) * Z * (Matrix.of (y j)).adjugate) = 0 := by
    funext i
    have h := (wordDeriv_fderiv_wordGerm hw hx a (finProdFinEquiv (j, i))).symm.trans
      (congrFun hL (finProdFinEquiv (j, i)))
    rwa [Equiv.symm_apply_apply, leftTangent_apply] at h
  have htr : (Matrix.of (y j) * Z * (Matrix.of (y j)).adjugate).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, adjugate_mul, hdet j, one_smul, Matrix.one_mul,
      trace_tracelessArray]
  have hZ : Z = 0 := by
    have h := tracelessArray_tracelessCoord htr
    rw [hcoord, map_zero] at h
    have h' := congrArg (fun M => (Matrix.of (y j)).adjugate * M * Matrix.of (y j)) h.symm
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, hdet j, one_smul, Matrix.one_mul,
      Matrix.mul_assoc, adjugate_mul, hdet j, one_smul, Matrix.mul_one] at h'
    rw [h']
    simp
  have := congrArg tracelessCoord hZ
  rwa [tracelessCoord_tracelessArray, map_zero] at this

end FarTopology.SkeinFloer
