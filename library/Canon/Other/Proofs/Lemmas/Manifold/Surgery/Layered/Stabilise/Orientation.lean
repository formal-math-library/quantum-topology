import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Orientations of maps of products with the line keeping level zero

A local diffeomorphism of products of surfaces with the line which keeps level zero and its upper
side is as positive as the map of the surfaces at level zero.

## Main results

* `preservesOrientation_prod_real_iff`: the linear case;
* `preservesOrientationAt_prod_line_iff`: the case of manifolds.
-/

noncomputable section

open Module Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- A linear map keeping the level zero and its upper side is as positive as its restriction. -/
theorem preservesOrientation_prod_real_iff
    {L : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ}
    {A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)} (hL : ∀ v, L (v, 0) = (A v, 0))
    (hd : 0 < (L (0, 1)).2)
    (o o' : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    PreservesOrientation L (prodOrientation o realOrientation)
        (prodOrientation o' realOrientation) ↔ PreservesOrientation A o o' := by
  set b := finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  have hdet : LinearMap.det L = LinearMap.det A * (L (0, 1)).2 := by
    rw [← LinearMap.det_toMatrix (b.prod (Basis.singleton Unit ℝ)),
      ← LinearMap.det_toMatrix b A]
    have : LinearMap.toMatrix (b.prod (Basis.singleton Unit ℝ))
      (b.prod (Basis.singleton Unit ℝ)) L =
        Matrix.fromBlocks (LinearMap.toMatrix b b A)
          (Matrix.of fun i _ => b.repr (L (0, 1)).1 i) 0 (Matrix.of fun _ _ => (L (0, 1)).2) := by
      ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, hL]
    rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (n := Unit)]
    rfl
  have hself : ∀ o, PreservesOrientation L (prodOrientation o realOrientation)
      (prodOrientation o realOrientation) ↔ PreservesOrientation A o o := fun o => by
    rw [preservesOrientation_self_iff_det_pos, preservesOrientation_self_iff_det_pos, hdet,
      mul_pos_iff_of_pos_right hd]
  have hne : Function.Bijective L ↔ Function.Bijective A := by
    rw [← Module.End.isUnit_iff, ← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det,
      LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero, hdet,
      mul_ne_zero_iff, and_iff_left hd.ne']
  rcases preservesOrientation_or_neg (A := LinearMap.id)
    Function.bijective_id o o' with h | h
  · obtain rfl := (preservesOrientation_id o).unique h
    exact hself o
  · have ho : o' = -o := by
      rw [(preservesOrientation_id o).unique h]
      exact (neg_neg o').symm
    rw [ho, prodOrientation_neg_left]
    constructor <;> intro hp
    · refine (preservesOrientation_or_neg (hne.1 hp.bijective) o o).resolve_left fun h => ?_
      exact ((hself o).2 h).not_neg hp
    · refine (preservesOrientation_or_neg (hne.2 hp.bijective) _ _).resolve_left fun h => ?_
      exact ((hself o).1 h).not_neg hp

variable {F F' : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F'] (o : ManifoldOrientation (𝓡 2) F) (o' : ManifoldOrientation (𝓡 2) F')

/-- A map of products with the line keeping level zero and its upper side near a point preserves
orientations there if and only if the map of the surfaces does. -/
theorem preservesOrientationAt_prod_line_iff {f : F' × ℝ → F × ℝ} {ι : F' → F} {q : F'}
    (hf : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ f (q, 0))
    (h0 : ∀ᶠ q' in 𝓝 q, f (q', 0) = (ι q', 0))
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (f (q, t)).2) :
    PreservesOrientationAt (o'.prod ManifoldOrientation.real) (o.prod ManifoldOrientation.real) f
        (q, 0) ↔ PreservesOrientationAt o' o ι q := by
  set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) f (q, 0)
  have hfd : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) f (q, 0) L :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  set i₁ := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  set i₂ := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  set p₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  set p₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hline : HasMFDerivAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (fun q' : F' => f (q', 0)) q (L.comp i₁) :=
    hfd.comp q ((hasMFDerivAt_id q).prodMk (hasMFDerivAt_const (0 : ℝ) q))
  have hι : HasMFDerivAt (𝓡 2) (𝓡 2) ι q (p₁.comp (L.comp i₁)) :=
    ((hasMFDerivAt_fst _).comp q hline).congr_of_eventuallyEq
      (h0.mono fun q' hq' => by simp [hq'])
  have hA : differential (𝓡 2) (𝓡 2) ι q = p₁.comp (L.comp i₁) := hι.mfderiv
  have hzero : p₂.comp (L.comp i₁) = 0 :=
    hasMFDerivAt_unique ((hasMFDerivAt_snd _).comp q hline)
      ((hasMFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq
        (h0.mono fun q' hq' => by simp [hq']))
  have hL : ∀ v, L (v, 0) = ((p₁.comp (L.comp i₁)) v, 0) := fun v =>
    Prod.ext rfl (ContinuousLinearMap.ext_iff.1 hzero v)
  have hd : 0 < (L (0, 1)).2 := by
    have hvert : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (f (q, t)).2) 0 (p₂.comp (L.comp i₂)) :=
      (hasMFDerivAt_snd _).comp (0 : ℝ)
        (hfd.comp (0 : ℝ) ((hasMFDerivAt_const q (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))))
    have hf' : HasFDerivAt (fun t : ℝ => (f (q, t)).2) (p₂.comp (L.comp i₂)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 hvert
    have hder : HasDerivAt (fun t : ℝ => (f (q, t)).2) (L (0, 1)).2 0 := hf'.hasDerivAt
    have hnn : 0 ≤ (L (0, 1)).2 := by
      refine ge_of_tendsto
        ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) self_notMem_Ioi).1
        (hder.hasDerivWithinAt (s := Ioi 0))) ?_
      filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
      simp only [slope, h0.self_of_nhds, sub_zero, vsub_eq_sub, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (le_of_lt ht0)) ht
    refine hnn.lt_of_ne fun h => ?_
    obtain ⟨w, hw⟩ := (bijective_differential hf (by simp)).2
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
    have e := congrArg Prod.snd (show L w = ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) from hw)
    rw [show (w : EuclideanSpace ℝ (Fin 2) × ℝ) = (w.1, 0) + w.2 • ((0 : EuclideanSpace ℝ (Fin 2)),
      (1 : ℝ)) from Prod.ext (by simp) (by simp), map_add, map_smul] at e
    simp [hL, ← h] at e
  simp only [PreservesOrientationAt, h0.self_of_nhds, ManifoldOrientation.prod_orient, hA]
  exact preservesOrientation_prod_real_iff (L := L.toLinearMap) hL hd _ _

end Canon
