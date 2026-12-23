import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Smooth maps from Euclidean space to the sphere of the same dimension

Such a map is a local diffeomorphism where its derivative in the ambient space is injective, and
it preserves orientations where its value followed by its partial derivatives is a positive frame.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

section LocalDiffeomorph

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → UnitSphere n}

/-- A map into the sphere is smooth on an open set when it is smooth there into the ambient
space. -/
theorem contMDiffOn_unitSphere {U : Set F} (hU : IsOpen U)
    (h : ContDiffOn ℝ ∞ (fun y => (g y).1) U) : ContMDiffOn 𝓘(ℝ, F) (𝓡 n) ∞ g U := fun x hx => by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  let U' : TopologicalSpace.Opens F := ⟨U, hU⟩
  have h1 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (fun y : U' => (g y).1) :=
    fun y => contMDiffAt_subtype_iff.2 ((h y.1 y.2).contDiffAt (hU.mem_nhds y.2)).contMDiffAt
  have h2 : ContMDiff 𝓘(ℝ, F) (𝓡 n) ∞ (fun y : U' => g y) :=
    h1.codRestrict_sphere (fun y : U' => (g y).2)
  exact (contMDiffAt_subtype_iff.1 (h2 ⟨x, hx⟩)).contMDiffWithinAt

/-- The differential of the inclusion of the sphere after that of a map into it is the derivative
of the map into the ambient space. -/
theorem differential_val_comp {x : F}
    {L : F →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hg : MDifferentiableAt 𝓘(ℝ, F) (𝓡 n) g x) (hL : HasFDerivAt (fun y => (g y).1) L x)
    (v : F) :
    differential (𝓡 n) (𝓡 (n + 1)) (Subtype.val : UnitSphere n → _) (g x)
      (differential 𝓘(ℝ, F) (𝓡 n) g x v) = L v := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hι := (contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin (n + 1)))
    (n := n)).mdifferentiableAt (x := g x) (by simp)
  exact (DFunLike.congr_fun (hasMFDerivAt_unique hL.hasMFDerivAt
    (hι.hasMFDerivAt.comp x hg.hasMFDerivAt)) v).symm

/-- Where the derivative into the ambient space is injective the differential is bijective. -/
theorem bijective_differential_unitSphere [FiniteDimensional ℝ F] {x : F}
    {L : F →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hg : MDifferentiableAt 𝓘(ℝ, F) (𝓡 n) g x) (hL : HasFDerivAt (fun y => (g y).1) L x)
    (hF : finrank ℝ F = n) (hi : Function.Injective L) :
    Function.Bijective (differential 𝓘(ℝ, F) (𝓡 n) g x) := by
  have hinj : Function.Injective (differential 𝓘(ℝ, F) (𝓡 n) g x) := fun v w hvw =>
    hi (by rw [← differential_val_comp hg hL, ← differential_val_comp hg hL, hvw])
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (differential 𝓘(ℝ, F) (𝓡 n) g x).toLinearMap) (by rw [hF, finrank_euclideanSpace_fin])).1
      hinj⟩

/-- An injective smooth map into the sphere with injective derivatives in the ambient space is a
local diffeomorphism. -/
theorem isLocalDiffeomorphAt_unitSphere [FiniteDimensional ℝ F] [Nonempty F]
    (hF : finrank ℝ F = n) {U : Set F} (hU : IsOpen U)
    (h : ContDiffOn ℝ ∞ (fun y => (g y).1) U) (hinj : InjOn g U)
    (hd : ∀ y ∈ U, Function.Injective (fderiv ℝ (fun y => (g y).1) y))
    {x : F} (hx : x ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F) (𝓡 n) ∞ g x :=
  isLocalDiffeomorphAt_of_injOn hU (contMDiffOn_unitSphere hU h) hinj
    (fun y hy => show Function.Bijective (differential 𝓘(ℝ, F) (𝓡 n) g y) from
      bijective_differential_unitSphere
      (((contMDiffOn_unitSphere hU h).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      (((h y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt hF (hd y hy))
    hx

end LocalDiffeomorph

variable {g : EuclideanSpace ℝ (Fin n) → UnitSphere n}

/-- A map into the sphere preserves the standard orientations at a point when the value there
followed by the partial derivatives is a positive frame of the ambient space. -/
theorem preservesOrientationAt_unitSphere_of_det {x : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hg : MDifferentiableAt (𝓡 n) (𝓡 n) g x) (hL : HasFDerivAt (fun y => (g y).1) L x)
    (hdet : 0 < (Matrix.of fun i j : Fin (n + 1) =>
      Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin (n + 1))) (g x).1
        (fun c => L (EuclideanSpace.single c 1)) j i).det) :
    PreservesOrientationAt (standardOrientation n) (ManifoldOrientation.sphere n) g x := by
  let v' : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin (n + 1))) (g x).1
      fun c => L (EuclideanSpace.single c 1)
  have hv : IsPositiveFrame (euclideanOrientation (n + 1))
      (v' ∘ Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ))) := by
    rw [euclideanOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex]
    convert hdet using 1
    rw [Basis.det_apply]
    congr 1
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    by_contra hne
    have hmul : Matrix.mulVec (Matrix.of fun i j : Fin (n + 1) => v' j i)
        (Fin.cons 0 fun c => w c) = 0 := by
      funext i
      have := congrArg (fun u : EuclideanSpace ℝ (Fin (n + 1)) => u i) hw
      rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v', mul_comm] using this
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet.ne' hmul
    refine hne (PiLp.ext fun c => ?_)
    simpa using congrFun hzero c.succ
  have hb := bijective_differential_unitSphere hg hL finrank_euclideanSpace_fin hi
  refine (preservesOrientationAt_or_neg hb).resolve_right fun hn => ?_
  set D := differential (𝓡 n) (𝓡 n) g x
  have hm := (preservesOrientation_id realOrientation).prodMap
    (show PreservesOrientation D.toLinearMap (euclideanOrientation n)
      (-sphereTangentOrientation (g x)) from hn)
  rw [prodOrientation_neg_right] at hm
  obtain ⟨h, h5⟩ := hm.comp (preservesOrientation_neg_iff.2
    (preservesOrientation_sphereNormalMap (g x)))
  let e := (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  let u : Fin (finrank ℝ ℝ) → ℝ := fun _ => 1
  let w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n) :=
    fun i => EuclideanSpace.single (Fin.cast e i) 1
  have hu : IsPositiveFrame realOrientation u := by
    convert isPositiveFrame_orientation_self ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)) using 1
    · rfl
    · funext i; simp [u]
  have hw : IsPositiveFrame (euclideanOrientation n) w := by
    convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr e.symm)) using 1
    all_goals first | rfl | (funext i; simp [w])
  have hpos := (h5 (prodFrame u w)).1
    ((isPositiveFrame_prodOrientation_iff _ _ _ _).2 (Or.inl ⟨hu, hw⟩))
  refine hpos.not_neg ?_
  have hnn : ∀ o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))), -(-o) = o := fun o => by
    induction o using Module.Ray.ind with | h f hf => simp [neg_rayOfNeZero]
  rw [hnn]
  convert hv using 1
  funext j
  obtain ⟨k, hk⟩ := (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin n))).surjective (Fin.cast h j)
  simp only [frameMap, Function.comp_apply, LinearMap.coe_comp, ← hk, prodFrame,
    Equiv.symm_apply_apply]
  have hval := congrArg Fin.val hk
  simp only [prodFrameEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hval
  rcases k with a | c
  · have hj : Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)) j = 0 := by
      have : (a : ℕ) < 1 := a.isLt.trans_eq (finrank_self ℝ)
      apply Fin.ext
      simp [finSumFinEquiv_apply_left] at hval
      simp; omega
    rw [hj]
    show (sphereNormalMap (g x)) (u a, D 0) = _
    simp [sphereNormalMap, u, v']
  · have hj : Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)) j =
        (Fin.cast e c).succ := by
      apply Fin.ext
      simp [finSumFinEquiv_apply_right, finrank_self] at hval
      simp; omega
    rw [hj]
    show (sphereNormalMap (g x)) (0, D (w c)) = _
    simp [sphereNormalMap, v', w, D, differential_val_comp hg hL]

/-- A map that preserves orientations at a point from Euclidean space takes the unit coordinate
vectors there to a positive frame. -/
theorem isPositiveFrame_of_preservesOrientationAt_standard {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    {o : ManifoldOrientation (𝓡 n) M} {f : EuclideanSpace ℝ (Fin n) → M}
    {x : EuclideanSpace ℝ (Fin n)} (h : PreservesOrientationAt (standardOrientation n) o f x) :
    IsPositiveFrame (o.orient (f x)) fun i => differential (𝓡 n) (𝓡 n) f x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
  obtain ⟨_, h⟩ := h
  refine (h fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1).1 ?_
  show IsPositiveFrame (euclideanOrientation n) _
  convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) using 1
  all_goals first | rfl | (funext i; simp)

end Canon

end
