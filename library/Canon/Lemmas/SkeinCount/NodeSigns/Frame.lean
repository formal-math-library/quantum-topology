/-
The sign of a frame in coordinates.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.Manifold.Orientation.PositiveFrame
import Canon.Lemmas.SkeinCount.Tangency.NormalDirection

/-!
# The sign of a frame in coordinates

The sign of a frame of an oriented threefold is that of the determinant of its vectors in
coordinates which preserve the orientation.

* `BareCurves.HasFrameSign.mul_det_mfderiv_pos`: any coordinates.
* `SkeinsOnBranes.BraneFamily.IsAdaptedChart.mul_det_pos`: the coordinates adapted to a brane.
* `SkeinsOnBranes.BraneFamily.IsAdaptedChart.mul_det_im_pos`: the imaginary parts of the vectors
  after an almost complex structure.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {n : N}
  {x y z : EuclideanSpace ℝ (Fin 3)} {k : ℤˣ} {A : Matrix (Fin 3) (Fin 3) ℝ}

/-- **The sign of a frame in coordinates.**  Coordinates which preserve the orientation carry the
vectors of a frame of the sign `k` to the rows of a matrix whose determinant has this sign. -/
theorem BareCurves.HasFrameSign.mul_det_mfderiv_pos (h : HasFrameSign o n x y z k)
    {f : N → Fin 3 → ℝ} (hf : o.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (SkeinsOnBranes.realFrame 3).orientation) f n)
    (hA : ∀ i, (show EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) f n) (![x, y, z] i) = A i) : 0 < k * A.det := by
  obtain ⟨b, hb, hdet⟩ := h
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ := mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) f n
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let L : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→ₗ[ℝ] ℝ :=
    (Pi.basisFun ℝ (Fin 3)).det.compLinearMap D.toLinearMap
  have h1 : 0 < L (b.reindex e) :=
    (Manifold.Orientation.preservesAt_ofModel_iff_det_pos finrank_euclideanSpace_fin
      (finrank_fin_fun ℝ) (b.reindex e) (by
        rw [← hb, show (b.reindex e).reindex (finCongr finrank_euclideanSpace_fin.symm) = b from
          DFunLike.ext _ _ fun i => by simp [e]]) (Pi.basisFun ℝ (Fin 3))).1 hf
  have h2 : L ![x, y, z] = A.det := by
    show (Pi.basisFun ℝ (Fin 3)).det (fun i => D (![x, y, z] i)) = A.det
    rw [Pi.basisFun_det_apply, funext hA]
    rfl
  have h3 : L ![x, y, z] = L (b.reindex e) * (b.reindex e).det ![x, y, z] :=
    DFunLike.congr_fun (L.eq_smul_basis_det (b.reindex e)) _
  rw [Basis.det_reindex] at h3
  rw [← h2, h3, mul_left_comm]
  exact mul_pos h1 hdet

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ}

/-- **The sign of a frame of the Lagrangian** of a brane is that of the determinant of its vectors
in adapted coordinates. -/
theorem BraneFamily.IsAdaptedChart.mul_det_pos (hΦ : B.IsAdaptedChart s U Φ)
    (φ : N ≃ₘ^∞⟮𝓡 3, IM⟯ M) (ho : o.Preserves B.orientation φ)
    (h : BareCurves.HasFrameSign o n x y z k) {p : X} (hn : B.map s (φ n) = p) (hp : p ∈ U)
    {v : Fin 3 → E} (hv : ∀ i, (show EuclideanSpace ℝ (Fin 3) →L[ℝ] E from
      mfderiv (𝓡 3) 𝓘(ℝ, E) (fun n => B.map s (φ n)) n) (![x, y, z] i) = v i)
    (hA : ∀ i, (show E →L[ℝ] Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ p) (v i) =
      realIncl (A i)) : 0 < k * A.det := by
  subst hn
  have hφ := φ.contMDiff.mdifferentiableAt (by simp) (x := n)
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) (fun n => B.map s (φ n)) n :=
    ((B.contMDiff_map_time s).mdifferentiableAt (by simp) (x := φ n)).comp n hφ
  have h1 := realCoord.hasMFDerivAt.comp n
    ((hΦ.isPointChart.mdifferentiableAt hp).hasMFDerivAt.comp n hi.hasMFDerivAt)
  refine h.mul_det_mfderiv_pos ((hΦ.preservesAt_map hp).comp (ho n)
    ((hΦ.contMDiffAt_lagrangianCoord hp).mdifferentiableAt (by simp)) hφ) fun i => ?_
  refine (DFunLike.congr_fun h1.mfderiv _).trans
    ((congrArg realCoord ?_).trans (realCoord_realIncl (A i)))
  exact (congrArg _ (hv i)).trans (hA i)

omit [IsManifold (𝓡 3) ∞ N] in
/-- In adapted coordinates the vectors tangent to the Lagrangian are real. -/
theorem BraneFamily.IsAdaptedChart.im_mfderiv_map (hΦ : B.IsAdaptedChart s U Φ)
    (φ : N ≃ₘ^∞⟮𝓡 3, IM⟯ M) (hn : B.map s (φ n) ∈ U) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    ((show E →L[ℝ] Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s (φ n)))
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] E from
        mfderiv (𝓡 3) 𝓘(ℝ, E) (fun n => B.map s (φ n)) n) x) j).im = 0 := by
  have h1 := DFunLike.congr_fun (mfderiv_comp (I := 𝓡 3) (I' := IM) (I'' := 𝓘(ℝ, E)) n
    ((B.contMDiff_map_time s).mdifferentiableAt (by simp) (x := φ n))
    (φ.contMDiff.mdifferentiableAt (by simp) (x := n))) x
  exact (congrArg (fun z : Fin 3 → ℂ => (z j).im) ((congrArg _ h1).trans
    (hΦ.mfderiv_map_eq_realIncl hn _))).trans (realIncl_im _ _)

/-- The sign of a frame of the Lagrangian of a brane is that of the determinant of the imaginary
parts, in adapted coordinates, of its vectors after the almost complex structure. -/
theorem BraneFamily.IsAdaptedChart.mul_det_im_pos (hΦ : B.IsAdaptedChart s U Φ)
    (φ : N ≃ₘ^∞⟮𝓡 3, IM⟯ M) (ho : o.Preserves B.orientation φ)
    (h : BareCurves.HasFrameSign o n x y z k) {p : X} (hn : B.map s (φ n) = p) (hp : p ∈ U)
    {v : Fin 3 → E} (hv : ∀ i, (show EuclideanSpace ℝ (Fin 3) →L[ℝ] E from
      mfderiv (𝓡 3) 𝓘(ℝ, E) (fun n => B.map s (φ n)) n) (![x, y, z] i) = v i)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJ : (σ s).IsTamed J)
    (hJB : B.IsCompatible s J) : 0 < k * (Matrix.of fun i j =>
      ((show E →L[ℝ] Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ p)
        ((show E →L[ℝ] E from J p) (v i)) j).im).det := by
  subst hn
  obtain ⟨-, K, -, hK, -, -, -, hdet⟩ := hΦ.exists_model hJ hJB hp
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i => realCoord
    ((show E →L[ℝ] Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s (φ n))) (v i))
  have hA (i) : (show E →L[ℝ] Fin 3 → ℂ from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s (φ n))) (v i) = realIncl (A i) := by
    refine (realIncl_realCoord fun j => ?_).symm
    rw [← hv]
    exact hΦ.im_mfderiv_map φ hp _ j
  have h1 := mul_pos (hΦ.mul_det_pos φ ho h rfl hp hv hA) hdet
  rw [mul_assoc, ← Matrix.det_transpose (Matrix.of fun i j => (K (Pi.single j 1) i).im),
    ← Matrix.det_mul] at h1
  refine h1.trans_eq (congrArg (fun N : Matrix (Fin 3) (Fin 3) ℝ => (k : ℝ) * N.det) ?_)
  ext i j
  have h2 (a : Fin 3 → ℝ) : ∑ l, a l * (K (Pi.single l 1) j).im = (K (realIncl a) j).im := by
    have h3 : realIncl a = ∑ l, a l • Pi.single (M := fun _ => ℂ) l (1 : ℂ) := by
      funext k
      apply Complex.ext <;> fin_cases k <;> simp [realIncl, Fin.sum_univ_three]
    rw [h3, map_sum, Finset.sum_apply, Complex.im_sum]
    exact Finset.sum_congr rfl fun l _ => by simp
  exact (h2 _).trans (congrArg (fun z : Fin 3 → ℂ => (z j).im)
    ((congrArg K (hA i)).symm.trans (hK _)))

end SkeinsOnBranes

end
