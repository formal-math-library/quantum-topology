import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Frame spaces

The space with an action of the orthogonal group formed by the orthonormal frames of a Euclidean
vector bundle, through which tangential structures are written.
-/

open Bundle

namespace Canon

variable {n : ℕ}

/-- The action of an orthogonal matrix on a tuple of vectors, seen as a linear map out of `ℝⁿ`:
composition with the inverse matrix. -/
def frameSMul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → V) : Fin n → V :=
  fun j ↦ ∑ i, (g : Matrix (Fin n) (Fin n) ℝ) j i • v i

theorem frameSMul_one {V : Type*} [AddCommGroup V] [Module ℝ V] (v : Fin n → V) :
    frameSMul (1 : Matrix.orthogonalGroup (Fin n) ℝ) v = v := by
  funext j
  simp [frameSMul, Matrix.one_apply]

theorem frameSMul_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g h : Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → V) :
    frameSMul (g * h) v = frameSMul g (frameSMul h v) := by
  funext j
  simp only [frameSMul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  rfl

theorem orthonormal_frameSMul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : Matrix.orthogonalGroup (Fin n) ℝ) {v : Fin n → V} (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (frameSMul g v) := by
  rw [orthonormal_iff_ite]
  intro a b
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp g.2) a) b
  rw [Matrix.one_apply] at h
  rw [frameSMul, frameSMul, ← h, hv.inner_sum]
  simp [Matrix.mul_apply]

/-- An orthonormal frame of a vector bundle of rank `n` with continuous inner products: a point of
the base and an orthonormal `n`-tuple, hence a basis, in the fibre over it. It can be seen as an
isometry `u : ℝⁿ → E x`, on which `g` acts by `u ↦ u ∘ g⁻¹`.


-/
@[ext]
structure OrthonormalFrame (n : ℕ) {B : Type} [TopologicalSpace B] (E : B → Type)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] where
  /-- The base point. -/
  base : B
  /-- The vectors of the frame. -/
  vec : Fin n → E base
  orthonormal : Orthonormal ℝ vec

namespace OrthonormalFrame

variable {B : Type} [TopologicalSpace B] {E : B → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The topology of the bundle of orthonormal frames: a frame moves continuously when its base
point and each of its vectors in the total space do.

-/
instance topologicalSpace : TopologicalSpace (OrthonormalFrame n E) :=
  .induced (fun p ↦ (p.base, fun i ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.base (p.vec i)))
    inferInstance

/-- The action of `O(n)` on orthonormal frames, which makes their bundle principal: `g` sends a
frame, seen as an isometry `u`, to `u ∘ g⁻¹`.


-/
instance mulAction : MulAction (Matrix.orthogonalGroup (Fin n) ℝ) (OrthonormalFrame n E) where
  smul g p := ⟨p.base, frameSMul g p.vec, orthonormal_frameSMul g p.orthonormal⟩
  one_smul p := OrthonormalFrame.ext rfl (heq_of_eq (frameSMul_one p.vec))
  mul_smul g h p := OrthonormalFrame.ext rfl (heq_of_eq (frameSMul_mul g h p.vec))

theorem smul_vec (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrame n E) :
    (g • p).vec = frameSMul g p.vec := rfl

instance :
    ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) (OrthonormalFrame n E) := by
  refine ⟨continuous_induced_rng.2 ?_⟩
  have hb : Continuous fun q : Matrix.orthogonalGroup (Fin n) ℝ × OrthonormalFrame n E ↦
      q.2.base :=
    (continuous_fst.comp (continuous_induced_dom (f := fun p : OrthonormalFrame n E ↦
      (p.base, fun i ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.base (p.vec i))))).comp
      continuous_snd
  refine hb.prodMk (continuous_pi fun j ↦ continuous_iff_continuousAt.2 fun q₀ ↦ ?_)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hb.continuousAt, ?_⟩
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) E q₀.2.base
  have hv : ∀ i, Continuous fun q : Matrix.orthogonalGroup (Fin n) ℝ × OrthonormalFrame n E ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) q.2.base (q.2.vec i) := fun i ↦
    ((continuous_apply i).comp (continuous_snd.comp (continuous_induced_dom (f := fun p :
      OrthonormalFrame n E ↦ (p.base, fun i ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.base
        (p.vec i)))))).comp continuous_snd
  have hsum : ContinuousAt (fun q : Matrix.orthogonalGroup (Fin n) ℝ × OrthonormalFrame n E ↦
      ∑ i, (q.1 : Matrix (Fin n) (Fin n) ℝ) j i • (e ⟨q.2.base, q.2.vec i⟩).2) q₀ := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact (((continuous_id.matrix_elem j i).comp
        (continuous_subtype_val.comp continuous_fst)).continuousAt (x := q₀)).smul
      ((FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin n)) _).1 (hv i).continuousAt).2
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hb.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' q₀.2.base))] with q hq
  show (e ⟨q.2.base, frameSMul q.1 q.2.vec j⟩).2 = _
  exact (map_sum ((e.linear ℝ hq).mk' _) (fun i ↦ (q.1 : Matrix (Fin n) (Fin n) ℝ) j i • q.2.vec i)
    Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦ (e.linear ℝ hq).map_smul _ _)

end OrthonormalFrame

end Canon
