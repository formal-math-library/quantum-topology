import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedEmbedding

/-!
# Linear images of framed embeddings of discs

A continuous linear map of the ambient space carries a family of framed embeddings of discs to
maps smooth along fibres, whose derivative is read in the images of the framing vectors.

## Main results

* `Canon.FramedEmbeddingFamily.smooth_linear`
* `Canon.FramedEmbeddingFamily.fibreDeriv_linear`
* `Canon.FramedEmbeddingFamily.continuous_toFun`
* `Canon.discExtend_affine_smooth`, `Canon.fibreDeriv_discExtend_affine`
-/

open Set

namespace Canon

variable {n : ℕ}

/-- Extension by zero commutes with maps preserving zero. -/
theorem discExtend_comp {E F : Type*} [Zero E] [Zero F] {P : Type*} (L : E → F) (hL : L 0 = 0)
    (f : Disc n → P → E) (q : EuclideanSpace ℝ (Fin n) × P) :
    discExtend (fun x s ↦ L (f x s)) q = L (discExtend f q) := by
  unfold discExtend
  split <;> simp [hL]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem discExtend_clm {P : Type*} (L : E →L[ℝ] F) (f : Disc n → P → E) :
    discExtend (fun x s ↦ L (f x s)) = fun q ↦ L (discExtend f q) :=
  funext (discExtend_comp L (map_zero L) f)

namespace Bordism

/-- A linear map commutes with the derivative along the fibres. -/
theorem fibreDeriv_clm {P : Type*} [TopologicalSpace P] {f : EuclideanSpace ℝ (Fin n) × P → E}
    {U : Set (EuclideanSpace ℝ (Fin n) × P)} (hf : IsSmoothAlongFibres f U) (L : E →L[ℝ] F)
    {q : EuclideanSpace ℝ (Fin n) × P} (hq : q ∈ U) :
    fibreDeriv (fun q ↦ L (f q)) q = L.comp (fibreDeriv f q) :=
  (L.hasFDerivAt.comp q.1 (hf.hasFDerivAt hq)).fderiv

end Bordism

/-- An affine image of a map of the disc smooth along fibres is smooth along fibres. -/
theorem discExtend_affine_smooth {P : Type*} [TopologicalSpace P] {f : Disc n → P → E}
    (hf : Bordism.IsSmoothAlongFibres (discExtend f) (Metric.ball 0 1 ×ˢ univ))
    (L : E →L[ℝ] F) (c : F) :
    Bordism.IsSmoothAlongFibres (discExtend fun x s ↦ L (f x s) + c)
      (Metric.ball 0 1 ×ˢ univ) :=
  ((hf.comp_left L).add (Bordism.IsSmoothAlongFibres.of_contDiff (g := fun _ ↦ c)
    contDiff_const)).congr (Metric.isOpen_ball.prod isOpen_univ) fun q hq ↦
      (discExtend_coe (fun x s ↦ L (f x s) + c) ⟨q.1, hq.1⟩ q.2).trans
        (congrArg (L · + c) (discExtend_coe f ⟨q.1, hq.1⟩ q.2).symm)

/-- The derivative of an affine image of a map of the disc. -/
theorem fibreDeriv_discExtend_affine {P : Type*} [TopologicalSpace P] {f : Disc n → P → E}
    (hf : Bordism.IsSmoothAlongFibres (discExtend f) (Metric.ball 0 1 ×ˢ univ))
    (L : E →L[ℝ] F) (c : F) (x : Disc n) (s : P) (w : EuclideanSpace ℝ (Fin n)) :
    Bordism.fibreDeriv (discExtend fun x s ↦ L (f x s) + c) (x.1, s) w =
      L (Bordism.fibreDeriv (discExtend f) (x.1, s) w) := by
  have h := ((L.hasFDerivAt.comp x.1 (hf.hasFDerivAt (q := (x.1, s))
    ⟨x.2, mem_univ s⟩)).add_const c).congr_of_eventuallyEq
      (f₁ := fun y ↦ discExtend (fun x s ↦ L (f x s) + c) (y, s))
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds x.2) fun y hy ↦
        (discExtend_coe (fun x s ↦ L (f x s) + c) ⟨y, hy⟩ s).trans
          (congrArg (L · + c) (discExtend_coe f ⟨y, hy⟩ s).symm))
  rw [Bordism.fibreDeriv, h.fderiv]
  rfl

namespace FramedEmbeddingFamily

variable [FiniteDimensional ℝ E] {M : FramedSubmanifold n E} {k l : ℕ}

/-- The discs of a family are continuous in the point and the parameter. -/
theorem continuous_toFun (j : FramedEmbeddingFamily M k l) (i : Fin k) :
    Continuous fun q : Disc n × TopologicalSimplex l ↦ j.toFun i q.1 q.2 := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  exact ((j.smooth i).continuousOn.comp_continuous
    (f := fun q : Disc n × TopologicalSimplex l ↦ (q.1.1, q.2)) (by fun_prop)
    fun q ↦ ⟨q.1.2, mem_univ _⟩).congr fun q ↦ discExtend_coe _ _ _

/-- The image of a family of framed embeddings under a linear map is smooth along fibres. -/
theorem smooth_linear (j : FramedEmbeddingFamily M k l) (L : E →L[ℝ] F) (i : Fin k) :
    Bordism.IsSmoothAlongFibres (discExtend fun x s ↦ L (j.toFun i x s))
      (Metric.ball 0 1 ×ˢ univ) := by
  rw [discExtend_clm L fun x s ↦ (j.toFun i x s : E)]
  exact (j.smooth i).comp_left L

/-- The derivative of the image, in the images of the framing vectors. -/
theorem fibreDeriv_linear (j : FramedEmbeddingFamily M k l) (L : E →L[ℝ] F) (i : Fin k)
    (x : Disc n) (s : TopologicalSimplex l) (a : Fin n) :
    Bordism.fibreDeriv (discExtend fun x s ↦ L (j.toFun i x s)) (x.1, s)
        (EuclideanSpace.single a 1) =
      ∑ b, j.homotopy (((i, x), s), 1) b a • L (M.vec (j.toFun i x s) b) := by
  rw [discExtend_clm L fun x s ↦ (j.toFun i x s : E),
    Bordism.fibreDeriv_clm (j.smooth i) L (q := (x.1, s)) ⟨x.2, mem_univ s⟩,
    ContinuousLinearMap.comp_apply, j.homotopy_one, map_sum]
  simp only [map_smul]

end FramedEmbeddingFamily

end Canon
