import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedEmbedding
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.OpenFramedSubmanifold

/-!
# Small round discs in open subsets of Euclidean space
-/

open Set Canon.Bordism
open scoped ContDiff unitInterval

namespace Canon.FramedEmbeddingFamily

variable {n l : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}

/-- The disc with centre `p` and radius `r` as a framed embedding into an open subset containing
it, its framing shrunk to the radius along the homotopy. -/
noncomputable def affineDisc (hW : IsOpen W) (p : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball p r ⊆ W) :
    FramedEmbeddingFamily (FramedSubmanifold.ofIsOpen W hW) 1 l where
  toFun _ x _ := ⟨p + r • x.1, hball (by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [mem_ball_zero_iff.1 x.2])⟩
  homotopy := ⟨fun q ↦ r ^ (q.2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ),
    ((Continuous.rpow continuous_const (continuous_subtype_val.comp continuous_snd)
      fun _ ↦ Or.inl hr.ne')).smul continuous_const⟩
  smooth _ := (IsSmoothAlongFibres.of_contDiff (g := fun e ↦ p + r • e) (by fun_prop)).congr
    (Metric.isOpen_ball.prod isOpen_univ) fun q hq ↦ by
      simp only [discExtend, dif_pos (show q.1 ∈ Metric.ball 0 1 from hq.1)]
  injective _ a b h := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    have h' : p + r • x.1 = p + r • y.1 :=
      congrArg (fun v : (FramedSubmanifold.ofIsOpen W hW).carrier ↦
          (v : EuclideanSpace ℝ (Fin n))) h
    exact Prod.ext (Subsingleton.elim i j)
      (Subtype.ext (smul_right_injective _ hr.ne' (add_left_cancel h')))
  det_ne_zero q := by
    simp [(Real.rpow_pos_of_pos hr _).ne']
  homotopy_zero _ := by simp
  homotopy_one i x s a := by
    have h : (fun e ↦ discExtend (fun (x : Disc n) (_ : TopologicalSimplex l) ↦ p + r • x.1) (e, s))
        =ᶠ[nhds x.1] fun e ↦ p + r • e :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds x.2) fun e he ↦ by
        simp only [discExtend, dif_pos he]
    rw [fibreDeriv, ((((hasFDerivAt_id x.1).const_smul r).const_add
        p).congr_of_eventuallyEq h).fderiv]
    simp [FramedSubmanifold.ofIsOpen, Matrix.one_apply]

end Canon.FramedEmbeddingFamily
