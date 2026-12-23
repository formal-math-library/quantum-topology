/-
Gram–Schmidt orthonormalisation in the oriented frame bundle of a manifold with a Riemannian
metric.
-/
import Canon.Manifold.FrameBundle
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Topology.Homotopy.Basic

/-!
# Orthonormal frames in the oriented frame bundle

For a continuous Riemannian metric `g` on the tangent bundle of an oriented manifold, the
Gram–Schmidt process, applied in each tangent space, is a deformation of the bundle of all
positively oriented frames onto the positively oriented frames that are orthonormal for `g`: the
segment from a frame to its orthonormalisation consists of positively oriented frames, as the
matrix of the orthonormalisation in the frame is triangular with positive diagonal.

## Main statements

* `InnerProductSpace.exists_basis_lineMap_gramSchmidtNormed`: the segment from a basis of a real
  inner product space to its orthonormalisation consists of bases of the same orientation.
* `Manifold.OrientedFrameBundle.exists_orthonormal_deformation_of_riemannianBundle`: the
  deformation, for inner products on the tangent spaces given by Mathlib's classes
  `Bundle.RiemannianBundle` and `IsContinuousRiemannianBundle`.
* `Manifold.OrientedFrameBundle.exists_orthonormal_deformation`: the deformation, for a
  continuous Riemannian metric.
-/

open scoped Manifold
open Module

noncomputable section

namespace InnerProductSpace

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The segment from a basis to its Gram–Schmidt orthonormalisation consists of bases with the
orientation of the given basis: in the given basis, the matrix of each point of the segment is
upper triangular with positive diagonal. -/
theorem exists_basis_lineMap_gramSchmidtNormed (b : Basis (Fin n) ℝ V) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ∃ b' : Basis (Fin n) ℝ V, b'.orientation = b.orientation ∧
      ∀ i, b' i = (1 - t) • b i + t • gramSchmidtNormed ℝ b i := by
  set v : Fin n → V := fun i => (1 - t) • b i + t • gramSchmidtNormed ℝ b i with hv
  have hentry : ∀ k l, b.toMatrix v k l =
      (1 - t) * (if k = l then 1 else 0) +
        t * (‖gramSchmidt ℝ b l‖⁻¹ * b.repr (gramSchmidt ℝ b l) k) := by
    intro k l
    rw [Basis.toMatrix_apply, hv]
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      gramSchmidtNormed_eq_inv_norm_smul, Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hpos : 0 < b.det v := by
    have htri : (b.toMatrix v).IsUpperTriangular := by
      intro k l hlk
      have hlk' : l < k := hlk
      rw [hentry, if_neg (ne_of_gt hlk'), gramSchmidt_triangular hlk' b]
      ring
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_pos fun k _ => ?_
    have hc : 0 < ‖gramSchmidt ℝ b k‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (gramSchmidt_ne_zero k b.linearIndependent))
    rw [hentry, if_pos rfl, repr_gramSchmidt_self, mul_one, mul_one]
    rcases ht1.lt_or_eq with h | h
    · have : 0 ≤ t * ‖gramSchmidt ℝ b k‖⁻¹ := mul_nonneg ht0 hc.le
      linarith
    · rw [h]
      simpa using hc
  have hli := (b.is_basis_iff_det (v := v)).2 (isUnit_iff_ne_zero.2 hpos.ne')
  refine ⟨Basis.mk hli.1 hli.2.ge, ?_, fun i => by rw [Basis.mk_apply]⟩
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
  exact hpos

end InnerProductSpace

namespace Manifold

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The vectors of a frame are the vectors of a basis of the tangent space at its base point
which has the orientation of the manifold there. -/
theorem exists_basis_coe_eq_vec {o : Orientation I M} (p : OrientedFrameBundle o) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p.1.1),
      b.orientation = o.toFun p.1.1 ∧ ⇑b = vec p := by
  obtain ⟨b, hb, hv⟩ := p.2
  refine ⟨b, hb, funext fun i => ?_⟩
  change b i = (p.1.2 i).2
  rw [hv i]

section Riemannian

open Bundle InnerProductSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] {o : Orientation I M}

/-- The points of the segment from a positively oriented frame to its Gram–Schmidt
orthonormalisation, for inner products on the tangent spaces, are positively oriented
frames. -/
theorem isOrientedFrame_lineMap_gramSchmidtNormed (p : OrientedFrameBundle o) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsOrientedFrame o (p.1.1, fun i =>
      (⟨p.1.1, (1 - t) • vec p i + t • gramSchmidtNormed ℝ (vec p) i⟩ : TangentBundle I M)) := by
  obtain ⟨b, hb, hv⟩ := exists_basis_coe_eq_vec p
  obtain ⟨b', hb', h⟩ := exists_basis_lineMap_gramSchmidtNormed b ht0 ht1
  refine ⟨b', hb'.trans hb, fun i => ?_⟩
  rw [h i, hv]

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The segment from a positively oriented frame to its Gram–Schmidt orthonormalisation, for a
continuous family of inner products on the tangent spaces, depends continuously on the frame
and the parameter of the segment. -/
theorem continuous_lineMap_gramSchmidtNormed (i : Fin (finrank ℝ E)) :
    Continuous fun q : OrientedFrameBundle o × unitInterval =>
      (⟨q.1.1.1, (1 - (q.2 : ℝ)) • vec q.1 i + (q.2 : ℝ) • gramSchmidtNormed ℝ (vec q.1) i⟩ :
        TangentBundle I M) := by
  have hb : Continuous fun q : OrientedFrameBundle o × unitInterval => q.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hvec : ∀ j, Continuous fun q : OrientedFrameBundle o × unitInterval =>
      (⟨q.1.1.1, vec q.1 j⟩ : TangentBundle I M) := fun j =>
    ((continuous_apply j).comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).congr
        fun q => (totalSpaceMk_vec q.1 j).symm
  have hgs := continuous_gramSchmidtNormed (F := E) (E := fun x : M => TangentSpace I x)
    (b := fun q : OrientedFrameBundle o × unitInterval => q.1.1.1) (fun q => vec q.1) hvec
    (fun q => by
      obtain ⟨b, -, hv⟩ := exists_basis_coe_eq_vec q.1
      rw [← hv]
      exact b.linearIndependent) i
  have ht : Continuous fun q : OrientedFrameBundle o × unitInterval => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h := continuous_totalSpace_sum_smul (F := E) (E := fun x : M => TangentSpace I x)
    (Finset.univ : Finset Bool) hb
    (c := fun c q => if c then (q.2 : ℝ) else 1 - (q.2 : ℝ))
    (v := fun c q => if c then gramSchmidtNormed ℝ (vec q.1) i else vec q.1 i)
    (fun c _ => by cases c; exacts [continuous_const.sub ht, ht])
    (fun c _ => by cases c; exacts [hvec i, hgs])
  refine h.congr fun q => congrArg (TotalSpace.mk q.1.1.1) ?_
  rw [Fintype.sum_bool, if_pos rfl, if_pos rfl, if_neg Bool.false_ne_true,
    if_neg Bool.false_ne_true, add_comm]

variable (o) in
/-- For a continuous family of inner products on the tangent spaces of an oriented manifold, the
Gram–Schmidt process is a deformation of the oriented frame bundle, over the manifold, onto the
orthonormal positively oriented frames, which stay fixed. -/
theorem exists_orthonormal_deformation_of_riemannianBundle :
    ∃ H : C(OrientedFrameBundle o × unitInterval, OrientedFrameBundle o),
      (∀ p, H (p, 0) = p) ∧
      (∀ p t, (H (p, t)).1.1 = p.1.1) ∧
      (∀ p, Orthonormal ℝ (vec (H (p, 1)))) ∧
      ∀ p, Orthonormal ℝ (vec p) → ∀ t, H (p, t) = p := by
  refine ⟨⟨fun q => ⟨(q.1.1.1, fun i => ⟨q.1.1.1, (1 - (q.2 : ℝ)) • vec q.1 i +
      (q.2 : ℝ) • gramSchmidtNormed ℝ (vec q.1) i⟩),
      isOrientedFrame_lineMap_gramSchmidtNormed q.1 q.2.2.1 q.2.2.2⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_pi fun i => continuous_lineMap_gramSchmidtNormed i)) _
  · intro p
    refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    change (⟨p.1.1, (1 - ((0 : unitInterval) : ℝ)) • vec p i +
      ((0 : unitInterval) : ℝ) • gramSchmidtNormed ℝ (vec p) i⟩ : TangentBundle I M) = p.1.2 i
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, totalSpaceMk_vec]
  · intro p t
    rfl
  · intro p
    obtain ⟨b, -, hv⟩ := exists_basis_coe_eq_vec p
    have horth : Orthonormal ℝ (gramSchmidtNormed ℝ (vec p)) := by
      rw [← hv]
      exact gramSchmidtNormed_orthonormal b.linearIndependent
    change Orthonormal ℝ fun k => (1 - ((1 : unitInterval) : ℝ)) • vec p k +
      ((1 : unitInterval) : ℝ) • gramSchmidtNormed ℝ (vec p) k
    simp only [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
    exact horth
  · intro p hp t
    refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    change (⟨p.1.1, (1 - (t : ℝ)) • vec p i +
      (t : ℝ) • gramSchmidtNormed ℝ (vec p) i⟩ : TangentBundle I M) = p.1.2 i
    rw [gramSchmidtNormed_eq_inv_norm_smul, gramSchmidt_of_orthogonal ℝ hp.2, hp.1 i, inv_one,
      one_smul, ← add_smul, sub_add_cancel, one_smul, totalSpaceMk_vec]

end Riemannian

open Bundle in
/-- For a continuous Riemannian metric `g` on the tangent bundle of the manifold `M` with
orientation `o`, the positively oriented frames that are orthonormal for `g` are a deformation
retract of the oriented frame bundle, over `M`: there is a continuous map `H` from the product
of the oriented frame bundle with the unit interval to the oriented frame bundle such that
`H (p, 0) = p`, every `H (p, t)` is a frame at the base point of `p`, every `H (p, 1)` is
orthonormal for `g`, and `H (p, t) = p` for all `t` when `p` is orthonormal for `g`. -/
theorem exists_orthonormal_deformation (o : Orientation I M)
    (g : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) :
    ∃ H : C(OrientedFrameBundle o × unitInterval, OrientedFrameBundle o),
      (∀ p, H (p, 0) = p) ∧
      (∀ p t, (H (p, t)).1.1 = p.1.1) ∧
      (∀ p i j, g.inner (H (p, 1)).1.1 (vec (H (p, 1)) i) (vec (H (p, 1)) j) =
        if i = j then 1 else 0) ∧
      ∀ p, (∀ i j, g.inner p.1.1 (vec p i) (vec p j) = if i = j then 1 else 0) →
        ∀ t, H (p, t) = p := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨H, h0, h1, h2, h3⟩ := exists_orthonormal_deformation_of_riemannianBundle o
  exact ⟨H, h0, h1, fun p => orthonormal_iff_ite.1 (h2 p), fun p hp =>
    h3 p (orthonormal_iff_ite.2 hp)⟩

end OrientedFrameBundle

end Manifold
