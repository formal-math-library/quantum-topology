/-
Gram–Schmidt orthonormalisation of positive frames and their rotation loops.
-/
import Canon.Lemmas.Manifold.PositiveFrames
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Topology.Homotopy.Basic

/-!
# Orthonormalisation of positive frames

The Gram–Schmidt process is a continuous retraction of the space of positive frames of `ℝⁿ`
onto the orthonormal ones, and the segment from a frame to its orthonormalisation stays in the
space of positive frames.  Hence the rotation loop of a positive frame is freely homotopic to
the rotation loop of an orthonormal frame.

## Main definitions and results

* `InnerProductSpace.continuousOn_gramSchmidtNormed_linearIndependent`: the normalised
  Gram–Schmidt process is continuous on the linearly independent tuples.
* `Manifold.ClosedBall.PositiveFrames.lineMap_gramSchmidtNormed_mem`: the segment from a positive
  frame to its orthonormalisation consists of positive frames.
* `Manifold.ClosedBall.PositiveFrames.orthonormalize n`: the Gram–Schmidt orthonormalisation,
  as a continuous map of the space of positive frames.
* `Manifold.ClosedBall.PositiveFrames.orthonormal_rotate`: turning a plane of an orthonormal
  tuple gives an orthonormal tuple.
* `Manifold.ClosedBall.PositiveFrames.rotationLoop_homotopic_orthonormalize`: the rotation loops
  of a frame and of its orthonormalisation are homotopic.
-/

open Module

noncomputable section

namespace InnerProductSpace

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gram–Schmidt process is continuous on the set of linearly independent tuples. -/
theorem continuousOn_gramSchmidt_linearIndependent (i : Fin n) :
    ContinuousOn (fun f : Fin n → V => gramSchmidt ℝ f i) {f | LinearIndependent ℝ f} := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hrec : ∀ f : Fin n → V, gramSchmidt ℝ f i = f i - ∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ f j) (f i) / ‖gramSchmidt ℝ f j‖ ^ 2) • gramSchmidt ℝ f j :=
      fun f => eq_sub_of_add_eq (by simpa using (gramSchmidt_def'' ℝ f i).symm)
    have hsum : ContinuousOn (fun f : Fin n → V => f i - ∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ f j) (f i) / ‖gramSchmidt ℝ f j‖ ^ 2) • gramSchmidt ℝ f j)
        {f | LinearIndependent ℝ f} := by
      refine (continuous_apply i).continuousOn.sub (continuousOn_finsetSum _ fun j hj => ?_)
      have hj := ih j (Finset.mem_Iio.mp hj)
      refine ContinuousOn.smul (ContinuousOn.div (hj.inner (continuous_apply i).continuousOn)
        (hj.norm.pow 2) fun f hf => ?_) hj
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero j hf))
    exact hsum.congr fun f _ => hrec f

/-- The normalised Gram–Schmidt vectors over the reals. -/
theorem gramSchmidtNormed_eq_inv_norm_smul (f : Fin n → V) (i : Fin n) :
    gramSchmidtNormed ℝ f i = ‖gramSchmidt ℝ f i‖⁻¹ • gramSchmidt ℝ f i := by
  simp [gramSchmidtNormed]

/-- The normalised Gram–Schmidt process is continuous on the set of linearly independent
tuples. -/
theorem continuousOn_gramSchmidtNormed_linearIndependent (i : Fin n) :
    ContinuousOn (fun f : Fin n → V => gramSchmidtNormed ℝ f i) {f | LinearIndependent ℝ f} := by
  have h := continuousOn_gramSchmidt_linearIndependent (V := V) i
  have h' : ContinuousOn (fun f : Fin n → V => ‖gramSchmidt ℝ f i‖⁻¹ • gramSchmidt ℝ f i)
      {f | LinearIndependent ℝ f} :=
    ContinuousOn.smul (h.norm.inv₀ fun f hf => norm_ne_zero_iff.2 (gramSchmidt_ne_zero i hf)) h
  exact h'.congr fun f _ => gramSchmidtNormed_eq_inv_norm_smul f i

/-- The coefficient of the `i`-th vector of a basis in the `i`-th vector of its Gram–Schmidt
orthogonalisation is one. -/
theorem repr_gramSchmidt_self (b : Basis (Fin n) ℝ V) (i : Fin n) :
    b.repr (gramSchmidt ℝ b i) i = 1 := by
  have hmem : gramSchmidt ℝ b i - b i ∈ Submodule.span ℝ (b '' Set.Iio i) := by
    have h1 : gramSchmidt ℝ b i - b i = -∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ b j) (b i) / ‖gramSchmidt ℝ b j‖ ^ 2) • gramSchmidt ℝ b j := by
      have h2 := gramSchmidt_def'' ℝ b i
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h2
      rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero]
      exact h2.symm
    rw [← span_gramSchmidt_Iio ℝ b i, h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hj))
  have hsupp := Basis.repr_support_subset_of_mem_span b (Set.Iio i) hmem
  have h0 : b.repr (gramSchmidt ℝ b i - b i) i = 0 := by
    by_contra hne
    exact lt_irrefl i (hsupp (Finsupp.mem_support_iff.2 hne))
  rw [map_sub, Finsupp.sub_apply, Basis.repr_self, Finsupp.single_eq_same] at h0
  linarith

end InnerProductSpace

open InnerProductSpace

namespace Manifold

namespace ClosedBall

namespace PositiveFrames

variable {n : ℕ}

/-- A tuple of positive determinant is linearly independent and spans the space. -/
theorem linearIndependent_and_span_eq_top {w : Fin n → EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ PositiveFrames n) :
    LinearIndependent ℝ w ∧ Submodule.span ℝ (Set.range w) = ⊤ :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.is_basis_iff_det (v := w)).2
    (isUnit_iff_ne_zero.2 (ne_of_gt hw))

/-- The segment from a positive frame to its Gram–Schmidt orthonormalisation consists of
positive frames: in the basis given by the frame, its points are upper triangular with positive
diagonal. -/
theorem lineMap_gramSchmidtNormed_mem {w : Fin n → EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ PositiveFrames n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) • w + s • gramSchmidtNormed ℝ w ∈ PositiveFrames n := by
  have hli := linearIndependent_and_span_eq_top hw
  let b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := Basis.mk hli.1 hli.2.ge
  have hb : ⇑b = w := Basis.coe_mk _ _
  set e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with he
  set v : Fin n → EuclideanSpace ℝ (Fin n) := (1 - s) • w + s • gramSchmidtNormed ℝ w with hv
  have hentry : ∀ k l, b.toMatrix v k l =
      (1 - s) * (if k = l then 1 else 0) +
        s * (‖gramSchmidt ℝ w l‖⁻¹ * b.repr (gramSchmidt ℝ w l) k) := by
    intro k l
    have h1 : b.repr (w l) k = if k = l then 1 else 0 := by
      rw [← hb, Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    rw [Basis.toMatrix_apply, hv]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, gramSchmidtNormed_eq_inv_norm_smul, h1]
  have htri : (b.toMatrix v).IsUpperTriangular := by
    intro k l hlk
    have hlk' : l < k := hlk
    have h0 : b.repr (gramSchmidt ℝ w l) k = 0 := by
      have := gramSchmidt_triangular (𝕜 := ℝ) hlk' b
      rwa [hb] at this
    rw [hentry, if_neg (ne_of_gt hlk'), h0]
    ring
  have hdiag : ∀ k, 0 < b.toMatrix v k k := by
    intro k
    have h1 : b.repr (gramSchmidt ℝ w k) k = 1 := by
      have := repr_gramSchmidt_self b k
      rwa [hb] at this
    have hc : 0 < ‖gramSchmidt ℝ w k‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (gramSchmidt_ne_zero k hli.1))
    rw [hentry, if_pos rfl, h1, mul_one, mul_one]
    rcases hs1.lt_or_eq with h | h
    · have : 0 ≤ s * ‖gramSchmidt ℝ w k‖⁻¹ := mul_nonneg hs0 hc.le
      linarith
    · rw [h]
      simpa using hc
  have hdet : e.det v = e.det w * (b.toMatrix v).det := by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_mul, ← hb, Basis.toMatrix_mul_toMatrix]
  show 0 < e.det v
  rw [hdet, Matrix.det_of_isUpperTriangular htri]
  exact mul_pos hw (Finset.prod_pos fun k _ => hdiag k)

variable (n) in
/-- The Gram–Schmidt orthonormalisation of positive frames of `ℝⁿ`. -/
def orthonormalize : C(PositiveFrames n, PositiveFrames n) where
  toFun w := ⟨gramSchmidtNormed ℝ (w : Fin n → EuclideanSpace ℝ (Fin n)), by
    simpa using lineMap_gramSchmidtNormed_mem w.2 zero_le_one le_rfl⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuousOn_gramSchmidtNormed_linearIndependent i).comp_continuous
      continuous_subtype_val fun w => (linearIndependent_and_span_eq_top w.2).1

/-- The vectors of the orthonormalisation of a positive frame are its normalised Gram–Schmidt
vectors. -/
theorem coe_orthonormalize (w : PositiveFrames n) :
    (orthonormalize n w : Fin n → EuclideanSpace ℝ (Fin n)) =
      gramSchmidtNormed ℝ (w : Fin n → EuclideanSpace ℝ (Fin n)) := rfl

/-- The orthonormalisation of a positive frame is orthonormal. -/
theorem orthonormal_orthonormalize (w : PositiveFrames n) :
    Orthonormal ℝ (orthonormalize n w : Fin n → EuclideanSpace ℝ (Fin n)) :=
  gramSchmidtNormed_orthonormal (linearIndependent_and_span_eq_top w.2).1

/-- An orthonormal positive frame is its own orthonormalisation. -/
theorem orthonormalize_eq_self {w : PositiveFrames n}
    (hw : Orthonormal ℝ (w : Fin n → EuclideanSpace ℝ (Fin n))) : orthonormalize n w = w := by
  refine Subtype.ext (funext fun i => ?_)
  rw [coe_orthonormalize, gramSchmidtNormed_eq_inv_norm_smul, gramSchmidt_of_orthogonal ℝ hw.2,
    hw.1 i, inv_one, one_smul]

/-- Turning a plane of an orthonormal tuple gives an orthonormal tuple. -/
theorem orthonormal_rotate {w : Fin n → EuclideanSpace ℝ (Fin n)} (hw : Orthonormal ℝ w)
    (i j : Fin n) (h : i ≠ j) (z : Circle) : Orthonormal ℝ (rotate w i j z) := by
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have h1 := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at h1
  rw [orthonormal_iff_ite] at hw ⊢
  intro k l
  unfold rotate
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;>
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hw,
      if_true, if_neg h, if_neg h.symm] <;>
    first
    | linear_combination hz
    | ring1
    | simp_all [eq_comm]

/-- Turning a plane of a tuple is continuous in the tuple and the point of the circle
jointly. -/
theorem continuous_rotate_uncurry (i j : Fin n) :
    Continuous fun p : (Fin n → EuclideanSpace ℝ (Fin n)) × Circle => rotate p.1 i j p.2 := by
  refine continuous_pi fun k => ?_
  have h1 : Continuous fun p : (Fin n → EuclideanSpace ℝ (Fin n)) × Circle => (p.2 : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous fun p : (Fin n → EuclideanSpace ℝ (Fin n)) × Circle => (p.2 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  have h3 : ∀ l, Continuous fun p : (Fin n → EuclideanSpace ℝ (Fin n)) × Circle => p.1 l :=
    fun l => (continuous_apply l).comp continuous_fst
  unfold rotate
  split_ifs
  · exact (h1.smul (h3 i)).add (h2.smul (h3 j))
  · exact (h2.neg.smul (h3 i)).add (h1.smul (h3 j))
  · exact h3 k

/-- The rotation loop of a positive frame is homotopic, as a free loop of positive frames, to
the rotation loop of its orthonormalisation. -/
theorem rotationLoop_homotopic_orthonormalize (w : PositiveFrames n) (i j : Fin n) (h : i ≠ j) :
    (rotationLoop w i j h).Homotopic (rotationLoop (orthonormalize n w) i j h) := by
  have hmem : ∀ s : unitInterval,
      (1 - (s : ℝ)) • (w : Fin n → EuclideanSpace ℝ (Fin n)) +
        (s : ℝ) • gramSchmidtNormed ℝ (w : Fin n → EuclideanSpace ℝ (Fin n)) ∈
          PositiveFrames n :=
    fun s => lineMap_gramSchmidtNormed_mem w.2 s.2.1 s.2.2
  have hcont : Continuous fun p : unitInterval × Circle =>
      ((1 - (p.1 : ℝ)) • (w : Fin n → EuclideanSpace ℝ (Fin n)) +
        (p.1 : ℝ) • gramSchmidtNormed ℝ (w : Fin n → EuclideanSpace ℝ (Fin n)), p.2) := by
    have hs : Continuous fun p : unitInterval × Circle => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact (((continuous_const.sub hs).smul continuous_const).add
      (hs.smul continuous_const)).prodMk continuous_snd
  refine ⟨{
    toFun := fun p => ⟨rotate ((1 - (p.1 : ℝ)) • (w : Fin n → EuclideanSpace ℝ (Fin n)) +
      (p.1 : ℝ) • gramSchmidtNormed ℝ (w : Fin n → EuclideanSpace ℝ (Fin n))) i j p.2,
      rotate_mem (hmem p.1) i j h p.2⟩
    continuous_toFun := ((continuous_rotate_uncurry i j).comp hcont).subtype_mk _
    map_zero_left := fun z => Subtype.ext ?_
    map_one_left := fun z => Subtype.ext ?_ }⟩
  · simp
  · simp [coe_orthonormalize]

end PositiveFrames

end ClosedBall

end Manifold
