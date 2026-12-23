/-
A connection with forms of trace zero on a vector bundle of determinant one.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.Gauge
import Canon.Lemmas.Manifold.ChernWeil.MatrixForms
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Connections with forms of trace zero

A real vector bundle whose coordinate changes have determinant one has a connection whose forms in
the frames have trace zero.

## Main results

* `ChernWeil.exists_frameForms_trace_eq_zero`: the connection.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {n : ℕ}

/-- The determinant of the complex matrix. -/
theorem det_complexMatrix (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (complexMatrix n L).det =
      ((LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) : ℝ) : ℂ) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  exact (RingHom.map_det Complex.ofRealHom _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*}
  {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι} [Z.IsContMDiff I ∞]

/-- The logarithmic derivative of the coordinate changes has trace zero. -/
theorem trace_mvfderiv_coordChange (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k,
      LinearMap.det (Z.coordChange i k x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) {i k : ι} {x : M}
    (hx : x ∈ Z.baseSet i ∩ Z.baseSet k) (v : TangentSpace I x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) ((mvfderiv I (Z.coordChange i k) x v).comp
      (Z.coordChange k i x) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = 0 := by
  have hO := ((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet k)).mem_nhds hx
  have hC : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (Z.coordChange i k) x :=
    ((Z.contMDiffOn_coordChange I i k).contMDiffAt hO).mdifferentiableAt (n := ∞) (by simp)
  set g := complexMatrix n (Z.coordChange i k x)
  set d := complexMatrix n (mvfderiv I (Z.coordChange i k) x v)
  have hdet (y) (hy : y ∈ Z.baseSet i ∩ Z.baseSet k) :
      (complexMatrix n (Z.coordChange i k y)).det = 1 := by
    rw [det_complexMatrix, hZ i k y hy, Complex.ofReal_one]
  have h1 : g.adjugate = complexMatrix n (Z.coordChange k i x) := by
    have h : complexMatrix n (Z.coordChange k i x) * g = 1 := by
      rw [← map_mul, ← map_one (complexMatrix n)]
      exact congrArg _ (ContinuousLinearMap.ext fun w => (Z.coordChange_comp i k i x
        ⟨hx, hx.1⟩ w).trans (Z.coordChange_self i x hx.1 w))
    rw [← one_mul g.adjugate, ← h, mul_assoc, Matrix.mul_adjugate, hdet x hx, one_smul, mul_one]
  have h2 : fderiv ℝ Matrix.det g d = 0 := by
    by_cases hd : DifferentiableAt ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) g
    · have h : (fun y => (complexMatrix n (Z.coordChange i k y)).det) =ᶠ[𝓝 x] fun _ => 1 :=
        Filter.mem_of_superset hO hdet
      have h' := (hd.hasFDerivAt.hasMFDerivAt.comp x
        ((complexMatrixCLM n).hasFDerivAt.hasMFDerivAt.comp x hC.hasMFDerivAt)).mfderiv.symm.trans
          (h.mfderiv_eq.trans mfderiv_const)
      exact congrArg (fun T => T v) h'
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  have h3 : (g.adjugate * d).trace = 0 := by
    rw [← Gauge.fderiv_det_mul (hdet x hx), ← mul_assoc, Matrix.mul_adjugate, hdet x hx, one_smul,
      one_mul, h2]
  rw [h1, Matrix.trace_mul_comm, ← map_mul, trace_complexMatrix] at h3
  exact_mod_cast h3

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **A vector bundle of determinant one has a connection with forms of trace zero.** -/
theorem exists_frameForms_trace_eq_zero (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k,
      LinearMap.det (Z.coordChange i k x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1) :
    ∃ A : FrameForms I Z, ∀ i, ∀ x ∈ Z.baseSet i, ∀ v : TangentSpace I x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (A.form i x v) = 0 := by
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ Z.baseSet
    Z.isOpen_baseSet fun x _ => mem_iUnion.2 ⟨_, Z.mem_baseSet_at x⟩
  let ψ (k i : ι) (x : M) : TangentSpace I x →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).flip (Z.coordChange i k x)).comp
        (mvfderiv I (Z.coordChange k i) x)
  have hψ (k i x) (v : TangentSpace I x) (z : EuclideanSpace ℝ (Fin n)) :
      ψ k i x v z = -(mvfderiv I (Z.coordChange k i) x v (Z.coordChange i k x z)) := rfl
  have hs (x k) (hk : k ∈ φ.finsupport x) : x ∈ Z.baseSet k :=
    hφ k (subset_tsupport _ ((φ.mem_finsupport x).1 hk))
  refine ⟨⟨fun i x => ∑ k ∈ φ.finsupport x, φ k x • ψ k i x, fun i x hi v => ?_,
    fun i l x hx v z => ?_⟩, fun i x hi v => ?_⟩
  · have h1 : (fun y => (∑ k ∈ φ.finsupport y, φ k y • ψ k i y) (chartField I x v y)) =
        fun y => ∑ᶠ k, φ k y • ψ k i y (chartField I x v y) := funext fun y =>
      (by simp : (∑ k ∈ φ.finsupport y, φ k y • ψ k i y) (chartField I x v y) =
        ∑ k ∈ φ.finsupport y, φ k y • ψ k i y (chartField I x v y)).trans
          (φ.sum_finsupport_smul_eq_finsum y fun k y => ψ k i y (chartField I x v y))
    rw [h1]
    refine φ.contMDiffAt_finsum fun k hk => ?_
    have hk' : x ∈ Z.baseSet k := hφ k hk
    have hX := (contMDiffOn_chartField x v).contMDiffAt
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source (I := I) x))
    have h2 := Manifold.contMDiffAt_mfderiv_section
      ((Z.isOpen_baseSet k).inter (Z.isOpen_baseSet i)) ⟨hk', hi⟩
      (Z.contMDiffOn_coordChange I k i) hX
    have h3 := (Z.contMDiffOn_coordChange (n := ∞) I i k).contMDiffAt
      (((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet k)).mem_nhds ⟨hi, hk'⟩)
    exact (h2.clm_comp h3).neg
  · have h1 (k) (hk : k ∈ φ.finsupport x) : ψ k l x v (Z.coordChange i l x z) =
        Z.coordChange i l x (ψ k i x v z) - mvfderiv I (Z.coordChange i l) x v z := by
      have hk' := hs x k hk
      have hd (i l) (hx : x ∈ Z.baseSet i ∩ Z.baseSet l) : MDifferentiableAt I
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (Z.coordChange i l) x :=
        ((Z.contMDiffOn_coordChange I i l).contMDiffAt (((Z.isOpen_baseSet i).inter
          (Z.isOpen_baseSet l)).mem_nhds hx)).mdifferentiableAt (n := ∞) (by simp)
      have h2 : Z.coordChange k l =ᶠ[𝓝 x] Z.coordChange i l * Z.coordChange k i := by
        filter_upwards [(Z.isOpen_baseSet k).mem_nhds hk', (Z.isOpen_baseSet i).mem_nhds hx.1,
          (Z.isOpen_baseSet l).mem_nhds hx.2] with y h1 h2 h3
        exact ContinuousLinearMap.ext fun w => (Z.coordChange_comp k i l y ⟨⟨h1, h2⟩, h3⟩ w).symm
      have h3 : mvfderiv I (Z.coordChange k l) x v = Z.coordChange i l x *
          mvfderiv I (Z.coordChange k i) x v + mvfderiv I (Z.coordChange i l) x v *
            Z.coordChange k i x :=
        congrArg (fun L => L v) (h2.mfderiv_eq.trans ((hd i l hx).hasMFDerivAt.mul'
          (hd k i ⟨hk', hx.1⟩).hasMFDerivAt).mfderiv)
      rw [hψ, hψ, h3, Z.coordChange_comp i l k x ⟨hx, hk'⟩]
      have h4 : Z.coordChange k i x (Z.coordChange i k x z) = z :=
        (Z.coordChange_comp i k i x ⟨⟨hx.1, hk'⟩, hx.1⟩ z).trans (Z.coordChange_self i x hx.1 z)
      rw [_root_.add_apply, neg_add]
      show -(Z.coordChange i l x (mvfderiv I (Z.coordChange k i) x v (Z.coordChange i k x z))) +
        -(mvfderiv I (Z.coordChange i l) x v (Z.coordChange k i x (Z.coordChange i k x z))) = _
      rw [h4, map_neg, sub_eq_add_neg]
    have h2 (l) (w : EuclideanSpace ℝ (Fin n)) : (∑ k ∈ φ.finsupport x, φ k x • ψ k l x) v w =
        ∑ k ∈ φ.finsupport x, φ k x • ψ k l x v w := by simp
    rw [h2, h2, map_sum, ← one_smul ℝ (mvfderiv I (Z.coordChange i l) x v z),
      ← φ.sum_finsupport x (mem_univ x), Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h1 k hk, smul_sub, map_smul]
  · have h1 (k) (hk : k ∈ φ.finsupport x) :
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (ψ k i x v) = 0 := by
      have h := trace_mvfderiv_coordChange hZ ⟨hs x k hk, hi⟩ v
      refine Eq.trans ?_ ((congrArg Neg.neg h).trans neg_zero)
      rw [← map_neg]
      rfl
    have h2 : (∑ k ∈ φ.finsupport x, φ k x • ψ k i x) v =
        ∑ k ∈ φ.finsupport x, φ k x • ψ k i x v := by simp
    show (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) ∘ₗ ContinuousLinearMap.coeLM ℝ)
      ((∑ k ∈ φ.finsupport x, φ k x • ψ k i x) v) = 0
    rw [h2, map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [map_smul]
    exact (congrArg (φ k x • ·) (h1 k hk)).trans (smul_zero _)

end ChernWeil

end
