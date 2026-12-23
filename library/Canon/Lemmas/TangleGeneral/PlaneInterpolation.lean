import Canon.Topology.Grassmannian
import Canon.Lemmas.Analysis.StarProjection
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.UnitInterval

/-!
# Interpolation of nearby planes

The balls `planeBall Q`, the planes `P` with `tr (P Q) > d - 1/128`, behave as convex sets of the
Grassmannian: two planes of one ball are joined by rounding the segment between their projections
to a plane, continuously in the two planes, and this path stays in every ball that contains both
ends and keeps every vector orthogonal to both ends.  So an intersection of balls, cut by
conditions that the path keeps, is contractible as soon as it is nonempty.

## Main definitions

* `TangleGeneral.planeOverlap P Q`: the trace of `P Q`.
* `TangleGeneral.planeBall Q`: the ball around a plane.
* `TangleGeneral.planeMix`: the path between two planes of a common ball.

## Main results

* `TangleGeneral.isOpen_planeBall`, `TangleGeneral.self_mem_planeBall`.
* `TangleGeneral.planeMix_mem_planeBall`: the path stays in every ball containing both ends.
* `TangleGeneral.planeMix_apply_eq_zero`: the path keeps common normal vectors.
-/

open Module ContinuousLinearMap unitInterval
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ}

/-- The trace of the product of two operators. -/
def planeOverlap (A B : E →L[ℝ] E) : ℝ :=
  LinearMap.trace ℝ E ((A ∘L B : E →L[ℝ] E) : E →ₗ[ℝ] E)

/-- The trace of a product in an orthonormal basis. -/
theorem planeOverlap_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {A : E →L[ℝ] E}
    (hA : IsSelfAdjoint A) (B : E →L[ℝ] E) :
    planeOverlap A B = ∑ i, ⟪A (b i), B (b i)⟫ := by
  rw [planeOverlap, LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ => (hA.isSymmetric _ _).symm

/-- The overlap depends continuously on its first operator. -/
theorem continuous_planeOverlap (B : E →L[ℝ] E) :
    Continuous fun A : E →L[ℝ] E => planeOverlap A B :=
  LinearMap.continuous_of_finiteDimensional
    ((LinearMap.trace ℝ E).comp ((ContinuousLinearMap.coeLM ℝ).comp
      ((ContinuousLinearMap.compL ℝ E E E).flip B).toLinearMap))

omit [FiniteDimensional ℝ E] in
/-- The overlap is additive in segments. -/
theorem planeOverlap_segment (A A' B : E →L[ℝ] E) (s : ℝ) :
    planeOverlap ((1 - s) • A + s • A') B =
      (1 - s) * planeOverlap A B + s * planeOverlap A' B := by
  simp [planeOverlap, add_comp, smul_comp]

/-- A plane meets itself in its dimension. -/
theorem planeOverlap_self (P : RealGrassmannian d E) : planeOverlap P.1 P.1 = d := by
  have h : P.1 ∘L P.1 = P.1 := P.2.1.isIdempotentElem.eq
  rw [planeOverlap, h, StarProjection.trace_eq_finrank_range P.2.1, P.2.2]

/-- **The ball around a plane.** -/
def planeBall (Q : RealGrassmannian d E) : Set (RealGrassmannian d E) :=
  {P | (d : ℝ) - 1 / 128 < planeOverlap P.1 Q.1}

/-- Balls are open. -/
theorem isOpen_planeBall (Q : RealGrassmannian d E) : IsOpen (planeBall Q) :=
  isOpen_lt continuous_const ((continuous_planeOverlap Q.1).comp continuous_subtype_val)

/-- A plane lies in its ball. -/
theorem self_mem_planeBall (Q : RealGrassmannian d E) : Q ∈ planeBall Q := by
  change (d : ℝ) - 1 / 128 < planeOverlap Q.1 Q.1
  rw [planeOverlap_self]
  norm_num

/-- The planes of a ball are near its centre in norm. -/
theorem norm_sub_le_of_mem_planeBall {P Q : RealGrassmannian d E} (h : P ∈ planeBall Q) :
    ‖P.1 - Q.1‖ ≤ 1 / 8 := by
  let b := stdOrthonormalBasis ℝ E
  have hA : IsSelfAdjoint (P.1 - Q.1) := P.2.1.isSelfAdjoint.sub Q.2.1.isSelfAdjoint
  have hsum : ∑ i, ‖(P.1 - Q.1) (b i)‖ ^ 2 ≤ 1 / 64 := by
    have h1 : ∀ i, ‖(P.1 - Q.1) (b i)‖ ^ 2 = ⟪P.1 (b i), P.1 (b i)⟫ -
        2 * ⟪P.1 (b i), Q.1 (b i)⟫ + ⟪Q.1 (b i), Q.1 (b i)⟫ := fun i => by
      rw [sub_apply, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← planeOverlap_eq_sum b P.2.1.isSelfAdjoint, ← planeOverlap_eq_sum b Q.2.1.isSelfAdjoint,
      planeOverlap_self]
    change (d : ℝ) - 1 / 128 < planeOverlap P.1 Q.1 at h
    linarith
  refine opNorm_le_bound _ (by norm_num) fun x => ?_
  have hx : (P.1 - Q.1) x = ∑ i, b.repr x i • (P.1 - Q.1) (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp [map_sum]
  have hr : ∑ i, b.repr x i ^ 2 = ‖x‖ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
  calc ‖(P.1 - Q.1) x‖ ≤ ∑ i, |b.repr x i| * ‖(P.1 - Q.1) (b i)‖ := by
        rw [hx]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
          rw [norm_smul, Real.norm_eq_abs])
    _ ≤ Real.sqrt (∑ i, |b.repr x i| ^ 2) * Real.sqrt (∑ i, ‖(P.1 - Q.1) (b i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ‖x‖ * (1 / 8) := by
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (norm_nonneg _)
        · simp [sq_abs, hr]
        · refine (Real.sqrt_le_left (by norm_num)).2 ?_
          calc ∑ i, ‖(P.1 - Q.1) (b i)‖ ^ 2 ≤ 1 / 64 := hsum
            _ = (1 / 8) ^ 2 := by norm_num
    _ = 1 / 8 * ‖x‖ := mul_comm _ _

/-- A plane is a rounding of an operator when it commutes with it and is near it. -/
def IsRounding (X : E →L[ℝ] E) (P : RealGrassmannian d E) : Prop :=
  X ∘L P.1 = P.1 ∘L X ∧ ‖P.1 - X‖ ≤ 2 / 5

/-- An operator has at most one rounding. -/
theorem IsRounding.eq {X : E →L[ℝ] E} {P P' : RealGrassmannian d E} (h : IsRounding X P)
    (h' : IsRounding X P') : P = P' := by
  have key : ∀ P P' : RealGrassmannian d E, IsRounding X P → IsRounding X P' →
      P.1 * P'.1 = P.1 := by
    intro P P' h h'
    have hP : P.1 * P.1 = P.1 := P.2.1.isIdempotentElem.eq
    have hP' : P'.1 * P'.1 = P'.1 := P'.2.1.isIdempotentElem.eq
    set K := P.1 - P.1 * P'.1 with hK
    have h1 : K * P'.1 = 0 := by rw [hK, sub_mul, mul_assoc, hP', sub_self]
    have h2 : P.1 * K = K := by rw [hK, mul_sub, ← mul_assoc, hP]
    have hc : X * P.1 = P.1 * X := h.1
    have hc' : X * P'.1 = P'.1 * X := h'.1
    have hXK : X * K = K * X := by
      rw [hK, mul_sub, sub_mul, ← mul_assoc, hc, mul_assoc, hc', mul_assoc]
    have hlow : K = X * K + (P.1 - X) * K := by
      rw [sub_mul, h2]; abel
    have hup : X * K = K * (X - P'.1) := by
      rw [mul_sub K, h1, sub_zero, hXK]
    have hn : ‖K‖ ≤ 4 / 5 * ‖K‖ := by
      calc ‖K‖ = ‖K * (X - P'.1) + (P.1 - X) * K‖ := by rw [← hup, ← hlow]
        _ ≤ ‖K‖ * ‖X - P'.1‖ + ‖P.1 - X‖ * ‖K‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ ‖K‖ * (2 / 5) + 2 / 5 * ‖K‖ := by
          rw [norm_sub_rev X]
          exact add_le_add (mul_le_mul_of_nonneg_left h'.2 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _))
        _ = 4 / 5 * ‖K‖ := by ring
    have h0 : K = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg K])
    exact (sub_eq_zero.1 h0).symm
  refine Subtype.ext ?_
  have e := key P P' h h'
  have e' := congrArg star (key P' P h' h)
  rw [star_mul, P.2.1.isSelfAdjoint.star_eq, P'.2.1.isSelfAdjoint.star_eq] at e'
  exact e.symm.trans e'

/-- A rounding kills the vectors that the operator kills. -/
theorem IsRounding.apply_eq_zero {X : E →L[ℝ] E} {P : RealGrassmannian d E}
    (h : IsRounding X P) {x : E} (hx : X x = 0) : P.1 x = 0 := by
  have hXy : X (P.1 x) = 0 := by
    change (X ∘L P.1) x = 0
    rw [h.1]
    simp [hx]
  have hy : (P.1 - X) (P.1 x) = P.1 x := by
    have hP : P.1 (P.1 x) = P.1 x :=
      congrArg (fun f : E →L[ℝ] E => f x) P.2.1.isIdempotentElem.eq
    rw [sub_apply, hP, hXy, sub_zero]
  have hn := (P.1 - X).le_opNorm (P.1 x)
  rw [hy] at hn
  have h2 := mul_le_mul_of_nonneg_right h.2 (norm_nonneg (P.1 x))
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg (P.1 x)])

/-- A point of the segment between two projections has values in `[0, 1]` on unit vectors. -/
theorem inner_segment_mem (P P' : RealGrassmannian d E) (s : I) {v : E} (hv : ‖v‖ = 1) :
    ⟪v, ((1 - (s : ℝ)) • P.1 + (s : ℝ) • P'.1) v⟫ ∈ Set.Icc (0 : ℝ) 1 := by
  have hb : ∀ R : RealGrassmannian d E, ⟪v, R.1 v⟫ ∈ Set.Icc (0 : ℝ) 1 := by
    intro R
    have he : R.1 (R.1 v) = R.1 v :=
      congrArg (fun f : E →L[ℝ] E => f v) R.2.1.isIdempotentElem.eq
    have h1 : ⟪v, R.1 v⟫ = ‖R.1 v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, R.2.1.isSelfAdjoint.isSymmetric.apply_clm, he]
    have h2 : ⟪v, R.1 v⟫ ≤ ‖R.1 v‖ := by
      simpa [hv] using real_inner_le_norm v (R.1 v)
    refine ⟨h1 ▸ sq_nonneg _, ?_⟩
    rw [h1] at h2 ⊢
    nlinarith [norm_nonneg (R.1 v)]
  rw [add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
  exact (convex_Icc (0 : ℝ) 1) (hb P) (hb P') (sub_nonneg.2 s.2.2) s.2.1 (by ring)

/-- The segment between two planes of a ball stays near its centre. -/
theorem norm_segment_sub_le {P P' Q : RealGrassmannian d E} (h : P ∈ planeBall Q)
    (h' : P' ∈ planeBall Q) (s : I) :
    ‖(1 - (s : ℝ)) • P.1 + (s : ℝ) • P'.1 - Q.1‖ ≤ 1 / 8 := by
  have e : (1 - (s : ℝ)) • P.1 + (s : ℝ) • P'.1 - Q.1 =
      (1 - (s : ℝ)) • (P.1 - Q.1) + (s : ℝ) • (P'.1 - Q.1) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  have hs := s.2.1
  have hs' := sub_nonneg.2 s.2.2
  rw [e]
  calc _ ≤ (1 - (s : ℝ)) * ‖P.1 - Q.1‖ + s * ‖P'.1 - Q.1‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg hs']
    _ ≤ (1 - (s : ℝ)) * (1 / 8) + s * (1 / 8) := by
        gcongr
        · exact norm_sub_le_of_mem_planeBall h
        · exact norm_sub_le_of_mem_planeBall h'
    _ = 1 / 8 := by ring

/-- The segment between two planes of a ball has a rounding, whose overlap with the centre is
at least that of the segment. -/
theorem exists_isRounding_segment {P P' Q : RealGrassmannian d E} (h : P ∈ planeBall Q)
    (h' : P' ∈ planeBall Q) (s : I) :
    ∃ R : RealGrassmannian d E, IsRounding ((1 - (s : ℝ)) • P.1 + (s : ℝ) • P'.1) R ∧
      (1 - (s : ℝ)) * planeOverlap P.1 Q.1 + s * planeOverlap P'.1 Q.1 ≤
        planeOverlap R.1 Q.1 := by
  classical
  set X := (1 - (s : ℝ)) • P.1 + (s : ℝ) • P'.1 with hX
  have hXsa : IsSelfAdjoint X :=
    ((IsSelfAdjoint.all _).smul P.2.1.isSelfAdjoint).add
      ((IsSelfAdjoint.all _).smul P'.2.1.isSelfAdjoint)
  have hsym := isSelfAdjoint_iff_isSymmetric.1 hXsa
  set b := hsym.eigenvectorBasis rfl
  set ev : Fin (finrank ℝ E) → ℝ := hsym.eigenvalues rfl with hevdef
  have hev : ∀ i, X (b i) = ev i • b i := fun i => hsym.apply_eigenvectorBasis rfl i
  have hnorm : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hval : ∀ i, ev i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    have := inner_segment_mem P P' s (hnorm i)
    rwa [← hX, hev, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow,
      mul_one] at this
  -- every eigenvalue is near `0` or `1`, as every vector of the centre is
  have hnear : ∀ i, ‖Q.1 (b i) - ev i • b i‖ ≤ 1 / 8 := fun i => by
    rw [← hev, ← norm_sub_rev]
    change ‖(X - Q.1) (b i)‖ ≤ 1 / 8
    refine (le_opNorm _ _).trans ?_
    rw [hnorm, mul_one]
    exact norm_segment_sub_le h h' s
  set q : Fin (finrank ℝ E) → ℝ := fun i => ⟪b i, Q.1 (b i)⟫
  have hq : ∀ i, q i = ‖Q.1 (b i)‖ ^ 2 := fun i => by
    rw [← real_inner_self_eq_norm_sq, Q.2.1.isSelfAdjoint.isSymmetric.apply_clm]
    exact congrArg _ (congrArg (fun f : E →L[ℝ] E => f (b i)) Q.2.1.isIdempotentElem.eq).symm
  have hdist : ∀ i, (1 - 2 * ev i) * q i + ev i ^ 2 ≤ 1 / 64 := fun i => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnear i) 2
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hnorm, mul_one, Real.norm_eq_abs, sq_abs,
      Q.2.1.isSelfAdjoint.isSymmetric.apply_clm, ← hq i] at h1
    change q i - 2 * (ev i * q i) + ev i ^ 2 ≤ _ at h1
    linarith
  have hq01 : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    have := inner_segment_mem Q Q (0 : I) (hnorm i)
    simpa using this
  -- the projection on the eigenvectors with eigenvalue above a half
  set p : Fin (finrank ℝ E) → ℝ := fun i => if 1 / 2 < ev i then 1 else 0 with hp
  have hclose : ∀ i, |p i - ev i| ≤ 1 / 8 ∧ 0 ≤ (p i - ev i) * (q i - 1 / 2) := fun i => by
    have h1 := hdist i
    have h2 := hq01 i
    have h3 := hval i
    by_cases hi : 1 / 2 < ev i
    · have hle : 1 - ev i ≤ 1 / 8 := by nlinarith [h2.2]
      have hq' : 1 / 2 ≤ q i := by nlinarith [h2.2]
      simp only [hp, if_pos hi]
      exact ⟨by rw [abs_of_nonneg (by linarith [h3.2])]; exact hle,
        mul_nonneg (by linarith [h3.2]) (by linarith)⟩
    · push Not at hi
      have hle : ev i ≤ 1 / 8 := by nlinarith [h2.1]
      have hq' : q i ≤ 1 / 2 := by nlinarith [h2.1]
      simp only [hp, if_neg (not_lt.2 hi)]
      exact ⟨by rw [zero_sub, abs_neg, abs_of_nonneg h3.1]; exact hle,
        mul_nonneg_of_nonpos_of_nonpos (by linarith [h3.1]) (by linarith)⟩
  set R : E →L[ℝ] E := ∑ i, p i • (innerSL ℝ (b i)).smulRight (b i) with hR
  have hRb : ∀ j, R (b j) = p j • b j := fun j => by
    simp [hR, orthonormal_iff_ite.1 b.orthonormal]
  have hext : ∀ A B : E →L[ℝ] E, (∀ j, A (b j) = B (b j)) → A = B := fun A B hAB =>
    ContinuousLinearMap.coe_inj.1 (b.toBasis.ext fun j => by simpa using hAB j)
  have hRsa : IsSelfAdjoint R := by
    refine isSelfAdjoint_iff_isSymmetric.2 fun x y => ?_
    simp [hR, inner_sum, sum_inner, inner_smul_left, inner_smul_right, real_inner_comm (b _) x]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hRid : IsIdempotentElem R := by
    refine hext _ _ fun j => ?_
    change R (R (b j)) = R (b j)
    simp only [hRb, map_smul, smul_smul]
    have hpp : p j * p j = p j := by
      simp only [hp]
      split_ifs <;> norm_num
    rw [hpp]
  have hcomm : X ∘L R = R ∘L X := hext _ _ fun j => by
    simp [hRb, hev, smul_smul, mul_comm]
  have hdiff : ‖R - X‖ ≤ 1 / 8 := by
    refine opNorm_le_bound _ (by norm_num) fun x => ?_
    have hrep : ∀ i, b.repr ((R - X) x) i = (p i - ev i) * b.repr x i := fun i => by
      rw [b.repr_apply_apply, b.repr_apply_apply, ← (hRsa.sub hXsa).isSymmetric.apply_clm]
      simp [hRb, hev, inner_sub_left, inner_smul_left, sub_mul]
    rw [← b.repr.norm_map, ← b.repr.norm_map x]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hrep, mul_pow, ← sq_abs (p i - ev i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hclose i).1 2) (sq_nonneg _)
  have hproj : IsStarProjection R := ⟨hRid, hRsa⟩
  have hRQ : ‖R - Q.1‖ < 1 :=
    ((norm_sub_le_norm_sub_add_norm_sub R X Q.1).trans
      (add_le_add hdiff (norm_segment_sub_le h h' s))).trans_lt (by norm_num)
  have hrank : finrank ℝ R.range = d := by
    have hle : ∀ {A B : E →L[ℝ] E}, IsStarProjection A → IsStarProjection B → ‖A - B‖ < 1 →
        finrank ℝ A.range ≤ finrank ℝ B.range := by
      intro A B hA hB hAB
      refine LinearMap.finrank_le_finrank_of_injective
        (f := (B : E →ₗ[ℝ] E).restrict (p := A.range) (q := B.range) fun x _ => ⟨x, rfl⟩) ?_
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨x, y, rfl⟩ hx
      have hB0 : B (A y) = 0 := congrArg Subtype.val hx
      have hAA : A (A y) = A y :=
        congrArg (fun f : E →L[ℝ] E => f y) hA.isIdempotentElem.eq
      have hn := (A - B).le_opNorm (A y)
      rw [sub_apply, hB0, hAA, sub_zero] at hn
      refine Subtype.ext (norm_le_zero_iff.1 ?_ : A y = 0)
      nlinarith [norm_nonneg (A y)]
    rw [← Q.2.2]
    exact le_antisymm (hle hproj Q.2.1 hRQ) (hle Q.2.1 hproj (norm_sub_rev R Q.1 ▸ hRQ))
  let R' : RealGrassmannian d E := ⟨R, hproj, hrank⟩
  refine ⟨R', ⟨hcomm, hdiff.trans (by norm_num)⟩, ?_⟩
  rw [← planeOverlap_segment, ← hX, planeOverlap_eq_sum b hXsa,
    planeOverlap_eq_sum b hRsa]
  have hpl : ∀ i, ⟪R (b i), Q.1 (b i)⟫ = p i * q i := fun i => by
    rw [hRb, inner_smul_left]; rfl
  have hel : ∀ i, ⟪X (b i), Q.1 (b i)⟫ = ev i * q i := fun i => by
    rw [hev, inner_smul_left]; rfl
  simp only [hpl, hel]
  have htr : ∑ i, p i = ∑ i, ev i := by
    have hd : ∀ R₀ : RealGrassmannian d E, ∑ i, ⟪b i, R₀.1 (b i)⟫ = d := fun R₀ => by
      refine Eq.trans ?_ ((StarProjection.trace_eq_finrank_range R₀.2.1).trans
        (congrArg Nat.cast R₀.2.2))
      rw [LinearMap.trace_eq_sum_inner _ b]
      rfl
    calc ∑ i, p i = ∑ i, ⟪b i, R (b i)⟫ := by simp [hRb, inner_smul_right, hnorm]
      _ = d := hd R'
      _ = (1 - (s : ℝ)) * d + s * d := by ring
      _ = ∑ i, ⟪b i, X (b i)⟫ := by
        simp only [hX, add_apply, smul_apply, inner_add_right, inner_smul_right,
          Finset.sum_add_distrib, ← Finset.mul_sum, hd]
      _ = ∑ i, ev i := by simp [hev, inner_smul_right, hnorm]
  have hnonneg := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hclose i).2
  have he : ∀ i, (p i - ev i) * (q i - 1 / 2) =
      p i * q i - ev i * q i - (p i - ev i) * (1 / 2) := fun i => by ring
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_mul] at hnonneg
  rw [htr, sub_self, zero_mul, sub_zero] at hnonneg
  linarith

variable (d E) in
/-- The pairs of planes that lie in a common ball. -/
abbrev MixablePair : Type _ :=
  {p : RealGrassmannian d E × RealGrassmannian d E //
    ∃ Q, p.1 ∈ planeBall Q ∧ p.2 ∈ planeBall Q}

/-- The point of the segment between the projections of a pair. -/
def segmentOp (w : MixablePair E d × I) : E →L[ℝ] E :=
  (1 - (w.2 : ℝ)) • w.1.1.1.1 + (w.2 : ℝ) • w.1.1.2.1

/-- The segment of a pair has a rounding. -/
theorem exists_isRounding_segmentOp (w : MixablePair E d × I) :
    ∃ R : RealGrassmannian d E, IsRounding (segmentOp w) R := by
  obtain ⟨Q, h, h'⟩ := w.1.2
  exact (exists_isRounding_segment h h' w.2).imp fun R hR => hR.1

/-- The rounding of the segment of a pair. -/
def mixPlane (w : MixablePair E d × I) : RealGrassmannian d E :=
  (exists_isRounding_segmentOp w).choose

/-- The rounding of a segment depends continuously on the pair and the time. -/
theorem continuous_mixPlane : Continuous (mixPlane (E := E) (d := d)) := by
  have : CompactSpace (RealGrassmannian d E) :=
    isCompact_iff_compactSpace.mp (StarProjection.isCompact_setOf_finrank_range_eq d)
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have hset : mixPlane ⁻¹' C = Prod.fst ''
      ({p : (MixablePair E d × I) × RealGrassmannian d E | IsRounding (segmentOp p.1) p.2} ∩
        Prod.snd ⁻¹' C) := by
    ext w
    constructor
    · exact fun hw => ⟨(w, mixPlane w), ⟨(exists_isRounding_segmentOp w).choose_spec, hw⟩, rfl⟩
    · rintro ⟨⟨w, R⟩, ⟨hR, hR'⟩, rfl⟩
      have e : mixPlane w = R := (exists_isRounding_segmentOp w).choose_spec.eq hR
      change mixPlane w ∈ C
      rw [e]
      exact hR'
  rw [hset]
  refine isClosedMap_fst_of_compactSpace _ (IsClosed.inter ?_ (hC.preimage continuous_snd))
  have hX : Continuous fun p : (MixablePair E d × I) × RealGrassmannian d E =>
      segmentOp p.1 := by
    unfold segmentOp
    fun_prop
  have hR : Continuous fun p : (MixablePair E d × I) × RealGrassmannian d E =>
      (p.2.1 : E →L[ℝ] E) := continuous_subtype_val.comp continuous_snd
  exact (isClosed_eq (hX.clm_comp hR) (hR.clm_comp hX)).inter
    (isClosed_le (hR.sub hX).norm continuous_const)

/-- **The path between two planes of a common ball.** -/
def planeMix : C(MixablePair E d × I, RealGrassmannian d E) :=
  ⟨mixPlane, continuous_mixPlane⟩

/-- The path starts at the first plane. -/
theorem planeMix_zero (p : MixablePair E d) : planeMix (p, 0) = p.1.1 := by
  refine (exists_isRounding_segmentOp (p, 0)).choose_spec.eq ?_
  simp [IsRounding, segmentOp]
  norm_num

/-- The path ends at the second plane. -/
theorem planeMix_one (p : MixablePair E d) : planeMix (p, 1) = p.1.2 := by
  refine (exists_isRounding_segmentOp (p, 1)).choose_spec.eq ?_
  simp [IsRounding, segmentOp]
  norm_num

/-- The path between equal planes is constant. -/
theorem planeMix_of_eq (p : MixablePair E d) (h : p.1.2 = p.1.1) (s : I) :
    planeMix (p, s) = p.1.1 := by
  refine (exists_isRounding_segmentOp (p, s)).choose_spec.eq ?_
  have e : segmentOp (p, s) = p.1.1.1 := by
    simp [segmentOp, h, ← add_smul]
  rw [e]
  simp [IsRounding]
  norm_num

/-- **The path stays in every ball that contains both ends.** -/
theorem planeMix_mem_planeBall (p : MixablePair E d) (s : I) {Q : RealGrassmannian d E}
    (h : p.1.1 ∈ planeBall Q) (h' : p.1.2 ∈ planeBall Q) : planeMix (p, s) ∈ planeBall Q := by
  obtain ⟨R, hR, hle⟩ := exists_isRounding_segment h h' s
  have e : planeMix (p, s) = R := (exists_isRounding_segmentOp (p, s)).choose_spec.eq hR
  rw [e]
  refine lt_of_lt_of_le ?_ hle
  change (d : ℝ) - 1 / 128 < planeOverlap p.1.1.1 Q.1 at h
  change (d : ℝ) - 1 / 128 < planeOverlap p.1.2.1 Q.1 at h'
  rcases eq_or_lt_of_le s.2.1 with hs | hs
  · simpa [← hs] using h
  · nlinarith [mul_lt_mul_of_pos_left h' hs,
      mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 s.2.2)]

/-- **The path keeps the vectors orthogonal to both ends.** -/
theorem planeMix_apply_eq_zero (p : MixablePair E d) (s : I) {x : E} (h : p.1.1.1 x = 0)
    (h' : p.1.2.1 x = 0) : (planeMix (p, s)).1 x = 0 :=
  (exists_isRounding_segmentOp (p, s)).choose_spec.apply_eq_zero (by simp [segmentOp, h, h'])

end TangleGeneral
