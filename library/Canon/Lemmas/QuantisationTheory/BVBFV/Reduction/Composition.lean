/-
Composites of reductions of residual fields and their Gaussian factors.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.GaussianProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Independence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exponential

/-!
# The torsion factor along a reduction

The composite of two reductions is a reduction, and the frames of two fibre integrals along them
give a frame of the composite whose Gaussian factor is the product.  So the torsion factor of a
space times the constant of a fibre integral of its state is the torsion factor of the smaller
space.

## Main definitions

* `QuantisationTheory.BVBFV.composeReduction`: the composite of two reductions.

## Main results

* `QuantisationTheory.BVBFV.isResidualReduction_composeReduction`: it is a reduction.
* `QuantisationTheory.BVBFV.gaussianFactor_composite`: the Gaussian factor of a composite frame.
* `QuantisationTheory.BVBFV.fibreConstant_eq_mul_of_reduction`: the constants multiply.
* `QuantisationTheory.BVBFV.isTorsionFactor_mul_fibreConstant`: the torsion factor of the smaller
  space.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' W'' : ResidualSpace P}

/-- The composite of the matrices of two reductions. -/
def composeReduction (M : Bool → W'.Res → W.Res → ℝ) (M' : Bool → W''.Res → W'.Res → ℝ) :
    Bool → W''.Res → W.Res → ℝ :=
  fun k t r => ∑ u, M' k t u * M k u r

variable {M : Bool → W'.Res → W.Res → ℝ} {M' : Bool → W''.Res → W'.Res → ℝ}

/-- The coefficients of a combination through a composite. -/
theorem sum_mul_composeReduction (k : Bool) (v : W''.Res → ℝ) (r : W.Res) :
    ∑ t, v t * composeReduction M M' k t r = ∑ u, (∑ t, v t * M' k t u) * M k u r := by
  simp only [composeReduction, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- A vector whose form is closed is a cycle. -/
theorem differentialA_eq_zero_of_closed {q : ℕ} {a : W.Res → ℝ} (ha : IsHomogeneous W q a)
    (β : P.closedA q) (hβ : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β.1.1 x w = ∑ r, a r * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) :
    differentialA W a = 0 := by
  have hform : formA W q a = β.1 :=
    Subtype.ext <| funext fun x => ContinuousAlternatingMap.ext fun w =>
      (formA_apply W q a x w).trans (hβ x w).symm
  refine eq_zero_of_formA_eq_zero W (isHomogeneous_differentialA W ha) (Subtype.ext ?_)
  rw [← extDeriv_formA W q _ ha, hform]
  exact β.2

/-- A vector whose dual form is closed is a cocycle. -/
theorem differentialB_eq_zero_of_closed {q : ℕ} {b : W.Res → ℝ}
    (hb : ∀ r, n + 1 - W.deg r ≠ q → b r = 0) (β : P.closedB q)
    (hβ : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β.1.1 x w = ∑ r, b r * wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩] w) :
    differentialB W b = 0 := by
  have hform : formB W q b = β.1 :=
    Subtype.ext <| funext fun x => ContinuousAlternatingMap.ext fun w =>
      (formB_apply W q b x w).trans (hβ x w).symm
  have hzero : formB W (q + 1) (fun r => (-1 : ℝ) ^ (n + 1 + W.deg r) * differentialB W b r) = 0 :=
    Subtype.ext (by rw [← extDeriv_formB W q hb, hform]; exact β.2)
  funext r
  by_cases hr : n + 1 - W.deg r = q + 1
  · have h := wedgeIntegral_form W (W.deg_le r) (Pi.single r 1)
      (fun r => (-1 : ℝ) ^ (n + 1 + W.deg r) * differentialB W b r)
      fun s hs => Pi.single_eq_of_ne (fun e : s = r => hs (e ▸ rfl)) _
    rw [hr, hzero] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    have h0 : (-1 : ℝ) ^ (n + 1 + W.deg r) * differentialB W b r = 0 := by
      refine h.symm.trans ?_
      exact LinearMap.map_zero₂ (integralForm (W.deg r) (q + 1)) _
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))
  · rw [differentialB_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : W.deg s = W.deg r + 1
    · have := W.deg_le s
      rw [hb s (by omega), mul_zero]
    · rw [W.differential_eq_zero r s hs, zero_mul]

/-- **Reductions compose.** -/
theorem isResidualReduction_composeReduction (hM : IsResidualReduction W W' M)
    (hM' : IsResidualReduction W' W'' M') :
    IsResidualReduction W W'' (composeReduction M M') := by
  refine ⟨fun k t r h => Finset.sum_eq_zero fun u _ => ?_, fun t t' => ?_, fun t s => ?_,
    fun t s => ?_, fun q v β' β hv hval => ?_, fun q v β' β hv hval => ?_⟩
  · by_cases hu : W'.deg u = W''.deg t
    · rw [hM.1 k u r (hu ▸ h), mul_zero]
    · rw [hM'.1 k t u hu, zero_mul]
  · refine Eq.trans ?_ (hM'.2.1 t t')
    simp only [composeReduction, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    have h : ∀ v, ∑ r, M' true t u * M true u r * (M' false t' v * M false v r) =
        M' true t u * M' false t' v * ∑ r, M true u r * M false v r := fun v => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [h, hM.2.1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · calc ∑ r, composeReduction M M' true t r * W.differential r s
        = ∑ u, M' true t u * ∑ r, M true u r * W.differential r s := by
          simp only [composeReduction, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ w, (∑ u, M' true t u * W'.differential u w) * M true w s := by
          simp only [hM.2.2.1, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ v, W''.differential t v * composeReduction M M' true v s := by
          simp only [hM'.2.2.1, composeReduction, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  · calc ∑ r, composeReduction M M' false t r * W.differential s r
        = ∑ u, M' false t u * ∑ r, M false u r * W.differential s r := by
          simp only [composeReduction, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ w, (∑ u, M' false t u * W'.differential w u) * M false w s := by
          simp only [hM.2.2.2.1, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ v, W''.differential v t * composeReduction M M' false v s := by
          simp only [hM'.2.2.2.1, composeReduction, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  · let b : W'.Res → ℝ := fun u => ∑ t, v t * M' true t u
    have hb : IsHomogeneous W' q b := fun u hu => Finset.sum_eq_zero fun t _ => by
      by_cases ht : W''.deg t = q
      · rw [hM'.1 true t u (ht ▸ hu), mul_zero]
      · rw [hv t ht, zero_mul]
    have hz : differentialA W' b = 0 := funext fun s => by
      have h : ∀ u, ∑ t, v t * W''.differential t u = 0 := fun u =>
        (differentialA_apply W'' v u).symm.trans
          (congrFun (differentialA_eq_zero_of_closed hv β' fun x w => (hval x w).1) u)
      calc differentialA W' b s = ∑ t, v t * ∑ u, M' true t u * W'.differential u s := by
            simp only [differentialA_apply, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ u, (∑ t, v t * W''.differential t u) * M' true u s := by
            simp only [hM'.2.2.1, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = 0 := by simp only [h, zero_mul, Finset.sum_const_zero]
    refine (hM.2.2.2.2.1 q b (cycleForm W' q ⟨b, hb, hz⟩) β hb fun x w =>
      ⟨formA_apply W' q b x w, ?_⟩).trans (hM'.2.2.2.2.1 q v β' _ hv fun x w =>
        ⟨(hval x w).1, formA_apply W' q b x w⟩)
    simp only [(hval x w).2, sum_mul_composeReduction, b]
  · let b : W'.Res → ℝ := fun u => ∑ t, v t * M' false t u
    have hb : ∀ u, n + 1 - W'.deg u ≠ q → b u = 0 := fun u hu => Finset.sum_eq_zero fun t _ => by
      by_cases ht : n + 1 - W''.deg t = q
      · rw [hM'.1 false t u fun e => hu (e ▸ ht), mul_zero]
      · rw [hv t ht, zero_mul]
    have hz : differentialB W' b = 0 := funext fun s => by
      have h : ∀ u, ∑ t, W''.differential u t * v t = 0 := fun u =>
        (differentialB_apply W'' v u).symm.trans
          (congrFun (differentialB_eq_zero_of_closed hv β' fun x w => (hval x w).1) u)
      calc differentialB W' b s = ∑ t, v t * ∑ u, M' false t u * W'.differential s u := by
            simp only [differentialB_apply, b, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ u, (∑ t, W''.differential u t * v t) * M' false u s := by
            simp only [hM'.2.2.2.1, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by simp only [h, zero_mul, Finset.sum_const_zero]
    refine (hM.2.2.2.2.2 q b ⟨formB W' q b,
      LinearMap.mem_ker.2 (extDeriv_formB_eq_zero W' q hz hb)⟩ β hb fun x w =>
      ⟨formB_apply W' q b x w, ?_⟩).trans (hM'.2.2.2.2.2 q v β' _ hv fun x w =>
        ⟨(hval x w).1, formB_apply W' q b x w⟩)
    simp only [(hval x w).2, sum_mul_composeReduction, b]

variable {ι : Type} [Fintype ι]

/-- The rows of a composite are the images of the rows of the second matrix. -/
theorem componentMatrix_composeReduction (x : Bool × ι × W''.Res) :
    componentMatrix ι (composeReduction M M') x =
      componentMatrix ι M' x ᵥ* reductionMatrix W W' ι M := by
  obtain ⟨k, i, t⟩ := x
  funext y
  rw [componentMatrix_eq, componentMatrix_eq, Matrix.vecMul, dotProduct, sum_componentVector_mul,
    componentVector_apply]
  by_cases h : y.1 = k ∧ y.2.1 = i
  · obtain ⟨rfl, rfl⟩ := h
    simp [composeReduction, reductionMatrix, componentMatrix]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    show _ * componentMatrix ι M (k, i, u) y = 0
    rw [componentMatrix, if_neg fun e => h ⟨e.1.symm, e.2.symm⟩, mul_zero]

/-- A bilinear form on the image of a vector. -/
theorem bilin_vecMul (B : LinearMap.BilinForm ℝ (Bool × ι × W.Res → ℝ))
    (u : Bool × ι × W.Res → ℝ) (v : Bool × ι × W'.Res → ℝ) :
    B u (v ᵥ* reductionMatrix W W' ι M) = ∑ x, v x * B u (componentMatrix ι M x) ∧
      B (v ᵥ* reductionMatrix W W' ι M) u = ∑ x, v x * B (componentMatrix ι M x) u := by
  rw [show v ᵥ* reductionMatrix W W' ι M = ∑ x, v x • componentMatrix ι M x from funext fun y => by
    simp [Matrix.vecMul, dotProduct, reductionMatrix, Finset.sum_apply]]
  simp [map_sum]

/-- The image of a homogeneous vector is homogeneous. -/
theorem vecMul_reductionMatrix_eq_zero (hM : IsResidualReduction W W' M) {a : ℤ}
    {v : Bool × ι × W'.Res → ℝ} (hv : ∀ x, coordinateDegree W'.deg x ≠ a → v x = 0)
    (y : Bool × ι × W.Res) (hy : coordinateDegree W.deg y ≠ a) :
    (v ᵥ* reductionMatrix W W' ι M) y = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : coordinateDegree W'.deg x = a
  · exact mul_eq_zero_of_right _ (reductionMatrix_eq_zero hM (hx.symm ▸ hy))
  · rw [hv x hx, zero_mul]

/-- A reduction keeps the pairing and the action. -/
theorem coordinatePairing_vecMul (hM : IsResidualReduction W W' M)
    (v w : Bool × ι × W'.Res → ℝ) :
    coordinatePairing n W.deg (v ᵥ* reductionMatrix W W' ι M) (w ᵥ* reductionMatrix W W' ι M) =
        coordinatePairing n W'.deg v w ∧
      actionValue W (v ᵥ* reductionMatrix W W' ι M) (w ᵥ* reductionMatrix W W' ι M) =
        actionValue W' v w := by
  constructor
  · rw [← pairingForm_apply, (bilin_vecMul _ _ _).1, ← pairingMatrix_apply_pairing, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [(bilin_vecMul _ _ _).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [pairingForm_apply, coordinatePairing_image hM]; ring
  · rw [← actionForm_apply, (bilin_vecMul _ _ _).1, actionValue, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [(bilin_vecMul _ _ _).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [actionForm_apply, actionValue_matrix hM]; ring

/-- Vectors orthogonal to the image do not meet the images of vectors. -/
theorem coordinatePairing_vecMul_eq_zero {u : Bool × ι × W.Res → ℝ}
    (hu : ∀ x, coordinatePairing n W.deg u (componentMatrix ι M x) = 0)
    (v : Bool × ι × W'.Res → ℝ) :
    coordinatePairing n W.deg u (v ᵥ* reductionMatrix W W' ι M) = 0 ∧
      coordinatePairing n W.deg (v ᵥ* reductionMatrix W W' ι M) u = 0 := by
  have h : coordinatePairing n W.deg u (v ᵥ* reductionMatrix W W' ι M) = 0 := by
    rw [← pairingForm_apply, (bilin_vecMul _ _ _).1]
    exact Finset.sum_eq_zero fun x _ => by rw [pairingForm_apply, hu, mul_zero]
  exact ⟨h, (coordinatePairing_symm W.deg _ _).trans h⟩

/-- The Berezinian sees the degrees only by their parity. -/
theorem parityBerezinian_congr {T : Type} [Fintype T] [DecidableEq T] {d d' : T → ℤ}
    (h : ∀ x, Even (d x) ↔ Even (d' x)) (G : Matrix T T ℝ) :
    parityBerezinian d G = parityBerezinian d' G := by
  have ho : ∀ x, Odd (d x) ↔ Odd (d' x) := fun x => by
    simp only [← Int.not_even_iff_odd, h]
  rw [parityBerezinian, parityBerezinian]
  exact congrArg₂ (fun a b : ℝ => |a| / |b|)
    (Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight h)
      (G.submatrix (fun b : {b // Even (d' b)} => b.1) (fun b => b.1)))
    (Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight ho)
      (G.submatrix (fun b : {b // Odd (d' b)} => b.1) (fun b => b.1)))

/-- The Berezinian of a product with a matrix that keeps the parity. -/
theorem parityBerezinian_mul {T : Type} [Fintype T] [DecidableEq T] {d : T → ℤ} {A : Matrix T T ℝ}
    (hA : ∀ i k, A i k ≠ 0 → (Even (d i) ↔ Even (d k))) (B : Matrix T T ℝ) :
    parityBerezinian d (A * B) = parityBerezinian d A * parityBerezinian d B := by
  rw [parityBerezinian, parityBerezinian, parityBerezinian,
    submatrix_mul_of_preserves_left A B (fun x => Even (d x)) fun i k hi h => (hA i k h).1 hi,
    submatrix_mul_of_preserves_left A B (fun x => Odd (d x)) fun i k hi h => by
      simpa only [← Int.not_even_iff_odd, hA i k h] using hi,
    Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, div_mul_div_comm]

/-- The Berezinian of a renamed matrix, for whichever decisions of equality. -/
theorem parityBerezinian_rename {T U : Type} [Fintype T] [Fintype U] [DecidableEq T]
    [DecidableEq U] (e : T ≃ U) (d : U → ℤ) (G : Matrix U U ℝ) :
    parityBerezinian (d ∘ e) (G.submatrix e e) = parityBerezinian d G := by
  convert parityBerezinian_submatrix_equiv e d G using 2

/-- The Berezinian of a matrix beside the identity, for whichever decisions of equality. -/
theorem parityBerezinian_fromBlocks_one {T U : Type} [Fintype T] [Fintype U] [DecidableEq T]
    [DecidableEq U] [DecidableEq (T ⊕ U)] (d : T ⊕ U → ℤ) (A : Matrix T T ℝ) :
    parityBerezinian d (fromBlocks A 0 0 1) = parityBerezinian (fun a => d (Sum.inl a)) A := by
  have h := parityBerezinian_fromBlocks d A (1 : Matrix U U ℝ)
  rw [parityBerezinian_eq_one _ rfl, mul_one] at h
  convert h using 2

section Frames

variable {m m' : ℕ} {de : Fin m → ℤ} {de' : Fin m' → ℤ}
  {e f : Fin m → Bool × ι × W.Res → ℝ} {e' f' : Fin m' → Bool × ι × W'.Res → ℝ}

/-- The lines of a composite frame. -/
def compositeLines (M : Bool → W'.Res → W.Res → ℝ) (e : Fin m → Bool × ι × W.Res → ℝ)
    (e' : Fin m' → Bool × ι × W'.Res → ℝ) : Fin (m + m') → Bool × ι × W.Res → ℝ :=
  fun r => Sum.elim e (fun s => e' s ᵥ* reductionMatrix W W' ι M) (finSumFinEquiv.symm r)

/-- The degrees of the lines of a composite frame. -/
def compositeDegree (de : Fin m → ℤ) (de' : Fin m' → ℤ) : Fin (m + m') → ℤ :=
  fun r => Sum.elim de de' (finSumFinEquiv.symm r)

/-- The members of a composite frame as those of the second frame and the lines of the first. -/
def compositeIndex (X : Type) (m m' : ℕ) :
    X ⊕ Fin (m + m') ⊕ Fin (m + m') ≃ (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m) :=
  ((Equiv.refl _).sumCongr (((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm _ _ _ _)).trans (Equiv.sumComm _ _))).trans (Equiv.sumAssoc _ _ _).symm

/-- The lines of the first frame in a composite. -/
theorem compositeIndex_inl (X : Type) (r : Fin m) :
    compositeIndex X m m' (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl r)))) = Sum.inr (Sum.inl r) ∧
      compositeIndex X m m' (Sum.inr (Sum.inr (finSumFinEquiv (Sum.inl r)))) =
        Sum.inr (Sum.inr r) := by
  simp [compositeIndex, Equiv.sumAssoc, Equiv.sumSumSumComm]

/-- The lines of the second frame in a composite. -/
theorem compositeIndex_inr (X : Type) (r : Fin m') :
    compositeIndex X m m' (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr r)))) =
        Sum.inl (Sum.inr (Sum.inl r)) ∧
      compositeIndex X m m' (Sum.inr (Sum.inr (finSumFinEquiv (Sum.inr r)))) =
        Sum.inl (Sum.inr (Sum.inr r)) := by
  simp [compositeIndex, Equiv.sumAssoc, Equiv.sumSumSumComm]

omit [Fintype ι] in
/-- The degrees of the members of a composite frame. -/
theorem frameDegree_compositeIndex (z : (Bool × ι × W''.Res) ⊕ Fin (m + m') ⊕ Fin (m + m')) :
    frameDegree W''.deg (compositeDegree de de') z =
      Sum.elim (frameDegree W''.deg de') (Sum.elim de fun r => -1 - de r)
        (compositeIndex _ m m' z) := by
  rcases z with x | r | r
  · rfl
  all_goals
    obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    rcases r with r | r <;>
      simp [compositeIndex, compositeDegree, frameDegree, Equiv.sumAssoc, Equiv.sumSumSumComm]

variable (σ : (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
  (σ' : (Bool × ι × W''.Res) ⊕ Fin m' ⊕ Fin m' ≃ Bool × ι × W'.Res)

/-- The coordinates matched with a composite frame. -/
def compositeMatch : (Bool × ι × W''.Res) ⊕ Fin (m + m') ⊕ Fin (m + m') ≃ Bool × ι × W.Res :=
  (compositeIndex _ m m').trans ((σ'.sumCongr (Equiv.refl _)).trans σ)

variable (hM : IsResidualReduction W W' M) (hM' : IsResidualReduction W' W'' M')
  (hdeg : ∀ r y, (coordinateDegree W.deg y ≠ de r → e r y = 0) ∧
    (coordinateDegree W.deg y ≠ -1 - de r → f r y = 0))
  (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0 ∧
    coordinatePairing n W.deg (f r) (componentMatrix ι M x) = 0)
  (hdual : ∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
    coordinatePairing n W.deg (e r) (f s) = if r = s then 1 else 0)
  (hpar : ∀ z, Even (coordinateDegree W.deg (σ z)) ↔ Even (frameDegree W'.deg de z))
  (hdeg' : ∀ r y, (coordinateDegree W'.deg y ≠ de' r → e' r y = 0) ∧
    (coordinateDegree W'.deg y ≠ -1 - de' r → f' r y = 0))
  (horth' : ∀ r x, coordinatePairing n W'.deg (e' r) (componentMatrix ι M' x) = 0 ∧
    coordinatePairing n W'.deg (f' r) (componentMatrix ι M' x) = 0)
  (hdual' : ∀ r s, coordinatePairing n W'.deg (e' r) (e' s) = 0 ∧
    coordinatePairing n W'.deg (e' r) (f' s) = if r = s then 1 else 0)
  (hpar' : ∀ z, Even (coordinateDegree W'.deg (σ' z)) ↔ Even (frameDegree W''.deg de' z))

include hM hdeg hdeg' in
/-- The composite lines and conjugates are homogeneous. -/
theorem compositeLines_eq_zero (r : Fin (m + m')) (y : Bool × ι × W.Res) :
    (coordinateDegree W.deg y ≠ compositeDegree de de' r → compositeLines M e e' r y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - compositeDegree de de' r →
        compositeLines M f f' r y = 0) := by
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  simp only [compositeDegree, compositeLines, Equiv.symm_apply_apply]
  rcases r with r | r
  · exact hdeg r y
  · exact ⟨vecMul_reductionMatrix_eq_zero hM (fun x => (hdeg' r x).1) y,
      vecMul_reductionMatrix_eq_zero hM (fun x => (hdeg' r x).2) y⟩

include hM horth horth' in
/-- They are orthogonal to the image of the composite. -/
theorem coordinatePairing_compositeLines_image (r : Fin (m + m'))
    (x : Bool × ι × W''.Res) :
    coordinatePairing n W.deg (compositeLines M e e' r)
        (componentMatrix ι (composeReduction M M') x) = 0 ∧
      coordinatePairing n W.deg (compositeLines M f f' r)
        (componentMatrix ι (composeReduction M M') x) = 0 := by
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  simp only [compositeLines, Equiv.symm_apply_apply, componentMatrix_composeReduction]
  rcases r with r | r
  · exact ⟨(coordinatePairing_vecMul_eq_zero (fun x => (horth r x).1) _).1,
      (coordinatePairing_vecMul_eq_zero (fun x => (horth r x).2) _).1⟩
  · simp only [Sum.elim_inr, (coordinatePairing_vecMul hM _ _).1]
    exact horth' r x

include hM horth hdual hdual' in
/-- The composite lines are isotropic and dual to their conjugates. -/
theorem coordinatePairing_compositeLines (r s : Fin (m + m')) :
    coordinatePairing n W.deg (compositeLines M e e' r) (compositeLines M e e' s) = 0 ∧
      coordinatePairing n W.deg (compositeLines M e e' r) (compositeLines M f f' s) =
        if r = s then 1 else 0 := by
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  simp only [compositeLines, Equiv.symm_apply_apply, finSumFinEquiv.injective.eq_iff]
  rcases r with r | r <;> rcases s with s | s <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]
  · exact hdual r s
  · exact ⟨(coordinatePairing_vecMul_eq_zero (fun x => (horth r x).1) _).1,
      (coordinatePairing_vecMul_eq_zero (fun x => (horth r x).1) _).1⟩
  · exact ⟨(coordinatePairing_vecMul_eq_zero (fun x => (horth s x).1) _).2,
      (coordinatePairing_vecMul_eq_zero (fun x => (horth s x).2) _).2⟩
  · simp only [(coordinatePairing_vecMul hM _ _).1]
    exact hdual' r s

include hM hdeg horth in
/-- The action on the composite lines is block diagonal. -/
theorem actionMatrix_compositeLines :
    (Matrix.of fun r s => actionValue W (compositeLines M e e' r)
      (compositeLines M e e' s)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (Matrix.of fun r s => actionValue W (e r) (e s)) 0 0
        (Matrix.of fun r s => actionValue W' (e' r) (e' s)) := by
  have hrad := fun r x => actionValue_image_eq_zero hM (fun r y => (hdeg r y).1)
    (fun r x => (horth r x).1) r x
  ext (r | r) (s | s) <;>
    simp only [Matrix.submatrix_apply, Matrix.of_apply, compositeLines, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]
  · rw [← actionForm_apply, (bilin_vecMul _ _ _).1]
    exact Finset.sum_eq_zero fun x _ => by rw [actionForm_apply, (hrad r x).2, mul_zero]
  · rw [← actionForm_apply, (bilin_vecMul _ _ _).2]
    exact Finset.sum_eq_zero fun x _ => by rw [actionForm_apply, (hrad s x).1, mul_zero]
  · exact (coordinatePairing_vecMul hM _ _).2

include hM hdeg horth in
/-- The action is nondegenerate on the composite lines if it is on both families. -/
theorem det_actionMatrix_compositeLines
    (hdet : (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0)
    (hdet' : (Matrix.of fun r s => actionValue W' (e' r) (e' s)).det ≠ 0) :
    (Matrix.of fun r s => actionValue W (compositeLines M e e' r)
      (compositeLines M e e' s)).det ≠ 0 := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, actionMatrix_compositeLines hM hdeg horth,
    Matrix.det_fromBlocks_zero₁₂]
  exact mul_ne_zero hdet hdet'

/-- **A composite frame spans.** -/
theorem span_compositeLines
    (hspan : Submodule.span ℝ (Set.range (componentMatrix ι M) ∪ Set.range e ∪ Set.range f) = ⊤)
    (hspan' : Submodule.span ℝ
      (Set.range (componentMatrix ι M') ∪ Set.range e' ∪ Set.range f') = ⊤) :
    Submodule.span ℝ (Set.range (componentMatrix ι (composeReduction M M')) ∪
      Set.range (compositeLines M e e') ∪ Set.range (compositeLines M f f')) = ⊤ := by
  set S := Submodule.span ℝ (Set.range (componentMatrix ι (composeReduction M M')) ∪
    Set.range (compositeLines M e e') ∪ Set.range (compositeLines M f f'))
  have himage : ∀ v : Bool × ι × W'.Res → ℝ, v ᵥ* reductionMatrix W W' ι M ∈ S := fun v => by
    have hv : v ∈ Submodule.span ℝ
        (Set.range (componentMatrix ι M') ∪ Set.range e' ∪ Set.range f') :=
      hspan' ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with (⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩
      · exact Submodule.subset_span (Or.inl (Or.inl ⟨x, componentMatrix_composeReduction x⟩))
      · exact Submodule.subset_span
          (Or.inl (Or.inr ⟨finSumFinEquiv (Sum.inr r), by simp [compositeLines]⟩))
      · exact Submodule.subset_span (Or.inr ⟨finSumFinEquiv (Sum.inr r), by simp [compositeLines]⟩)
    | zero => rw [Matrix.zero_vecMul]; exact S.zero_mem
    | add v w _ _ hv hw => rw [Matrix.add_vecMul]; exact S.add_mem hv hw
    | smul a v _ hv => rw [Matrix.smul_vecMul]; exact S.smul_mem a hv
  refine eq_top_iff.2 (hspan ▸ Submodule.span_le.2 ?_)
  rintro v ((⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
  · have h : Pi.single x 1 ᵥ* reductionMatrix W W' ι M = componentMatrix ι M x :=
      Matrix.single_one_vecMul _ _
    exact h ▸ himage _
  · exact Submodule.subset_span
      (Or.inl (Or.inr ⟨finSumFinEquiv (Sum.inl r), by simp [compositeLines]⟩))
  · exact Submodule.subset_span (Or.inr ⟨finSumFinEquiv (Sum.inl r), by simp [compositeLines]⟩)

/-- The even lines of a composite frame are those of both. -/
theorem even_card_compositeDegree (hev : Even (Fintype.card {r // Even (de r)}))
    (hev' : Even (Fintype.card {r // Even (de' r)})) :
    Even (Fintype.card {r // Even (compositeDegree de de' r)}) := by
  rw [card_part_sum finSumFinEquiv fun z => Even z]
  simp only [compositeDegree, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  exact hev.add hev'

omit [Fintype ι] in
include hpar hpar' in
/-- A composite frame keeps the parities. -/
theorem parity_compositeMatch (z : (Bool × ι × W''.Res) ⊕ Fin (m + m') ⊕ Fin (m + m')) :
    Even (coordinateDegree W.deg (compositeMatch σ σ' z)) ↔
      Even (frameDegree W''.deg (compositeDegree de de') z) := by
  rw [frameDegree_compositeIndex]
  refine (hpar _).trans ?_
  rcases compositeIndex (Bool × ι × W''.Res) m m' z with u | r | r
  exacts [hpar' u, Iff.rfl, Iff.rfl]

include hM' hdeg' hpar' in
/-- **The Berezinian of a composite frame is the product.** -/
theorem frameBerezinian_composite :
    frameBerezinian W''.deg (compositeDegree de de') (compositeMatch σ σ')
      (componentMatrix ι (composeReduction M M')) (compositeLines M e e') (compositeLines M f f') =
    frameBerezinian W'.deg de σ (componentMatrix ι M) e f *
      frameBerezinian W''.deg de' σ' (componentMatrix ι M') e' f' := by
  let X := Bool × ι × W''.Res
  let τ := compositeIndex X m m'
  let ρ₀ : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m) ≃ (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m :=
    σ'.sumCongr (Equiv.refl _)
  let D : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m) → ℤ :=
    Sum.elim (frameDegree W''.deg de') (Sum.elim de fun r => -1 - de r)
  let A₀ : Matrix ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m) ((Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m) ℝ :=
    Matrix.of fun z z' => Sum.elim (componentMatrix ι M) (Sum.elim e f) z (σ z')
  let A₁ : Matrix (X ⊕ Fin m' ⊕ Fin m') (X ⊕ Fin m' ⊕ Fin m') ℝ :=
    Matrix.of fun z z' => Sum.elim (componentMatrix ι M') (Sum.elim e' f') z (σ' z')
  have hρ : ∀ u, Even (frameDegree W'.deg de (ρ₀ u)) ↔ Even (D u) := by
    rintro (u | r | r)
    exacts [hpar' u, Iff.rfl, Iff.rfl]
  have hprod : (Matrix.of fun z z' => Sum.elim (componentMatrix ι (composeReduction M M'))
      (Sum.elim (compositeLines M e e') (compositeLines M f f')) z (compositeMatch σ σ' z')) =
        (fromBlocks A₁ 0 0 1 * A₀.submatrix ρ₀ ρ₀).submatrix τ τ := by
    have hrow : ∀ (v : Bool × ι × W'.Res → ℝ) (u : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m)),
        (v ᵥ* reductionMatrix W W' ι M) (σ (ρ₀ u)) =
          ∑ y, v (σ' y) * A₀ (ρ₀ (Sum.inl y)) (ρ₀ u) := fun v u =>
      (σ'.sum_comp fun x => v x * componentMatrix ι M x (σ (ρ₀ u))).symm
    have h1 : ∀ (y : (Fin m ⊕ Fin m)) (u : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m)),
        (fromBlocks A₁ 0 0 (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * A₀.submatrix ρ₀ ρ₀)
          (Sum.inr y) u =
          A₀ (ρ₀ (Sum.inr y)) (ρ₀ u) := fun y u => by
      simp [Matrix.mul_apply, Matrix.one_apply]
    have h2 : ∀ (y : X ⊕ Fin m' ⊕ Fin m') (u : (X ⊕ Fin m' ⊕ Fin m') ⊕ (Fin m ⊕ Fin m)),
        (fromBlocks A₁ 0 0 (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * A₀.submatrix ρ₀ ρ₀)
          (Sum.inl y) u =
          (Sum.elim (componentMatrix ι M') (Sum.elim e' f') y ᵥ* reductionMatrix W W' ι M)
            (σ (ρ₀ u)) := fun y u => by
      rw [hrow, Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.submatrix_apply]
      rfl
    refine Matrix.ext fun z z' => ?_
    rw [Matrix.submatrix_apply, Matrix.of_apply,
      show compositeMatch σ σ' z' = σ (ρ₀ (τ z')) from rfl]
    rcases z with x | r | r
    · rw [show τ (Sum.inl x) = Sum.inl (Sum.inl x) from rfl, h2]
      exact congrFun (componentMatrix_composeReduction x) _
    all_goals
      obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
      rcases r with r | r
    · rw [(compositeIndex_inl X r).1, h1]
      simp [compositeLines, A₀, ρ₀]
    · rw [(compositeIndex_inr X r).1, h2]
      simp [compositeLines]
    · rw [(compositeIndex_inl X r).2, h1]
      simp [compositeLines, A₀, ρ₀]
    · rw [(compositeIndex_inr X r).2, h2]
      simp [compositeLines]
  have hkeep : ∀ i k, (fromBlocks A₁ 0 0 (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) i k ≠ 0 →
      (Even (D i) ↔ Even (D k)) := by
    rintro (i | i) (k | k) hne
    · refine Iff.trans ?_ (hpar' k)
      by_contra hk
      refine hne ?_
      show Sum.elim (componentMatrix ι M') (Sum.elim e' f') i (σ' k) = 0
      rcases i with x | r | r
      · rw [Sum.elim_inl, componentMatrix_eq]
        exact componentVector_eq_zero x.1 x.2.1 (fun s hs => hM'.1 x.1 x.2.2 s hs) _
          fun e => hk (by rw [e]; rfl)
      · exact (hdeg' r _).1 fun e => hk (by rw [e]; rfl)
      · exact (hdeg' r _).2 fun e => hk (by rw [e]; rfl)
    · exact absurd rfl hne
    · exact absurd rfl hne
    · by_cases h : i = k
      · rw [h]
      · exact absurd (Matrix.one_apply_ne h) hne
  have hd₀ : parityBerezinian D (A₀.submatrix ρ₀ ρ₀) =
      frameBerezinian W'.deg de σ (componentMatrix ι M) e f := by
    rw [← parityBerezinian_congr hρ (A₀.submatrix ρ₀ ρ₀)]
    exact (parityBerezinian_rename ρ₀ (frameDegree W'.deg de) A₀).trans
      (parityBerezinian_eq_frameBerezinian de σ (componentMatrix ι M) e f)
  have hd₁ : parityBerezinian (fun x => D (Sum.inl x)) A₁ =
      frameBerezinian W''.deg de' σ' (componentMatrix ι M') e' f' :=
    parityBerezinian_eq_frameBerezinian de' σ' (componentMatrix ι M') e' f'
  have hDτ : Sum.elim (coordinateDegree W''.deg)
      (Sum.elim (compositeDegree de de') fun r => -1 - compositeDegree de de' r) = D ∘ τ :=
    funext frameDegree_compositeIndex
  rw [← parityBerezinian_eq_frameBerezinian, hprod, hDτ, parityBerezinian_rename τ D,
    parityBerezinian_mul hkeep, parityBerezinian_fromBlocks_one, hd₀, hd₁, mul_comm]

include hM hM' hdeg horth hdeg' hpar' in
/-- **The Gaussian factor of a composite frame is the product.** -/
theorem gaussianFactor_composite
    (hev : Even (Fintype.card {r // Even (de r)}) ∧ Even (Fintype.card {r // Odd (de r)}))
    (hev' : Even (Fintype.card {r // Even (de' r)}) ∧ Even (Fintype.card {r // Odd (de' r)})) :
    gaussianFactor (compositeDegree de de')
        (Matrix.of fun r s => actionValue W (compositeLines M e e' r) (compositeLines M e e' s))
        (frameBerezinian W''.deg (compositeDegree de de') (compositeMatch σ σ')
          (componentMatrix ι (composeReduction M M')) (compositeLines M e e')
          (compositeLines M f f')) =
      gaussianFactor de (Matrix.of fun r s => actionValue W (e r) (e s))
          (frameBerezinian W'.deg de σ (componentMatrix ι M) e f) *
        gaussianFactor de' (Matrix.of fun r s => actionValue W' (e' r) (e' s))
          (frameBerezinian W''.deg de' σ' (componentMatrix ι M') e' f') := by
  have hl : (fun a => compositeDegree de de' (finSumFinEquiv (Sum.inl a))) = de :=
    funext fun a => by simp [compositeDegree]
  have hr : (fun b => compositeDegree de de' (finSumFinEquiv (Sum.inr b))) = de' :=
    funext fun b => by simp [compositeDegree]
  rw [frameBerezinian_composite σ σ' hM' hdeg' hpar']
  refine (gaussianFactor_fromBlocks finSumFinEquiv (actionMatrix_compositeLines hM hdeg horth)
    ?_ ?_ ?_).trans ?_
  · simp only [compositeDegree, Equiv.symm_apply_apply, Sum.elim_inl]
    exact hev
  · simp only [compositeDegree, Equiv.symm_apply_apply, Sum.elim_inr]
    exact hev'
  · exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  · rw [hl, hr]

end Frames

variable [hd : DecidableEq ι] {V : Interaction n P.M ι} {gf : GaugeFixing P}
  {c : ResidualBases gf}

/-- **The constants multiply**: the fibre integral of the exponential of the residual action to
cohomological residual fields has as constant that of the state to a smaller space times that
from there. -/
theorem fibreConstant_eq_mul_of_reduction {M' : Bool → (ResidualSpace.ofBases c).Res → W'.Res → ℝ}
    (hM : IsResidualReduction W W' M)
    (hM' : IsResidualReduction W' (ResidualSpace.ofBases c) M')
    {Mc : Bool → (ResidualSpace.ofBases c).Res → W.Res → ℝ}
    (hMc : IsResidualReduction W (ResidualSpace.ofBases c) Mc)
    {Ψ : List (W'.gaugeData.variables ι).Point → StateRing}
    {Ψ' Ψc : List (compositeSpace n P.N ι (ResidualSpace.ofBases c).Res P.aPart
      (ResidualSpace.ofBases c).deg).Point → StateRing}
    {κ κ' κc : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ κ)
    (h' : ∃ L, IsFibreIntegral n P.aPart W'.deg (ResidualSpace.ofBases c).deg
      (componentMatrix ι M') L (exp W'.residualAction) Ψ' κ')
    (hc : ∃ L, IsFibreIntegral n P.aPart W.deg (ResidualSpace.ofBases c).deg
      (componentMatrix ι Mc) L (exp W.residualAction) Ψc κc) :
    κc = κ * κ' := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, horth, hdual, -, hpar, hev, hqs, hdet, -, hg, hFg, -,
    rfl⟩ := h
  obtain ⟨_, m', de', e', f', σ', q', g', -, hdeg', horth', hdual', -, hpar', hev', hqs', hdet', -,
    hg', hFg', -, rfl⟩ := h'
  obtain ⟨_, mc, dec, ec, fc, σc, qc, gc, -, hdegc, horthc, hdualc, -, hparc, -, -, hdetc, -, hgc,
    hFgc, -, rfl⟩ := hc
  obtain rfl := quadraticExponent_eq (fun r y => (hdegc r y).1) hgc hFgc
  obtain rfl := quadraticExponent_eq (fun r y => (hdeg' r y).1) hg' hFg'
  have hact := actionValue_eq_exponent (fun r y => (hdeg r y).1) (fun r s => (hqs r s).2) hg hFg
  obtain rfl : q = Matrix.of fun r s => actionValue W (e r) (e s) :=
    Matrix.ext fun r s => (hact r s).symm
  rw [gaussianFactor_frame_eq (isResidualReduction_composeReduction hM hM') hMc
      (compositeMatch σ σ') σc (compositeLines_eq_zero hM hdeg hdeg')
      (coordinatePairing_compositeLines_image hM horth horth')
      (coordinatePairing_compositeLines hM horth hdual hdual')
      (parity_compositeMatch σ σ' hpar hpar')
      (det_actionMatrix_compositeLines hM hdeg horth hdet hdet') hdegc horthc hdualc hparc hdetc,
    basisFactor_self, one_pow, Complex.ofReal_one, HahnSeries.single_zero_one, one_mul]
  exact gaussianFactor_composite σ σ' hM hM' hdeg horth hdeg' hpar' ⟨hev, even_card_odd hqs hdet⟩
    ⟨hev', even_card_odd hqs' hdet'⟩

/-- **The torsion factor of a space times the constant of a fibre integral of its state is the
torsion factor of the smaller space.** -/
theorem isTorsionFactor_mul_fibreConstant (hM : IsResidualReduction W W' M)
    {Ψ : List (W'.gaugeData.variables ι).Point → StateRing} {κ κ₀ : LaurentSeries ℂ}
    (hκ : W.IsTorsionFactor ι κ)
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ κ₀) :
    W'.IsTorsionFactor ι (κ * κ₀) := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨gf, c, Mc, Ψc, κc, hMc, hc, hτ⟩ := hκ
  obtain ⟨M', hM'⟩ := exists_isResidualReduction_ofBases W' c
  obtain ⟨Ψ', κ', h'⟩ := exists_isFibreIntegral_exp (ι := ι) hM'
  refine ⟨gf, c, M', Ψ', κ', hM', h', ?_⟩
  rwa [mul_assoc, ← fibreConstant_eq_mul_of_reduction hM hM' hMc h h' hc]

end QuantisationTheory.BVBFV
