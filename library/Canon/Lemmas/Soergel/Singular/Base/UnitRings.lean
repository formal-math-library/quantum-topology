import Canon.Lemmas.Soergel.Demazure
import Canon.Lemmas.Soergel.Singular.BlockAction
import Canon.Lemmas.Soergel.Singular.SquarePoint
import Canon.Lemmas.Soergel.Singular.Step.Hom
import Canon.Soergel.Rouquier

/-!
# The bimodules of a crossing of two strands of colour one among all strands

For two neighbouring strands `p`, `q` of all strands there are maps of rings from `M_0` of a
crossing of colours one to `R ⊗_{R^s} R`, `s` the transposition of `p` and `q`, and from `M_1` to
`R`.  They send the variables of the two blocks to `-x_p` and `-x_q`, and the two maps between
`M_0` and `M_1` to the multiplication and to `1 ↦ x_p ⊗ 1 - 1 ⊗ x_q`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Unit.squareRing_induction`: the left and right values generate.
* `Soergel.Singular.Unit.zeroHom_squareDown`, `Soergel.Singular.Unit.oneHom_squareUp`: the maps.
-/

open TensorProduct Polynomial

noncomputable section

namespace Soergel.Singular.Unit

variable (k : Type) [CommRing k]

/-! ### The values of the variables -/

/-- A monic polynomial of degree one has two coefficients. -/
theorem hasTop_one_eq {R : Type*} [CommRing R] {F : R[X]} (h : HasTop 1 F) :
    F = X + C (F.coeff 0) := by
  conv_lhs => rw [← monicOf_coeff h]
  simp [monicOf]

/-- The polynomial of an empty alphabet is one. -/
theorem squarePoly_of_zero {a b i n : ℕ} (hn : n = 0) (g : Fin n → SquareGen a b i) :
    squarePoly k a b i g = 1 := by
  subst hn
  simp [squarePoly, monicOf]

variable {i : ℕ}

/-- The product of the two left block polynomials is that of the right ones. -/
theorem blocks_eq (a b : ℕ) :
    squarePoly k a b i .common * squarePoly k a b i .leftFirst *
        squarePoly k a b i .leftSecond =
      squarePoly k a b i .common * squarePoly k a b i .rightFirst *
        squarePoly k a b i .rightSecond := by
  rw [mul_assoc, squarePoly_relation, mul_assoc]

/-- The left values of two blocks of size one as coefficients. -/
theorem blocks_left_eq (hi : i ≤ 1) :
    squarePoly k 1 1 i .common * squarePoly k 1 1 i .leftFirst *
        squarePoly k 1 1 i .leftSecond =
      (X + C (leftValue k 1 1 i (.inl 0))) * (X + C (leftValue k 1 1 i (.inr 0))) := by
  have h := (hasTop_squarePoly k
    (SquareGen.common : Fin i → SquareGen 1 1 i)).mul
    (hasTop_squarePoly k (SquareGen.leftFirst : Fin (1 - i) → SquareGen 1 1 i))
  rw [show i + (1 - i) = 1 by omega] at h
  refine congrArg₂ (· * ·) ((hasTop_one_eq h).trans ?_)
    ((hasTop_one_eq (hasTop_squarePoly k _)).trans ?_) <;> rfl

/-- The right values of two blocks of size one as coefficients. -/
theorem blocks_right_eq (hi : i ≤ 1) :
    squarePoly k 1 1 i .common * squarePoly k 1 1 i .rightFirst *
        squarePoly k 1 1 i .rightSecond =
      (X + C (rightValue k 1 1 i (.inl 0))) * (X + C (rightValue k 1 1 i (.inr 0))) := by
  have h := (hasTop_squarePoly k
    (SquareGen.common : Fin i → SquareGen 1 1 i)).mul
    (hasTop_squarePoly k (SquareGen.rightFirst : Fin (1 - i) → SquareGen 1 1 i))
  rw [show i + (1 - i) = 1 by omega] at h
  refine congrArg₂ (· * ·) ((hasTop_one_eq h).trans ?_)
    ((hasTop_one_eq (hasTop_squarePoly k _)).trans ?_) <;> rfl

/-- The coefficients of a product of two monic polynomials of degree one. -/
theorem coeff_linear_mul {R : Type*} [CommRing R] (a b : R) :
    ((X + C a) * (X + C b)).coeff 1 = a + b ∧ ((X + C a) * (X + C b)).coeff 0 = a * b := by
  have h : (X + C a) * (X + C b) = X ^ 2 + C (a + b) * X + C (a * b) := by
    rw [map_add, map_mul]
    ring
  rw [h]
  constructor <;> simp [coeff_X_pow]

/-- The two sums agree. -/
theorem leftValue_add (hi : i ≤ 1) :
    leftValue k 1 1 i (.inl 0) + leftValue k 1 1 i (.inr 0) =
      rightValue k 1 1 i (.inl 0) + rightValue k 1 1 i (.inr 0) := by
  have h := congrArg (fun F => F.coeff 1) (blocks_eq k (i := i) 1 1)
  simp only [blocks_left_eq k hi, blocks_right_eq k hi] at h
  rwa [(coeff_linear_mul _ _).1, (coeff_linear_mul _ _).1] at h

/-- The two products agree. -/
theorem leftValue_mul (hi : i ≤ 1) :
    leftValue k 1 1 i (.inl 0) * leftValue k 1 1 i (.inr 0) =
      rightValue k 1 1 i (.inl 0) * rightValue k 1 1 i (.inr 0) := by
  have h := congrArg (fun F => F.coeff 0) (blocks_eq k (i := i) 1 1)
  simp only [blocks_left_eq k hi, blocks_right_eq k hi] at h
  rwa [(coeff_linear_mul _ _).2, (coeff_linear_mul _ _).2] at h

/-- On `M_1` the two rings act alike. -/
theorem leftValue_one_eq_rightValue (y : Fin 1 ⊕ Fin 1) :
    leftValue k 1 1 1 y = rightValue k 1 1 1 y := by
  have hA : ∀ g : Fin (1 - 1) → SquareGen 1 1 1, squarePoly k 1 1 1 g = 1 :=
    squarePoly_of_zero k (Nat.sub_self 1)
  have hBD := squarePoly_relation k 1 1 1
  rw [hA, hA, one_mul, one_mul] at hBD
  rcases y with r | r <;> simp only [leftValue, rightValue, leftImage, Sum.elim_inl,
    Sum.elim_inr]
  · rw [hA, hA]
  · rw [hBD]

/-- The values of the variables generate. -/
theorem squareRing_induction (hi : i ≤ 1) {motive : SquareRing k 1 1 i → Prop} (one : motive 1)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : k) x, motive x → motive (c • x))
    (left : ∀ y x, motive x → motive (leftValue k 1 1 i y * x))
    (right : ∀ y x, motive x → motive (rightValue k 1 1 i y * x)) (x : SquareRing k 1 1 i) :
    motive x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h := smul c 1 one
    rwa [← Algebra.algebraMap_eq_smul_one] at h
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | mul_X f g hf =>
    rw [map_mul, mul_comm]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have hY : ∀ g : Fin 0 → SquareGen 1 1 0, squarePoly k 1 1 0 g = 1 :=
        squarePoly_of_zero k rfl
      rcases g with r | r | r | r | r
      · exact r.elim0
      · have h := left (.inl ⟨r, by omega⟩) _ hf
        simpa only [leftValue, leftImage, Sum.elim_inl, hY, one_mul, coeff_squarePoly] using h
      · have h := left (.inr r) _ hf
        simpa only [leftValue, leftImage, Sum.elim_inr, coeff_squarePoly] using h
      · have h := right (.inl ⟨r, by omega⟩) _ hf
        simpa only [rightValue, leftImage, Sum.elim_inl, hY, one_mul, coeff_squarePoly] using h
      · have h := right (.inr r) _ hf
        simpa only [rightValue, leftImage, Sum.elim_inr, coeff_squarePoly] using h
    · have hA : ∀ g : Fin (1 - 1) → SquareGen 1 1 1, squarePoly k 1 1 1 g = 1 :=
        squarePoly_of_zero k (Nat.sub_self 1)
      rcases g with r | r | r | r | r
      · have h := left (.inl r) _ hf
        simpa only [leftValue, leftImage, Sum.elim_inl, hA, mul_one, coeff_squarePoly] using h
      · exact absurd r.isLt (by omega)
      · have h := left (.inr r) _ hf
        simpa only [leftValue, leftImage, Sum.elim_inr, coeff_squarePoly] using h
      · exact absurd r.isLt (by omega)
      · have h := right (.inr r) _ hf
        simpa only [rightValue, leftImage, Sum.elim_inr, coeff_squarePoly] using h

/-! ### The maps of rings -/

variable {N : ℕ} (j : Fin (N - 1))

/-- The ring `R ⊗_{R^s} R`. -/
abbrev PairRing : Type :=
  MvPolynomial (Fin N) k ⊗[invariants k N j] MvPolynomial (Fin N) k

/-- The variables of the two blocks as polynomials in the strands. -/
def strandVal : Fin 1 ⊕ Fin 1 → MvPolynomial (Fin N) k :=
  Sum.elim (fun _ => -MvPolynomial.X (lo N j)) fun _ => -MvPolynomial.X (hi N j)

/-- A left polynomial in the tensor product. -/
def leftIncl : MvPolynomial (Fin N) k →+* PairRing k j :=
  Algebra.TensorProduct.includeLeftRingHom

/-- A right polynomial in the tensor product. -/
def rightIncl : MvPolynomial (Fin N) k →ₐ[k] PairRing k j :=
  (Algebra.TensorProduct.includeRight : MvPolynomial (Fin N) k →ₐ[invariants k N j]
    PairRing k j).restrictScalars k

theorem leftIncl_apply (f : MvPolynomial (Fin N) k) : leftIncl k j f = f ⊗ₜ 1 := rfl

theorem rightIncl_apply (f : MvPolynomial (Fin N) k) : rightIncl k j f = 1 ⊗ₜ f := rfl

theorem leftIncl_eq_rightIncl {s : MvPolynomial (Fin N) k} (hs : s ∈ invariants k N j) :
    leftIncl k j s = rightIncl k j s :=
  tmul_one_eq_one_tmul k N j s hs

theorem pair_relation :
    (X - C (leftIncl k j (MvPolynomial.X (lo N j)))) *
        (X - C (leftIncl k j (MvPolynomial.X (hi N j)))) =
      (X - C (rightIncl k j (MvPolynomial.X (lo N j)))) *
        (X - C (rightIncl k j (MvPolynomial.X (hi N j)))) := by
  have key : ∀ u v : PairRing k j,
      (X - C u) * (X - C v) = X ^ 2 - C (u + v) * X + C (u * v) := fun u v => by
    rw [map_add, map_mul]
    ring
  rw [key, key, ← map_add, ← map_mul, ← map_add, ← map_mul,
    leftIncl_eq_rightIncl k j (X_add_X_mem_invariants k N j),
    leftIncl_eq_rightIncl k j (X_mul_X_mem_invariants k N j)]

/-- The map from `M_0` to `R ⊗_{R^s} R`. -/
def zeroHom : SquareRing k 1 1 0 →ₐ[k] PairRing k j :=
  squareHom k 1 (A := X - C (leftIncl k j (MvPolynomial.X (lo N j))))
    (B := X - C (leftIncl k j (MvPolynomial.X (hi N j))))
    (C' := X - C (rightIncl k j (MvPolynomial.X (lo N j))))
    (D := X - C (rightIncl k j (MvPolynomial.X (hi N j))))
    (hasTop_X_sub_C _) (hasTop_X_sub_C _) (hasTop_X_sub_C _) (hasTop_X_sub_C _)
    (pair_relation k j)

/-- The map from `M_1` to `R`. -/
def oneHom : SquareRing k 1 1 1 →ₐ[k] MvPolynomial (Fin N) k :=
  squareHom k (X - C (MvPolynomial.X (lo N j))) (A := 1)
    (B := X - C (MvPolynomial.X (hi N j))) (C' := 1) (D := X - C (MvPolynomial.X (hi N j)))
    ⟨natDegree_one.le, coeff_one_zero⟩ (hasTop_X_sub_C _) ⟨natDegree_one.le, coeff_one_zero⟩
    (hasTop_X_sub_C _) rfl

theorem zeroHom_leftValue (y : Fin 1 ⊕ Fin 1) :
    zeroHom k j (leftValue k 1 1 0 y) = leftIncl k j (strandVal k j y) := by
  show (zeroHom k j).toRingHom _ = _
  rw [leftValue, map_leftImage, zeroHom,
    map_squareHom_common k _ _ _ _ _ _ (show HasTop 0 (1 : (PairRing k j)[X]) from
      ⟨natDegree_one.le, coeff_one_zero⟩), map_squareHom_leftFirst, map_squareHom_leftSecond]
  rcases y with r | r <;> simp [leftImage, strandVal]

theorem zeroHom_rightValue (y : Fin 1 ⊕ Fin 1) :
    zeroHom k j (rightValue k 1 1 0 y) = rightIncl k j (strandVal k j y) := by
  show (zeroHom k j).toRingHom _ = _
  rw [rightValue, map_leftImage, zeroHom,
    map_squareHom_common k _ _ _ _ _ _ (show HasTop 0 (1 : (PairRing k j)[X]) from
      ⟨natDegree_one.le, coeff_one_zero⟩), map_squareHom_rightFirst, map_squareHom_rightSecond]
  rcases y with r | r <;> simp [leftImage, strandVal]

theorem oneHom_leftValue (y : Fin 1 ⊕ Fin 1) :
    oneHom k j (leftValue k 1 1 1 y) = strandVal k j y := by
  show (oneHom k j).toRingHom _ = _
  rw [leftValue, map_leftImage, oneHom]
  erw [map_squareHom_common k _ _ _ _ _ _ (hasTop_X_sub_C _), map_squareHom_leftFirst,
    map_squareHom_leftSecond]
  rcases y with r | r <;> simp [leftImage, strandVal]

theorem oneHom_rightValue (y : Fin 1 ⊕ Fin 1) :
    oneHom k j (rightValue k 1 1 1 y) = strandVal k j y := by
  rw [← leftValue_one_eq_rightValue, oneHom_leftValue]

/-- **`squareDown` is `1 ↦ x_p ⊗ 1 - 1 ⊗ x_q`.** -/
theorem zeroHom_squareDown (x : SquareRing k 1 1 1) :
    zeroHom k j (squareDown k (i := 0) Nat.one_pos Nat.one_pos x) =
      unitMap k N j (oneHom k j x) := by
  have hvar : ∀ (y : Fin 1 ⊕ Fin 1) (f : MvPolynomial (Fin N) k),
      unitMap k N j (strandVal k j y * f) = leftIncl k j (strandVal k j y) * unitMap k N j f :=
    fun y f => by
      rw [unitMap_apply, unitMap_apply, leftIncl_apply, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  induction x using squareRing_induction (k := k) le_rfl with
  | one =>
    rw [squareDown_one_one_one, map_one, map_sub, unitMap_apply]
    have h1 := zeroHom_rightValue k j (.inr 0)
    have h2 := zeroHom_leftValue k j (.inl 0)
    simp only [rightValue, leftValue, leftImage, Sum.elim_inr, Sum.elim_inl,
      squarePoly_of_zero k (a := 1) (b := 1) (i := 0) rfl, one_mul] at h1 h2
    rw [coeff_squarePoly] at h1
    erw [coeff_squarePoly k 1 1 0 (⟨0, Nat.one_pos⟩ : Fin (1 - 0))] at h2
    erw [h1, h2]
    simp [leftIncl_apply, rightIncl_apply, strandVal, unitElement, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, sub_eq_add_neg, add_comm, ← Algebra.TensorProduct.one_def]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]
  | left y x hx =>
    have h := squareDown_mul k (i := 0) Nat.one_pos Nat.one_pos
      (downClass_mul_leftValue k Nat.one_pos y) x
    rw [mk_freeLeftValue] at h
    rw [h, map_mul, map_mul, zeroHom_leftValue, oneHom_leftValue, hx, hvar]
  | right y x hx =>
    have h := squareDown_mul k (i := 0) Nat.one_pos Nat.one_pos
      (downClass_mul_rightValue k Nat.one_pos y) x
    rw [mk_freeRightValue] at h
    rw [h, map_mul, map_mul, zeroHom_rightValue, oneHom_rightValue, hx]
    rcases y with r | r <;>
      simp only [strandVal, Sum.elim_inl, Sum.elim_inr, map_neg, neg_mul, unitMap_X_mul',
        rightIncl_apply] <;>
      exact neg_mul (α := PairRing k j) _ _

/-- **`squareUp` is the multiplication.** -/
theorem oneHom_squareUp (x : SquareRing k 1 1 0) :
    oneHom k j (squareUp k (i := 0) Nat.one_pos Nat.one_pos x) =
      mulMap k N j (zeroHom k j x) := by
  induction x using squareRing_induction (k := k) (Nat.zero_le 1) with
  | one =>
    rcases subsingleton_or_nontrivial (SquareRing k 1 1 (0 + 1)) with _ | _
    · rw [Subsingleton.elim (squareUp k _ _ _) 1, map_one, map_one, Algebra.TensorProduct.one_def,
        mulMap_tmul, one_mul]
    rw [squareUp_apply, map_one, ← map_one (AdjoinRoot.mk _), RootCoefficient.rootCoeff_mk,
      modByMonic_eq_self_iff (hasTop_squarePoly k _).monic |>.mpr (by
        rw [degree_one, degree_eq_natDegree (hasTop_squarePoly k _).monic.ne_zero,
          (hasTop_squarePoly k _).natDegree_eq]
        exact_mod_cast Nat.one_pos),
      coeff_one_zero, map_one, map_one, Algebra.TensorProduct.one_def, mulMap_tmul, one_mul]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]
  | left y x hx =>
    rw [squareUp_mul k _ _ (upHom_leftValue k Nat.one_pos Nat.one_pos y), map_mul, map_mul, hx,
      zeroHom_leftValue]
    erw [oneHom_leftValue]
    rw [mulMap_mul, leftIncl_apply, mulMap_tmul, mul_one]
  | right y x hx =>
    rw [squareUp_mul k _ _ (upHom_rightValue k Nat.one_pos Nat.one_pos y), map_mul, map_mul, hx,
      zeroHom_rightValue]
    erw [oneHom_rightValue]
    rw [mulMap_mul, rightIncl_apply, mulMap_tmul, one_mul]

/-! ### Degrees -/

/-- The pieces of `R ⊗_{R^s} R` multiply. -/
theorem gradedMonoid_soergelPiece : SetLike.GradedMonoid (soergelPiece k N j) where
  one_mem := Submodule.subset_span
    ⟨0, 1, 1, one_mem_polyPiece k N, by simpa using one_mem_polyPiece k N, rfl⟩
  mul_mem := by
    intro a b s t hs ht
    induction hs, ht using Submodule.span_induction₂ with
    | mem_mem s t hs ht =>
      obtain ⟨p, f, g, hf, hg, rfl⟩ := hs
      obtain ⟨p', f', g', hf', hg', rfl⟩ := ht
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      refine Submodule.subset_span
        ⟨p + p', _, _, mul_mem_polyPiece k N _ _ _ _ hf hf', ?_, rfl⟩
      rw [show a + b - (p + p') = a - p + (b - p') by ring]
      exact mul_mem_polyPiece k N _ _ _ _ hg hg'
    | zero_left t => simp
    | zero_right s => simp
    | add_left x y z _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | add_right x y z _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul_left c x y _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    | smul_right c x y _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- A homomorphism out of `M_i` keeps the degrees if the images of the generators have
theirs. -/
theorem squareHom_mem {a b : ℕ} {U : Type*} [CommRing U] [Algebra k U] {𝒜 : ℤ → Submodule k U}
    [SetLike.GradedMonoid 𝒜] (Y : U[X]) {A B C' D : U[X]} (hA : HasTop (a - i) A)
    (hB : HasTop b B) (hC : HasTop (b - i) C') (hD : HasTop a D) (h : A * B = C' * D)
    (hg : ∀ g, (squareImage Y A B C' D : SquareGen a b i → U) g ∈ 𝒜 (squareWeight a b i g))
    {d : ℤ} {x : SquareRing k a b i} (hx : x ∈ squarePiece k a b i d) :
    squareHom k Y hA hB hC hD h x ∈ 𝒜 d := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact aeval_mem hg hf

/-- The map from `M_0` keeps the degrees. -/
theorem zeroHom_mem {d : ℤ} {x : SquareRing k 1 1 0} (hx : x ∈ squarePiece k 1 1 0 d) :
    zeroHom k j x ∈ soergelPiece k N j d := by
  have := gradedMonoid_soergelPiece k j
  rw [zeroHom]
  refine squareHom_mem (𝒜 := soergelPiece k N j) k _ _ _ _ _ _ (fun g => ?_) hx
  have hl : ∀ p, leftIncl k j (MvPolynomial.X p) ∈ soergelPiece k N j 2 := fun p =>
    Submodule.subset_span ⟨2, _, 1, X_mem_polyPiece k N p, by
      rw [sub_self]; exact one_mem_polyPiece k N, rfl⟩
  have hr : ∀ p, rightIncl k j (MvPolynomial.X p) ∈ soergelPiece k N j 2 := fun p =>
    Submodule.subset_span ⟨0, 1, _, one_mem_polyPiece k N, by
      rw [sub_zero]; exact X_mem_polyPiece k N p, rfl⟩
  rcases g with r | r | r | r | r
  · exact r.elim0
  all_goals
    obtain ⟨r, hr'⟩ := r
    obtain rfl : r = 0 := by omega
    simp only [squareImage, squareWeight, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
      neg_mem_iff]
    norm_num
  · exact hl _
  · exact hl _
  · exact hr _
  · exact hr _

/-- The map from `M_1` keeps the degrees. -/
theorem oneHom_mem {d : ℤ} {x : SquareRing k 1 1 1} (hx : x ∈ squarePiece k 1 1 1 d) :
    oneHom k j x ∈ polyPiece k N d := by
  have : SetLike.GradedMonoid (polyPiece k N) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  rw [oneHom]
  refine squareHom_mem (𝒜 := polyPiece k N) k _ _ _ _ _ _ (fun g => ?_) hx
  rcases g with r | r | r | r | r
  all_goals
    obtain ⟨r, hr⟩ := r
    obtain rfl : r = 0 := by omega
    first
    | omega
    | (simp only [squareImage, squareWeight, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
        neg_mem_iff]
       norm_num
       exact X_mem_polyPiece k N _)

end Soergel.Singular.Unit
