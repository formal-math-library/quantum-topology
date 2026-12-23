import Canon.Lemmas.Soergel.Singular.CableModel
import Canon.Lemmas.Soergel.Singular.SquarePoint
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The complex of a crossing is not exact

Over a non-trivial coefficient ring the complex of a letter, extended on the right to all
polynomials of the cable, has a cycle that is not a boundary.  It lies in the term `M_0`, and it
is detected at the point where `A' = D = T ^ a` and `B = C' = (T - 1) ^ b`: there every value of
`squareDown` vanishes, while the resultant of `A'` and `C'`, which `squareUp` kills, is a unit.

## Main results

* `Soergel.Singular.not_exact_letterComplex_tensor`,
  `Soergel.Singular.not_exact_braidComplex_singleton_tensor`.
-/

open Polynomial

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ σ : Type} {wl : ι → ℤ} {wm : κ → ℤ}

/-- A cycle has a functional that does not vanish on it, vanishes on boundaries and sees the
right ring through the values `val` of its variables. -/
def HasDetector (M : GradedBimoduleComplex k wl wm) (val : κ → k) : Prop :=
  ∃ (φ : M.carrier →ₗ[k] k) (x : M.carrier), M.d x = 0 ∧ φ x ≠ 0 ∧ (∀ y, φ (M.d y) = 0) ∧
    ∀ j m, φ (M.xr j m) = val j * φ m

variable {M : GradedBimoduleComplex k wl wm} {val : κ → k}

/-- A complex with a detector is not exact. -/
theorem HasDetector.not_exact (h : M.HasDetector val) : ¬ Function.Exact M.d M.d := by
  obtain ⟨φ, x, hx, hne, hd, -⟩ := h
  intro he
  obtain ⟨y, rfl⟩ := (he x).1 hx
  exact hne (hd y)

/-- Renaming the variables keeps detectors. -/
theorem HasDetector.comap (h : M.HasDetector val) {ι' κ' : Type} {wl' : ι' → ℤ} {wm' : κ' → ℤ}
    (f : ι' → ι) (g : κ' → κ) (hf : ∀ i, wl (f i) = wl' i) (hg : ∀ j, wm (g j) = wm' j) :
    (M.comap f g hf hg).HasDetector (val ∘ g) := by
  obtain ⟨φ, x, hx, hne, hd, hr⟩ := h
  exact ⟨φ, x, hx, hne, hd, fun j => hr (g j)⟩

/-- Further variables go to zero. -/
theorem HasDetector.extendScalars (h : M.HasDetector val) (ws : σ → ℤ) :
    (M.extendScalars ws).HasDetector (Sum.elim val 0) := by
  obtain ⟨φ, x, hx, hne, hd, hr⟩ := h
  let ev : MvPolynomial σ k →ₗ[k] k := (MvPolynomial.aeval fun _ => (0 : k)).toLinearMap
  refine ⟨TensorProduct.lift ((LinearMap.mul k k).compl₁₂ φ ev), x ⊗ₜ[k] 1, ?_, ?_, ?_, ?_⟩
  · show TensorProduct.map M.d LinearMap.id (x ⊗ₜ[k] 1) = 0
    rw [TensorProduct.map_tmul, hx, TensorProduct.zero_tmul]
  · show φ x * ev 1 ≠ 0
    simpa [ev] using hne
  · intro y
    show TensorProduct.lift _ (TensorProduct.map M.d LinearMap.id y) = 0
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul m p => simp [hd]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  · intro j m
    show TensorProduct.lift _ (extendedOp M M.xr j m) = _ * TensorProduct.lift _ m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul m p => cases j <;> simp [extendedOp, ev, hr, mul_assoc]
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, mul_add]

/-- Tensoring with a bimodule in degree zero that has a compatible point keeps detectors. -/
theorem HasDetector.tensor (h : M.HasDetector val) {μ : Type} {wr : μ → ℤ}
    (N : GradedBimoduleComplex k wm wr) (hN : N.d = 0) (ψ : N.carrier →ₗ[k] k) {n₀ : N.carrier}
    (h₀ : ψ n₀ = 1) (val' : μ → k) (hl : ∀ j n, ψ (N.xl j n) = val j * ψ n)
    (hψ : ∀ j n, ψ (N.xr j n) = val' j * ψ n) : (M.tensor N).HasDetector val' := by
  obtain ⟨φ, x, hx, hne, hd, hr⟩ := h
  let Φ : (M.tensor N).carrier →ₗ[k] k :=
    tensorLift M N ((LinearMap.mul k k).compl₁₂ φ ψ) fun j m n => by
      simp [hr, hl, mul_assoc, mul_left_comm]
  have hdt : ∀ m n, (M.tensor N).d (tmul M N m n) = tmul M N (M.d m) n := fun m n => by
    rw [tensor_d_tmul, hN, LinearMap.zero_apply, tmul_zero, add_zero]
  refine ⟨Φ, tmul M N x n₀, ?_, ?_, ?_, ?_⟩
  · rw [hdt, hx, zero_tmul]
  · simpa [Φ, h₀] using hne
  · intro y
    induction y using tensor_induction with
    | tmul m n => simp [hdt, Φ, hd]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  · intro j m
    induction m using tensor_induction with
    | tmul m n => simp [tensor_xr_tmul, Φ, hψ, mul_left_comm]
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, mul_add]

end GradedBimoduleComplex

namespace Singular

open GradedBimoduleComplex RootCoefficient Braid

variable (k : Type) [CommRing k] (a b : ℕ)

/-- `(T - 1) ^ n` is monic of degree `n`. -/
theorem hasTop_X_sub_one_pow (n : ℕ) : HasTop n ((X - C 1 : k[X]) ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih => exact pow_succ (X - C 1 : k[X]) n ▸ ih.mul (hasTop_X_sub_C 1)

/-- The values of the five alphabets at the detecting point. -/
def detectingValue : SquareGen a b 0 → k
  | .common _ => 0
  | .leftFirst _ => 0
  | .leftSecond r => ((X - C 1 : k[X]) ^ b).coeff r
  | .rightFirst r => ((X - C 1 : k[X]) ^ b).coeff r
  | .rightSecond _ => 0

theorem monicOf_detectingValue_leftFirst :
    monicOf (fun r => detectingValue k a b (.leftFirst r)) = X ^ a :=
  monicOf_zero a

theorem monicOf_detectingValue_rightFirst :
    monicOf (fun r => detectingValue k a b (.rightFirst r)) = (X - C 1) ^ b :=
  monicOf_coeff (hasTop_X_sub_one_pow k b)

/-- The point `A' = D = T ^ a`, `B = C' = (T - 1) ^ b` of `M_0`. -/
def detectingPoint : SquareRing k a b 0 →ₐ[k] k :=
  squarePoint (detectingValue k a b) (by
    rw [monicOf_detectingValue_leftFirst, monicOf_detectingValue_rightFirst,
      show monicOf (fun r => detectingValue k a b (.leftSecond r)) = (X - C 1) ^ b from
        monicOf_coeff (hasTop_X_sub_one_pow k b),
      show monicOf (fun r => detectingValue k a b (.rightSecond r)) = X ^ a from monicOf_zero a,
      mul_comm])

/-- The polynomials of the alphabets at the detecting point. -/
theorem map_squarePoly_detectingPoint {n : ℕ} (g : Fin n → SquareGen a b 0) :
    (squarePoly k a b 0 g).map (detectingPoint k a b).toRingHom =
      monicOf fun r => detectingValue k a b (g r) :=
  map_squarePoly_squarePoint _ g

/-- Every value of `squareDown` vanishes at the detecting point. -/
theorem detectingPoint_squareDown (ha : 0 < a) (hb : 0 < b) (x : SquareRing k a b 1) :
    detectingPoint k a b (squareDown k (i := 0) ha hb x) = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨F, hF⟩ := AdjoinRoot.mk_surjective (MvPolynomial.aeval (downGen k (i := 0)) f :
    DownRing k a b 0)
  have hclass : downClass k a b 0 = AdjoinRoot.mk _ (squarePoly k a b 0 .rightSecond) := by
    rw [downClass, downPoly, eval_map, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.aeval_eq, aeval_def,
      AdjoinRoot.algebraMap_eq]
  have hP := (hasTop_squarePoly k
    (SquareGen.leftFirst : Fin (a - 0) → SquareGen a b 0)).monic
  rw [squareDown_mk, ← hF, hclass, ← map_mul, rootCoeff_mk]
  change (detectingPoint k a b).toRingHom _ = 0
  rw [← coeff_map, map_modByMonic _ hP, Polynomial.map_mul, map_squarePoly_detectingPoint,
    map_squarePoly_detectingPoint, monicOf_detectingValue_leftFirst,
    show monicOf (fun r => detectingValue k a b (.rightSecond r)) = X ^ a from monicOf_zero a,
    (modByMonic_eq_zero_iff_dvd (monic_X_pow a)).2 (dvd_mul_right _ _), coeff_zero]

/-- The resultant of `A'` and `C'`. -/
def squareResultant : SquareRing k a b 0 :=
  resultant (squarePoly k a b 0 .leftFirst) (squarePoly k a b 0 .rightFirst) (a - 0) (b - 0)

/-- The resultant is a sign at the detecting point. -/
theorem detectingPoint_squareResultant :
    detectingPoint k a b (squareResultant k a b) = (-1) ^ (b * a) := by
  change (detectingPoint k a b).toRingHom _ = _
  rw [squareResultant, ← resultant_map_map, map_squarePoly_detectingPoint,
    map_squarePoly_detectingPoint, monicOf_detectingValue_leftFirst,
    monicOf_detectingValue_rightFirst]
  simp only [Nat.sub_zero]
  rw [resultant_X_pow_left _ _ _ (hasTop_X_sub_one_pow k b).1, coeff_zero_eq_eval_zero,
    eval_pow, eval_sub, eval_X, eval_C, zero_sub, pow_mul]

/-- `squareUp` kills the resultant: in the correspondence `A'` and `C'` share the root. -/
theorem squareUp_squareResultant (ha : 0 < a) (hb : 0 < b) :
    squareUp k ha hb (squareResultant k a b) = 0 := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant
    (squarePoly k a b 0 .leftFirst) (squarePoly k a b 0 .rightFirst)
    (hasTop_squarePoly k (SquareGen.leftFirst : Fin (a - 0) → SquareGen a b 0)).1
    (hasTop_squarePoly k (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0)).1
    (Or.inl (by omega))
  have h' := congrArg (fun F => (F.map (upHom k ha hb).toRingHom).eval (AdjoinRoot.root _)) h
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul, eval_C] at h'
  rw [map_upHom, map_upHom, monicOf_upGen_leftFirst k ha, monicOf_upGen_rightFirst k hb] at h'
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h'
  have h0 : upHom k ha hb (squareResultant k a b) = 0 := h'.symm
  rw [squareUp_apply, h0, map_zero]

/-- The values of the right variables at the detecting point. -/
def detectingColourValue : Fin b ⊕ Fin a → k :=
  Sum.elim (fun r => ((X - C 1 : k[X]) ^ b).coeff r) fun r => ((X : k[X]) ^ a).coeff r

/-- The right actions at the detecting point. -/
theorem detectingPoint_rightValue (x : Fin b ⊕ Fin a) :
    detectingPoint k a b (rightValue k a b 0 x) = detectingColourValue k a b x := by
  change (detectingPoint k a b).toRingHom _ = _
  rw [rightValue, map_leftImage, map_squarePoly_detectingPoint, map_squarePoly_detectingPoint,
    map_squarePoly_detectingPoint, monicOf_detectingValue_rightFirst,
    show monicOf (fun r => detectingValue k a b (.rightSecond r)) = X ^ a from monicOf_zero a,
    show monicOf (fun r => detectingValue k a b (.common r)) = (X : k[X]) ^ 0 from monicOf_zero 0,
    pow_zero]
  cases x <;> simp [leftImage, detectingColourValue]

/-- Evaluation of the term `M_0` at the detecting point. -/
def crossingPoint : CrossingModule k a b →ₗ[k] k :=
  (detectingPoint k a b).toLinearMap ∘ₗ LinearMap.proj (0 : Fin (min a b + 1))

/-- The point sees the right actions through its values. -/
theorem crossingPoint_mul_right (x : Fin b ⊕ Fin a) (m : CrossingModule k a b) :
    crossingPoint k a b (crossingMul k a b (fun i => rightValue k a b i x) m) =
      detectingColourValue k a b x * crossingPoint k a b m :=
  (map_mul (detectingPoint k a b) _ _).trans
    (congrArg (· * _) (detectingPoint_rightValue k a b x))

/-- The point on an element of the term `M_0`. -/
theorem crossingPoint_single (c : SquareRing k a b 0) :
    crossingPoint k a b (Pi.single (0 : Fin (min a b + 1)) c : CrossingModule k a b) =
      detectingPoint k a b c :=
  congrArg (detectingPoint k a b) (Pi.single_eq_same (M := fun i : Fin (min a b + 1) =>
    SquareRing k a b i) 0 c)

/-- The unit of `M_0` detects the complex of a positive crossing. -/
theorem hasDetector_positiveCrossing [Nontrivial k] :
    (positiveCrossing k a b).HasDetector (detectingColourValue k a b) := by
  refine ⟨crossingPoint k a b, (Pi.single 0 1 : CrossingModule k a b), ?_, ?_, ?_,
    crossingPoint_mul_right k a b⟩
  · show positiveD k a b _ = 0
    funext i
    induction i using Fin.lastCases with
    | last => exact positiveD_last k a b _
    | cast j =>
      rw [positiveD_castSucc, Pi.single_eq_of_ne (Fin.succ_ne_zero j), map_zero]
      rfl
  · exact ((crossingPoint_single k a b 1).trans (map_one _)).trans_ne one_ne_zero
  · intro y
    show detectingPoint k a b (positiveD k a b y 0) = 0
    rcases Nat.eq_zero_or_pos (min a b) with h | h
    · have h0 : positiveD k a b y 0 = 0 := by
        have hl := positiveD_last k a b y
        have e : Fin.last (min a b) = 0 := Fin.ext (by simp [h])
        exact e ▸ hl
      exact (congrArg (detectingPoint k a b) h0).trans (map_zero _)
    · exact (congrArg _ (positiveD_castSucc k a b y ⟨0, h⟩)).trans
        (detectingPoint_squareDown k a b (by omega) (by omega) _)

/-- The resultant in `M_0` detects the complex of a negative crossing. -/
theorem hasDetector_negativeCrossing [Nontrivial k] :
    (negativeCrossing k a b).HasDetector (detectingColourValue k a b) := by
  refine ⟨crossingPoint k a b,
    (Pi.single 0 (squareResultant k a b) : CrossingModule k a b), ?_, ?_, ?_,
    crossingPoint_mul_right k a b⟩
  · show negativeD k a b _ = 0
    funext i
    induction i using Fin.cases with
    | zero => exact negativeD_zero k a b _
    | succ j =>
      rw [negativeD_succ]
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero =>
        refine (congrArg _ (Pi.single_eq_same _ _)).trans ?_
        exact squareUp_squareResultant k a b (by omega) (by omega)
      | succ j =>
        exact (congrArg _ (Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _)).trans (map_zero _)
  · exact ((crossingPoint_single k a b _).trans (detectingPoint_squareResultant k a b)).trans_ne
      ((isUnit_one.neg.pow _).ne_zero)
  · intro y
    exact (congrArg (detectingPoint k a b) (negativeD_zero k a b y)).trans (map_zero _)

section Letter

open Braid.BraidGroup

variable {n N : ℕ} (μ : Fin n → ℕ) (hN : ∑ s, μ s = N) (j : Fin (n - 1)) (e : Bool)

/-- The values of the strands: one in the block of the lower slot after the crossing, zero in the
others. -/
def strandValue (x : Fin N) : k :=
  if cableBlock (μ ∘ adjSwap n j) (sum_adjSwap μ hN j) x = lo n j then 1 else 0

/-- The value of a variable of the colours after the crossing. -/
theorem aeval_cableVar (y : ColourVar (μ ∘ adjSwap n j)) :
    MvPolynomial.aeval (strandValue k μ hN j) (cableVar k _ (sum_adjSwap μ hN j) y) =
      Sum.elim (detectingColourValue k (μ (lo n j)) (μ (hi n j))) 0
        (rightStrandVar μ j y) := by
  have hval : ∀ (c : k), (∀ x, cableBlock (μ ∘ adjSwap n j) (sum_adjSwap μ hN j) x = y.1 →
      strandValue k μ hN j x = c) →
      MvPolynomial.aeval (strandValue k μ hN j) (cableVar k _ (sum_adjSwap μ hN j) y) =
        ((X - C c) ^ (μ ∘ adjSwap n j) y.1).coeff (y.2 : ℕ) := fun c hc => by
    show (MvPolynomial.aeval (strandValue k μ hN j)).toRingHom (blockVar k _ _ y) = _
    rw [blockVar, ← coeff_map, blockPoly, Polynomial.map_prod,
      Finset.prod_congr rfl (g := fun _ => X - C c) fun x hx => by
        simp [hc x (Finset.mem_filter.1 hx).2],
      Finset.prod_const, card_cableBlock]
  rw [rightStrandVar]
  split_ifs with h h'
  · rw [hval 1 fun x hx => by rw [strandValue, if_pos (hx.trans h)]]
    simp [detectingColourValue, h,
      show adjSwap n j (lo n j) = hi n j from Equiv.swap_apply_left _ _]
  · rw [hval 0 fun x hx => by rw [strandValue, if_neg fun h₁ => h (hx.symm.trans h₁)]]
    simp [detectingColourValue, h',
      show adjSwap n j (hi n j) = lo n j from Equiv.swap_apply_right _ _]
  · rw [hval 0 fun x hx => by rw [strandValue, if_neg fun h₁ => h (hx.symm.trans h₁)]]
    rw [C_0, sub_zero, coeff_X_pow, if_neg y.2.isLt.ne]
    rfl

/-- The complex of a letter has a detector. -/
theorem hasDetector_letterComplex [Nontrivial k] :
    (letterComplex μ j k e).HasDetector fun y =>
      MvPolynomial.aeval (strandValue k μ hN j) (cableVar k _ (sum_adjSwap μ hN j) y) := by
  rw [funext (aeval_cableVar k μ hN j)]
  cases e
  · exact ((hasDetector_negativeCrossing k _ _).extendScalars _).comap _ _ _ _
  · exact ((hasDetector_positiveCrossing k _ _).extendScalars _).comap _ _ _ _

/-- A detector that sees the right ring through the strands survives extension to all
polynomials. -/
theorem hasDetector_tensor_blockRegular {ι : Type} {wl : ι → ℤ} {ν : Fin n → ℕ}
    {hν : ∑ s, ν s = N} {M : GradedBimoduleComplex k wl (colourWeight ν)} {w : Fin N → k}
    (h : M.HasDetector fun y => MvPolynomial.aeval w (cableVar k ν hν y)) :
    (M.tensor (blockRegular k ν hν)).HasDetector w :=
  h.tensor (blockRegular k ν hν) rfl (MvPolynomial.aeval w).toLinearMap
    (n₀ := ofPoly k (BimoduleComplex.twoWeight N) 1) (map_one (MvPolynomial.aeval w)) w
    (fun y f => by
      obtain ⟨f, rfl⟩ := (ofPoly k (BimoduleComplex.twoWeight N)).surjective f
      exact (congrArg (MvPolynomial.aeval w) (regular_leftAct _ f)).trans (map_mul _ _ _))
    (fun i f => (map_mul (MvPolynomial.aeval w) (MvPolynomial.X i) f).trans
      (congrArg (· * _) (MvPolynomial.aeval_X w i)))

/-- **The complex of a letter extended to all polynomials is not exact.** -/
theorem not_exact_letterComplex_tensor [Nontrivial k] :
    ¬ Function.Exact
      ((letterComplex μ j k e).tensor
        (blockRegular k (μ ∘ adjSwap n j) (sum_adjSwap μ hN j))).d
      ((letterComplex μ j k e).tensor
        (blockRegular k (μ ∘ adjSwap n j) (sum_adjSwap μ hN j))).d :=
  (hasDetector_tensor_blockRegular k (hasDetector_letterComplex k μ hN j e)).not_exact

/-- **The complex of a word of one letter extended to all polynomials is not exact.** -/
theorem not_exact_braidComplex_singleton_tensor [Nontrivial k] :
    ¬ Function.Exact
      ((braidComplex k μ [(j, e)]).tensor
        (blockRegular k (endColours [(j, e)] μ) (sum_endColours μ hN [(j, e)]))).d
      ((braidComplex k μ [(j, e)]).tensor
        (blockRegular k (endColours [(j, e)] μ) (sum_endColours μ hN [(j, e)]))).d :=
  (hasDetector_tensor_blockRegular k (w := strandValue k μ hN j)
    ((hasDetector_letterComplex k μ hN j e).tensor (regularGraded k _) rfl
      (MvPolynomial.aeval _).toLinearMap (n₀ := ofPoly k _ 1) (map_one (MvPolynomial.aeval _)) _
      (fun y f => (map_mul (MvPolynomial.aeval _) (MvPolynomial.X y) f).trans
        (congrArg (· * _) (MvPolynomial.aeval_X _ y)))
      (fun y f => (map_mul (MvPolynomial.aeval _) (MvPolynomial.X y) f).trans
        (congrArg (· * _) (MvPolynomial.aeval_X _ y))))).not_exact

end Letter

end Singular

end Soergel
