import Canon.Lemmas.Soergel.Singular.Base.UnitRings
import Canon.Lemmas.Soergel.Singular.Extended
import Canon.Lemmas.Soergel.Singular.Restriction
import Canon.Lemmas.Soergel.PolynomialAction
import Canon.Soergel.Singular.Crossing

/-!
# A crossing of two strands of colour one among all strands

The complex of a crossing of colours one, extended by variables that are symmetric in the two
strands and then to all polynomials on the right, is the Rouquier complex of a crossing of the
two strands with the left action restricted: `R → B` for the positive and `B → R` for the
negative crossing, in the normalisation of Elias and Hogancamp.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Unit.htpyEquiv_unitLetter`.
-/

open TensorProduct

noncomputable section

namespace Soergel.Singular.Unit

open GradedBimoduleComplex

variable {k : Type} [CommRing k] {N : ℕ} (j : Fin (N - 1)) {σ : Type} {ws : σ → ℤ}
  (ω : MvPolynomial σ k →ₐ[k] MvPolynomial (Fin N) k)

variable (k σ) in
/-- The carrier of the complexes of a crossing of colours one extended by the variables `σ`. -/
abbrev LetterModule : Type := CrossingModule k 1 1 ⊗[k] MvPolynomial σ k

/-- The values of all variables of a letter as polynomials in the strands. -/
def letterVal {a b : ℕ} : (Fin a ⊕ Fin b) ⊕ σ → MvPolynomial (Fin N) k :=
  Sum.elim (Sum.elim (fun _ => -MvPolynomial.X (lo N j)) fun _ => -MvPolynomial.X (hi N j))
    fun s => ω (MvPolynomial.X s)

/-- The term `M_0`. -/
def compZero : CrossingModule k 1 1 →ₗ[k] SquareRing k 1 1 0 :=
  LinearMap.proj (0 : Fin (min 1 1 + 1))

/-- The term `M_1`. -/
def compOne : CrossingModule k 1 1 →ₗ[k] SquareRing k 1 1 1 :=
  LinearMap.proj (1 : Fin (min 1 1 + 1))

/-- The term `M_0` in the sum. -/
def inclZero : SquareRing k 1 1 0 →ₗ[k] CrossingModule k 1 1 :=
  LinearMap.single k (fun t : Fin (min 1 1 + 1) => SquareRing k 1 1 t) 0

/-- The term `M_1` in the sum. -/
def inclOne : SquareRing k 1 1 1 →ₗ[k] CrossingModule k 1 1 :=
  LinearMap.single k (fun t : Fin (min 1 1 + 1) => SquareRing k 1 1 t) 1

/-- The first index is not the second. -/
theorem one_ne_zero_index : (1 : Fin (min 1 1 + 1)) ≠ 0 := by decide

theorem compZero_inclZero (x : SquareRing k 1 1 0) : compZero (inclZero x) = x := by
  simp only [compZero, inclZero, LinearMap.coe_proj, Function.eval, LinearMap.coe_single]
  exact Pi.single_eq_same (M := fun t : Fin (min 1 1 + 1) => SquareRing k 1 1 t) 0 x

theorem compOne_inclOne (x : SquareRing k 1 1 1) : compOne (inclOne x) = x := by
  simp only [compOne, inclOne, LinearMap.coe_proj, Function.eval, LinearMap.coe_single]
  exact Pi.single_eq_same (M := fun t : Fin (min 1 1 + 1) => SquareRing k 1 1 t) 1 x

theorem compZero_inclOne (x : SquareRing k 1 1 1) : compZero (inclOne x) = 0 := by
  simp only [compZero, inclOne, LinearMap.coe_proj, Function.eval, LinearMap.coe_single]
  exact Pi.single_eq_of_ne (M := fun t : Fin (min 1 1 + 1) => SquareRing k 1 1 t)
    one_ne_zero_index.symm x

theorem compOne_inclZero (x : SquareRing k 1 1 0) : compOne (inclZero x) = 0 := by
  simp only [compOne, inclZero, LinearMap.coe_proj, Function.eval, LinearMap.coe_single]
  exact Pi.single_eq_of_ne (M := fun t : Fin (min 1 1 + 1) => SquareRing k 1 1 t)
    one_ne_zero_index x

/-- Elements with the same two terms are equal. -/
theorem crossingModule_ext {m m' : CrossingModule k 1 1} (h₀ : compZero m = compZero m')
    (h₁ : compOne m = compOne m') : m = m' := by
  funext t
  rcases (by decide : ∀ t : Fin (min 1 1 + 1), t = 0 ∨ t = 1) t with rfl | rfl
  · exact h₀
  · exact h₁

/-- An element is the sum of its two terms. -/
theorem inclZero_add_inclOne (m : CrossingModule k 1 1) :
    inclZero (compZero m) + inclOne (compOne m) = m :=
  crossingModule_ext
    (by rw [map_add, compZero_inclZero, compZero_inclOne, add_zero])
    (by rw [map_add, compOne_inclZero, compOne_inclOne, zero_add])

theorem compZero_crossingMul (v : ∀ t : Fin (min 1 1 + 1), SquareRing k 1 1 t)
    (m : CrossingModule k 1 1) :
    compZero (crossingMul k 1 1 v m) = (show SquareRing k 1 1 0 from v 0) * compZero m := rfl

theorem compOne_crossingMul (v : ∀ t : Fin (min 1 1 + 1), SquareRing k 1 1 t)
    (m : CrossingModule k 1 1) :
    compOne (crossingMul k 1 1 v m) = (show SquareRing k 1 1 1 from v 1) * compOne m := rfl

/-- Multiplication on the term `M_0`. -/
theorem crossingMul_inclZero (v : ∀ t : Fin (min 1 1 + 1), SquareRing k 1 1 t)
    (x : SquareRing k 1 1 0) :
    crossingMul k 1 1 v (inclZero x) = inclZero ((show SquareRing k 1 1 0 from v 0) * x) :=
  crossingModule_ext (by rw [compZero_crossingMul, compZero_inclZero, compZero_inclZero])
    (by rw [compOne_crossingMul, compOne_inclZero, compOne_inclZero, mul_zero])

/-- Multiplication on the term `M_1`. -/
theorem crossingMul_inclOne (v : ∀ t : Fin (min 1 1 + 1), SquareRing k 1 1 t)
    (x : SquareRing k 1 1 1) :
    crossingMul k 1 1 v (inclOne x) = inclOne ((show SquareRing k 1 1 1 from v 1) * x) :=
  crossingModule_ext (by rw [compZero_crossingMul, compZero_inclOne, compZero_inclOne, mul_zero])
    (by rw [compOne_crossingMul, compOne_inclOne, compOne_inclOne])

/-- The left action of a variable. -/
def leftOp : (Fin 1 ⊕ Fin 1) ⊕ σ → (LetterModule k σ →ₗ[k] LetterModule k σ) :=
  Sum.elim
    (fun y => TensorProduct.map (crossingMul k 1 1 fun t => leftValue k 1 1 t y) LinearMap.id)
    fun s => TensorProduct.map LinearMap.id (LinearMap.mulLeft k (MvPolynomial.X s))

/-- The right action of a variable. -/
def rightOp : (Fin 1 ⊕ Fin 1) ⊕ σ → (LetterModule k σ →ₗ[k] LetterModule k σ) :=
  Sum.elim
    (fun y => TensorProduct.map (crossingMul k 1 1 fun t => rightValue k 1 1 t y) LinearMap.id)
    fun s => TensorProduct.map LinearMap.id (LinearMap.mulLeft k (MvPolynomial.X s))

theorem compOne_crossingMul_leftValue (y : Fin 1 ⊕ Fin 1) (m : CrossingModule k 1 1) :
    compOne (crossingMul k 1 1 (fun t => leftValue k 1 1 t y) m) =
      leftValue k 1 1 1 y * compOne m := rfl

theorem compOne_crossingMul_rightValue (y : Fin 1 ⊕ Fin 1) (m : CrossingModule k 1 1) :
    compOne (crossingMul k 1 1 (fun t => rightValue k 1 1 t y) m) =
      rightValue k 1 1 1 y * compOne m := rfl

theorem compZero_crossingMul_leftValue (y : Fin 1 ⊕ Fin 1) (m : CrossingModule k 1 1) :
    compZero (crossingMul k 1 1 (fun t => leftValue k 1 1 t y) m) =
      leftValue k 1 1 0 y * compZero m := rfl

theorem compZero_crossingMul_rightValue (y : Fin 1 ⊕ Fin 1) (m : CrossingModule k 1 1) :
    compZero (crossingMul k 1 1 (fun t => rightValue k 1 1 t y) m) =
      rightValue k 1 1 0 y * compZero m := rfl

theorem leftOp_inl_tmul (y : Fin 1 ⊕ Fin 1) (m : CrossingModule k 1 1) (g : MvPolynomial σ k) :
    leftOp (.inl y) (m ⊗ₜ g) = crossingMul k 1 1 (fun t => leftValue k 1 1 t y) m ⊗ₜ g := rfl

theorem rightOp_inl_tmul (y : Fin 1 ⊕ Fin 1) (m : CrossingModule k 1 1) (g : MvPolynomial σ k) :
    rightOp (.inl y) (m ⊗ₜ g) = crossingMul k 1 1 (fun t => rightValue k 1 1 t y) m ⊗ₜ g := rfl

theorem leftOp_inr_tmul (s : σ) (m : CrossingModule k 1 1) (g : MvPolynomial σ k) :
    leftOp (.inr s) (m ⊗ₜ g) = m ⊗ₜ (MvPolynomial.X s * g) := rfl

theorem rightOp_inr_tmul (s : σ) (m : CrossingModule k 1 1) (g : MvPolynomial σ k) :
    rightOp (.inr s) (m ⊗ₜ g) = m ⊗ₜ (MvPolynomial.X s * g) := rfl

theorem letterVal_inl (y : Fin 1 ⊕ Fin 1) : letterVal j ω (.inl y) = strandVal k j y := rfl

theorem letterVal_inr {a b : ℕ} (s : σ) :
    letterVal j ω (Sum.inr s : (Fin a ⊕ Fin b) ⊕ σ) = ω (MvPolynomial.X s) := rfl

/-! ### The two terms as values -/

/-- The term `M_1` as polynomials in the strands. -/
def lamOne : LetterModule k σ →ₗ[k] MvPolynomial (Fin N) k :=
  TensorProduct.lift
    (((LinearMap.mul k (MvPolynomial (Fin N) k)).comp ((oneHom k j).toLinearMap ∘ₗ compOne)).compl₂
      ω.toLinearMap)

/-- The term `M_0` as elements of `R ⊗_{R^s} R`. -/
def lamZero : LetterModule k σ →ₗ[k] PairRing k j :=
  TensorProduct.lift
    (((LinearMap.mul k (PairRing k j)).comp ((zeroHom k j).toLinearMap ∘ₗ compZero)).compl₂
      ((rightIncl k j).toLinearMap ∘ₗ ω.toLinearMap))

theorem lamOne_tmul (m : CrossingModule k 1 1) (g : MvPolynomial σ k) :
    lamOne j ω (m ⊗ₜ g) = oneHom k j (compOne m) * ω g := rfl

theorem lamZero_tmul (m : CrossingModule k 1 1) (g : MvPolynomial σ k) :
    lamZero j ω (m ⊗ₜ g) = zeroHom k j (compZero m) * rightIncl k j (ω g) := rfl

theorem lamOne_leftOp (y : (Fin 1 ⊕ Fin 1) ⊕ σ) (l : LetterModule k σ) :
    lamOne j ω (leftOp y l) = letterVal j ω y * lamOne j ω l := by
  induction l using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    cases y with
    | inl y =>
      rw [leftOp_inl_tmul, lamOne_tmul,
        compOne_crossingMul_leftValue, map_mul, oneHom_leftValue, mul_assoc,
        lamOne_tmul, letterVal_inl]
    | inr s =>
      rw [leftOp_inr_tmul, lamOne_tmul, map_mul, mul_left_comm, lamOne_tmul,
        letterVal_inr]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

theorem lamOne_rightOp (y : (Fin 1 ⊕ Fin 1) ⊕ σ) (l : LetterModule k σ) :
    lamOne j ω (rightOp y l) = letterVal j ω y * lamOne j ω l := by
  induction l using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    cases y with
    | inl y =>
      rw [rightOp_inl_tmul, lamOne_tmul,
        compOne_crossingMul_rightValue, map_mul, oneHom_rightValue, mul_assoc,
        lamOne_tmul, letterVal_inl]
    | inr s =>
      rw [rightOp_inr_tmul, lamOne_tmul, map_mul, mul_left_comm, lamOne_tmul,
        letterVal_inr]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

theorem lamZero_rightOp (y : (Fin 1 ⊕ Fin 1) ⊕ σ) (l : LetterModule k σ) :
    lamZero j ω (rightOp y l) = rightIncl k j (letterVal j ω y) * lamZero j ω l := by
  induction l using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    cases y with
    | inl y =>
      rw [rightOp_inl_tmul, lamZero_tmul,
        compZero_crossingMul_rightValue, map_mul, zeroHom_rightValue, mul_assoc,
        lamZero_tmul, letterVal_inl]
    | inr s =>
      rw [rightOp_inr_tmul, lamZero_tmul, map_mul, map_mul, mul_left_comm, lamZero_tmul,
        letterVal_inr]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

theorem lamZero_leftOp (hω : ∀ s, ω (MvPolynomial.X s) ∈ invariants k N j)
    (y : (Fin 1 ⊕ Fin 1) ⊕ σ) (l : LetterModule k σ) :
    lamZero j ω (leftOp y l) = leftIncl k j (letterVal j ω y) * lamZero j ω l := by
  induction l using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    cases y with
    | inl y =>
      rw [leftOp_inl_tmul, lamZero_tmul,
        compZero_crossingMul_leftValue, map_mul, zeroHom_leftValue, mul_assoc,
        lamZero_tmul, letterVal_inl]
    | inr s =>
      rw [leftOp_inr_tmul, lamZero_tmul, map_mul, map_mul, mul_left_comm, lamZero_tmul,
        letterVal_inr, leftIncl_eq_rightIncl k j (hω s)]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- Both terms with a polynomial on the right. -/
def pairBilin : LetterModule k σ →ₗ[k]
    MvPolynomial (Fin N) k →ₗ[k] MvPolynomial (Fin N) k × PairRing k j :=
  LinearMap.mk₂ k (fun l r => (lamOne j ω l * r, lamZero j ω l * rightIncl k j r))
    (fun l l' r => by simp [add_mul])
    (fun c l r => by
      rw [map_smul, map_smul, smul_mul_assoc, Prod.smul_mk]
      exact congrArg (Prod.mk _) (smul_mul_assoc c _ _))
    (fun l r r' => by simp [mul_add])
    (fun c l r => by
      rw [map_smul, mul_smul_comm, Prod.smul_mk]
      exact congrArg (Prod.mk _) (mul_smul_comm c _ _))

theorem pairBilin_rightOp (y : (Fin 1 ⊕ Fin 1) ⊕ σ) (l : LetterModule k σ)
    (r : MvPolynomial (Fin N) k) :
    pairBilin j ω (rightOp y l) r = pairBilin j ω l (letterVal j ω y * r) := by
  show (lamOne j ω (rightOp y l) * r, lamZero j ω (rightOp y l) * rightIncl k j r) =
    (lamOne j ω l * (letterVal j ω y * r), lamZero j ω l * rightIncl k j (letterVal j ω y * r))
  rw [lamOne_rightOp, lamZero_rightOp, map_mul]
  exact Prod.ext (by ring) (by ring)

/-! ### Bijectivity -/

/-- The coordinate of `x_p ⊗ 1` on `R ⊗_{R^s} R`. -/
def pairCoord : PairRing k j →+ MvPolynomial (Fin N) k :=
  TensorProduct.liftAddHom
    { toFun := fun f =>
        { toFun := fun g => demazure (lo N j) (hi N j) f * g
          map_zero' := mul_zero _
          map_add' := mul_add _ }
      map_zero' := by ext; simp
      map_add' := fun f f' => by ext g; simp [add_mul] }
    fun s f g => by
      show demazure (lo N j) (hi N j) (s.1 * f) * g = demazure (lo N j) (hi N j) f * (s.1 * g)
      rw [demazure_invariant_mul (fun h => absurd (congrArg Fin.val h) (by simp [lo, hi]))
        (mem_invariants k N j s.1 |>.1 s.2)]
      ring

theorem pairCoord_tmul (f g : MvPolynomial (Fin N) k) :
    pairCoord j (f ⊗ₜ g) = demazure (lo N j) (hi N j) f * g := rfl

/-- An element of `R ⊗_{R^s} R` has coordinates on `1 ⊗ 1` and `x_p ⊗ 1`. -/
theorem exists_pair_eq (t : PairRing k j) : ∃ b c,
    rightIncl k j b + leftIncl k j (MvPolynomial.X (lo N j)) * rightIncl k j c = t := by
  have hne : lo N j ≠ hi N j := fun h => absurd (congrArg Fin.val h) (by simp [lo, hi])
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul f g =>
    set d := demazure (lo N j) (hi N j) f
    refine ⟨(f - d * MvPolynomial.X (lo N j)) * g, d * g, ?_⟩
    rw [map_mul, map_mul,
      ← leftIncl_eq_rightIncl k j ((mem_invariants k N j _).2
        (rename_swap_sub_demazure_mul_X hne f)),
      ← leftIncl_eq_rightIncl k j ((mem_invariants k N j _).2 (rename_swap_demazure hne f)),
      ← mul_assoc, ← map_mul, ← add_mul, ← map_add, leftIncl_apply, rightIncl_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    congr 1
    ring
  | add x y hx hy =>
    obtain ⟨b, c, hx⟩ := hx
    obtain ⟨b', c', hy⟩ := hy
    exact ⟨b + b', c + c', by rw [← hx, ← hy, map_add, map_add, mul_add]; abel⟩

variable {V : Type} [AddCommGroup V] [Module k V]

/-- **A model of the tensor product with all polynomials is the two terms.** -/
theorem bijective_of_model
    (τ : LetterModule k σ →ₗ[k] MvPolynomial (Fin N) k →ₗ[k] V)
    (hspan : ∀ S : Submodule k V, (∀ l r, τ l r ∈ S) → ∀ v, v ∈ S)
    (hbal : ∀ y l r, τ (rightOp y l) r = τ l (letterVal j ω y * r))
    (T : V →ₗ[k] MvPolynomial (Fin N) k × PairRing k j)
    (hT : ∀ l r, T (τ l r) = pairBilin j ω l r) : Function.Bijective T := by
  let a₀ : SquareRing k 1 1 0 := leftValue k 1 1 0 (.inl 0)
  let e₁ : LetterModule k σ := inclOne 1 ⊗ₜ 1
  let e₀ : LetterModule k σ := inclZero 1 ⊗ₜ 1
  let e₀' : LetterModule k σ := inclZero a₀ ⊗ₜ 1
  let E := (τ e₁).coprod ((τ e₀).coprod (-(τ e₀')))
  let S := LinearMap.range E
  have hE : ∀ a b c, E (a, b, c) = τ e₁ a + (τ e₀ b + -(τ e₀' c)) := fun a b c => rfl
  have hone : ∀ (x : SquareRing k 1 1 1) r, τ (inclOne x ⊗ₜ 1) r ∈ S := by
    intro x
    induction x using squareRing_induction (k := k) le_rfl with
    | one => exact fun r => ⟨(r, 0, 0), by simp [hE, e₁]⟩
    | add x y hx hy =>
      intro r
      rw [map_add, TensorProduct.add_tmul, map_add, LinearMap.add_apply]
      exact add_mem (hx r) (hy r)
    | smul c x hx =>
      intro r
      rw [map_smul, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ c (hx r)
    | left y x hx =>
      intro r
      rw [leftValue_one_eq_rightValue]
      have h : inclOne (rightValue k 1 1 1 y * x) ⊗ₜ[k] (1 : MvPolynomial σ k) =
          rightOp (.inl y) (inclOne x ⊗ₜ 1) := by
        show _ = crossingMul k 1 1 _ (inclOne x) ⊗ₜ[k] _
        rw [crossingMul_inclOne]
        rfl
      rw [h, hbal]
      exact hx _
    | right y x hx =>
      intro r
      have h : inclOne (rightValue k 1 1 1 y * x) ⊗ₜ[k] (1 : MvPolynomial σ k) =
          rightOp (.inl y) (inclOne x ⊗ₜ 1) := by
        show _ = crossingMul k 1 1 _ (inclOne x) ⊗ₜ[k] _
        rw [crossingMul_inclOne]
        rfl
      rw [h, hbal]
      exact hx _
  have hzero : ∀ (x : SquareRing k 1 1 0),
      (∀ r, τ (inclZero x ⊗ₜ 1) r ∈ S) ∧ ∀ r, τ (inclZero (a₀ * x) ⊗ₜ 1) r ∈ S := by
    have hop : ∀ y x r, (∀ r, τ (inclZero x ⊗ₜ 1) r ∈ S) →
        τ (inclZero (rightValue k 1 1 0 y * x) ⊗ₜ 1) r ∈ S := by
      intro y x r hx
      have h : inclZero (rightValue k 1 1 0 y * x) ⊗ₜ[k] (1 : MvPolynomial σ k) =
          rightOp (.inl y) (inclZero x ⊗ₜ 1) := by
        show _ = crossingMul k 1 1 _ (inclZero x) ⊗ₜ[k] _
        rw [crossingMul_inclZero]
        rfl
      rw [h, hbal]
      exact hx _
    intro x
    induction x using squareRing_induction (k := k) (Nat.zero_le 1) with
    | one =>
      refine ⟨fun r => ⟨(0, r, 0), by simp [hE, e₀]⟩, fun r => ⟨(0, 0, -r), ?_⟩⟩
      simp [hE, e₀']
    | add x y hx hy =>
      constructor <;> intro r
      · rw [map_add, TensorProduct.add_tmul, map_add, LinearMap.add_apply]
        exact add_mem (hx.1 r) (hy.1 r)
      · rw [mul_add, map_add, TensorProduct.add_tmul, map_add, LinearMap.add_apply]
        exact add_mem (hx.2 r) (hy.2 r)
    | smul c x hx =>
      constructor <;> intro r
      · rw [map_smul, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ c (hx.1 r)
      · rw [mul_smul_comm, map_smul, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ c (hx.2 r)
    | right y x hx =>
      refine ⟨fun r => hop y x r hx.1, fun r => ?_⟩
      rw [mul_left_comm]
      exact hop y _ r hx.2
    | left y x hx =>
      have hsum := leftValue_add k (i := 0) (Nat.zero_le 1)
      have hprod := leftValue_mul k (i := 0) (Nat.zero_le 1)
      rcases y with z | z <;> obtain rfl : z = 0 := Subsingleton.elim _ _
      · refine ⟨hx.2, fun r => ?_⟩
        rw [show a₀ * (a₀ * x) = rightValue k 1 1 0 (.inl 0) * (a₀ * x) +
            rightValue k 1 1 0 (.inr 0) * (a₀ * x) -
              rightValue k 1 1 0 (.inl 0) * (rightValue k 1 1 0 (.inr 0) * x) from by
            linear_combination (a₀ * x) * hsum - x * hprod,
          map_sub, map_add, TensorProduct.sub_tmul, TensorProduct.add_tmul, map_sub, map_add,
          LinearMap.sub_apply, LinearMap.add_apply]
        exact sub_mem (add_mem (hop _ _ r hx.2) (hop _ _ r hx.2))
          (hop _ _ r fun r => hop _ _ r hx.1)
      · refine ⟨fun r => ?_, fun r => ?_⟩
        · rw [show leftValue k 1 1 0 (.inr 0) * x = rightValue k 1 1 0 (.inl 0) * x +
              rightValue k 1 1 0 (.inr 0) * x - a₀ * x from by linear_combination x * hsum,
            map_sub, map_add, TensorProduct.sub_tmul, TensorProduct.add_tmul, map_sub, map_add,
            LinearMap.sub_apply, LinearMap.add_apply]
          exact sub_mem (add_mem (hop _ _ r hx.1) (hop _ _ r hx.1)) (hx.2 r)
        · rw [show a₀ * (leftValue k 1 1 0 (.inr 0) * x) = rightValue k 1 1 0 (.inl 0) *
              (rightValue k 1 1 0 (.inr 0) * x) from by linear_combination x * hprod]
          exact hop _ _ r fun r => hop _ _ r hx.1
  have hall : ∀ v, v ∈ S := by
    refine hspan S fun l => ?_
    induction l using TensorProduct.induction_on with
    | zero => simp
    | tmul m g =>
      intro r
      induction g using MvPolynomial.induction_on generalizing r with
      | C c =>
        rw [show m ⊗ₜ[k] (MvPolynomial.C c : MvPolynomial σ k) = c • (m ⊗ₜ[k] 1) by
          rw [← TensorProduct.tmul_smul, MvPolynomial.smul_eq_C_mul, mul_one], map_smul,
          LinearMap.smul_apply, ← inclZero_add_inclOne m, TensorProduct.add_tmul, map_add,
          LinearMap.add_apply]
        exact Submodule.smul_mem _ c (add_mem ((hzero _).1 r) (hone _ r))
      | add g g' hg hg' =>
        rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
        exact add_mem (hg r) (hg' r)
      | mul_X g s hg =>
        rw [mul_comm, show m ⊗ₜ[k] (MvPolynomial.X s * g) = rightOp (.inr s) (m ⊗ₜ g) from rfl,
          hbal]
        exact hg _
    | add x y hx hy =>
      intro r
      rw [map_add, LinearMap.add_apply]
      exact add_mem (hx r) (hy r)
  have hTE : ∀ a b c, T (E (a, b, c)) = (a,
      rightIncl k j b + leftIncl k j (MvPolynomial.X (lo N j)) * rightIncl k j c) := by
    intro a b c
    rw [hE, map_add, map_add, map_neg, hT, hT, hT]
    show (lamOne j ω e₁ * a, lamZero j ω e₁ * rightIncl k j a) +
      ((lamOne j ω e₀ * b, lamZero j ω e₀ * rightIncl k j b) +
        -(lamOne j ω e₀' * c, lamZero j ω e₀' * rightIncl k j c)) = _
    simp only [e₁, e₀, e₀', lamOne_tmul, lamZero_tmul, compOne_inclOne, compOne_inclZero,
      compZero_inclZero, compZero_inclOne, map_one, map_zero,
      a₀, zeroHom_leftValue, mul_one, zero_mul, one_mul,
      strandVal, Sum.elim_inl]
    simp
    exact (congrArg Neg.neg (neg_mul (α := PairRing k j) _ _)).trans (neg_neg _)
  have hne : lo N j ≠ hi N j := fun h => absurd (congrArg Fin.val h) (by simp [lo, hi])
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨⟨a, b, c⟩, rfl⟩ := hall v
    rw [hTE, Prod.mk_eq_zero] at hv
    obtain ⟨rfl, hv⟩ := hv
    rw [leftIncl_apply, rightIncl_apply, rightIncl_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at hv
    have hc : c = 0 := by
      have := congrArg (pairCoord j) hv
      rwa [map_add, map_zero, pairCoord_tmul, pairCoord_tmul, demazure_one hne,
        demazure_X_left hne, zero_mul, zero_add, one_mul] at this
    subst hc
    have hb := congrArg (mulMap k N j) hv
    rw [map_add, map_zero, mulMap_tmul, mulMap_tmul, one_mul, mul_zero, add_zero] at hb
    subst hb
    exact map_zero E
  · rintro ⟨a, t⟩
    obtain ⟨b, c, rfl⟩ := exists_pair_eq j t
    exact ⟨E (a, b, c), hTE a b c⟩

/-! ### The differentials -/

/-- The map `1 ↦ x_p ⊗ 1 - 1 ⊗ x_q` is linear on the right. -/
theorem unitMap_mul_rightIncl (f g : MvPolynomial (Fin N) k) :
    unitMap k N j (f * g) = unitMap k N j f * rightIncl k j g := by
  induction g using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [mul_comm f, ← MvPolynomial.smul_eq_C_mul, map_smul,
      show (MvPolynomial.C c : MvPolynomial (Fin N) k) = c • 1 by
        rw [MvPolynomial.smul_eq_C_mul, mul_one],
      map_smul, map_one, mul_smul_comm, mul_one]
  | add p q hp hq => rw [mul_add, map_add, map_add, mul_add, hp, hq]
  | mul_X p i hp =>
    rw [show f * (p * MvPolynomial.X i) = MvPolynomial.X i * (f * p) by ring, unitMap_X_mul',
      hp, map_mul, rightIncl_apply (f := MvPolynomial.X i)]
    ring

theorem lamOne_positiveD (l : LetterModule k σ) :
    lamOne j ω (TensorProduct.map (positiveD k 1 1) LinearMap.id l) = 0 := by
  induction l using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    rw [TensorProduct.map_tmul, lamOne_tmul,
      show compOne (positiveD k 1 1 m) = 0 from positiveD_last k 1 1 m, map_zero, zero_mul]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem lamZero_positiveD (l : LetterModule k σ) :
    lamZero j ω (TensorProduct.map (positiveD k 1 1) LinearMap.id l) =
      unitMap k N j (lamOne j ω l) := by
  induction l using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    rw [TensorProduct.map_tmul, lamZero_tmul, lamOne_tmul, unitMap_mul_rightIncl,
      show compZero (positiveD k 1 1 m) =
        squareDown k (i := 0) Nat.one_pos Nat.one_pos (compOne m) from
        positiveD_castSucc k 1 1 m (Fin.mk 0 (lt_min Nat.one_pos Nat.one_pos) : Fin (min 1 1)),
      zeroHom_squareDown]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem lamZero_negativeD (l : LetterModule k σ) :
    lamZero j ω (TensorProduct.map (negativeD k 1 1) LinearMap.id l) = 0 := by
  induction l using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    rw [TensorProduct.map_tmul, lamZero_tmul,
      show compZero (negativeD k 1 1 m) = 0 from negativeD_zero k 1 1 m, map_zero, zero_mul]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem lamOne_negativeD (l : LetterModule k σ) :
    lamOne j ω (TensorProduct.map (negativeD k 1 1) LinearMap.id l) =
      mulMap k N j (lamZero j ω l) := by
  induction l using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    rw [TensorProduct.map_tmul, lamOne_tmul, lamZero_tmul, mulMap_mul, rightIncl_apply,
      mulMap_tmul, one_mul, ← oneHom_squareUp,
      show compOne (negativeD k 1 1 m) =
        squareUp k (i := 0) Nat.one_pos Nat.one_pos (compZero m) from
        negativeD_succ k 1 1 m (Fin.mk 0 (lt_min Nat.one_pos Nat.one_pos) : Fin (min 1 1))]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### The degrees -/

variable (hω : ∀ s, MvPolynomial.IsWeightedHomogeneous (BimoduleComplex.twoWeight N)
  (ω (MvPolynomial.X s)) (ws s))

include hω in
theorem omega_mem {g : MvPolynomial σ k} {e : ℤ}
    (hg : MvPolynomial.IsWeightedHomogeneous ws g e) : ω g ∈ polyPiece k N e := by
  have : SetLike.GradedMonoid (polyPiece k N) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  rw [MvPolynomial.aeval_unique ω]
  exact aeval_mem (𝒜 := polyPiece k N)
    (fun s => (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hω s)) hg

include hω in
/-- The term `M_1` of a homogeneous element. -/
theorem lamOne_mem {τ c : Fin (min 1 1 + 1) → ℤ} {p h : ℤ} {m : CrossingModule k 1 1}
    (hm : m ∈ crossingPiece k 1 1 τ c p h) {g : MvPolynomial σ k} {e : ℤ}
    (hg : MvPolynomial.IsWeightedHomogeneous ws g e) {r : MvPolynomial (Fin N) k} {d : ℤ}
    (hr : r ∈ polyPiece k N d) :
    (h = τ 1 → lamOne j ω (m ⊗ₜ g) * r ∈ polyPiece k N (p + c 1 + e + d)) ∧
      (h ≠ τ 1 → lamOne j ω (m ⊗ₜ g) * r = 0) := by
  have hm' := Internal.mem_placedPiece.mp hm 1
  refine ⟨fun hh => mul_mem_polyPiece k N _ _ _ _ (mul_mem_polyPiece k N _ _ _ _
    (oneHom_mem k j (hm'.1 hh)) (omega_mem ω hω hg)) hr, fun hh => ?_⟩
  rw [lamOne_tmul, show compOne m = 0 from hm'.2 hh, map_zero, zero_mul, zero_mul]

include hω in
/-- The term `M_0` of a homogeneous element. -/
theorem lamZero_mem {τ c : Fin (min 1 1 + 1) → ℤ} {p h : ℤ} {m : CrossingModule k 1 1}
    (hm : m ∈ crossingPiece k 1 1 τ c p h) {g : MvPolynomial σ k} {e : ℤ}
    (hg : MvPolynomial.IsWeightedHomogeneous ws g e) {r : MvPolynomial (Fin N) k} {d : ℤ}
    (hr : r ∈ polyPiece k N d) :
    (h = τ 0 → lamZero j ω (m ⊗ₜ g) * rightIncl k j r ∈ soergelPiece k N j (p + c 0 + e + d)) ∧
      (h ≠ τ 0 → lamZero j ω (m ⊗ₜ g) * rightIncl k j r = 0) := by
  have hm' := Internal.mem_placedPiece.mp hm 0
  have hB := gradedMonoid_soergelPiece k j
  have hincl : ∀ {f : MvPolynomial (Fin N) k} {u : ℤ}, f ∈ polyPiece k N u →
      rightIncl k j f ∈ soergelPiece k N j u := fun {f u} hf =>
    Submodule.subset_span ⟨0, 1, f, one_mem_polyPiece k N, by rwa [sub_zero], rfl⟩
  refine ⟨fun hh => SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
    (zeroHom_mem k j (hm'.1 hh)) (hincl (omega_mem ω hω hg))) (hincl hr), fun hh => ?_⟩
  rw [lamZero_tmul, show compZero m = 0 from hm'.2 hh, map_zero, zero_mul, zero_mul]

/-! ### The Rouquier complexes of the crossing -/

theorem lact_negativeEH (f a : MvPolynomial (Fin N) k) (b : PairRing k j) :
    BimoduleComplex.lact (negativeEH k N j) f (a, b) = (f * a, leftIncl k j f * b) := by
  induction f using MvPolynomial.induction_on generalizing a b with
  | C c =>
    refine (BimoduleComplex.lact_C (negativeEH k N j) c (a, b)).trans ?_
    have hb : leftIncl k j (MvPolynomial.C c) * b = c • b := by
      rw [leftIncl_apply, ← mul_one (MvPolynomial.C c), ← MvPolynomial.smul_eq_C_mul,
        ← TensorProduct.smul_tmul', smul_mul_assoc, ← Algebra.TensorProduct.one_def, one_mul]
    rw [MvPolynomial.C_mul', hb]
    rfl
  | add p q hp hq =>
    rw [map_add]
    refine ((LinearMap.add_apply _ _ _).trans (congrArg₂ (· + ·) (hp a b) (hq a b))).trans ?_
    rw [map_add, add_mul, add_mul]
    rfl
  | mul_X p i hp =>
    refine (BimoduleComplex.lact_mul_X (negativeEH k N j) i p (a, b)).trans
      (((congrArg _ (show (negativeEH k N j).xl i (a, b) =
        (MvPolynomial.X i * a, leftIncl k j (MvPolynomial.X i) * b) from rfl)).trans
          (hp _ _)).trans ?_)
    rw [map_mul, mul_assoc, mul_assoc]
    rfl

theorem lact_positiveEH (f a : MvPolynomial (Fin N) k) (b : PairRing k j) :
    BimoduleComplex.lact (positiveEH k N j) f (b, a) = (leftIncl k j f * b, f * a) := by
  induction f using MvPolynomial.induction_on generalizing a b with
  | C c =>
    refine (BimoduleComplex.lact_C (positiveEH k N j) c (b, a)).trans ?_
    have hb : leftIncl k j (MvPolynomial.C c) * b = c • b := by
      rw [leftIncl_apply, ← mul_one (MvPolynomial.C c), ← MvPolynomial.smul_eq_C_mul,
        ← TensorProduct.smul_tmul', smul_mul_assoc, ← Algebra.TensorProduct.one_def, one_mul]
    rw [MvPolynomial.C_mul', hb]
    rfl
  | add p q hp hq =>
    rw [map_add]
    refine ((LinearMap.add_apply _ _ _).trans (congrArg₂ (· + ·) (hp a b) (hq a b))).trans ?_
    rw [map_add, add_mul, add_mul]
    rfl
  | mul_X p i hp =>
    refine (BimoduleComplex.lact_mul_X (positiveEH k N j) i p (b, a)).trans
      (((congrArg _ (show (positiveEH k N j).xl i (b, a) =
        (leftIncl k j (MvPolynomial.X i) * b, MvPolynomial.X i * a) from rfl)).trans
          (hp _ _)).trans ?_)
    rw [map_mul, mul_assoc, mul_assoc]
    rfl

section Letter

variable {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}

/-- The two terms in the other order. -/
def swapTerms : (MvPolynomial (Fin N) k × PairRing k j) ≃ₗ[k]
    (PairRing k j × MvPolynomial (Fin N) k) :=
  LinearEquiv.prodComm k _ _

variable (u : ι → (Fin 1 ⊕ Fin 1) ⊕ σ) (v : κ → (Fin 1 ⊕ Fin 1) ⊕ σ)
  (hu : ∀ x, Sum.elim (pairWeight 1 1) ws (u x) = wl x)
  (hv : ∀ y, Sum.elim (pairWeight 1 1) ws (v y) = wr y) (hsurj : Function.Surjective v)
  (hinv : ∀ s, ω (MvPolynomial.X s) ∈ invariants k N j)
  {Lf : ι → MvPolynomial (Fin N) k}
  (hLf : IsHomogeneousFamily (BimoduleComplex.twoWeight N) wl Lf)
  (hL : ∀ x, Lf x = letterVal j ω (u x))
  {Q : κ → MvPolynomial (Fin N) k}
  (hQ : IsHomogeneousFamily (BimoduleComplex.twoWeight N) wr Q)
  (hQv : ∀ y, Q y = letterVal j ω (v y))

include hsurj hinv hω hL hQv

/-- The negative crossing of colours one is `B → R`. -/
theorem htpyEquiv_unitNegative :
    GradedBimoduleComplex.HtpyEquiv
      ((((negativeCrossing k 1 1).extendScalars ws).comap u v hu hv).tensor
        ((regularGraded k (BimoduleComplex.twoWeight N)).restrictLeft Q hQ))
      ((positiveEH k N j).toGraded.restrictLeft Lf hLf) := by
  let BR := (regularGraded k (BimoduleComplex.twoWeight N)).restrictLeft Q hQ
  have hBR : ∀ (y : κ) (r : MvPolynomial (Fin N) k), BR.xl y r = Q y * r := fun y r =>
    regular_leftAct (Q y) r
  let Mx := ((negativeCrossing k 1 1).extendScalars ws).comap u v hu hv
  have hbal : ∀ (y : κ) (l : LetterModule k σ) (r : MvPolynomial (Fin N) k),
      pairBilin j ω (Mx.xr y l) r = pairBilin j ω l (BR.xl y r) := fun y l r => by
    rw [show Mx.xr y l = rightOp (v y) l from rfl, pairBilin_rightOp, hBR, hQv]
  let T : (Mx.tensor BR).carrier →ₗ[k] MvPolynomial (Fin N) k × PairRing k j :=
    tensorLift Mx BR (pairBilin j ω) hbal
  have hT : Function.Bijective T := bijective_of_model j ω (tmulₗ Mx BR)
    (fun S h t => by
      induction t using tensor_induction with
      | tmul m m' => exact h m m'
      | add x y hx hy => exact S.add_mem hx hy)
    (fun z l r => by
      obtain ⟨y, rfl⟩ := hsurj z
      exact (xr_tmul Mx BR y l r).trans
        (congrArg (tmul Mx BR l) ((hBR y r).trans (by rw [hQv]))))
    T (fun l r => rfl)
  let T' : (Mx.tensor BR).carrier →ₗ[k] PairRing k j × MvPolynomial (Fin N) k :=
    (swapTerms j).toLinearMap ∘ₗ T
  refine HtpyEquiv.ofEquiv (LinearEquiv.ofBijective T' ((swapTerms j).bijective.comp hT))
    ⟨fun x t => ?_, fun i t => ?_, fun p q t ht => ?_⟩ fun t => ?_
  · induction t using tensor_induction with
    | tmul l r =>
      have key : ∀ (l : LetterModule k σ) (r : MvPolynomial (Fin N) k),
          (lamZero j ω (leftOp (u x) l) * rightIncl k j r, lamOne j ω (leftOp (u x) l) * r) =
            (positiveEH k N j).toGraded.leftAct (Lf x)
              (lamZero j ω l * rightIncl k j r, lamOne j ω l * r) := fun l r => by
        refine Eq.symm ((BimoduleComplex.toGraded_leftAct _ _ _).trans ?_)
        refine (lact_positiveEH j _ _ _).trans ?_
        rw [lamZero_leftOp j ω hinv, lamOne_leftOp, hL, mul_assoc, mul_assoc]
      exact key l r
    | add s t hs ht => simp only [map_add, hs, ht]
  · induction t using tensor_induction with
    | tmul l r =>
      have key : ∀ (l : LetterModule k σ) (r : MvPolynomial (Fin N) k),
          (lamZero j ω l * rightIncl k j (MvPolynomial.X i * r),
              lamOne j ω l * (MvPolynomial.X i * r)) =
            (rightIncl k j (MvPolynomial.X i) * (lamZero j ω l * rightIncl k j r),
              MvPolynomial.X i * (lamOne j ω l * r)) := fun l r => by
        rw [map_mul, mul_left_comm, mul_left_comm (lamOne j ω l)]
      exact key l r
    | add s t hs ht => simp only [map_add, hs, ht]
  · refine tensor_piece_le Mx BR
      (S := ((positiveEH k N j).piece (p + 0) (q + 0)).comap T') ?_ ht
    intro p' q' l r hl hr
    rw [add_zero, add_zero]
    change r ∈ (if q - q' = 0 then polyPiece k N (p - p') else ⊥) at hr
    by_cases hq : q - q' = 0
    swap
    · rw [if_neg hq] at hr
      rw [show r = 0 from (Submodule.mem_bot k (M := MvPolynomial (Fin N) k)).mp hr,
        GradedBimoduleComplex.tmul_zero]
      exact zero_mem _
    rw [if_pos hq] at hr
    obtain rfl : q' = q := by omega
    refine extendScalars_piece_le ws (negativeCrossing k 1 1)
      (S := ((positiveEH k N j).piece p q').comap (T' ∘ₗ (tmulₗ Mx BR).flip r)) ?_ hl
    intro c m g hm hg
    have h0 := lamZero_mem j ω hω hm hg hr
    have h1 := lamOne_mem j ω hω hm hg hr
    refine ⟨?_, ?_⟩
    · show lamZero j ω (m ⊗ₜ g) * rightIncl k j (show MvPolynomial (Fin N) k from r) ∈
        (if q' = 0 then soergelPiece k N j (p + 1) else ⊥)
      split_ifs with hh
      · exact mem_of_eq (h0.1 (by simpa using hh)) (by simp; ring)
      · rw [Submodule.mem_bot]
        exact h0.2 (by simpa using hh)
    · show lamOne j ω (m ⊗ₜ g) * (show MvPolynomial (Fin N) k from r) ∈
        (if q' - 1 = 0 then polyPiece k N (p - -1) else ⊥)
      split_ifs with hh
      · exact mem_of_eq (h1.1 (by simp; omega)) (by simp; ring)
      · rw [Submodule.mem_bot]
        exact h1.2 (by simp; omega)
  · induction t using tensor_induction with
    | tmul l r =>
      have key : ∀ (l : LetterModule k σ) (r : MvPolynomial (Fin N) k),
          (lamZero j ω (TensorProduct.map (negativeD k 1 1) LinearMap.id l) * rightIncl k j r,
              lamOne j ω (TensorProduct.map (negativeD k 1 1) LinearMap.id l) * r) =
            ((0 : PairRing k j), mulMap k N j (lamZero j ω l * rightIncl k j r) +
              ((((1 : ℤ)).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin N) k)) := fun l r => by
        rw [lamZero_negativeD, lamOne_negativeD, zero_mul, smul_zero, add_zero, mulMap_mul,
          rightIncl_apply, mulMap_tmul, one_mul]
      show T' (tmul Mx BR (Mx.d l) r + tmul Mx BR (Mx.sign l) 0) =
        (positiveEH k N j).d (T' (tmul Mx BR l r))
      rw [GradedBimoduleComplex.tmul_zero, add_zero]
      exact key l r
    | add s t hs ht => erw [map_add, map_add, map_add, map_add, hs, ht]

/-- The positive crossing of colours one is `R → B`. -/
theorem htpyEquiv_unitPositive :
    GradedBimoduleComplex.HtpyEquiv
      ((((positiveCrossing k 1 1).extendScalars ws).comap u v hu hv).tensor
        ((regularGraded k (BimoduleComplex.twoWeight N)).restrictLeft Q hQ))
      ((negativeEH k N j).toGraded.restrictLeft Lf hLf) := by
  let BR := (regularGraded k (BimoduleComplex.twoWeight N)).restrictLeft Q hQ
  have hBR : ∀ (y : κ) (r : MvPolynomial (Fin N) k), BR.xl y r = Q y * r := fun y r =>
    regular_leftAct (Q y) r
  let Mx := ((positiveCrossing k 1 1).extendScalars ws).comap u v hu hv
  have hbal : ∀ (y : κ) (l : LetterModule k σ) (r : MvPolynomial (Fin N) k),
      pairBilin j ω (Mx.xr y l) r = pairBilin j ω l (BR.xl y r) := fun y l r => by
    rw [show Mx.xr y l = rightOp (v y) l from rfl, pairBilin_rightOp, hBR, hQv]
  let T : (Mx.tensor BR).carrier →ₗ[k] MvPolynomial (Fin N) k × PairRing k j :=
    tensorLift Mx BR (pairBilin j ω) hbal
  have hT : Function.Bijective T := bijective_of_model j ω (tmulₗ Mx BR)
    (fun S h t => by
      induction t using tensor_induction with
      | tmul m m' => exact h m m'
      | add x y hx hy => exact S.add_mem hx hy)
    (fun z l r => by
      obtain ⟨y, rfl⟩ := hsurj z
      exact (xr_tmul Mx BR y l r).trans
        (congrArg (tmul Mx BR l) ((hBR y r).trans (by rw [hQv]))))
    T (fun l r => rfl)
  refine HtpyEquiv.ofEquiv (LinearEquiv.ofBijective T hT)
    ⟨fun x t => ?_, fun i t => ?_, fun p q t ht => ?_⟩ fun t => ?_
  · induction t using tensor_induction with
    | tmul l r =>
      have key : ∀ (l : LetterModule k σ) (r : MvPolynomial (Fin N) k),
          (lamOne j ω (leftOp (u x) l) * r, lamZero j ω (leftOp (u x) l) * rightIncl k j r) =
            (negativeEH k N j).toGraded.leftAct (Lf x)
              (lamOne j ω l * r, lamZero j ω l * rightIncl k j r) := fun l r => by
        refine Eq.symm ((BimoduleComplex.toGraded_leftAct _ _ _).trans ?_)
        refine (lact_negativeEH j _ _ _).trans ?_
        rw [lamZero_leftOp j ω hinv, lamOne_leftOp, hL, mul_assoc, mul_assoc]
      exact key l r
    | add s t hs ht => simp only [map_add, hs, ht]
  · induction t using tensor_induction with
    | tmul l r =>
      have key : ∀ (l : LetterModule k σ) (r : MvPolynomial (Fin N) k),
          (lamOne j ω l * (MvPolynomial.X i * r),
              lamZero j ω l * rightIncl k j (MvPolynomial.X i * r)) =
            (MvPolynomial.X i * (lamOne j ω l * r),
              rightIncl k j (MvPolynomial.X i) * (lamZero j ω l * rightIncl k j r)) := fun l r => by
        rw [map_mul, mul_left_comm, mul_left_comm (lamZero j ω l)]
      exact key l r
    | add s t hs ht => simp only [map_add, hs, ht]
  · refine tensor_piece_le Mx BR
      (S := ((negativeEH k N j).piece (p + 0) (q + 0)).comap T) ?_ ht
    intro p' q' l r hl hr
    rw [add_zero, add_zero]
    change r ∈ (if q - q' = 0 then polyPiece k N (p - p') else ⊥) at hr
    by_cases hq : q - q' = 0
    swap
    · rw [if_neg hq] at hr
      rw [show r = 0 from (Submodule.mem_bot k (M := MvPolynomial (Fin N) k)).mp hr,
        GradedBimoduleComplex.tmul_zero]
      exact zero_mem _
    rw [if_pos hq] at hr
    obtain rfl : q' = q := by omega
    refine extendScalars_piece_le ws (positiveCrossing k 1 1)
      (S := ((negativeEH k N j).piece p q').comap (T ∘ₗ (tmulₗ Mx BR).flip r)) ?_ hl
    intro c m g hm hg
    have h0 := lamZero_mem j ω hω hm hg hr
    have h1 := lamOne_mem j ω hω hm hg hr
    refine ⟨?_, ?_⟩
    · show lamOne j ω (m ⊗ₜ g) * (show MvPolynomial (Fin N) k from r) ∈
        (if q' - -1 = 0 then polyPiece k N (p - 1) else ⊥)
      split_ifs with hh
      · exact mem_of_eq (h1.1 (by simp; omega)) (by simp; ring)
      · rw [Submodule.mem_bot]
        exact h1.2 (by simp; omega)
    · show lamZero j ω (m ⊗ₜ g) * rightIncl k j (show MvPolynomial (Fin N) k from r) ∈
        (if q' = 0 then soergelPiece k N j (p + 1) else ⊥)
      split_ifs with hh
      · exact mem_of_eq (h0.1 (by simpa using hh)) (by simp; ring)
      · rw [Submodule.mem_bot]
        exact h0.2 (by simpa using hh)
  · induction t using tensor_induction with
    | tmul l r =>
      have key : ∀ (l : LetterModule k σ) (r : MvPolynomial (Fin N) k),
          (lamOne j ω (TensorProduct.map (positiveD k 1 1) LinearMap.id l) * r,
              lamZero j ω (TensorProduct.map (positiveD k 1 1) LinearMap.id l) * rightIncl k j r) =
            (((((-1 : ℤ)).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin N) k),
              unitMap k N j (lamOne j ω l * r) + (0 : PairRing k j)) := fun l r => by
        rw [lamOne_positiveD, lamZero_positiveD, zero_mul, smul_zero, add_zero,
          unitMap_mul_rightIncl]
      show T (tmul Mx BR (Mx.d l) r + tmul Mx BR (Mx.sign l) 0) =
        (negativeEH k N j).d (T (tmul Mx BR l r))
      rw [GradedBimoduleComplex.tmul_zero, add_zero]
      exact key l r
    | add s t hs ht => erw [map_add, map_add, map_add, map_add, hs, ht]

omit hu hv hLf hsurj hL hQv in
/-- **A crossing of colours one is the crossing of two strands.** -/
theorem htpyEquiv_unitLetter (e : Bool) {a b : ℕ} (ha : a = 1) (hb : b = 1)
    (u : ι → (Fin a ⊕ Fin b) ⊕ σ) (v : κ → (Fin b ⊕ Fin a) ⊕ σ)
    (hu : ∀ x, Sum.elim (pairWeight a b) ws (u x) = wl x)
    (hv : ∀ y, Sum.elim (pairWeight b a) ws (v y) = wr y) (hsurj : Function.Surjective v)
    (hL : ∀ x, Lf x = letterVal j ω (u x)) (hLf : IsHomogeneousFamily
      (BimoduleComplex.twoWeight N) wl Lf)
    (hQv : ∀ y, Q y = letterVal j ω (v y)) :
    GradedBimoduleComplex.HtpyEquiv
      ((((if e then positiveCrossing k a b else negativeCrossing k a b).extendScalars ws).comap
        u v hu hv).tensor ((regularGraded k (BimoduleComplex.twoWeight N)).restrictLeft Q hQ))
      ((if e then negativeEH k N j else positiveEH k N j).toGraded.restrictLeft Lf hLf) := by
  subst ha hb
  cases e
  · exact htpyEquiv_unitNegative j ω hω u v hu hv hsurj hinv hLf hL hQ hQv
  · exact htpyEquiv_unitPositive j ω hω u v hu hv hsurj hinv hLf hL hQ hQv

end Letter

end Soergel.Singular.Unit
