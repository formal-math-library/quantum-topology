import Canon.BraidRep.Basic
import Canon.Lemmas.Links3.Proofs.QuantumSl2.WeightModuleRMatrix
import Canon.Lemmas.QuantumGroup.Uqsl2Relations
import Canon.Lemmas.QuantumSl2.TiltingWeylRange
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Fusion
import Canon.Published3.QuantumSl2.Irreducible
import Canon.Published3.QuantumSl2.TensorProduct
import Canon.Published3.QuantumSl2.WeightPower

/-!
# Constructions with weight modules in the bracket variable

The translation `Published3.Links.bracketModule` writes an official weight module of quantum `sl₂`
at `q = s²` in the generators `E K⁻¹` and `K F`, in which the proofs work with their modules
`Canon.QHolonomicity.WeightModule`. This file follows the constructions with weight modules through
the translation.

## Main results

* `tensor_bracketModule`: tensor products.
* `isHom_bracketModule_iff`: homomorphisms.
* `weightPow_bracketModule`: powers of the Cartan element.
* `circleTrace_bracketModule`: the value of a coloured unknot.
* `isomorphic_irreducible`: the irreducible modules.
* `exists_basis_fundamental`: the fundamental module is the standard representation.
* `isomorphic_tensorPower`: the tensor powers of the fundamental module.
* `isomorphic_dual`: the dual module, with `mirrorModule_tensorProduct`: the translation for the
  inverted variable.
-/

namespace Published3.Links.WeightModules

open _root_.QuantumSl2 Canon.QHolonomicity
open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q s : kˣ}

/-- **Tensor products agree.** -/
theorem tensor_bracketModule (X Y : WeightModuleB (s ^ 2)) :
    (bracketModule X).tensor s (bracketModule Y) =
      bracketModule (Published3.QuantumSl2.tensorProduct X Y) :=
  (bracketModule_tensorObj X Y).symm

/-- **Powers of the Cartan element agree**: the operator `A ^ (n H)` of the proofs is the official
operator `u ^ H` for `u = A ^ n`. -/
theorem weightPow_bracketModule (X : WeightModuleB q) (A : kˣ) (n : ℤ) :
    (bracketModule X).weightPow A n = Published3.QuantumSl2.weightPower X (A ^ n) := by
  simp only [WeightModule.weightPow, Published3.QuantumSl2.weightPower, zpow_mul]
  rfl

/-- **The values of a coloured unknot agree.** -/
theorem circleTrace_bracketModule (X : WeightModuleB (s ^ 2)) :
    (bracketModule X).circleTrace s = Published3.QuantumSl2.unknotBracket X := by
  rw [Published3.QuantumSl2.unknotBracket, Published3.QuantumSl2.weightPower, Matrix.trace_diagonal]
  rfl

/-- A matrix that preserves weights commutes with the operators that are functions of the
weight. -/
theorem mul_diagonal_wt {X Y : WeightModuleB q} {g : Matrix Y.ι X.ι k}
    (h : ∀ i j, g i j ≠ 0 → Y.wt i = X.wt j) (φ : ℤ → k) :
    g * Matrix.diagonal (fun i => φ (X.wt i)) = Matrix.diagonal (fun i => φ (Y.wt i)) * g := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : g i j = 0
  · rw [hij, zero_mul, mul_zero]
  · rw [h i j hij, mul_comm]

/-- **Homomorphisms agree.** -/
theorem isHom_bracketModule_iff (X Y : WeightModuleB q) (g : Matrix Y.ι X.ι k) :
    WeightModule.IsHom (bracketModule X) (bracketModule Y) g ↔
      Published3.QuantumSl2.IsHom X Y g := by
  have key (h : ∀ i j, g i j ≠ 0 → Y.wt i = X.wt j) :
      (g * (X.E * X.Kinv) = Y.E * Y.Kinv * g ↔ g * X.E = Y.E * g) ∧
        (g * (X.K * X.F) = Y.K * Y.F * g ↔ g * X.F = Y.F * g) := by
    have hK : g * X.K = Y.K * g := mul_diagonal_wt h fun n => ((q ^ n : kˣ) : k)
    have hKinv : g * X.Kinv = Y.Kinv * g := mul_diagonal_wt h fun n => ((q ^ (-n) : kˣ) : k)
    constructor
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc Y.E, ← hKinv, ← Matrix.mul_assoc]
      refine ⟨fun e => ?_, fun e => by rw [e]⟩
      have e' := congrArg (· * X.K) e
      simpa only [Matrix.mul_assoc, X.Kinv_mul_K, Matrix.mul_one] using e'
    · rw [← Matrix.mul_assoc, hK, Matrix.mul_assoc, Matrix.mul_assoc]
      refine ⟨fun e => ?_, fun e => by rw [e]⟩
      have e' := congrArg (Y.Kinv * ·) e
      simpa only [← Matrix.mul_assoc, Y.Kinv_mul_K, Matrix.one_mul] using e'
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨(key h).1.1 h1, (key h).2.1 h2, h⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨h, (key h).1.2 h1, (key h).2.2 h2⟩

/-- Two modules on the same weight basis are isomorphic if rescaling the basis vectors carries the
operators of the one to those of the other. -/
theorem isomorphic_of_rescale {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : WeightModule k ι}
    (c : ι → kˣ) (hw : M.wt = N.wt)
    (hr : ∀ i j, (c i : k) * M.raise i j = N.raise i j * c j)
    (hl : ∀ i j, (c i : k) * M.lower i j = N.lower i j * c j) : M.Isomorphic N := by
  refine ⟨Matrix.diagonal fun i => (c i : k), Matrix.diagonal fun i => ((c i)⁻¹ : kˣ),
    ⟨fun i j h => ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← hw, show i = j from by_contra fun hij => h (Matrix.diagonal_apply_ne _ hij)]
  · ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hr]
  · ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hl]
  · simp
  · simp

/-- **Irreducible modules agree**: the module of dimension `n + 1` of the proofs is isomorphic to the
official irreducible module of highest weight `n` if `[1], …, [n]` do not vanish. -/
theorem isomorphic_irreducible (s : kˣ) (n : ℕ)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → QuantumGroup.qInt (s ^ 2) (i : ℤ) ≠ 0) :
    (WeightModule.irreducible s (n + 1)).Isomorphic
      (bracketModule (Published3.QuantumSl2.irreducibleModule (s ^ 2) n)) := by
  have hn (m : ℕ) : Canon.qNat (s ^ 2) m = QuantumGroup.qInt (s ^ 2) (m : ℤ) :=
    (QuantumGroup.qInt_natCast _ m).symm
  have hf (i : Fin (n + 1)) : QuantumGroup.qFactorial (s ^ 2) (i : ℕ) ≠ 0 :=
    qFactorial_ne_zero_of_qInt_ne_zero _ h (Nat.le_of_lt_succ i.2)
  refine isomorphic_of_rescale (fun i => (s ^ 2) ^ ((n : ℤ) * (i : ℕ) - (i : ℕ) * ((i : ℕ) + 1)) *
    Units.mk0 (QuantumGroup.qFactorial (s ^ 2) (i : ℕ)) (hf i)) ?_ ?_ ?_
  · funext i
    change ((n + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℕ) = (n : ℤ) - 2 * (i : ℕ)
    push_cast
    ring
  · intro i j
    have h : (bracketModule (weylModule (s ^ 2) n)).raise i j =
        (weylModule (s ^ 2) n).E i j * (((s ^ 2) ^ (-(weylModule (s ^ 2) n).wt j) : kˣ) : k) :=
      Matrix.mul_diagonal _ _ _ _
    rw [h]
    simp only [WeightModule.irreducible, weylModule, Matrix.of_apply, hn, Units.val_mul,
      Units.val_mk0]
    by_cases hij : (i : ℕ) + 1 = j
    · rw [if_pos hij, if_pos hij.symm, ← hij, Nat.cast_sub (by omega), QuantumGroup.qFactorial_succ,
        show ((n + 1 : ℕ) : ℤ) - ((i : ℕ) + 1 : ℕ) = n - (i : ℕ) by push_cast; ring,
        show (n : ℤ) * (i : ℕ) - (i : ℕ) * ((i : ℕ) + 1) = -((n : ℤ) - 2 * ((i : ℕ) + 1 : ℕ)) +
          (n * ((i : ℕ) + 1 : ℕ) - ((i : ℕ) + 1 : ℕ) * (((i : ℕ) + 1 : ℕ) + 1)) by push_cast; ring,
        zpow_add, Units.val_mul]
      push_cast
      ring
    · rw [if_neg hij, if_neg (Ne.symm hij), mul_zero, zero_mul, zero_mul]
  · intro i j
    have h : (bracketModule (weylModule (s ^ 2) n)).lower i j =
        (((s ^ 2) ^ (weylModule (s ^ 2) n).wt i : kˣ) : k) * (weylModule (s ^ 2) n).F i j :=
      Matrix.diagonal_mul _ _ _ _
    rw [h]
    simp only [WeightModule.irreducible, weylModule, Matrix.of_apply, Units.val_mul, Units.val_mk0]
    by_cases hij : (i : ℕ) = j + 1
    · rw [if_pos hij, if_pos hij, hij, QuantumGroup.qFactorial_succ,
        show (n : ℤ) * ((j : ℕ) + 1 : ℕ) - ((j : ℕ) + 1 : ℕ) * (((j : ℕ) + 1 : ℕ) + 1) =
          n - 2 * ((j : ℕ) + 1 : ℕ) + (n * (j : ℕ) - (j : ℕ) * ((j : ℕ) + 1)) by push_cast; ring,
        zpow_add, Units.val_mul]
      push_cast
      ring
    · rw [if_neg hij, if_neg hij, mul_zero, mul_zero, zero_mul]

/-- **The fundamental module is the standard representation**: in the basis `v₀`, `q⁻¹ v₁` the
elements `E K⁻¹`, `K F` and `K` of `U_q(sl₂)` act on `k²` by the matrices of the fundamental
module. -/
theorem exists_basis_fundamental (q : kˣ) : ∃ b : Module.Basis Bool k (Fin 2 → k),
    QuantumGroup.Uqsl2.standardRep q (QuantumGroup.UqAt.gen _ 1 q (.E ()) *
        QuantumGroup.UqAt.gen _ 1 q (.Kinv ())) =
      Matrix.toLin b b WeightModule.fundamental.raise ∧
    QuantumGroup.Uqsl2.standardRep q (QuantumGroup.UqAt.gen _ 1 q (.K ()) *
        QuantumGroup.UqAt.gen _ 1 q (.F ())) =
      Matrix.toLin b b WeightModule.fundamental.lower ∧
    QuantumGroup.Uqsl2.standardRep q (QuantumGroup.UqAt.gen _ 1 q (.K ())) =
      Matrix.toLin b b (WeightModule.fundamental.weightPow q 1) := by
  let e : Fin 2 ≃ Bool := ⟨![true, false], fun i => if i then 0 else 1, by decide, by decide⟩
  let b : Module.Basis Bool k (Fin 2 → k) :=
    ((Pi.basisFun k (Fin 2)).reindex e).unitsSMul fun i => if i then 1 else q⁻¹
  have ht : b true = ![1, 0] := by
    ext i
    fin_cases i <;> simp [b, e, Module.Basis.unitsSMul_apply]
  have hf : b false = ![0, ((q⁻¹ : kˣ) : k)] := by
    ext i
    fin_cases i <;> simp [b, e, Module.Basis.unitsSMul_apply, Units.smul_def]
  refine ⟨b, ?_, ?_, ?_⟩ <;> refine b.ext fun i => ?_ <;>
    rw [Matrix.toLin_self, Fintype.sum_bool, ht, hf] <;>
    simp only [map_mul, Module.End.mul_apply, QuantumGroup.Uqsl2.standardRep_gen,
      Matrix.toLin'_apply, WeightModule.fundamental, WeightModule.weightPow] <;>
    cases i <;> simp only [ht, hf] <;> ext j <;> fin_cases j <;>
    simp [QuantumGroup.Uqsl2.standardMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Tensoring on the right respects isomorphisms. -/
theorem tensor_right {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (A : kˣ) {M : WeightModule k ι} {N : WeightModule k κ}
    (h : M.Isomorphic N) (L : WeightModule k μ) : (M.tensor A L).Isomorphic (N.tensor A L) := by
  obtain ⟨g, f, hg, hgf, hfg⟩ := h
  have hw : g * M.weightPow A (-2) = N.weightPow A (-2) * g := by
    ext i j
    rw [WeightModule.weightPow, WeightModule.weightPow, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : g i j = 0
    · simp [h]
    · rw [hg.1 i j h, mul_comm]
  refine ⟨g ⊗ₖ (1 : Matrix μ μ k), f ⊗ₖ (1 : Matrix μ μ k), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    rw [Matrix.kroneckerMap_apply] at h
    obtain rfl : a = b := by_contra fun hab => right_ne_zero_of_mul h (Matrix.one_apply_ne hab)
    simp [WeightModule.tensor, hg.1 i j (left_ne_zero_of_mul h)]
  · simp [WeightModule.tensor, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      hg.2.1, hw]
  · simp [WeightModule.tensor, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, hg.2.2]
  · rw [← Matrix.mul_kronecker_mul, hgf, Matrix.one_mul, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, hfg, Matrix.one_mul, Matrix.one_kronecker_one]

/-- The fundamental module is the irreducible module of dimension two. -/
theorem isomorphic_fundamental (s : kˣ) : WeightModule.fundamental.Isomorphic
    (bracketModule (Published3.QuantumSl2.irreducibleModule (s ^ 2) 1)) := by
  let e : Bool ≃ Fin 2 := ⟨fun i => if i then 0 else 1, ![true, false], by decide, by decide⟩
  have h : (WeightModule.fundamental (K := k)).reindex e = WeightModule.irreducible s 2 := by
    refine WeightModule.ext ?_ ?_ ?_
    · funext i
      fin_cases i <;> rfl
    · ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · change (1 : k) = Canon.qNat (s ^ 2) 1 * Canon.qNat (s ^ 2) 1
        rw [Canon.qNat_one, mul_one]
      · rfl
      · rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
  exact (h ▸ WeightModule.isomorphic_reindex e _).trans (isomorphic_irreducible s 1
    (qInt_ne_zero_of_le_one _ le_rfl))

/-- **Tensor powers agree**: the tensor power of the fundamental module of the proofs is isomorphic
to the tensor power of the official fundamental module in the monoidal category of weight
modules. -/
theorem isomorphic_tensorPower (s : kˣ) : ∀ m : ℕ, (WeightModule.tensorPower s m).Isomorphic
    (bracketModule (BraidRep.tensorPow (Published3.QuantumSl2.irreducibleModule (s ^ 2) 1) m))
  | 0 => by
    let e : (Fin 0 → Bool) ≃ Unit := Equiv.ofUnique _ _
    have h : (WeightModule.tensorPower s 0).reindex e = bracketModule (BraidRep.tensorPow
        (Published3.QuantumSl2.irreducibleModule (s ^ 2) 1) 0) := by
      refine WeightModule.ext rfl ?_ ?_
      · exact (Matrix.zero_mul _).symm
      · exact (Matrix.mul_zero _).symm
    exact h ▸ WeightModule.isomorphic_reindex e _
  | m + 1 => by
    have h : (WeightModule.tensorPower s (m + 1)).Isomorphic
        (WeightModule.fundamental.tensor s (WeightModule.tensorPower s m)) := by
      have h := WeightModule.isomorphic_reindex (WeightModule.consWord m).symm
        (WeightModule.tensorPower s (m + 1))
      have h' : (WeightModule.tensorPower s (m + 1)).reindex (WeightModule.consWord m).symm =
          WeightModule.fundamental.tensor s (WeightModule.tensorPower s m) := by
        refine WeightModule.ext ?_ ?_ ?_
        · funext i
          simp [WeightModule.tensorPower, WeightModule.reindex]
        · ext i j
          simp [WeightModule.tensorPower, WeightModule.reindex]
        · ext i j
          simp [WeightModule.tensorPower, WeightModule.reindex]
      exact h' ▸ h
    have h1 := tensor_right s (isomorphic_fundamental s) (bracketModule (BraidRep.tensorPow
      (Published3.QuantumSl2.irreducibleModule (s ^ 2) 1) m))
    rw [tensor_bracketModule] at h1
    exact (h.trans (WeightModule.Isomorphic.tensor_left s (isomorphic_tensorPower s m) _)).trans h1

/-- An official weight module in the generators `E` and `F` themselves. This is the translation for
the inverted variable `s⁻¹`, see `mirrorModule_tensorProduct`. -/
def mirrorModule (X : WeightModuleB q) : WeightModule k X.ι where
  wt := X.wt
  raise := X.E
  lower := X.F
  wt_raise := X.E_wt
  wt_lower := X.F_wt

/-- In the generators `E` and `F` the official tensor product of `X` and `Y` is the tensor product
of the proofs of `Y` and `X` for the inverted variable. -/
theorem mirrorModule_tensorProduct (X Y : WeightModuleB (s ^ 2)) :
    mirrorModule (Published3.QuantumSl2.tensorProduct X Y) =
      ((mirrorModule Y).tensor s⁻¹ (mirrorModule X)).reindex (Equiv.prodComm Y.ι X.ι) := by
  have hK : (mirrorModule Y).weightPow s⁻¹ (-2) = Y.K :=
    congrArg Matrix.diagonal (funext fun i => congrArg _ (by
      change s⁻¹ ^ (-2 * Y.wt i) = (s ^ 2) ^ Y.wt i
      rw [inv_zpow', neg_mul, neg_neg, zpow_mul, zpow_ofNat]))
  have hKinv : (mirrorModule X).weightPow s⁻¹ 2 = X.Kinv :=
    congrArg Matrix.diagonal (funext fun i => congrArg _ (by
      change s⁻¹ ^ (2 * X.wt i) = (s ^ 2) ^ (-X.wt i)
      rw [inv_zpow', neg_mul_eq_mul_neg, zpow_mul, zpow_ofNat]))
  refine WeightModule.ext ?_ ?_ ?_
  · funext i
    exact add_comm _ _
  · ext ⟨i, a⟩ ⟨j, b⟩
    change X.E i j * Y.K a b + (1 : Matrix X.ι X.ι k) i j * Y.E a b =
      Y.E a b * (1 : Matrix X.ι X.ι k) i j + (mirrorModule Y).weightPow s⁻¹ (-2) a b * X.E i j
    rw [hK]
    ring
  · ext ⟨i, a⟩ ⟨j, b⟩
    change X.F i j * (1 : Matrix Y.ι Y.ι k) a b + X.Kinv i j * Y.F a b =
      Y.F a b * (mirrorModule X).weightPow s⁻¹ 2 i j + (1 : Matrix Y.ι Y.ι k) a b * X.F i j
    rw [hKinv]
    ring

/-- **Duals agree**: the dual module of the proofs, which has the variable `s⁻¹`, is isomorphic to
the official dual module in the translation for this variable. -/
theorem isomorphic_dual (X : WeightModuleB q) :
    (bracketModule X).dual.Isomorphic (mirrorModule (Published3.QuantumSl2.dual X)) := by
  have hc (i j : X.ι) (h : X.wt i = X.wt j + 2) :
      (((-1) ^ (X.wt i / 2) : kˣ) : k) = -(((-1) ^ (X.wt j / 2) : kˣ) : k) := by
    rw [h, Int.add_ediv_of_dvd_right (dvd_refl 2), Int.ediv_self (by norm_num), zpow_add_one]
    simp
  refine isomorphic_of_rescale (fun i => (-1) ^ (X.wt i / 2)) rfl (fun i j => ?_) fun i j => ?_
  · change _ * (bracketModule X).raise j i = -(bracketModule X).raise j i * _
    by_cases h : (bracketModule X).raise j i = 0
    · rw [h, neg_zero, mul_zero, zero_mul]
    · rw [hc j i ((bracketModule X).wt_raise j i h), neg_mul_neg, mul_comm]
  · change _ * (bracketModule X).lower j i = -(bracketModule X).lower j i * _
    by_cases h : (bracketModule X).lower j i = 0
    · rw [h, neg_zero, mul_zero, zero_mul]
    · have hw : X.wt i = X.wt j + 2 := by
        have := (bracketModule X).wt_lower j i h
        change X.wt j = X.wt i - 2 at this
        omega
      rw [hc i j hw, neg_mul, neg_mul, mul_comm]

end Published3.Links.WeightModules
