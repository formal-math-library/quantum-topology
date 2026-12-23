import Canon.QuantumGroup.OqSL
import Canon.Lemmas.QuantumMatrix.Basic
import Canon.Lemmas.QuantumMatrix.Det
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The quantum matrix bialgebra `O_q(M_n)`

For a commutative ring `R`, a unit `q` of `R` and `n : ℕ`, the algebra `QuantumGroup.OqM R q n`
is the quotient of the free `R`-algebra on symbols `x i j` (`i j : Fin n`) by the four families of
relations of a quantum matrix (`QuantumGroup.IsQMatrix`); the quantum determinant is not set
to `1`. It is a bialgebra with `Δ (x i j) = ∑ k, x i k ⊗ₜ x k j` and `ε (x i j) = δ i j`, and
`O_q(SL_n)` is a quotient of it.

## Main definitions and results

* `QuantumGroup.OqM R q n`, its generators `OqM.x i j`, the universal property `OqM.lift` for
  quantum matrices, `OqM.hom_ext`.
* `OqM.instBialgebra`, with `OqM.comul_x` and `OqM.counit_x`.
* `OqM.det`: the quantum determinant of the matrix of generators; it is group-like.
* `OqM.toOqSL`: the bialgebra map onto `O_q(SL_n)`; `OqM.toOqSL_det`.
* `OqM.mono I J`: the monomial `x (I 0) (J 0) * ⋯ * x (I (m-1)) (J (m-1))` of two words of
  length `m`, with `OqM.comul_mono`, `OqM.counit_mono`: the monomials of a given length are the
  matrix coefficients of a comodule, the `m`-th tensor power of the vector comodule.
-/

universe u v w

open scoped TensorProduct

namespace QuantumGroup

variable {R : Type u} [CommRing R] {n : ℕ}

section Matrix

variable {B : Type v} [Ring B] [Algebra R B]

/-- The relations of the quantum matrix algebra, read for an `n × n` matrix `X` with entries in an
`R`-algebra: `MRel q X a b` holds when `a = b` is one of the four families of relations of
`QuantumGroup.IsQMatrix` (rows `i < j`, columns `k < l`). -/
def MRel (q : Rˣ) (X : Fin n → Fin n → B) (a b : B) : Prop :=
  (∃ i k l, k < l ∧ a = X i l * X i k ∧ b = (q : R) • (X i k * X i l)) ∨
  (∃ i j k, i < j ∧ a = X j k * X i k ∧ b = (q : R) • (X i k * X j k)) ∨
  (∃ i j k l, i < j ∧ k < l ∧ a = X i l * X j k ∧ b = X j k * X i l) ∨
  (∃ i j k l, i < j ∧ k < l ∧
    a = X i k * X j l ∧ b = X j l * X i k + ((↑q⁻¹ : R) - q) • (X i l * X j k))

/-- An algebra homomorphism carries each relation for `X` to the same relation for the image
of `X`. -/
theorem MRel.map {C : Type w} [Ring C] [Algebra R C] (f : B →ₐ[R] C) {q : Rˣ}
    {X : Fin n → Fin n → B} {a b : B} (h : MRel q X a b) :
    MRel q (fun i j => f (X i j)) (f a) (f b) := by
  rcases h with ⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
    ⟨i, j, k, l, h, h', rfl, rfl⟩
  · exact Or.inl ⟨i, k, l, h, by simp, by simp⟩
  · exact Or.inr (Or.inl ⟨i, j, k, h, by simp, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, k, l, h, h', by simp, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, j, k, l, h, h', by simp, by simp⟩))

/-- The relations `MRel q X` hold exactly when `X` is a quantum matrix. -/
theorem mrel_iff {q : Rˣ} {X : Fin n → Fin n → B} :
    (∀ ⦃a b : B⦄, MRel q X a b → a = b) ↔ IsQMatrix q X := by
  constructor
  · intro h
    exact ⟨fun i k l hkl => h (Or.inl ⟨i, k, l, hkl, rfl, rfl⟩),
      fun i j k hij => h (Or.inr (Or.inl ⟨i, j, k, hij, rfl, rfl⟩)),
      fun i j k l hij hkl => h (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, hij, hkl, rfl, rfl⟩))),
      fun i j k l hij hkl => h (Or.inr (Or.inr (Or.inr ⟨i, j, k, l, hij, hkl, rfl, rfl⟩)))⟩
  · rintro h a b (⟨i, k, l, hkl, rfl, rfl⟩ | ⟨i, j, k, hij, rfl, rfl⟩ |
      ⟨i, j, k, l, hij, hkl, rfl, rfl⟩ | ⟨i, j, k, l, hij, hkl, rfl, rfl⟩)
    · exact h.row i hkl
    · exact h.col hij k
    · exact h.anti hij hkl
    · exact h.diag hij hkl

end Matrix

/-- The quantum matrix algebra `O_q(M_n)`: the quotient of the free `R`-algebra on the symbols
`(i, j)`, `i j : Fin n`, by the relations `MRel q` read for the matrix of these symbols. -/
def OqM (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) : Type u :=
  RingQuot (MRel q fun i j : Fin n => FreeAlgebra.ι R (i, j))

namespace OqM

variable {q : Rˣ}

instance instRing : Ring (OqM R q n) :=
  inferInstanceAs (Ring (RingQuot (MRel q fun i j : Fin n => FreeAlgebra.ι R (i, j))))

instance instAlgebra : Algebra R (OqM R q n) :=
  inferInstanceAs (Algebra R (RingQuot (MRel q fun i j : Fin n => FreeAlgebra.ι R (i, j))))

/-- The quotient map from the free algebra on the symbols `(i, j)`. -/
def mk : FreeAlgebra R (Fin n × Fin n) →ₐ[R] OqM R q n :=
  RingQuot.mkAlgHom R _

/-- The generator `x i j` of `O_q(M_n)`: the entry in row `i` and column `j` of the matrix of
generators. -/
def x (i j : Fin n) : OqM R q n :=
  mk (FreeAlgebra.ι R (i, j))

theorem mk_surjective : Function.Surjective (mk : FreeAlgebra R (Fin n × Fin n) → OqM R q n) :=
  RingQuot.mkAlgHom_surjective R _

theorem mk_rel {a b : FreeAlgebra R (Fin n × Fin n)}
    (h : MRel q (fun i j : Fin n => FreeAlgebra.ι R (i, j)) a b) :
    (mk a : OqM R q n) = mk b :=
  RingQuot.mkAlgHom_rel R h

/-- The generators of `O_q(M_n)` form a quantum matrix. -/
theorem isQMatrix_x : IsQMatrix q (x : Fin n → Fin n → OqM R q n) := by
  refine mrel_iff.1 ?_
  rintro a b (⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
    ⟨i, j, k, l, h, h', rfl, rfl⟩)
  · simpa [x] using mk_rel (q := q) (Or.inl ⟨i, k, l, h, rfl, rfl⟩)
  · simpa [x] using mk_rel (q := q) (Or.inr (Or.inl ⟨i, j, k, h, rfl, rfl⟩))
  · simpa [x] using mk_rel (q := q) (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, h, h', rfl, rfl⟩)))
  · simpa [x] using mk_rel (q := q) (Or.inr (Or.inr (Or.inr ⟨i, j, k, l, h, h', rfl, rfl⟩)))

section Lift

variable {B : Type v} [Ring B] [Algebra R B]

theorem lift_aux {X : Fin n → Fin n → B} (hX : IsQMatrix q X)
    ⦃a b : FreeAlgebra R (Fin n × Fin n)⦄
    (h : MRel q (fun i j : Fin n => FreeAlgebra.ι R (i, j)) a b) :
    FreeAlgebra.lift R (fun p : Fin n × Fin n => X p.1 p.2) a =
      FreeAlgebra.lift R (fun p : Fin n × Fin n => X p.1 p.2) b :=
  mrel_iff.2 hX (by simpa using MRel.map (FreeAlgebra.lift R fun p : Fin n × Fin n => X p.1 p.2) h)

/-- The universal property of `O_q(M_n)`: a quantum matrix `X` with entries in an `R`-algebra `B`
gives the algebra homomorphism `O_q(M_n) → B` that sends the generator `x i j` to `X i j`. -/
def lift (X : Fin n → Fin n → B) (hX : IsQMatrix q X) : OqM R q n →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun p : Fin n × Fin n => X p.1 p.2, lift_aux hX⟩

@[simp]
theorem lift_x (X : Fin n → Fin n → B) (hX : IsQMatrix q X) (i j : Fin n) :
    lift X hX (x i j) = X i j := by
  have h := RingQuot.liftAlgHom_mkAlgHom_apply R
    (FreeAlgebra.lift R fun p : Fin n × Fin n => X p.1 p.2) (lift_aux hX) (FreeAlgebra.ι R (i, j))
  rw [FreeAlgebra.lift_ι_apply] at h
  exact h

/-- Two algebra homomorphisms out of `O_q(M_n)` that agree on the generators are equal. -/
@[ext]
theorem hom_ext {f g : OqM R q n →ₐ[R] B} (h : ∀ i j, f (x i j) = g (x i j)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext p
  exact h p.1 p.2

end Lift

/-- The generators `x i j` generate `O_q(M_n)` as an algebra. -/
theorem adjoin_range_x :
    Algebra.adjoin R (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : OqM R q n)) = ⊤ := by
  have h : (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : OqM R q n)) =
      (mk : FreeAlgebra R (Fin n × Fin n) →ₐ[R] OqM R q n) ''
        Set.range (FreeAlgebra.ι R) := by
    rw [← Set.range_comp]
    rfl
  rw [h, Algebra.adjoin_image, FreeAlgebra.adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
  exact mk_surjective

/-- Induction on `O_q(M_n)`: a property that holds for the scalars and the generators and is
preserved by sums and products holds for every element. -/
theorem induction_on {p : OqM R q n → Prop} (a : OqM R q n)
    (algebraMap : ∀ r : R, p (algebraMap R (OqM R q n) r)) (x : ∀ i j, p (x i j))
    (add : ∀ a b, p a → p b → p (a + b)) (mul : ∀ a b, p a → p b → p (a * b)) : p a := by
  have h : a ∈ Algebra.adjoin R
      (Set.range fun p : Fin n × Fin n => (OqM.x p.1 p.2 : OqM R q n)) := by
    rw [adjoin_range_x]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    exact x p.1 p.2
  | algebraMap r => exact algebraMap r
  | add a b _ _ ha hb => exact add a b ha hb
  | mul a b _ _ ha hb => exact mul a b ha hb

/-! ### The bialgebra structure -/

/-- The comultiplication: the algebra homomorphism `Δ` into the tensor square with
`Δ (x i j) = ∑ k, x i k ⊗ₜ x k j`. -/
def comul : OqM R q n →ₐ[R] OqM R q n ⊗[R] OqM R q n :=
  lift (fun i j => ∑ k, x i k ⊗ₜ[R] x k j) (isQMatrix_x.tmul isQMatrix_x)

theorem comul_x (i j : Fin n) : comul (x i j : OqM R q n) = ∑ k, x i k ⊗ₜ[R] x k j :=
  lift_x _ _ i j

/-- The counit: the algebra homomorphism `ε` to the ground ring with `ε (x i j) = 1` if `i = j`
and `0` otherwise. -/
def counit : OqM R q n →ₐ[R] R :=
  lift (fun i j => if i = j then 1 else 0)
    (isQMatrix_diagonal q (fun _ => (1 : R)) fun _ _ => rfl)

theorem counit_x (i j : Fin n) : counit (x i j : OqM R q n) = if i = j then 1 else 0 :=
  lift_x _ _ i j

theorem comul_coassoc :
    (Algebra.TensorProduct.assoc R R R (OqM R q n) (OqM R q n) (OqM R q n)).toAlgHom.comp
        ((Algebra.TensorProduct.map comul (AlgHom.id R (OqM R q n))).comp comul) =
      (Algebra.TensorProduct.map (AlgHom.id R (OqM R q n)) comul).comp comul := by
  apply hom_ext
  intro i j
  simp only [AlgHom.comp_apply, comul_x, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact Finset.sum_comm

theorem counit_rTensor :
    (Algebra.TensorProduct.map counit (AlgHom.id R (OqM R q n))).comp comul =
      (Algebra.TensorProduct.lid R (OqM R q n)).symm := by
  apply hom_ext
  intro i j
  simp [comul_x, counit_x, TensorProduct.ite_tmul]

theorem counit_lTensor :
    (Algebra.TensorProduct.map (AlgHom.id R (OqM R q n)) counit).comp comul =
      (Algebra.TensorProduct.rid R R (OqM R q n)).symm := by
  apply hom_ext
  intro i j
  simp [comul_x, counit_x, TensorProduct.tmul_ite]

instance instBialgebra : Bialgebra R (OqM R q n) :=
  Bialgebra.ofAlgHom comul counit comul_coassoc counit_rTensor counit_lTensor

theorem coalgebra_comul_x (i j : Fin n) :
    Coalgebra.comul (R := R) (x i j : OqM R q n) = ∑ k, x i k ⊗ₜ[R] x k j :=
  comul_x i j

theorem coalgebra_counit_x (i j : Fin n) :
    Coalgebra.counit (R := R) (x i j : OqM R q n) = if i = j then 1 else 0 :=
  counit_x i j

theorem comulAlgHom_eq : Bialgebra.comulAlgHom R (OqM R q n) = comul :=
  hom_ext fun _ _ => rfl

theorem counitAlgHom_eq : Bialgebra.counitAlgHom R (OqM R q n) = counit :=
  hom_ext fun _ _ => rfl

/-! ### The quantum determinant -/

/-- The quantum determinant of the matrix of generators of `O_q(M_n)`. -/
def det (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) : OqM R q n :=
  qdet q (x : Fin n → Fin n → OqM R q n)

/-- A homomorphism out of `O_q(M_n)` sends the quantum determinant to the quantum determinant of
the image of the matrix of generators. -/
theorem lift_det {B : Type v} [Ring B] [Algebra R B] (X : Fin n → Fin n → B)
    (hX : IsQMatrix q X) : lift X hX (det R q n) = qdet q X := by
  unfold det
  rw [map_qdet]
  simp only [lift_x]

/-! ### The map onto `O_q(SL_n)` -/

/-- The quotient map from the quantum matrix algebra onto `O_q(SL_n)`. -/
def toOqSL : OqM R q n →ₐ[R] (OqSL R q n).1 :=
  lift OqSL.x OqSL.isQMatrix_x

@[simp]
theorem toOqSL_x (i j : Fin n) : toOqSL (x i j : OqM R q n) = OqSL.x i j :=
  lift_x _ _ i j

theorem toOqSL_det : toOqSL (det R q n) = 1 := by
  rw [toOqSL, lift_det]
  exact OqSL.qdet_x

theorem toOqSL_surjective : Function.Surjective (toOqSL : OqM R q n → (OqSL R q n).1) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← OqSL.adjoin_range_x, Algebra.adjoin_le_iff]
  rintro _ ⟨p, rfl⟩
  exact ⟨x p.1 p.2, toOqSL_x p.1 p.2⟩

/-- The map onto `O_q(SL_n)` respects the comultiplications. -/
theorem comul_toOqSL (a : OqM R q n) :
    Coalgebra.comul (R := R) (toOqSL a) =
      Algebra.TensorProduct.map toOqSL toOqSL (Coalgebra.comul (R := R) a) := by
  have h : (Bialgebra.comulAlgHom R (OqSL R q n).1).comp toOqSL =
      (Algebra.TensorProduct.map toOqSL toOqSL).comp (Bialgebra.comulAlgHom R (OqM R q n)) := by
    apply hom_ext
    intro i j
    simp only [AlgHom.comp_apply, toOqSL_x, Bialgebra.comulAlgHom_apply, OqSL.coalgebra_comul_x,
      coalgebra_comul_x, map_sum, Algebra.TensorProduct.map_tmul]
  exact DFunLike.congr_fun h a

/-- The map onto `O_q(SL_n)` respects the counits. -/
theorem counit_toOqSL (a : OqM R q n) :
    Coalgebra.counit (R := R) (toOqSL a) = Coalgebra.counit (R := R) a := by
  have h : (Bialgebra.counitAlgHom R (OqSL R q n).1).comp toOqSL =
      Bialgebra.counitAlgHom R (OqM R q n) := by
    apply hom_ext
    intro i j
    simp only [AlgHom.comp_apply, toOqSL_x, Bialgebra.counitAlgHom_apply,
      OqSL.coalgebra_counit_x, coalgebra_counit_x]
  exact DFunLike.congr_fun h a

/-! ### Monomials -/

/-- The monomial `x (I 0) (J 0) * ⋯ * x (I (m-1)) (J (m-1))` of two words `I`, `J` of
length `m`. -/
def mono {m : ℕ} (I J : Fin m → Fin n) : OqM R q n :=
  (List.ofFn fun a => x (I a) (J a)).prod

@[simp]
theorem mono_zero (I J : Fin 0 → Fin n) : (mono I J : OqM R q n) = 1 := by
  simp [mono]

theorem mono_cons {m : ℕ} (i j : Fin n) (I J : Fin m → Fin n) :
    (mono (Fin.cons i I) (Fin.cons j J) : OqM R q n) = x i j * mono I J := by
  simp [mono, List.ofFn_succ]

theorem mono_succ {m : ℕ} (I J : Fin (m + 1) → Fin n) :
    (mono I J : OqM R q n) = x (I 0) (J 0) * mono (Fin.tail I) (Fin.tail J) := by
  simp [mono, List.ofFn_succ, Fin.tail]

/-- The comultiplication of a monomial: `Δ (x_{IJ}) = ∑ K, x_{IK} ⊗ₜ x_{KJ}`, the sum over all
words `K` of the same length. -/
theorem comul_mono : ∀ {m : ℕ} (I J : Fin m → Fin n),
    comul (mono I J : OqM R q n) = ∑ K : Fin m → Fin n, mono I K ⊗ₜ[R] mono K J
  | 0, I, J => by
    simp [Algebra.TensorProduct.one_def]
  | m + 1, I, J => by
    rw [mono_succ, map_mul, comul_x, comul_mono (Fin.tail I) (Fin.tail J), Finset.sum_mul_sum]
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun K _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    rw [mono_succ I, mono_succ _ J]
    simp [Fin.consEquiv]

/-- The counit of a monomial: `ε (x_{IJ}) = δ_{IJ}`. -/
theorem counit_mono : ∀ {m : ℕ} (I J : Fin m → Fin n),
    counit (mono I J : OqM R q n) = if I = J then 1 else 0
  | 0, I, J => by
    have : I = J := Subsingleton.elim _ _
    simp [this]
  | m + 1, I, J => by
    rw [mono_succ, map_mul, counit_x, counit_mono (Fin.tail I) (Fin.tail J)]
    have h : I = J ↔ I 0 = J 0 ∧ Fin.tail I = Fin.tail J := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        rw [← Fin.cons_self_tail I, ← Fin.cons_self_tail J, h0, ht]
    by_cases h0 : I 0 = J 0 <;> by_cases ht : Fin.tail I = Fin.tail J <;> simp [h, h0, ht]

end OqM

end QuantumGroup
