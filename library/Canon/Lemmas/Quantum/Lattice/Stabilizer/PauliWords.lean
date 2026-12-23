/-
Pauli words in the quasi-local algebra of a set of qubits.
-/
import Canon.Lemmas.Quantum.Lattice.IsingModel
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.PauliProduct
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Finsupp.SMul

/-!
# Pauli words

A Pauli word is a product of Pauli matrices at finitely many qubits of a lattice system. It is
given by two bits at every site, not both zero at finitely many: the exponents of `σˣ` and `σᶻ`.
Words multiply up to signs as their exponents add, two of them commute or anticommute, and every
local element is a finite combination of them.

## Main definitions

* `Quantum.Lattice.pauliWord ι p`: the word of the exponents `p`.
* `Quantum.Lattice.wordSign p q`, `Quantum.Lattice.wordPairing p q`: the bits of the signs by which
  words multiply and commute.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.pauliWord_mul`, `pauliWord_comm`: products.
* `Quantum.Lattice.IsQuasiLocalAlgebra.mem_span_pauliWord`: words span the local elements.
-/

namespace Quantum.Lattice

open PlanarModel (sx sz sx_mul sz_mul)

/-- The Pauli matrix `σˣ ^ s * σᶻ ^ t` of two bits `(s, t)`. -/
def wordMatrix (p : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if p.1 = 0 then 1 else sx) * if p.2 = 0 then 1 else sz

@[simp]
theorem wordMatrix_zero : wordMatrix 0 = 1 := by simp [wordMatrix]

/-- `σᶻ` and `σˣ` anticommute. -/
theorem sz_mul_sx : sz * sx = -(sx * sz) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sx, sz, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli matrices multiply up to a sign as their exponents add. -/
theorem wordMatrix_mul (p q : ZMod 2 × ZMod 2) :
    wordMatrix p * wordMatrix q = bitSign (p.2 * q.1) • wordMatrix (p + q) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hx := sx_mul.1
  have hz := sz_mul.1
  have hx' : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, sx * (sx * M) = M := fun M => by
    rw [← mul_assoc, hx, one_mul]
  have hzx : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, sz * (sx * M) = -(sx * (sz * M)) := fun M => by
    rw [← mul_assoc, sz_mul_sx, neg_mul, mul_assoc]
  rcases bit_eq_zero_or_one a with rfl | rfl <;> rcases bit_eq_zero_or_one b with rfl | rfl <;>
    rcases bit_eq_zero_or_one c with rfl | rfl <;> rcases bit_eq_zero_or_one d with rfl | rfl <;>
    simp [wordMatrix, bitSign_one, h11, hx, hz, hx', hzx, sz_mul_sx, mul_assoc]

/-- The adjoint of a Pauli matrix. -/
theorem star_wordMatrix (p : ZMod 2 × ZMod 2) :
    star (wordMatrix p) = bitSign (p.2 * p.1) • wordMatrix p := by
  obtain ⟨a, b⟩ := p
  rcases bit_eq_zero_or_one a with rfl | rfl <;> rcases bit_eq_zero_or_one b with rfl | rfl <;>
    simp [wordMatrix, bitSign_one, sx_mul.2.1, sz_mul.2, sz_mul_sx]

/-- Every `2 × 2` matrix is a combination of Pauli matrices. -/
theorem exists_eq_sum_wordMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ c : ZMod 2 × ZMod 2 → ℂ, M = ∑ p, c p • wordMatrix p := by
  refine ⟨fun p => if p.1 = 0 then (if p.2 = 0 then (M 0 0 + M 1 1) / 2 else (M 0 0 - M 1 1) / 2)
    else if p.2 = 0 then (M 0 1 + M 1 0) / 2 else (M 1 0 - M 0 1) / 2, ?_⟩
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair zero_ne_one, Finset.sum_pair zero_ne_one, Finset.sum_pair zero_ne_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wordMatrix, sx, sz] <;> ring

/-- The sign of a sum of bits is the product of the signs. -/
theorem bitSign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    bitSign (∑ x ∈ s, f x) = ∏ x ∈ s, bitSign (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, bitSign_add, ih]

variable {V : Type*}

/-- The bit of the sign of a product of Pauli words: how often `σᶻ` of the first meets `σˣ` of the
second. -/
noncomputable def wordSign (p q : V →₀ ZMod 2 × ZMod 2) : ZMod 2 :=
  p.sum fun x s => s.2 * (q x).1

/-- The symplectic pairing of Pauli words: zero if they commute, one if they anticommute. -/
noncomputable def wordPairing (p q : V →₀ ZMod 2 × ZMod 2) : ZMod 2 :=
  wordSign p q + wordSign q p

/-- The sign of a product, over any volume that contains the first word. -/
theorem wordSign_eq_sum {p q : V →₀ ZMod 2 × ZMod 2} {X : Finset V} (h : p.support ⊆ X) :
    wordSign p q = ∑ x ∈ X, (p x).2 * (q x).1 :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

theorem wordSign_add_left (p p' q : V →₀ ZMod 2 × ZMod 2) :
    wordSign (p + p') q = wordSign p q + wordSign p' q :=
  Finsupp.sum_add_index' (by simp) fun x s t => by simp [add_mul]

theorem wordSign_add_right (p q q' : V →₀ ZMod 2 × ZMod 2) :
    wordSign p (q + q') = wordSign p q + wordSign p q' := by
  simp [wordSign, mul_add, Finsupp.sum_add]

theorem wordPairing_comm (p q : V →₀ ZMod 2 × ZMod 2) : wordPairing p q = wordPairing q p :=
  add_comm _ _

theorem wordPairing_add_left (p p' q : V →₀ ZMod 2 × ZMod 2) :
    wordPairing (p + p') q = wordPairing p q + wordPairing p' q := by
  rw [wordPairing, wordPairing, wordPairing, wordSign_add_left, wordSign_add_right]
  ring

theorem wordPairing_add_right (p q q' : V →₀ ZMod 2 × ZMod 2) :
    wordPairing p (q + q') = wordPairing p q + wordPairing p q' := by
  rw [wordPairing_comm, wordPairing_add_left, wordPairing_comm q, wordPairing_comm q']

@[simp]
theorem wordSign_zero_left (q : V →₀ ZMod 2 × ZMod 2) : wordSign 0 q = 0 := Finsupp.sum_zero_index

@[simp]
theorem wordSign_zero_right (p : V →₀ ZMod 2 × ZMod 2) : wordSign p 0 = 0 := by
  simp [wordSign]

@[simp]
theorem wordPairing_zero_left (q : V →₀ ZMod 2 × ZMod 2) : wordPairing 0 q = 0 := by
  simp [wordPairing]

@[simp]
theorem wordPairing_zero_right (p : V →₀ ZMod 2 × ZMod 2) : wordPairing p 0 = 0 := by
  simp [wordPairing]

/-- A word commutes with itself. -/
@[simp]
theorem wordPairing_self (p : V →₀ ZMod 2 × ZMod 2) : wordPairing p p = 0 :=
  CharTwo.add_self_eq_zero _

/-- The pairing with a word as a linear map. -/
noncomputable def wordPairingMap (q : V →₀ ZMod 2 × ZMod 2) :
    (V →₀ ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  AddMonoidHom.toZModLinearMap 2
    (AddMonoidHom.mk' (fun p => wordPairing p q) fun p p' => wordPairing_add_left p p' q)

@[simp]
theorem wordPairingMap_apply (p q : V →₀ ZMod 2 × ZMod 2) :
    wordPairingMap q p = wordPairing p q :=
  rfl

/-- Twice the same exponents are none. -/
theorem word_add_self (p : V →₀ ZMod 2 × ZMod 2) : p + p = 0 := by
  ext x <;> exact CharTwo.add_self_eq_zero _

variable [DecidableEq V]

/-- A factor at every site comes out of a product operator. -/
theorem productOp_smul {d : V → ℕ} {X : Finset V} (c : X → ℂ)
    (u : ∀ x : X, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    productOp (fun x => c x • u x) = (∏ x, c x) • productOp u := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [show opMatrix ((∏ x, c x) • productOp u) = (∏ x, c x) • opMatrix (productOp u) by
    simp [opMatrix], Matrix.smul_apply, opMatrix_productOp, opMatrix_productOp]
  simp [Finset.prod_mul_distrib]

/-- Identities at the other sites of a larger volume do not change an included product. -/
theorem includeOp_productOp {d : V → ℕ} {X Y : Finset V} (h : X ⊆ Y)
    (u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) ℂ) (hu : ∀ x ∉ X, u x = 1) :
    includeOp h (productOp fun x : X => u x) = productOp fun x : Y => u x := by
  rw [productOp_eq_mul h Finset.sdiff_subset Finset.disjoint_sdiff
    (Finset.union_sdiff_of_subset h) fun x : Y => u x]
  have h1 : (fun x : ↥(Y \ X) => u x) = fun _ => 1 :=
    funext fun x => hu x (Finset.mem_sdiff.1 x.2).2
  rw [h1, productOp_one, ← includeHom_apply Finset.sdiff_subset, map_one, mul_one]

variable {A : Type*} [CStarAlgebra A]

/-- The Pauli word of the exponents `p`: the product of the Pauli matrices `wordMatrix (p x)` at
the finitely many sites `x` where `p x` is not zero. -/
noncomputable def pauliWord (ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (p : V →₀ ZMod 2 × ZMod 2) : A :=
  ι p.support (productOp fun x => wordMatrix (p x))

namespace IsQuasiLocalAlgebra

variable {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- A Pauli word, as a product over any volume that contains it. -/
theorem pauliWord_eq (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {p : V →₀ ZMod 2 × ZMod 2}
    {X : Finset V} (h : p.support ⊆ X) :
    pauliWord ι p = ι X (productOp fun x => wordMatrix (p x)) := by
  have h1 := includeOp_productOp (d := fun _ => 2) h (fun x => wordMatrix (p x)) fun x hx => by
    rw [Finsupp.notMem_support_iff.1 hx, wordMatrix_zero]
  rw [pauliWord, ← hι.apply_includeOp h, h1]

/-- The empty word is the identity. -/
theorem pauliWord_zero : pauliWord ι 0 = 1 := by
  rw [pauliWord]
  simp only [Finsupp.coe_zero, Pi.zero_apply, wordMatrix_zero]
  rw [productOp_one, map_one]

/-- Words multiply up to a sign as their exponents add. -/
theorem pauliWord_mul (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (p q : V →₀ ZMod 2 × ZMod 2) :
    pauliWord ι p * pauliWord ι q = bitSign (wordSign p q) • pauliWord ι (p + q) := by
  have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
  rw [hι.pauliWord_eq hp, hι.pauliWord_eq (p := q) Finset.subset_union_right,
    hι.pauliWord_eq Finsupp.support_add, ← map_mul, productOp_mul, ← map_smul]
  simp only [wordMatrix_mul]
  rw [productOp_smul, wordSign_eq_sum hp, bitSign_sum,
    ← Finset.prod_coe_sort (p.support ∪ q.support)]
  rfl

/-- Two words commute or anticommute. -/
theorem pauliWord_comm (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (p q : V →₀ ZMod 2 × ZMod 2) :
    pauliWord ι p * pauliWord ι q =
      bitSign (wordPairing p q) • (pauliWord ι q * pauliWord ι p) := by
  rw [hι.pauliWord_mul, hι.pauliWord_mul, smul_smul, wordPairing, bitSign_add, mul_assoc,
    bitSign_mul_self, mul_one, add_comm q]

/-- The adjoint of a word is the word up to a sign. -/
theorem star_pauliWord (p : V →₀ ZMod 2 × ZMod 2) :
    star (pauliWord ι p) = bitSign (wordSign p p) • pauliWord ι p := by
  rw [pauliWord, ← map_star, star_productOp, ← map_smul]
  simp only [star_wordMatrix]
  rw [productOp_smul, wordSign_eq_sum subset_rfl, bitSign_sum, ← Finset.prod_coe_sort p.support]

/-- A word is unitary. -/
theorem star_pauliWord_mul_self (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (p : V →₀ ZMod 2 × ZMod 2) : star (pauliWord ι p) * pauliWord ι p = 1 := by
  rw [star_pauliWord, smul_mul_assoc, hι.pauliWord_mul, smul_smul, bitSign_mul_self, one_smul,
    word_add_self, pauliWord_zero]

/-- So is its adjoint. -/
theorem pauliWord_mul_star_self (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (p : V →₀ ZMod 2 × ZMod 2) : pauliWord ι p * star (pauliWord ι p) = 1 := by
  have h := hι.star_pauliWord_mul_self p
  rwa [star_pauliWord, smul_mul_assoc, ← mul_smul_comm, ← star_pauliWord] at h

/-- A product of Pauli matrices over a volume is a Pauli word. -/
theorem exists_pauliWord_eq (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (X : Finset V)
    (f : X → ZMod 2 × ZMod 2) :
    ∃ p, pauliWord ι p = ι X (productOp fun x => wordMatrix (f x)) := by
  let p : V →₀ ZMod 2 × ZMod 2 := Finsupp.onFinset X (fun v => if h : v ∈ X then f ⟨v, h⟩ else 0)
    fun v hv => by_contra fun h => hv (dif_neg h)
  have hp : (fun x : X => wordMatrix (p x)) = fun x => wordMatrix (f x) :=
    funext fun x => congrArg wordMatrix (dif_pos x.2)
  exact ⟨p, by rw [hι.pauliWord_eq Finsupp.support_onFinset_subset, hp]⟩

/-- **Pauli words span.** Every local element is a finite combination of Pauli words. -/
theorem mem_span_pauliWord (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {X : Finset V}
    (a : VolumeOp (fun _ => 2) X) : ι X a ∈ Submodule.span ℂ (Set.range (pauliWord ι)) := by
  rw [eq_sum_opMatrix_smul_matrixUnit a, map_sum]
  refine sum_mem fun u _ => ?_
  rw [map_sum]
  refine sum_mem fun v _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  choose c hc using fun x : X => exists_eq_sum_wordMatrix (Matrix.single (u x) (v x) 1)
  have h1 : matrixUnit (d := fun _ => 2) X u v =
      ∑ f : X → ZMod 2 × ZMod 2, (∏ x, c x (f x)) • productOp fun x => wordMatrix (f x) := by
    refine opMatrix_injective (Matrix.ext fun a b => ?_)
    have h2 : opMatrix (matrixUnit (d := fun _ => 2) X u v) a b =
        ∏ x, (Matrix.single (u x) (v x) 1 : Matrix (Fin 2) (Fin 2) ℂ) (a x) (b x) := by
      rw [opMatrix_matrixUnit]
      simp only [Matrix.single, Matrix.of_apply, Fintype.prod_ite_zero, Finset.prod_const_one,
        funext_iff, forall_and]
    have h3 : opMatrix (∑ f : X → ZMod 2 × ZMod 2, (∏ x, c x (f x)) •
        productOp (d := fun _ => 2) fun x => wordMatrix (f x)) a b =
        ∑ f : X → ZMod 2 × ZMod 2, (∏ x, c x (f x)) *
          opMatrix (productOp (d := fun _ => 2) fun x => wordMatrix (f x)) a b := by
      simp [opMatrix, Matrix.sum_apply]
    rw [h2, h3]
    simp only [opMatrix_productOp, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun x p => c x p * wordMatrix p (a x) (b x)]
    refine Finset.prod_congr rfl fun x _ => ?_
    conv_lhs => rw [hc x]
    simp [Matrix.sum_apply]
  rw [h1, map_sum]
  refine sum_mem fun f _ => ?_
  rw [map_smul]
  obtain ⟨p, hp⟩ := hι.exists_pauliWord_eq X f
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp⟩)

end IsQuasiLocalAlgebra

end Quantum.Lattice
