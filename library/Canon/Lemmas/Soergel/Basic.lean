import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Linarith
import Canon.Soergel.Basic

/-!
# Lemmas and examples for complexes of graded bimodules

## The graded parts of the polynomial ring

Membership, vanishing, freeness and rank of the part `Soergel.polyPiece k n a` of internal
degree `a` of the polynomial ring in `n` variables of degree two, and the parts of the regular
bimodule.

## Examples

* `Soergel.identityCone k n`: the complex `R → R` given by the identity of the polynomial ring
  `R`, with the two copies of `R` in homological degrees `-1` and `0`, an example of a complex
  whose differential is not zero. It is contractible.
* `Soergel.twistedRegular k n σ`: the polynomial ring with the right action twisted by a
  permutation of the variables, an example whose left and right actions differ.

## Actions of the polynomial ring

A commuting family of endomorphisms extends to an action of the polynomial ring; an endomorphism
commuting with the variables commutes with every polynomial; on a complex of graded bimodules a
polynomial of internal degree `a` raises the internal degree by `a`.
-/

section PolyPiece

open MvPolynomial

namespace Soergel

variable (k : Type) [CommRing k] (n : ℕ)

/-- With every variable of weight two, the weight of an exponent vector is twice its degree. -/
theorem weight_two_eq (d : Fin n →₀ ℕ) :
    Finsupp.weight (fun _ : Fin n => (2 : ℤ)) d = 2 * (d.degree : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- A polynomial lies in the part of degree `a` if and only if all its monomials have ordinary
degree `a / 2`. -/
theorem mem_polyPiece_iff {f : MvPolynomial (Fin n) k} {a : ℤ} :
    f ∈ polyPiece k n a ↔ ∀ d : Fin n →₀ ℕ, f.coeff d ≠ 0 → 2 * (d.degree : ℤ) = a := by
  rw [polyPiece, mem_weightedHomogeneousSubmodule]
  refine forall_congr' fun d => ?_
  rw [weight_two_eq]

/-- A monomial lies in the part whose degree is twice its ordinary degree. -/
theorem monomial_mem_polyPiece (d : Fin n →₀ ℕ) (c : k) :
    monomial d c ∈ polyPiece k n (2 * (d.degree : ℤ)) := by
  rw [polyPiece, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_monomial _ _ _ (weight_two_eq n d)

/-- The constant polynomials have degree zero. -/
theorem C_mem_polyPiece (c : k) : C c ∈ polyPiece k n 0 := by
  have h := monomial_mem_polyPiece k n 0 c
  simpa using h

/-- A nonzero polynomial lies in at most one graded part. -/
theorem eq_of_mem_polyPiece {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) {a b : ℤ}
    (ha : f ∈ polyPiece k n a) (hb : f ∈ polyPiece k n b) : a = b := by
  rw [polyPiece, mem_weightedHomogeneousSubmodule] at ha hb
  exact IsWeightedHomogeneous.inj_right hf ha hb

/-- There are no nonzero polynomials of odd degree. -/
theorem polyPiece_eq_bot_of_odd {a : ℤ} (ha : Odd a) : polyPiece k n a = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hne
  have := (mem_polyPiece_iff k n).mp hf d hd
  rw [← this] at ha
  exact (Int.not_odd_iff_even.mpr (even_two_mul _)) ha

/-- There are no nonzero polynomials of negative degree. -/
theorem polyPiece_eq_bot_of_neg {a : ℤ} (ha : a < 0) : polyPiece k n a = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hne
  have := (mem_polyPiece_iff k n).mp hf d hd
  have h0 : (0 : ℤ) ≤ (d.degree : ℤ) := Int.natCast_nonneg _
  omega

/-- The exponent vectors of ordinary degree `d` correspond to the multisets of size `d`. -/
noncomputable def weightTwoEquivSym (d : ℕ) :
    {e : Fin n →₀ ℕ | Finsupp.weight (fun _ : Fin n => (2 : ℤ)) e = 2 * (d : ℤ)} ≃
      Sym (Fin n) d :=
  (Equiv.subtypeEquivRight fun P => by
    change Finsupp.weight (fun _ : Fin n => (2 : ℤ)) P = 2 * (d : ℤ) ↔ (P.sum fun _ => id) = d
    rw [weight_two_eq, Finsupp.degree_apply]
    simp only [Finsupp.sum, id]
    constructor
    · intro h
      have : ((∑ i ∈ P.support, P i : ℕ) : ℤ) = d := by linarith
      exact_mod_cast this
    · intro h
      rw [h]).trans (Sym.equivNatSum (Fin n) d).symm

/-- For every degree there are finitely many exponent vectors of that weight. -/
theorem finite_weight_two (a : ℤ) :
    Finite {e : Fin n →₀ ℕ | Finsupp.weight (fun _ : Fin n => (2 : ℤ)) e = a} := by
  by_cases h : ∃ d : ℕ, a = 2 * (d : ℤ)
  · obtain ⟨d, rfl⟩ := h
    exact Finite.of_equiv _ (weightTwoEquivSym n d).symm
  · refine @Finite.of_subsingleton _ ⟨?_⟩
    rintro ⟨e, he⟩
    exact absurd ⟨e.degree, by rw [← he, weight_two_eq]⟩ h

/-- Each graded part of the polynomial ring is a free module. -/
theorem free_polyPiece (a : ℤ) : Module.Free k (polyPiece k n a) := by
  rw [polyPiece, weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.Free.of_equiv (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) _).symm

/-- Each graded part of the polynomial ring is a finitely generated module. -/
theorem finite_polyPiece (a : ℤ) : Module.Finite k (polyPiece k n a) := by
  rw [polyPiece, weightedHomogeneousSubmodule_eq_finsupp_supported]
  have := finite_weight_two n a
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) _).symm

/-- The part of degree `2 d` of the polynomial ring in `n` variables is free of rank the number
of monomials of ordinary degree `d`, that is the number of multisets of size `d` in `n`
elements. -/
theorem finrank_polyPiece [Nontrivial k] (d : ℕ) :
    Module.finrank k (polyPiece k n (2 * (d : ℤ))) = Nat.multichoose n d := by
  classical
  have : Fintype {e : Fin n →₀ ℕ | Finsupp.weight (fun _ : Fin n => (2 : ℤ)) e = 2 * (d : ℤ)} :=
    Fintype.ofEquiv _ (weightTwoEquivSym n d).symm
  rw [polyPiece, weightedHomogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_congr (weightTwoEquivSym n d), Sym.card_sym_eq_multichoose, Fintype.card_fin]

end Soergel

end PolyPiece

namespace Soergel

/-- The regular bimodule in homological degree zero consists of the polynomials of the given
degree. -/
theorem regular_piece_zero (k : Type) [CommRing k] (n : ℕ) (a : ℤ) :
    (regular k n).piece a 0 = polyPiece k n a := by
  change (if (0 : ℤ) = 0 then polyPiece k n a else ⊥) = _
  exact if_pos rfl

/-- The regular bimodule vanishes outside homological degree zero. -/
theorem regular_piece_of_ne (k : Type) [CommRing k] (n : ℕ) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (regular k n).piece a b = ⊥ := by
  change (if b = 0 then polyPiece k n a else ⊥) = _
  exact if_neg hb

end Soergel

noncomputable section

namespace Soergel

variable (k : Type) [CommRing k] (n : ℕ)

/-- Multiplication by a variable raises the internal degree by two in a slice of the polynomial
ring placed in one homological degree. -/
theorem X_mul_mem_slice (b₀ : ℤ) (i : Fin n) (a b : ℤ) (f : MvPolynomial (Fin n) k)
    (hf : f ∈ (if b = b₀ then polyPiece k n a else ⊥ : Submodule k (MvPolynomial (Fin n) k))) :
    MvPolynomial.X i * f ∈
      (if b = b₀ then polyPiece k n (a + 2) else ⊥ : Submodule k (MvPolynomial (Fin n) k)) := by
  by_cases hb : b = b₀
  · rw [if_pos hb] at hf ⊢
    exact X_mul_mem_polyPiece k n i a f hf
  · rw [if_neg hb, Submodule.mem_bot] at hf ⊢
    rw [hf, mul_zero]

/-- The complex `R → R` given by the identity of the polynomial ring, with the source in
homological degree `-1` and the target in homological degree `0`: the pair `(x, y)` has
differential `(0, x)`. -/
def identityCone : BimoduleComplex k n where
  carrier := MvPolynomial (Fin n) k × MvPolynomial (Fin n) k
  xl i := (LinearMap.mulLeft k (MvPolynomial.X i)).prodMap (LinearMap.mulLeft k (MvPolynomial.X i))
  xr i := (LinearMap.mulLeft k (MvPolynomial.X i)).prodMap (LinearMap.mulLeft k (MvPolynomial.X i))
  xl_comm i j := by ext m <;> simp [mul_left_comm]
  xr_comm i j := by ext m <;> simp [mul_left_comm]
  xl_xr_comm i j := by ext m <;> simp [mul_left_comm]
  piece a b := (if b = -1 then polyPiece k n a else ⊥).prod (if b = 0 then polyPiece k n a else ⊥)
  isInternal := Internal.isInternal_prod
    (fun p : ℤ × ℤ => if p.2 = -1 then polyPiece k n p.1 else ⊥)
    (fun p : ℤ × ℤ => if p.2 = 0 then polyPiece k n p.1 else ⊥)
    (Internal.isInternal_slice (polyPiece k n) (isInternal_polyPiece k n) (-1))
    (Internal.isInternal_slice (polyPiece k n) (isInternal_polyPiece k n) 0)
  xl_mem i a b m hm := by
    rw [Submodule.mem_prod] at hm ⊢
    exact ⟨X_mul_mem_slice k n (-1) i a b m.1 hm.1, X_mul_mem_slice k n 0 i a b m.2 hm.2⟩
  xr_mem i a b m hm := by
    rw [Submodule.mem_prod] at hm ⊢
    exact ⟨X_mul_mem_slice k n (-1) i a b m.1 hm.1, X_mul_mem_slice k n 0 i a b m.2 hm.2⟩
  d := LinearMap.inr k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) ∘ₗ
    LinearMap.fst k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)
  d_xl i := by ext m <;> simp
  d_xr i := by ext m <;> simp
  d_mem a b m hm := by
    rw [Submodule.mem_prod] at hm ⊢
    refine ⟨by simp, ?_⟩
    have h1 := hm.1
    by_cases hb : b = -1
    · subst hb
      simpa using h1
    · rw [if_neg hb, Submodule.mem_bot] at h1
      simp [h1]
  d_comp_d := by ext m <;> simp

/-- The differential of the complex `R → R` sends `(x, y)` to `(0, x)`. -/
theorem identityCone_d_apply (x y : MvPolynomial (Fin n) k) :
    (identityCone k n).d (x, y) = (0, x) :=
  rfl

/-- The part of bidegree `(a, b)` of the complex `R → R`. -/
theorem mem_identityCone_piece (a b : ℤ) (m : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    m ∈ (identityCone k n).piece a b ↔
      m.1 ∈ (if b = -1 then polyPiece k n a else ⊥ : Submodule k (MvPolynomial (Fin n) k)) ∧
        m.2 ∈ (if b = 0 then polyPiece k n a else ⊥ : Submodule k (MvPolynomial (Fin n) k)) :=
  Submodule.mem_prod

/-- The contracting homotopy of the complex `R → R`, sending `(x, y)` to `(y, 0)`. -/
def identityConeHomotopy : (identityCone k n).carrier →ₗ[k] (identityCone k n).carrier :=
  LinearMap.inl k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) ∘ₗ
    LinearMap.snd k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)

/-- The contracting homotopy is a homomorphism of bimodules lowering the homological degree by
one. -/
theorem isHom_identityConeHomotopy :
    (identityCone k n).IsHom (identityCone k n) (-1) (identityConeHomotopy k n) := by
  refine ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩
  · refine LinearMap.ext fun m => ?_
    obtain ⟨x, y⟩ := m
    exact Prod.ext rfl (mul_zero _).symm
  · refine LinearMap.ext fun m => ?_
    obtain ⟨x, y⟩ := m
    exact Prod.ext rfl (mul_zero _).symm
  · obtain ⟨x, y⟩ := m
    have h2 : y ∈ (if b = 0 then polyPiece k n a else ⊥ : Submodule k (MvPolynomial (Fin n) k)) :=
      ((mem_identityCone_piece k n a b (x, y)).mp hm).2
    refine (mem_identityCone_piece k n a (b + -1) (y, 0)).mpr ⟨?_, zero_mem _⟩
    by_cases hb : b = 0
    · subst hb
      simpa using h2
    · rw [if_neg hb, Submodule.mem_bot] at h2
      change y ∈ _
      rw [h2]
      exact zero_mem _

/-- The complex `R → R` is contractible: `d ∘ h + h ∘ d` is the identity. -/
theorem identityCone_d_comp_homotopy :
    (identityCone k n).d ∘ₗ identityConeHomotopy k n +
      identityConeHomotopy k n ∘ₗ (identityCone k n).d = LinearMap.id := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨x, y⟩ := m
  exact Prod.ext (zero_add _) (add_zero _)

/-- The polynomial ring as a bimodule whose right action is twisted by a permutation `σ` of the
variables: the `i`-th variable acts on the right as multiplication by the variable `σ i`. For the
identity permutation this is the regular bimodule. -/
def twistedRegular (σ : Equiv.Perm (Fin n)) :
    BimoduleComplex k n where
  carrier := MvPolynomial (Fin n) k
  xl i := LinearMap.mulLeft k (MvPolynomial.X i)
  xr i := LinearMap.mulLeft k (MvPolynomial.X (σ i))
  xl_comm i j := by ext f; simp [mul_left_comm]
  xr_comm i j := by ext f; simp [mul_left_comm]
  xl_xr_comm i j := by ext f; simp [mul_left_comm]
  piece a b := if b = 0 then polyPiece k n a else ⊥
  isInternal := Internal.isInternal_slice (polyPiece k n) (isInternal_polyPiece k n) 0
  xl_mem i a b m hm := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hm ⊢
      exact X_mul_mem_polyPiece k n i a m hm
    · simp only [hb, if_false, Submodule.mem_bot] at hm ⊢
      simp [hm]
  xr_mem i a b m hm := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hm ⊢
      exact X_mul_mem_polyPiece k n (σ i) a m hm
    · simp only [hb, if_false, Submodule.mem_bot] at hm ⊢
      simp [hm]
  d := 0
  d_xl i := by simp
  d_xr i := by simp
  d_mem a b m hm := by simp
  d_comp_d := by simp

end Soergel

end

namespace Soergel

section PolynomialAction

open MvPolynomial

variable {k : Type} [CommRing k] {n : ℕ}

/-- An endomorphism that commutes with the images of the variables under a homomorphism of
algebras from the polynomial ring commutes with the image of every polynomial. -/
theorem commute_algHom_of_commute_X {V : Type} [AddCommGroup V] [Module k V]
    (φ : MvPolynomial (Fin n) k →ₐ[k] Module.End k V) (g : Module.End k V)
    (h : ∀ i, Commute g (φ (X i))) (f : MvPolynomial (Fin n) k) : Commute g (φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Algebra.commute_algebraMap_right a g
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | mul_X p i hp =>
    rw [map_mul]
    exact hp.mul_right (h i)

open scoped IsMulCommutative in
/-- A commuting family of `n` endomorphisms of a module extends to a homomorphism of algebras
from the polynomial ring in `n` variables to the endomorphisms. -/
theorem exists_algHom_X_eq {V : Type} [AddCommGroup V] [Module k V] (x : Fin n → Module.End k V)
    (hx : ∀ i j, x i * x j = x j * x i) :
    ∃ φ : MvPolynomial (Fin n) k →ₐ[k] Module.End k V, ∀ i, φ (X i) = x i := by
  have := Algebra.isMulCommutative_adjoin k (s := Set.range x) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hx i j)
  exact ⟨(Algebra.adjoin k (Set.range x)).val.comp
    (MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => by simp⟩

namespace BimoduleComplex

variable (M : BimoduleComplex k n)

/-- For an action of the polynomial ring whose variables raise the internal degree by two, the
power `x_i ^ e` raises it by `2 e`. -/
theorem algHom_X_pow_mem_piece (φ : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier)
    (hφ : ∀ i a b m, m ∈ M.piece a b → φ (X i) m ∈ M.piece (a + 2) b) (i : Fin n) (e : ℕ)
    {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    φ (X i ^ e) m ∈ M.piece (a + 2 * (e : ℤ)) b := by
  induction e generalizing a m with
  | zero => simpa using hm
  | succ e ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply]
    have := ih (hφ i a b m hm)
    rwa [show a + 2 + 2 * (e : ℤ) = a + 2 * ((e + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- For an action of the polynomial ring whose variables raise the internal degree by two, a
monomial raises it by twice its degree. -/
theorem algHom_monomial_mem_piece (φ : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier)
    (hφ : ∀ i a b m, m ∈ M.piece a b → φ (X i) m ∈ M.piece (a + 2) b) (d : Fin n →₀ ℕ) (c : k)
    {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    φ (monomial d c) m ∈ M.piece (a + 2 * (d.degree : ℤ)) b := by
  induction d using Finsupp.induction generalizing a m with
  | zero =>
    have h : φ (monomial 0 c) = c • (1 : Module.End k M.carrier) := by
      rw [← MvPolynomial.C_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one]
    rw [h]
    simpa using Submodule.smul_mem _ c hm
  | single_add i e d _ _ ih =>
    rw [MvPolynomial.monomial_single_add, map_mul, Module.End.mul_apply]
    have h1 := ih hm
    have h2 := M.algHom_X_pow_mem_piece φ hφ i e h1
    rwa [show a + 2 * (d.degree : ℤ) + 2 * (e : ℤ) =
      a + 2 * ((Finsupp.single i e + d).degree : ℤ) by
        rw [map_add, Finsupp.degree_single]; push_cast; ring] at h2

/-- A homomorphism of algebras from the polynomial ring to the endomorphisms of a complex of
graded bimodules whose values on the variables raise the internal degree by two sends a
polynomial of internal degree `a'` to an endomorphism that raises the internal degree by `a'`. -/
theorem algHom_mem_piece (φ : MvPolynomial (Fin n) k →ₐ[k] Module.End k M.carrier)
    (hφ : ∀ i a b m, m ∈ M.piece a b → φ (X i) m ∈ M.piece (a + 2) b) {a' a b : ℤ}
    {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n a') {m : M.carrier}
    (hm : m ∈ M.piece a b) : φ f m ∈ M.piece (a + a') b := by
  rw [← f.support_sum_monomial_coeff, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h1 := (mem_polyPiece_iff k n).mp hf d (MvPolynomial.mem_support_iff.mp hd)
  have h2 := M.algHom_monomial_mem_piece φ hφ d (f.coeff d) hm
  rwa [h1] at h2

end BimoduleComplex

end PolynomialAction

end Soergel
