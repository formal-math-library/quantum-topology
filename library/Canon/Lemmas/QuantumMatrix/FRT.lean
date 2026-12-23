import Canon.Lemmas.QuantumMatrix.OqMGrading
import Canon.Lemmas.QuantumMatrix.WordMonomial
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Faddeev–Reshetikhin–Takhtajan duality for the quantum matrix algebra

Let `V` be the free module on `Fin n` and `W_m = V^{⊗m}` the free module on the words
`Fin m → Fin n`. The Hecke algebra with parameter `q ^ 2` acts on `W_m` by the exchange operators
`HeckeAlgebraB.TensorRep.op (q ^ 2) q (fun _ => q ^ 2)` at neighbouring positions. The monomials
`OqM.mono I J` of degree `m` of the quantum matrix algebra `O_q(M_n)` are the matrix coefficients
of a coaction of `O_q(M_n)` on `W_m`, and the linear relations among them are dual to the
commutant of the exchange operators:

-/

universe u

open scoped TensorProduct

namespace QuantumGroup

namespace FRT

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The kernel `G` on words of length `m` commutes with the exchange operator at the positions
`u`, `v`. -/
def CommAt (q : Rˣ) {m : ℕ} (G : (Fin m → Fin n) → (Fin m → Fin n) → R) (u v : Fin m) : Prop :=
  ∀ I J : Fin m → Fin n,
    al q (I u) (I v) * G I J + be q (I u) (I v) * G (I ∘ Equiv.swap u v) J =
      al q (J u) (J v) * G I J + be q (J u) (J v) * G I (J ∘ Equiv.swap u v)

/-- The kernel `G` on words of length `m` commutes with the exchange operators at all pairs of
neighbouring positions. -/
def IsComm (q : Rˣ) {m : ℕ} (G : (Fin m → Fin n) → (Fin m → Fin n) → R) : Prop :=
  ∀ u v : Fin m, v.val = u.val + 1 → CommAt q G u v

theorem CommAt.add {q : Rˣ} {m : ℕ} {G H : (Fin m → Fin n) → (Fin m → Fin n) → R} {u v : Fin m}
    (hG : CommAt q G u v) (hH : CommAt q H u v) : CommAt q (G + H) u v := by
  intro I J
  simp only [Pi.add_apply]
  linear_combination hG I J + hH I J

theorem CommAt.smul {q : Rˣ} {m : ℕ} {G : (Fin m → Fin n) → (Fin m → Fin n) → R} {u v : Fin m}
    (r : R) (hG : CommAt q G u v) : CommAt q (r • G) u v := by
  intro I J
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination r * hG I J

theorem CommAt.zero (q : Rˣ) {m : ℕ} (u v : Fin m) :
    CommAt q (0 : (Fin m → Fin n) → (Fin m → Fin n) → R) u v := by
  intro I J
  simp

/-- A kernel that commutes with the exchange operator at the first two positions satisfies the
relations of a quantum matrix in their uniform shape. -/
theorem CommAt.uniform {q : Rˣ} {m : ℕ} {G : (Fin (m + 2) → Fin n) → (Fin (m + 2) → Fin n) → R}
    (hG : CommAt q G 0 1) (i j k l : Fin n) (I J : Fin m → Fin n) :
    (if i = j then (q : R) else 1) * G (Fin.cons j (Fin.cons i I)) (Fin.cons k (Fin.cons l J)) +
        (if j < i then (q : R) - ↑q⁻¹ else 0) *
          G (Fin.cons i (Fin.cons j I)) (Fin.cons k (Fin.cons l J)) =
      (if k = l then (q : R) else 1) * G (Fin.cons i (Fin.cons j I)) (Fin.cons l (Fin.cons k J)) +
        (if l < k then (q : R) - ↑q⁻¹ else 0) *
          G (Fin.cons i (Fin.cons j I)) (Fin.cons k (Fin.cons l J)) := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  have h := hG (Fin.cons i (Fin.cons j I)) (Fin.cons k (Fin.cons l J))
  rw [cons_cons_comp_swap, cons_cons_comp_swap] at h
  have e1 : (Fin.cons i (Fin.cons j I) : Fin (m + 2) → Fin n) 1 = j := by
    rw [← Fin.succ_zero_eq_one]
    simp
  have e2 : (Fin.cons k (Fin.cons l J) : Fin (m + 2) → Fin n) 1 = l := by
    rw [← Fin.succ_zero_eq_one]
    simp
  simp only [Fin.cons_zero, e1, e2] at h
  have hd : (q : R) * ((q : R) - ↑q⁻¹) = (q : R) ^ 2 - 1 := by
    rw [mul_sub, hq]
    ring
  generalize (q : R) - ↑q⁻¹ = d at hd ⊢
  apply (q.isUnit.mul_left_cancel (a := (q : R)))
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases lt_trichotomy k l with hkl | rfl | hkl
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne,
        hij.not_gt, hkl.ne, hkl.not_gt, hij, hkl, if_true, if_false] at h ⊢
      linear_combination h
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne,
        hij.not_gt, hij, if_true, if_false, lt_irrefl] at h ⊢
      linear_combination h
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne,
        hij.not_gt, hkl.ne', hkl.not_gt, hij, hkl, if_true, if_false] at h ⊢
      linear_combination h -
        G (Fin.cons i (Fin.cons j I)) (Fin.cons k (Fin.cons l J)) * hd
  · rcases lt_trichotomy k l with hkl | rfl | hkl
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta,
        hkl.ne, hkl.not_gt, hkl, if_true, if_false, lt_irrefl] at h ⊢
      linear_combination h
    · simp only [if_true, if_false, lt_irrefl]
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta,
        hkl.ne', hkl.not_gt, hkl, if_true, if_false, lt_irrefl] at h ⊢
      linear_combination h -
        G (Fin.cons i (Fin.cons i I)) (Fin.cons k (Fin.cons l J)) * hd
  · rcases lt_trichotomy k l with hkl | rfl | hkl
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne',
        hij.not_gt, hkl.ne, hkl.not_gt, hij, hkl, if_true, if_false] at h ⊢
      linear_combination h +
        G (Fin.cons i (Fin.cons j I)) (Fin.cons k (Fin.cons l J)) * hd
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne',
        hij.not_gt, hij, if_true, if_false, lt_irrefl] at h ⊢
      linear_combination h +
        G (Fin.cons i (Fin.cons j I)) (Fin.cons k (Fin.cons k J)) * hd
    · simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, hij.ne',
        hij.not_gt, hkl.ne', hkl.not_gt, hij, hkl, if_true, if_false] at h ⊢
      linear_combination h

/-! ### The module of commuting kernels and the action of `O_q(M_n)` on it -/

/-- Sequences of kernels, one on the words of each length. -/
abbrev KerSeq (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  ∀ m : ℕ, (Fin m → Fin n) → (Fin m → Fin n) → R

/-- The sequences of kernels all of whose terms commute with the exchange operators. -/
def commSeq (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) : Submodule R (KerSeq R n) where
  carrier := {G | ∀ m, IsComm q (G m)}
  add_mem' := fun hG hH m u v huv => (hG m u v huv).add (hH m u v huv)
  zero_mem' := fun _ u v _ => CommAt.zero q u v
  smul_mem' := fun r _ hG m u v huv => (hG m u v huv).smul r

/-- The block of a sequence of kernels at a pair of first letters: the kernel on words of
length `m` is the restriction of the kernel on words of length `m + 1` to the words that begin
with `i`, respectively `j`. -/
def blk (R : Type u) [CommRing R] {n : ℕ} (i j : Fin n) : KerSeq R n →ₗ[R] KerSeq R n where
  toFun G := fun m I J => G (m + 1) (Fin.cons i I) (Fin.cons j J)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem blk_mem {q : Rˣ} (i j : Fin n) {G : KerSeq R n} (hG : G ∈ commSeq R q n) :
    blk R i j G ∈ commSeq R q n := by
  intro m u v huv I J
  have h := hG (m + 1) u.succ v.succ (by simp [huv]) (Fin.cons i I) (Fin.cons j J)
  simp only [Fin.cons_succ, cons_comp_swap_succ] at h
  exact h

/-- The block operators on the commuting sequences of kernels. -/
def blkComm (q : Rˣ) (i j : Fin n) : commSeq R q n →ₗ[R] commSeq R q n :=
  (blk R i j).restrict fun _ hG => blk_mem i j hG

theorem blkComm_apply (q : Rˣ) (i j : Fin n) (G : commSeq R q n) (m : ℕ)
    (I J : Fin m → Fin n) :
    (blkComm q i j G : KerSeq R n) m I J = (G : KerSeq R n) (m + 1) (Fin.cons i I) (Fin.cons j J) :=
  rfl

/-- The block operators, read in the opposite of the endomorphism algebra of the commuting
sequences of kernels, form a quantum matrix. -/
theorem isQMatrix_blkComm (q : Rˣ) :
    IsQMatrix q (fun i j : Fin n =>
      (MulOpposite.op (blkComm q i j) : (Module.End R (commSeq R q n))ᵐᵒᵖ)) := by
  rw [isQMatrix_iff_forall]
  intro i j k l
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro G
  apply Subtype.ext
  funext m I J
  have h := (G.2 (m + 2) 0 1 (by simp)).uniform i j k l I J
  split_ifs at h ⊢ <;> simpa [blkComm_apply] using h

/-- The action of `O_q(M_n)` on the commuting sequences of kernels, as an algebra homomorphism to
the opposite of the endomorphism algebra: the generator `x i j` acts by the block operator. -/
def act (q : Rˣ) : OqM R q n →ₐ[R] (Module.End R (commSeq R q n))ᵐᵒᵖ :=
  OqM.lift _ (isQMatrix_blkComm q)

theorem act_x (q : Rˣ) (i j : Fin n) :
    act q (OqM.x i j : OqM R q n) = MulOpposite.op (blkComm q i j) :=
  OqM.lift_x _ _ i j

/-- The pairing of `O_q(M_n)` with a commuting sequence of kernels. -/
def pair (q : Rˣ) (G : commSeq R q n) : OqM R q n →ₗ[R] R where
  toFun a := ((MulOpposite.unop (act q a) G : commSeq R q n) : KerSeq R n) 0 Fin.elim0 Fin.elim0
  map_add' a b := by simp
  map_smul' r a := by simp

/-- The pairing of a monomial with a commuting sequence of kernels is the entry of the kernel
at the two words of the monomial. -/
theorem pair_mono (q : Rˣ) : ∀ {m : ℕ} (G : commSeq R q n) (I J : Fin m → Fin n),
    pair q G (OqM.mono I J) = (G : KerSeq R n) m I J
  | 0, G, I, J => by
    have hI : I = Fin.elim0 := Subsingleton.elim _ _
    have hJ : J = Fin.elim0 := Subsingleton.elim _ _
    simp [pair, hI, hJ]
  | m + 1, G, I, J => by
    have h := pair_mono q (blkComm q (I 0) (J 0) G) (Fin.tail I) (Fin.tail J)
    rw [blkComm_apply, Fin.cons_self_tail, Fin.cons_self_tail] at h
    rw [← h, OqM.mono_succ]
    simp [pair, act_x]

/-- The sequence of kernels with a given kernel on the words of length `m` and zero elsewhere. -/
def single (m : ℕ) (G : (Fin m → Fin n) → (Fin m → Fin n) → R) : KerSeq R n :=
  fun m' => if h : m = m' then h ▸ G else 0

theorem single_same (m : ℕ) (G : (Fin m → Fin n) → (Fin m → Fin n) → R) :
    single m G m = G := by
  simp [single]

theorem single_mem {q : Rˣ} {m : ℕ} {G : (Fin m → Fin n) → (Fin m → Fin n) → R}
    (hG : IsComm q G) : single m G ∈ commSeq R q n := by
  intro m'
  by_cases h : m = m'
  · subst h
    rw [single_same]
    exact hG
  · have : single m G m' = 0 := by simp [single, h]
    rw [this]
    exact fun u v _ => CommAt.zero q u v

/-! ### The monomials commute with the exchange operators -/

/-- The matrix of the monomials of degree `m` commutes with the exchange operators. -/
theorem mono_commAt (q : Rˣ) {m : ℕ} (u v : Fin m) (huv : v.val = u.val + 1)
    (I J : Fin m → Fin n) :
    al q (I u) (I v) • (OqM.mono I J : OqM R q n) +
        be q (I u) (I v) • OqM.mono (I ∘ Equiv.swap u v) J =
      al q (J u) (J v) • OqM.mono I J + be q (J u) (J v) • OqM.mono I (J ∘ Equiv.swap u v) :=
  wordMonomial_commAt OqM.isQMatrix_x u v huv I J

/-! ### Duality over a field -/

section Field

variable {k : Type u} [Field k] {n : ℕ}

/-- The coefficient vector of the commutation of the monomials with the exchange operator at the
positions `u`, `v`, at the pair of words `I`, `J`. -/
def relVec (q : kˣ) {m : ℕ} (u v : Fin m) (I J : Fin m → Fin n) :
    (Fin m → Fin n) × (Fin m → Fin n) → k :=
  al q (I u) (I v) • Pi.single (I, J) 1 + be q (I u) (I v) • Pi.single (I ∘ Equiv.swap u v, J) 1 -
    al q (J u) (J v) • Pi.single (I, J) 1 - be q (J u) (J v) • Pi.single (I, J ∘ Equiv.swap u v) 1

/-- Over a field, a family of coefficients that is orthogonal to every kernel commuting with the
exchange operators gives a linear relation among the monomials of `O_q(M_n)`. -/
theorem sum_smul_mono_eq_zero_of_forall {q : kˣ} {m : ℕ}
    {c : (Fin m → Fin n) → (Fin m → Fin n) → k}
    (hc : ∀ G : (Fin m → Fin n) → (Fin m → Fin n) → k, IsComm q G →
      ∑ I, ∑ J, c I J * G I J = 0) :
    ∑ I, ∑ J, c I J • (OqM.mono I J : OqM k q n) = 0 := by
  classical
  let Ψ : ((Fin m → Fin n) × (Fin m → Fin n) → k) →ₗ[k] OqM k q n :=
    Fintype.linearCombination k fun p => OqM.mono p.1 p.2
  let S : Submodule k ((Fin m → Fin n) × (Fin m → Fin n) → k) :=
    Submodule.span k {ρ | ∃ u v : Fin m, v.val = u.val + 1 ∧ ∃ I J, ρ = relVec q u v I J}
  have hS : S ≤ LinearMap.ker Ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨u, v, huv, I, J, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [Ψ, relVec, map_sub, map_add, map_smul, Fintype.linearCombination_apply_single,
      one_smul]
    rw [sub_sub, sub_eq_zero]
    exact mono_commAt q u v huv I J
  have hmem : (fun p : (Fin m → Fin n) × (Fin m → Fin n) => c p.1 p.2) ∈ S := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    let G : (Fin m → Fin n) → (Fin m → Fin n) → k := fun I J => φ (Pi.single (I, J) 1)
    have hG : IsComm q G := by
      intro u v huv I J
      have h := hφ _ (Submodule.subset_span ⟨u, v, huv, I, J, rfl⟩)
      simp only [relVec, map_sub, map_add, map_smul, smul_eq_mul] at h
      linear_combination h
    have hexp : φ (fun p : (Fin m → Fin n) × (Fin m → Fin n) => c p.1 p.2) =
        ∑ I, ∑ J, c I J * G I J := by
      conv_lhs => rw [pi_eq_sum_univ' fun p : (Fin m → Fin n) × (Fin m → Fin n) => c p.1 p.2]
      rw [map_sum, Fintype.sum_prod_type]
      simp only [map_smul, smul_eq_mul, G]
    rw [hexp, hc G hG]
  have h := hS hmem
  rw [LinearMap.mem_ker] at h
  simpa only [Ψ, Fintype.linearCombination_apply, Fintype.sum_prod_type] using h

end Field

end FRT

end QuantumGroup
