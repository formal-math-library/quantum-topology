import Canon.Lemmas.QuantumMatrix.FRT
import Canon.Lemmas.Hecke.Basic
import Canon.Comodule.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The tensor powers of the vector comodule of `O_q(M_n)` and the Hecke algebra

The free module `W_m` on the words `Fin m → Fin n` is a right comodule over the quantum matrix
bialgebra `O_q(M_n)`, with coaction `e_J ↦ ∑ I, e_I ⊗ x_{IJ}`; it is the
`m`-th tensor power of the vector comodule. The Hecke algebra with parameter `q ^ 2` acts on `W_m`
by `HeckeAlgebraB.TensorRep.rep (q ^ 2) q (fun _ => q ^ 2)`.

## Main results

* `QuantumGroup.FRT.kernel`, `QuantumGroup.FRT.ofKernel`: endomorphisms of `W_m` and their
  kernels; `QuantumGroup.FRT.isComm_kernel_iff`: the kernel commutes with the exchange operators
  exactly when the endomorphism commutes with the generators of the Hecke algebra.
* `QuantumGroup.FRT.exists_linearMap_mono_eq`: an endomorphism commuting with the Hecke algebra
  gives a functional on `O_q(M_n)` whose values on the monomials of degree `m` are its matrix
  coefficients; `QuantumGroup.FRT.sum_smul_mono_eq_zero_of_forall_commute` (over a field): these
  functionals detect the linear relations among the monomials of degree `m`.
* `QuantumGroup.FRT.heckeRange`: the image of the Hecke algebra in the endomorphisms of `W_m`.
-/

universe u

open scoped TensorProduct

open HeckeAlgebraB.TensorRep (bas op posL posR)

noncomputable section

namespace QuantumGroup

namespace FRT

section Kernel

variable {R : Type u} [CommRing R] {n m : ℕ}

/-- The kernel of an endomorphism `g` of the free module on the words of length `m`: `kernel g I J`
is the coefficient of the word `I` in the image of the word `J`. -/
def kernel (g : Module.End R ((Fin m → Fin n) →₀ R)) : (Fin m → Fin n) → (Fin m → Fin n) → R :=
  fun I J => g (bas J) I

/-- The endomorphism of the free module on the words of length `m` with a given kernel. -/
def ofKernel (G : (Fin m → Fin n) → (Fin m → Fin n) → R) :
    Module.End R ((Fin m → Fin n) →₀ R) :=
  Finsupp.linearCombination R fun J => Finsupp.equivFunOnFinite.symm fun I => G I J

theorem ofKernel_bas (G : (Fin m → Fin n) → (Fin m → Fin n) → R) (J : Fin m → Fin n) :
    ofKernel G (bas J) = Finsupp.equivFunOnFinite.symm fun I => G I J := by
  simp [ofKernel, bas]

@[simp]
theorem kernel_ofKernel (G : (Fin m → Fin n) → (Fin m → Fin n) → R) : kernel (ofKernel G) = G := by
  funext I J
  simp [kernel, ofKernel_bas]

@[simp]
theorem ofKernel_kernel (g : Module.End R ((Fin m → Fin n) →₀ R)) : ofKernel (kernel g) = g := by
  apply HeckeAlgebraB.TensorRep.hom_ext_bas
  intro J
  rw [ofKernel_bas]
  ext I
  simp [kernel]

theorem kernel_injective :
    Function.Injective (kernel : Module.End R ((Fin m → Fin n) →₀ R) → _) :=
  Function.LeftInverse.injective ofKernel_kernel

/-- The kernel of an endomorphism commutes with the exchange operator at two positions exactly
when the endomorphism commutes with the exchange operator. -/
theorem commAt_kernel_iff (q : Rˣ) (g : Module.End R ((Fin m → Fin n) →₀ R)) (u v : Fin m) :
    CommAt q (kernel g) u v ↔
      Commute (op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) u v) g := by
  have h1 : ∀ I J : Fin m → Fin n,
      kernel (op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) u v * g) I J =
        al q (I u) (I v) * kernel g I J + be q (I u) (I v) * kernel g (I ∘ Equiv.swap u v) J :=
    fun I J => HeckeAlgebraB.TensorRep.op_apply _ _ _ u v (g (bas J)) I
  have h2 : ∀ I J : Fin m → Fin n,
      kernel (g * op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) u v) I J =
        al q (J u) (J v) * kernel g I J + be q (J u) (J v) * kernel g I (J ∘ Equiv.swap u v) :=
    fun I J => by
      rw [kernel, Module.End.mul_apply, HeckeAlgebraB.TensorRep.op_bas]
      simp [kernel]
  constructor
  · intro h
    apply kernel_injective
    funext I J
    rw [h1, h2]
    exact h I J
  · intro h I J
    rw [← h1, ← h2, h.eq]

/-- The kernel of an endomorphism commutes with the exchange operators at all pairs of
neighbouring positions exactly when the endomorphism commutes with the images of the generators
of the Hecke algebra. -/
theorem isComm_kernel_iff (q : Rˣ) (g : Module.End R ((Fin m → Fin n) →₀ R)) :
    IsComm q (kernel g) ↔ ∀ i : Fin (m - 1),
      Commute (op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) (posL i) (posR i)) g := by
  constructor
  · intro h i
    exact (commAt_kernel_iff q g _ _).1 (h (posL i) (posR i) rfl)
  · intro h u v huv
    have hu : u.val < m - 1 := by
      have := v.isLt
      omega
    have e1 : posL (⟨u.val, hu⟩ : Fin (m - 1)) = u := Fin.ext rfl
    have e2 : posR (⟨u.val, hu⟩ : Fin (m - 1)) = v := Fin.ext huv.symm
    have := (commAt_kernel_iff q g _ _).2 (h ⟨u.val, hu⟩)
    rwa [e1, e2] at this

/-- The functional on `O_q(M_n)` attached to an endomorphism `ψ` of the free module on the words
of length `m` that commutes with the generators of the Hecke algebra: it sends the monomial of
the words `I`, `J` of length `m` to the coefficient of `I` in `ψ (e_J)`, and it vanishes on the
parts of the other degrees. Over any commutative ring. -/
theorem exists_linearMap_mono_eq (q : Rˣ) (ψ : Module.End R ((Fin m → Fin n) →₀ R))
    (hψ : ∀ i : Fin (m - 1),
      Commute (op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) (posL i) (posR i)) ψ) :
    ∃ ℓ : OqM R q n →ₗ[R] R, (∀ I J : Fin m → Fin n, ℓ (OqM.mono I J) = ψ (bas J) I) ∧
      ∀ m' : ℕ, m' ≠ m → ∀ a ∈ OqM.degree R q n m', ℓ a = 0 := by
  refine ⟨pair q ⟨single m (kernel ψ), single_mem ((isComm_kernel_iff q ψ).2 hψ)⟩,
    fun I J => ?_, fun m' hm' a ha => ?_⟩
  · rw [pair_mono]
    simp only [single_same]
    rfl
  · rw [OqM.degree_eq_span_mono] at ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      rw [pair_mono]
      simp [single, Ne.symm hm']
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, ha, smul_zero]

end Kernel

section Field

variable {k : Type u} [Field k] {n : ℕ}

/-- Over a field, a family of coefficients that is orthogonal to every endomorphism commuting
with the generators of the Hecke algebra gives a linear relation among the monomials of degree `m`
of `O_q(M_n)`. -/
theorem sum_smul_mono_eq_zero_of_forall_commute (q : kˣ) {m : ℕ}
    {c : (Fin m → Fin n) → (Fin m → Fin n) → k}
    (hc : ∀ ψ : Module.End k ((Fin m → Fin n) →₀ k),
      (∀ i : Fin (m - 1),
        Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) ψ) →
      ∑ I, ∑ J, c I J * ψ (bas J) I = 0) :
    ∑ I, ∑ J, c I J • (OqM.mono I J : OqM k q n) = 0 := by
  refine sum_smul_mono_eq_zero_of_forall fun G hG => ?_
  have h := hc (ofKernel G) ((isComm_kernel_iff q _).1 (by rw [kernel_ofKernel]; exact hG))
  have e : ∀ I J : Fin m → Fin n, ofKernel G (bas J) I = G I J := fun I J =>
    congrFun (congrFun (kernel_ofKernel G) I) J
  simpa only [e] using h

/-- The image of the Hecke algebra with parameter `q ^ 2` in the endomorphisms of the free module
on the words of length `m`. -/
def heckeRange (q : kˣ) (n m : ℕ) : Subalgebra k (Module.End k ((Fin m → Fin n) →₀ k)) :=
  (HeckeAlgebraB.TensorRep.rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2)
    (sq q.1).symm (fun _ => Or.inl rfl) m).range

theorem heckeRange_eq_adjoin (q : kˣ) (n m : ℕ) :
    heckeRange q n m = Algebra.adjoin k (Set.range fun i : Fin (m - 1) =>
      op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) := by
  rw [heckeRange, ← Algebra.map_top, ← HeckeAlgebraB.adjoin_range_T, AlgHom.map_adjoin,
    ← Set.range_comp]
  congr 2
  funext i
  exact HeckeAlgebraB.TensorRep.rep_T _ _ _ _ _ i

/-- An endomorphism lies in the commutant of the image of the Hecke algebra exactly when it
commutes with the exchange operators at neighbouring positions. -/
theorem mem_centralizer_heckeRange_iff (q : kˣ) {m : ℕ}
    (g : Module.End k ((Fin m → Fin n) →₀ k)) :
    g ∈ Subalgebra.centralizer k (heckeRange q n m : Set (Module.End k ((Fin m → Fin n) →₀ k))) ↔
      ∀ i : Fin (m - 1),
        Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) g := by
  rw [heckeRange_eq_adjoin, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h i
    exact h _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  · intro h a ha
    have hle : Algebra.adjoin k (Set.range fun i : Fin (m - 1) =>
        op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) ≤
          Subalgebra.centralizer k {g} := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact (h i).eq.symm
    exact ((Subalgebra.mem_centralizer_iff k).1 (hle ha) g rfl).symm

end Field

end FRT

end QuantumGroup
