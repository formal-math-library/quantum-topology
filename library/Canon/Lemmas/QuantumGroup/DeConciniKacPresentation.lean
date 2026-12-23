/-
The presentation of the De Concini–Kac quantum algebra by its generators and relations.
-/
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators
import Canon.QuantumGroup.DeConciniKacAlgebra

/-!
# The presentation of the De Concini–Kac quantum algebra

The library builds the De Concini–Kac quantum algebra on a torus `K_μ`, `μ` in the root lattice.  De
Concini and Kac present it by generators `E_i`, `F_i`, `K_i`, `K_i⁻¹`, one of each for every simple
root, and the relations of the quantized enveloping algebra with `ζ` for `v`.  The two algebras are
the same.

## Main results

* `QuantumGroup.DeConciniKacAlgebra.existsUnique_algHom_iff_relations`: the algebra is the one which
  the generators and relations present.
-/

open Finset

namespace QuantumGroup.DeConciniKacAlgebra

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ) {B : Type*} [Ring B]
  [Algebra k B]

/-- **The presentation of De Concini and Kac**: elements `e_i`, `f_i`, `κ_i`, `κ'_i` of an algebra
are the images of `E_i`, `F_i`, `K_i`, `K_i⁻¹` under exactly one algebra map if and only if they
satisfy the defining relations.  So the algebra is the one presented by these generators, one of
each for every simple root, and these relations: with `ζ_i = ζ ^ d_i` and the Cartan matrix
`(a_ij)`, the `κ_i` commute with one another and `κ'_i` is inverse to `κ_i`;
`κ_i e_j κ_i⁻¹ = ζ_i ^ a_ij e_j` and `κ_i f_j κ_i⁻¹ = ζ_i ^ (-a_ij) f_j`;
`e_i f_j - f_j e_i = δ_ij (κ_i - κ_i⁻¹) / (ζ_i - ζ_i⁻¹)`; and the quantum Serre relations
`∑ₛ (-1)ˢ [1 - a_ij choose s] x_i ^ (1 - a_ij - s) x_j x_i ^ s = 0` hold for `x = e` and for `x = f`
when `i ≠ j`, the binomial coefficients being taken at `ζ_i`. -/
theorem existsUnique_algHom_iff_relations (e f κ κ' : I → B) :
    (∃! φ : DeConciniKacAlgebra C k ζ →ₐ[k] B, ∀ i,
      φ (E C k ζ i) = e i ∧ φ (F C k ζ i) = f i ∧ φ (K C k ζ i) = κ i ∧ φ (Kinv C k ζ i) = κ' i) ↔
    (∀ i j, κ i * κ j = κ j * κ i) ∧ (∀ i, κ i * κ' i = 1 ∧ κ' i * κ i = 1) ∧
    (∀ i j, κ i * e j * κ' i = ((ζ : k) ^ C.d i) ^ C.cartan i j • e j) ∧
    (∀ i j, κ i * f j * κ' i = ((ζ : k) ^ C.d i) ^ (-C.cartan i j) • f j) ∧
    (∀ i, e i * f i - f i * e i =
      ((ζ : k) ^ C.d i - ((ζ : k) ^ C.d i)⁻¹)⁻¹ • (κ i - κ' i)) ∧
    (∀ i j, i ≠ j → e i * f j - f j * e i = 0) ∧
    ∀ x ∈ ({e, f} : Set (I → B)), ∀ i j, i ≠ j → ∀ n : ℕ, (n : ℤ) = 1 - C.cartan i j →
      ∑ s ∈ range (n + 1),
        ((-1 : k) ^ s * qBinomial (ζ ^ C.d i) n s) • (x i ^ (n - s) * x j * x i ^ s) = 0 := by
  have hn : ∀ {i j : I}, i ≠ j → ∀ n : ℕ, (n : ℤ) = 1 - C.cartan i j ↔ n = C.serreExp i j := by
    intro i j hij n
    have := C.cartan_nonpos i j hij
    simp only [CartanDatum.serreExp]
    omega
  constructor
  · rintro ⟨φ, hφ, -⟩
    obtain rfl : φ ∘ E C k ζ = e := funext fun i => (hφ i).1
    obtain rfl : φ ∘ F C k ζ = f := funext fun i => (hφ i).2.1
    obtain rfl : φ ∘ K C k ζ = κ := funext fun i => (hφ i).2.2.1
    obtain rfl : φ ∘ Kinv C k ζ = κ' := funext fun i => (hφ i).2.2.2
    have hKK (i j : I) : K C k ζ i * K C k ζ j = K C k ζ j * K C k ζ i := Uq.K_comm _ _
    have hK (i : I) : K C k ζ i * Kinv C k ζ i = 1 := Uq.K_mul_K_neg _
    have hK' (i : I) : Kinv C k ζ i * K C k ζ i = 1 := Uq.K_neg_mul_K _
    have hE (i j : I) : K C k ζ i * E C k ζ j * Kinv C k ζ i =
        (((ζ ^ C.d i) ^ C.cartan i j : kˣ) : k) • E C k ζ j := Uq.K_single_mul_E_mul_K_neg i j
    have hF (i j : I) : K C k ζ i * F C k ζ j * Kinv C k ζ i =
        (((ζ ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) • F C k ζ j := Uq.K_single_mul_F_mul_K_neg i j
    have hEF (i : I) : E C k ζ i * F C k ζ i - F C k ζ i * E C k ζ i =
        (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k))⁻¹ • (K C k ζ i - Kinv C k ζ i) :=
      Uq.E_mul_F_sub i
    have hEF' {i j : I} (h : i ≠ j) : E C k ζ i * F C k ζ j = F C k ζ j * E C k ζ i :=
      Uq.E_mul_F_comm h
    have hsE {i j : I} (h : i ≠ j) :
        qSerre k (ζ ^ C.d i) (C.serreExp i j) (E C k ζ i) (E C k ζ j) = 0 := Uq.qSerre_E h
    have hsF {i j : I} (h : i ≠ j) :
        qSerre k (ζ ^ C.d i) (C.serreExp i j) (F C k ζ i) (F C k ζ j) = 0 := Uq.qSerre_F h
    refine ⟨fun i j => ?_, fun i => ⟨?_, ?_⟩, fun i j => ?_, fun i j => ?_, fun i => ?_,
      fun i j hij => ?_, ?_⟩
    · simpa using congrArg φ (hKK i j)
    · simpa using congrArg φ (hK i)
    · simpa using congrArg φ (hK' i)
    · simpa using congrArg φ (hE i j)
    · simpa using congrArg φ (hF i j)
    · simpa using congrArg φ (hEF i)
    · simpa [sub_eq_zero] using congrArg φ (hEF' hij)
    · rintro x (rfl | rfl) i j hij n h <;> obtain rfl := (hn hij n).1 h
      · simpa [qSerre] using congrArg φ (hsE hij)
      · simpa [qSerre] using congrArg φ (hsF hij)
  · rintro ⟨hκ, hinv, he, hf, hef, hef', hs⟩
    let u : I → Bˣ := fun i => ⟨κ i, κ' i, (hinv i).1, (hinv i).2⟩
    have hi (i : I) : (((u i)⁻¹ : Bˣ) : B) = κ' i := rfl
    have hu (i j : I) : u i * u j = u j * u i := Units.ext (hκ i j)
    have hue (i j : I) : (u i : B) * e j * (((u i)⁻¹ : Bˣ) : B) =
        (((ζ ^ C.d i) ^ C.cartan i j : kˣ) : k) • e j := by
      simpa [hi, u] using he i j
    have huf (i j : I) : (u i : B) * f j * (((u i)⁻¹ : Bˣ) : B) =
        (((ζ ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) • f j := by
      simpa [hi, u] using hf i j
    have huef (i : I) : e i * f i - f i * e i =
        (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
          ((u i : B) - (((u i)⁻¹ : Bˣ) : B)) := by
      simpa [hi, u] using hef i
    have huef' (i j : I) (hij : i ≠ j) : e i * f j = f j * e i := sub_eq_zero.1 (hef' i j hij)
    have hse (i j : I) (hij : i ≠ j) : qSerre k (ζ ^ C.d i) (C.serreExp i j) (e i) (e j) = 0 :=
      hs e (.inl rfl) i j hij _ ((hn hij _).2 rfl)
    have hsf (i j : I) (hij : i ≠ j) : qSerre k (ζ ^ C.d i) (C.serreExp i j) (f i) (f j) = 0 :=
      hs f (.inr rfl) i j hij _ ((hn hij _).2 rfl)
    let φ : DeConciniKacAlgebra C k ζ →ₐ[k] B :=
      Uq.liftRootLattice e f u hu hue huf huef huef' hse hsf
    have hφE (i : I) : φ (E C k ζ i) = e i := Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i
    have hφF (i : I) : φ (F C k ζ i) = f i := Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i
    have hφK (i : I) : φ (K C k ζ i) = κ i := Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i
    refine ⟨φ, fun i => ⟨hφE i, hφF i, hφK i, ?_⟩, fun ψ hψ =>
      Uq.hom_ext_rootLattice (fun i => (hψ i).1.trans (hφE i).symm)
        (fun i => (hψ i).2.1.trans (hφF i).symm) fun i => (hψ i).2.2.1.trans (hφK i).symm⟩
    have h : κ i * φ (Kinv C k ζ i) = 1 := by
      rw [← hφK, ← map_mul]
      exact (congrArg φ (Uq.K_mul_K_neg (Finsupp.single i 1))).trans (map_one φ)
    calc φ (Kinv C k ζ i) = κ' i * (κ i * φ (Kinv C k ζ i)) := by
          rw [← mul_assoc, (hinv i).2, one_mul]
      _ = κ' i := by rw [h, mul_one]

end QuantumGroup.DeConciniKacAlgebra
