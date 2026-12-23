/-
The torus relations of the specialised form of a lattice datum.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeDecomposition

/-!
# The torus relations of the specialised form

In the De Concini–Kac form of a lattice datum modulo `v - ζ` a torus element `K_x` commutes with
the products of the `E_i` and with those of the `F_i` up to a power of `ζ`.

## Main results

* `Uq.latticeSpecialization.K_mul_E`, `Uq.latticeSpecialization.K_mul_F`
* `Uq.latticeSpecialization.K_mul_of_mem_span_E`, `Uq.latticeSpecialization.K_mul_of_mem_span_F`
-/

noncomputable section

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ k : Type*} [AddCommGroup Λ] {C : CartanDatum I} [Field k] {R : LatticeDatum C Λ}
  {ζ : kˣ}

/-- Scaling by a power of the variable becomes scaling by the power of `ζ`. -/
theorem mk_eq_zpow_smul {n : ℤ} {x y : deConciniKacFormBase k R}
    (h : (y : Uq (RatFunc k) (genericParameter k) R) =
      ((genericParameter k ^ n : (RatFunc k)ˣ) : RatFunc k) • (x : Uq _ _ _)) :
    mk k R ζ y = ((ζ ^ n : kˣ) : k) • mk k R ζ x := by
  have key {m : ℕ} {x y : deConciniKacFormBase k R}
      (h : (y : Uq (RatFunc k) (genericParameter k) R) =
        ((genericParameter k ^ m : (RatFunc k)ˣ) : RatFunc k) • (x : Uq _ _ _)) :
      mk k R ζ y = ((ζ ^ m : kˣ) : k) • mk k R ζ x := by
    have e : y = deConciniKacParameter k R ^ m * x := Subtype.ext <| h.trans <| by
      rw [Algebra.smul_def, Units.val_pow_eq_pow_val, map_pow]
      rfl
    rw [e, map_mul, map_pow, mk_parameter, ← map_pow, ← Algebra.smul_def, Units.val_pow_eq_pow_val]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact key h
  · rw [zpow_neg] at h ⊢
    rw [key (x := y) (y := x) (m := m) ((inv_smul_eq_iff (g := genericParameter k ^ m)).1 h.symm),
      smul_smul, ← Units.val_mul]
    simp

variable (x : Λ)

/-- `K_x E_i = ζ ^ (x, α_i) E_i K_x`. -/
theorem K_mul_E (i : I) :
    K k R ζ x * E k R ζ i = ((ζ ^ R.pairing i x : kˣ) : k) • (E k R ζ i * K k R ζ x) := by
  rw [K, E, ← map_mul, ← map_mul]
  exact mk_eq_zpow_smul (Uq.K_mul_E x i)

/-- `K_x F_i = ζ ^ (-(x, α_i)) F_i K_x`. -/
theorem K_mul_F (i : I) :
    K k R ζ x * F k R ζ i = ((ζ ^ (-R.pairing i x) : kˣ) : k) • (F k R ζ i * K k R ζ x) := by
  rw [K, F, ← map_mul, ← map_mul]
  exact mk_eq_zpow_smul (Uq.K_mul_F x i)

/-- The exponents of a product. -/
private theorem sum_map_pairing (w : List I) : (w.map fun i => R.pairing i x).sum =
    (w.map fun i => Finsupp.single i 1).sum.sum fun i n => n • R.pairing i x := by
  induction w with
  | nil => simp
  | cons i w hw =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hw,
      Finsupp.sum_add_index' (h := fun i n => n • R.pairing i x) (by simp) (by simp [add_mul]),
      Finsupp.sum_single_index (by simp), one_smul]

variable {ν : I →₀ ℕ} {u : latticeSpecialization k R ζ}

/-- `K_x u = ζ ^ (x, ν) u K_x` if `u` is a sum of products of the `E_i` of degree `ν`. -/
theorem K_mul_of_mem_span_E (hu : u ∈ Submodule.span k {u | ∃ w : List I,
    (w.map fun i => Finsupp.single i 1).sum = ν ∧ (w.map (E k R ζ)).prod = u}) :
    K k R ζ x * u = ((ζ ^ ν.sum fun i n => n • R.pairing i x : kˣ) : k) • (u * K k R ζ x) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl, rfl⟩ := hu
    rw [← sum_map_pairing]
    induction w with
    | nil => simp
    | cons i w hw =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc, K_mul_E,
        smul_mul_assoc, mul_assoc, hw, mul_smul_comm, smul_smul, mul_assoc, zpow_add, Units.val_mul]
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add, hu, hv, add_mul, smul_add]
  | smul c u _ hu => rw [mul_smul_comm, hu, smul_mul_assoc, smul_comm]

/-- `K_x u = ζ ^ (-(x, ν)) u K_x` if `u` is a sum of products of the `F_i` of degree `-ν`. -/
theorem K_mul_of_mem_span_F (hu : u ∈ Submodule.span k {u | ∃ w : List I,
    (w.map fun i => Finsupp.single i 1).sum = ν ∧ (w.map (F k R ζ)).prod = u}) :
    K k R ζ x * u = ((ζ ^ (-ν.sum fun i n => n • R.pairing i x) : kˣ) : k) • (u * K k R ζ x) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl, rfl⟩ := hu
    rw [← sum_map_pairing]
    induction w with
    | nil => simp
    | cons i w hw =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, ← mul_assoc, K_mul_F,
        smul_mul_assoc, mul_assoc, hw, mul_smul_comm, smul_smul, mul_assoc, neg_add, zpow_add,
        Units.val_mul]
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add, hu, hv, add_mul, smul_add]
  | smul c u _ hu => rw [mul_smul_comm, hu, smul_mul_assoc, smul_comm]

end QuantumGroup.Uq.latticeSpecialization
