/-
The defining relations of the quantum affine algebra and the subalgebra on the finite nodes.
-/
import Canon.QuantumGroup.QuantumAffine
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Data.Finsupp.BigOperators

/-!
# The quantum affine algebra: relations and universal property

* the images in `QuantumGroup.QuantumAffine C q` of the defining relations;
* `QuantumAffine.lift`: the universal property;
* `QuantumAffine.kUnit`, `QuantumAffine.kMonomial`: the monomials in the `k_i^{±1}`;
* the relations of the finite quantum group for the `x^±_{i,0}` and `k_i^{±1}`, which give the map
  from the finite quantum group.
-/

namespace QuantumGroup

namespace QuantumAffine

open FreeAlgebra

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}

/-- Related words have the same image. -/
theorem mk_eq_of_rel {u v : FreeAlgebra ℂ (Gen I)} (h : Rel C q u v) : mk C q u = mk C q v :=
  RingQuot.mkAlgHom_rel ℂ h

/-- The quotient map is surjective. -/
theorem mk_surjective : Function.Surjective (mk C q) :=
  RingQuot.mkAlgHom_surjective ℂ _

section lift

variable {B : Type*} [Semiring B] [Algebra ℂ B]

/-- The universal property: values on the generators that respect the relations give an algebra
map out of the quantum affine algebra. -/
noncomputable def lift (g : Gen I → B)
    (hg : ∀ u v, Rel C q u v → FreeAlgebra.lift ℂ g u = FreeAlgebra.lift ℂ g v) :
    QuantumAffine C q →ₐ[ℂ] B :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ g, hg⟩

/-- The lift on the image of a word is the lift of the word. -/
@[simp]
theorem lift_mk (g : Gen I → B)
    (hg : ∀ u v, Rel C q u v → FreeAlgebra.lift ℂ g u = FreeAlgebra.lift ℂ g v)
    (u : FreeAlgebra ℂ (Gen I)) : lift g hg (mk C q u) = FreeAlgebra.lift ℂ g u :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- An algebra map out of the quantum affine algebra is determined by the generators. -/
theorem algHom_ext {f g : QuantumAffine C q →ₐ[ℂ] B}
    (h : ∀ a : Gen I, f (mk C q (ι ℂ a)) = g (mk C q (ι ℂ a))) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext a
  exact h a

end lift

section relations

/-- `k_i^s k_i^{-s} = 1`. -/
theorem k_mul_k_neg (s : ℤˣ) (i : I) : k C q s i * k C q (-s) i = 1 := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeK s i * freeK (-s) i) (v := 1)
    (.inr <| .inr <| .inl ⟨s, i, rfl, rfl⟩)
  rwa [map_mul, map_one] at this

/-- The `k_i` commute. -/
theorem k_mul_k_comm (i j : I) : k C q 1 i * k C q 1 j = k C q 1 j * k C q 1 i := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeK 1 i * freeK 1 j)
    (v := freeK 1 j * freeK 1 i) (.inr <| .inr <| .inr <| .inl ⟨i, j, rfl, rfl⟩)
  rwa [map_mul, map_mul] at this

/-- `k_i x^s_{j,r} = q_i^{s a_ij} x^s_{j,r} k_i`. -/
theorem k_mul_x (s : ℤˣ) (i j : I) (r : ℤ) :
    k C q 1 i * x C q s j r =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x C q s j r * k C q 1 i) := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeK 1 i * freeX s j r)
    (v := ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j r * freeK 1 i))
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, j, r, rfl, rfl⟩)
  rwa [map_smul, map_mul, map_mul] at this

/-- `x^+_{i,r}` and `x^-_{j,l}` commute for `i ≠ j`. -/
theorem x_mul_x_of_ne {i j : I} (hij : i ≠ j) (r l : ℤ) :
    x C q 1 i r * x C q (-1) j l = x C q (-1) j l * x C q 1 i r := by
  have := mk_eq_of_rel (C := C) (q := q)
    (u := freeX 1 i r * freeX (-1) j l - freeX (-1) j l * freeX 1 i r) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, j, r, l, hij, rfl, rfl⟩)
  rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at this
  exact this

/-- The exponential series starts with `1`. -/
theorem expCoeff_zero {A : Type*} [Ring A] [Algebra ℂ A] (a : ℕ → A) : expCoeff a 0 = 1 := by
  simp [expCoeff]

/-- `φ^s_{i,0} = k_i^s`. -/
theorem phi_zero (s : ℤˣ) (i : I) : phi C q s i 0 = k C q s i := by
  simp [phi, k, freePhi, expCoeff_zero]

/-- The commutator of `x^+_{i,0}` and `x^-_{i,0}`. -/
theorem x_zero_commutator (i : I) :
    x C q 1 i 0 * x C q (-1) i 0 - x C q (-1) i 0 * x C q 1 i 0 =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • (k C q 1 i - k C q (-1) i) := by
  have := mk_eq_of_rel (C := C) (q := q)
    (u := freeX 1 i 0 * freeX (-1) i 0 - freeX (-1) i 0 * freeX 1 i 0)
    (v := ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (freeCPow (0 - 0) * freePhi C q 1 i (0 + 0) -
        freeCPow (0 - 0) * freePhi C q (-1) i (0 + 0)))
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, 0, 0, rfl, rfl⟩)
  simpa [x, k, freePhi, expCoeff_zero, freeCPow] using this

/-- A permutation of a constant sequence changes nothing, so the Drinfeld–Serre relation at
`r = 0`, `l = 0` is `m!` times the quantum Serre relation. -/
theorem qSerre_x_zero (s : ℤˣ) {i j : I} (hij : i ≠ j) :
    qSerre ℂ (qPow C q i) (C.serreExp i j) (x C q s i 0) (x C q s j 0) = 0 := by
  have h := mk_eq_of_rel (C := C) (q := q)
    (u := freeSerre C q s i j (m := C.serreExp i j) (fun _ => 0) 0) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨s, i, j, fun _ => 0, 0, hij, rfl, rfl⟩)
  rw [map_zero] at h
  set m := C.serreExp i j
  have key : mk C q (freeSerre C q s i j (m := m) (fun _ => 0) 0) =
      (m.factorial : ℂ) • ((-1 : ℂ) ^ m • qSerre ℂ (qPow C q i) m (x C q s i 0) (x C q s j 0)) := by
    simp only [freeSerre, List.ofFn_const, List.take_replicate, List.drop_replicate,
      List.prod_replicate, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, map_sum, map_smul, map_mul, map_pow]
    congr 1
    rw [qSerre, Finset.smul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ m := Finset.mem_range_succ_iff.1 ht
    have h1 : m + 1 - 1 - t = m - t := by omega
    rw [h1, smul_smul, qBinomial_symm (qPow C q i) ht']
    have h2 : m - (m - t) = t := by omega
    rw [min_eq_left (Nat.sub_le m t), h2]
    refine congrArg₂ (fun a b => a • b) ?_ rfl
    have h3 : (-1 : ℂ) ^ m = (-1) ^ (m - t) * (-1) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel ht']
    rw [h3, mul_assoc, ← mul_assoc ((-1 : ℂ) ^ t), ← pow_add, ← two_mul, pow_mul]
    simp
  rw [key] at h
  simpa [smul_eq_zero, Nat.factorial_ne_zero] using h

end relations

section kMonomial

variable (C q) in
/-- The generator `k_i` as a unit. -/
noncomputable def kUnit (i : I) : (QuantumAffine C q)ˣ where
  val := k C q 1 i
  inv := k C q (-1) i
  val_inv := k_mul_k_neg 1 i
  inv_val := by simpa using k_mul_k_neg (C := C) (q := q) (-1) i

/-- The units `k_i` commute, with all their integer powers. -/
theorem kUnit_zpow_comm (i j : I) (a b : ℤ) :
    Commute (kUnit C q i ^ a) (kUnit C q j ^ b) :=
  Commute.zpow_zpow (Units.ext (k_mul_k_comm i j)) a b

variable (C q) in
/-- The monomial `∏ k_i ^ μ_i`. -/
noncomputable def kMonomial (μ : I →₀ ℤ) : (QuantumAffine C q)ˣ :=
  μ.support.noncommProd (fun i => kUnit C q i ^ μ i)
    fun i _ j _ _ => kUnit_zpow_comm i j _ _

/-- The monomial can be taken over any finite set that contains the support. -/
theorem kMonomial_eq {μ : I →₀ ℤ} {S : Finset I} (hS : μ.support ⊆ S) :
    kMonomial C q μ =
      S.noncommProd (fun i => kUnit C q i ^ μ i) fun i _ j _ _ => kUnit_zpow_comm i j _ _ := by
  classical
  induction S using Finset.strongInduction generalizing μ with
  | _ S ih =>
    by_cases h : μ.support = S
    · subst h; rfl
    · obtain ⟨a, haS, ha⟩ := Finset.exists_of_ssubset (hS.ssubset_of_ne h)
      rw [← Finset.noncommProd_erase_mul S haS _ fun i _ j _ _ => kUnit_zpow_comm i j _ _,
        ← ih (S.erase a) (Finset.erase_ssubset haS) (Finset.subset_erase.2 ⟨hS, ha⟩),
        Finsupp.notMem_support_iff.1 ha, zpow_zero, mul_one]

/-- The monomial of zero is `1`. -/
@[simp]
theorem kMonomial_zero : kMonomial C q (0 : I →₀ ℤ) = 1 := by
  simp [kMonomial]

/-- The monomial of a sum is the product of the monomials. -/
theorem kMonomial_add (μ ν : I →₀ ℤ) :
    kMonomial C q (μ + ν) = kMonomial C q μ * kMonomial C q ν := by
  classical
  rw [kMonomial_eq (S := μ.support ∪ ν.support) Finsupp.support_add,
    kMonomial_eq (μ := μ) (S := μ.support ∪ ν.support) Finset.subset_union_left,
    kMonomial_eq (μ := ν) (S := μ.support ∪ ν.support) Finset.subset_union_right]
  have h := Finset.noncommProd_mul_distrib (s := μ.support ∪ ν.support)
    (fun i => kUnit C q i ^ μ i) (fun i => kUnit C q i ^ ν i)
    (fun i _ j _ _ => kUnit_zpow_comm i j _ _) (fun i _ j _ _ => kUnit_zpow_comm i j _ _)
    (fun i _ j _ _ => kUnit_zpow_comm i j _ _)
  rw [← h]
  exact Finset.noncommProd_congr rfl (fun i _ => by simp [zpow_add]) _

/-- The monomial of a unit vector is `k_i`. -/
@[simp]
theorem kMonomial_single (i : I) (n : ℤ) :
    kMonomial C q (Finsupp.single i n) = kUnit C q i ^ n := by
  classical
  rw [kMonomial_eq (S := {i}) Finsupp.support_single_subset, Finset.noncommProd_singleton,
    Finsupp.single_eq_same]

/-- A unit that scales `x` scales it by the powers. -/
theorem units_zpow_mul {B : Type*} [Ring B] [Algebra ℂ B] {u : Bˣ} {b : B} {c : ℂˣ}
    (h : (u : B) * b = (c : ℂ) • (b * u)) (n : ℤ) :
    ((u ^ n : Bˣ) : B) * b = ((c ^ n : ℂˣ) : ℂ) • (b * ((u ^ n : Bˣ) : B)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Units.val_mul, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, Units.val_mul, mul_comm (c : ℂ)]
  | pred n ih =>
    have h' : ((u⁻¹ : Bˣ) : B) * b = ((c⁻¹ : ℂˣ) : ℂ) • (b * ((u⁻¹ : Bˣ) : B)) := by
      have := congrArg (fun z => ((u⁻¹ : Bˣ) : B) * z * ((u⁻¹ : Bˣ) : B)) h
      simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, Units.inv_mul, one_mul,
        Units.mul_inv_cancel_right] at this
      rw [this, smul_smul, Units.inv_mul, one_smul]
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, mul_assoc, h', mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, Units.val_mul, mul_comm ((c⁻¹ : ℂˣ) : ℂ)]

/-- `k^μ x^s_{j,r} = q^{s (μ, α_j)} x^s_{j,r} k^μ`. -/
theorem kMonomial_mul_x (μ : I →₀ ℤ) (s : ℤˣ) (j : I) (r : ℤ) :
    (kMonomial C q μ : QuantumAffine C q) * x C q s j r =
      ((q ^ ((s : ℤ) * (RootDatum.rootLattice C).pairing j μ) : ℂˣ) : ℂ) •
        (x C q s j r * (kMonomial C q μ : QuantumAffine C q)) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν =>
    rw [kMonomial_add, Units.val_mul, mul_assoc, hν, mul_smul_comm, ← mul_assoc, hμ,
      smul_mul_assoc, smul_smul, mul_assoc, ← Units.val_mul, ← zpow_add, map_add, mul_add,
      add_comm]
  | single i n =>
    rw [kMonomial_single, units_zpow_mul (c := qPow C q i ^ ((s : ℤ) * C.cartan i j))
      (show ((kUnit C q i : (QuantumAffine C q)ˣ) : QuantumAffine C q) * x C q s j r = _ from
        k_mul_x s i j r) n]
    congr 2
    simp only [qPow, RootDatum.rootLattice, LatticeDatum.pairing_mk, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, smul_eq_mul, ← zpow_natCast q (C.d i), ← zpow_mul]
    congr 1
    ring

end kMonomial

end QuantumAffine

end QuantumGroup
