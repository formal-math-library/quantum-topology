/-
The standard odd symplectic structure on a space with Darboux coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.Derivatives
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.OddSymplectic

/-!
# The standard odd symplectic structure

The supermanifold `ℝ^{n|n}` with coordinates `xⁱ`, `ξᵢ` has the odd symplectic structure for which
these are Darboux coordinates, for any degrees of `xⁱ` and `ξᵢ` with sum `-1`.

## Main definitions

* `QuantisationTheory.BVBFV.standardStructure d`: this structure, `d i` being the degree of `xⁱ`.
-/

open TopologicalSpace Supermanifold

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {V V' : Opens (EuclideanSpace ℝ (Fin n))}

/-- The antibracket with Darboux coordinates `xⁱ`, `ξᵢ`. -/
def standardBracket : domainAlgebra n n V →ₗ[ℝ] domainAlgebra n n V →ₗ[ℝ] domainAlgebra n n V :=
  ∑ i, ((LinearMap.mul ℝ _).compl₁₂ (evenDeriv i) (oddDeriv i) -
    (LinearMap.mul ℝ _).compl₁₂ ((domainAlgebra n n V).parity.toLinearMap ∘ₗ oddDeriv i)
      (evenDeriv i))

theorem standardBracket_apply (a b : domainAlgebra n n V) : standardBracket a b =
    ∑ i, (evenDeriv i a * oddDeriv i b -
      (domainAlgebra n n V).parity (oddDeriv i a) * evenDeriv i b) := by
  simp [standardBracket, LinearMap.sum_apply]

theorem parity_standardBracket (a b : domainAlgebra n n V) :
    (domainAlgebra n n V).parity (standardBracket a b) =
      -standardBracket ((domainAlgebra n n V).parity a) ((domainAlgebra n n V).parity b) := by
  rw [standardBracket_apply, standardBracket_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_mul, map_mul, parity_evenDeriv, parity_oddDeriv, parity_evenDeriv,
    parity_oddDeriv i ((domainAlgebra n n V).parity a), SuperCommAlgebra.parity_parity,
    SuperCommAlgebra.parity_parity]
  noncomm_ring

theorem standardBracket_comm_of_even {a : domainAlgebra n n V} (b : domainAlgebra n n V)
    (ha : (domainAlgebra n n V).parity a = a) :
    standardBracket a b = standardBracket ((domainAlgebra n n V).parity b) a := by
  rw [standardBracket_apply, standardBracket_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hE := parity_evenDeriv i a
  have hO := parity_oddDeriv i a
  rw [ha] at hE hO
  rw [(domainAlgebra n n V).even_comm _ _ hE, hO, neg_mul, (domainAlgebra n n V).odd_comm _ _ hO,
    parity_oddDeriv, SuperCommAlgebra.parity_parity, parity_evenDeriv]
  noncomm_ring

theorem standardBracket_comm_of_odd {a : domainAlgebra n n V} (b : domainAlgebra n n V)
    (ha : (domainAlgebra n n V).parity a = -a) : standardBracket a b = -standardBracket b a := by
  rw [standardBracket_apply, standardBracket_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hE := parity_evenDeriv i a
  have hO := parity_oddDeriv i a
  rw [ha, map_neg] at hE hO
  rw [neg_neg] at hO
  rw [(domainAlgebra n n V).odd_comm _ _ hE, hO, (domainAlgebra n n V).even_comm _ _ hO]
  noncomm_ring

theorem standardBracket_mul_of_even {a : domainAlgebra n n V} (b c : domainAlgebra n n V)
    (ha : (domainAlgebra n n V).parity a = a) : standardBracket a (b * c) =
      standardBracket a b * c + (domainAlgebra n n V).parity b * standardBracket a c := by
  simp only [standardBracket_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hE := parity_evenDeriv i a
  have hO := parity_oddDeriv i a
  rw [ha] at hE hO
  have h₁ := (domainAlgebra n n V).even_comm _ ((domainAlgebra n n V).parity b) hE
  have h₂ := (domainAlgebra n n V).odd_comm _ b hO
  rw [oddDeriv_mul, evenDeriv_mul, hO, mul_add, ← mul_assoc _ _ (oddDeriv i c), h₁]
  rw [mul_add, neg_mul _ (b * _), ← mul_assoc _ b, h₂]
  noncomm_ring

theorem standardBracket_mul_of_odd {a : domainAlgebra n n V} (b c : domainAlgebra n n V)
    (ha : (domainAlgebra n n V).parity a = -a) : standardBracket a (b * c) =
      standardBracket a b * c + b * standardBracket a c := by
  simp only [standardBracket_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hE := parity_evenDeriv i a
  have hO := parity_oddDeriv i a
  rw [ha, map_neg] at hE hO
  rw [neg_neg] at hO
  have h₁ := (domainAlgebra n n V).odd_comm _ ((domainAlgebra n n V).parity b) hE
  have h₂ := (domainAlgebra n n V).even_comm _ b hO
  rw [SuperCommAlgebra.parity_parity] at h₁
  rw [oddDeriv_mul, evenDeriv_mul, hO, mul_add, ← mul_assoc _ _ (oddDeriv i c), h₁]
  rw [mul_add, ← mul_assoc _ b, h₂]
  noncomm_ring

theorem standardBracket_restrict (h : V ≤ V') (a b : domainAlgebra n n V') :
    standardBracket (domainRestrict h a) (domainRestrict h b) =
      domainRestrict h (standardBracket a b) := by
  rw [standardBracket_apply, standardBracket_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evenDeriv_restrict, oddDeriv_restrict, oddDeriv_restrict, evenDeriv_restrict, map_sub,
    map_mul, map_mul]
  exact congrArg (_ - · * _) ((domainRestrict h).map_parity _).symm

/-- The even coordinates. -/
def evenFunction (i : Fin n) : domainAlgebra n n V := smoothHom n (coordinate i)

/-- The odd coordinates. -/
def oddFunction (i : Fin n) : domainAlgebra n n V :=
  grassmannHom V (ExteriorAlgebra.ι ℝ (Pi.single i 1))

theorem parity_evenFunction (i : Fin n) :
    (domainAlgebra n n V).parity (evenFunction i) = evenFunction i :=
  parity_smoothHom _

theorem parity_oddFunction (i : Fin n) :
    (domainAlgebra n n V).parity (oddFunction i) = -oddFunction i := by
  have h := parity_mul (q := n) (1 : smoothFunctions V) (ExteriorAlgebra.ι ℝ (Pi.single i 1))
  rw [map_one, one_mul, one_mul] at h
  rw [oddFunction, h, ← map_neg]
  exact congrArg _ (CliffordAlgebra.involute_ι _)

theorem evenDeriv_evenFunction (i j : Fin n) :
    evenDeriv i (evenFunction j : domainAlgebra n n V) = if i = j then 1 else 0 := by
  rw [evenFunction, evenDeriv_smoothHom, partialDeriv_coordinate]
  split_ifs
  exacts [map_one _, map_zero _]

theorem oddDeriv_oddFunction (i j : Fin n) :
    oddDeriv i (oddFunction j : domainAlgebra n n V) = if i = j then 1 else 0 := by
  rw [oddFunction, oddDeriv_grassmannHom, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h]

theorem evenDeriv_oddFunction (i j : Fin n) :
    evenDeriv i (oddFunction j : domainAlgebra n n V) = 0 :=
  evenDeriv_grassmannHom _ _

theorem oddDeriv_evenFunction (i j : Fin n) :
    oddDeriv i (evenFunction j : domainAlgebra n n V) = 0 :=
  oddDeriv_smoothHom _ _

/-- The Euler field for which `xⁱ` has degree `d i` and `ξᵢ` has degree `-1 - d i`. -/
def standardEuler (d : Fin n → ℤ) : domainAlgebra n n V →ₗ[ℝ] domainAlgebra n n V :=
  ∑ i, ((d i : ℝ) • (LinearMap.mulLeft ℝ (evenFunction i) ∘ₗ evenDeriv i) +
    ((-1 - d i : ℤ) : ℝ) • (LinearMap.mulLeft ℝ (oddFunction i) ∘ₗ oddDeriv i))

theorem standardEuler_apply (d : Fin n → ℤ) (a : domainAlgebra n n V) : standardEuler d a =
    ∑ i, ((d i : ℝ) • (evenFunction i * evenDeriv i a) +
      ((-1 - d i : ℤ) : ℝ) • (oddFunction i * oddDeriv i a)) := by
  simp [standardEuler, LinearMap.sum_apply]

theorem parity_standardEuler (d : Fin n → ℤ) (a : domainAlgebra n n V) :
    (domainAlgebra n n V).parity (standardEuler d a) =
      standardEuler d ((domainAlgebra n n V).parity a) := by
  rw [standardEuler_apply, standardEuler_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, map_mul, map_mul, parity_evenFunction, parity_oddFunction,
    parity_evenDeriv, parity_oddDeriv, neg_mul_neg]

theorem standardEuler_mul (d : Fin n → ℤ) (a b : domainAlgebra n n V) :
    standardEuler d (a * b) = standardEuler d a * b + a * standardEuler d b := by
  simp only [standardEuler_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := (domainAlgebra n n V).even_comm _ a (parity_evenFunction i)
  have h₂ := (domainAlgebra n n V).odd_comm _ ((domainAlgebra n n V).parity a)
    (parity_oddFunction i)
  rw [SuperCommAlgebra.parity_parity] at h₂
  rw [evenDeriv_mul, oddDeriv_mul, mul_add, mul_add, ← mul_assoc _ a, h₁,
    ← mul_assoc _ _ (oddDeriv i b), h₂]
  simp only [smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

theorem evenDeriv_standardEuler (d : Fin n → ℤ) (i : Fin n) (a : domainAlgebra n n V) :
    evenDeriv i (standardEuler d a) =
      standardEuler d (evenDeriv i a) + (d i : ℝ) • evenDeriv i a := by
  have h (j : Fin n) : evenDeriv i ((d j : ℝ) • (evenFunction j * evenDeriv j a) +
      ((-1 - d j : ℤ) : ℝ) • (oddFunction j * oddDeriv j a)) =
        (d j : ℝ) • (evenFunction j * evenDeriv j (evenDeriv i a)) +
          ((-1 - d j : ℤ) : ℝ) • (oddFunction j * oddDeriv j (evenDeriv i a)) +
          if i = j then (d i : ℝ) • evenDeriv i a else 0 := by
    rw [map_add, map_smul, map_smul, evenDeriv_mul, evenDeriv_mul, evenDeriv_evenFunction,
      evenDeriv_oddFunction, evenDeriv_comm, evenDeriv_oddDeriv]
    split_ifs with hij
    · subst hij
      rw [one_mul, zero_mul, zero_add, smul_add]
      abel
    · rw [zero_mul, zero_mul, zero_add, zero_add, add_zero]
  rw [standardEuler_apply, standardEuler_apply, map_sum, Finset.sum_congr rfl fun j _ => h j,
    Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

theorem oddDeriv_standardEuler (d : Fin n → ℤ) (i : Fin n) (a : domainAlgebra n n V) :
    oddDeriv i (standardEuler d a) =
      standardEuler d (oddDeriv i a) + ((-1 - d i : ℤ) : ℝ) • oddDeriv i a := by
  have h (j : Fin n) : oddDeriv i ((d j : ℝ) • (evenFunction j * evenDeriv j a) +
      ((-1 - d j : ℤ) : ℝ) • (oddFunction j * oddDeriv j a)) =
        (d j : ℝ) • (evenFunction j * evenDeriv j (oddDeriv i a)) +
          ((-1 - d j : ℤ) : ℝ) • (oddFunction j * oddDeriv j (oddDeriv i a)) +
          if i = j then ((-1 - d i : ℤ) : ℝ) • oddDeriv i a else 0 := by
    rw [map_add, map_smul, map_smul, oddDeriv_mul, oddDeriv_mul, oddDeriv_evenFunction,
      oddDeriv_oddFunction, parity_evenFunction, parity_oddFunction, oddDeriv_comm,
      ← evenDeriv_oddDeriv, neg_mul_neg]
    split_ifs with hij
    · subst hij
      rw [one_mul, zero_mul, zero_add, smul_add]
      abel
    · rw [zero_mul, zero_mul, zero_add, zero_add, add_zero]
  rw [standardEuler_apply, standardEuler_apply, map_sum, Finset.sum_congr rfl fun j _ => h j,
    Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

theorem standardEuler_standardBracket (d : Fin n → ℤ) (a b : domainAlgebra n n V) :
    standardEuler d (standardBracket a b) = standardBracket (standardEuler d a) b +
      standardBracket a (standardEuler d b) + standardBracket a b := by
  simp only [standardBracket_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, standardEuler_mul, standardEuler_mul, ← parity_standardEuler,
    evenDeriv_standardEuler, evenDeriv_standardEuler, oddDeriv_standardEuler,
    oddDeriv_standardEuler, map_add, map_smul]
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    Int.cast_sub, Int.cast_neg, Int.cast_one, sub_smul, neg_smul, one_smul]
  abel

theorem standardEuler_restrict (d : Fin n → ℤ) (h : V ≤ V') (a : domainAlgebra n n V') :
    standardEuler d (domainRestrict h a) = domainRestrict h (standardEuler d a) := by
  rw [standardEuler_apply, standardEuler_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evenDeriv_restrict, oddDeriv_restrict, map_add, map_smul, map_smul, map_mul, map_mul]
  rfl

theorem standardEuler_evenFunction (d : Fin n → ℤ) (i : Fin n) :
    standardEuler d (evenFunction i : domainAlgebra n n V) = (d i : ℝ) • evenFunction i := by
  simp [standardEuler_apply, evenDeriv_evenFunction, oddDeriv_evenFunction]

theorem standardEuler_oddFunction (d : Fin n → ℤ) (i : Fin n) :
    standardEuler d (oddFunction i : domainAlgebra n n V) =
      ((-1 - d i : ℤ) : ℝ) • oddFunction i := by
  simp [standardEuler_apply, evenDeriv_oddFunction, oddDeriv_oddFunction]

theorem standardBracket_even_odd (i j : Fin n) :
    standardBracket (evenFunction i : domainAlgebra n n V) (oddFunction j) =
      if i = j then 1 else 0 := by
  simp [standardBracket_apply, evenDeriv_evenFunction, oddDeriv_evenFunction, evenDeriv_oddFunction,
    oddDeriv_oddFunction, eq_comm]

theorem standardBracket_even_even (i j : Fin n) :
    standardBracket (evenFunction i : domainAlgebra n n V) (evenFunction j) = 0 := by
  simp [standardBracket_apply, oddDeriv_evenFunction]

theorem standardBracket_odd_odd (i j : Fin n) :
    standardBracket (oddFunction i : domainAlgebra n n V) (oddFunction j) = 0 := by
  simp [standardBracket_apply, evenDeriv_oddFunction]

theorem standardBracket_odd_even (i j : Fin n) :
    standardBracket (oddFunction i : domainAlgebra n n V) (evenFunction j) =
      if i = j then -1 else 0 := by
  rw [standardBracket_comm_of_odd _ (parity_oddFunction i), standardBracket_even_odd]
  split_ifs with h h' h'
  exacts [rfl, absurd h.symm h', absurd h'.symm h, neg_zero]

/-- The bracket of two linear functions. -/
theorem standardBracket_linear (A B C D : Fin n → ℝ) :
    standardBracket (∑ i, (A i • evenFunction i + B i • oddFunction i) : domainAlgebra n n V)
      (∑ i, (C i • evenFunction i + D i • oddFunction i)) =
        algebraMap ℝ _ (∑ i, (A i * D i - B i * C i)) := by
  simp only [map_sum, map_add, map_smul, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, standardBracket_even_even, standardBracket_odd_odd,
    standardBracket_even_odd, standardBracket_odd_even, smul_zero, zero_add, add_zero]
  simp only [Finset.sum_add_distrib, smul_ite, smul_neg, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Algebra.algebraMap_eq_smul_one]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by module

/-- **The standard odd symplectic structure**: the coordinates `xⁱ` of degree `d i` and `ξᵢ` of
degree `-1 - d i` are Darboux coordinates. -/
def standardStructure (d : Fin n → ℤ) : OddSymplecticStructure (superDomain n n ⊤) where
  euler _ := standardEuler d
  bracket _ := standardBracket
  euler_restrict h := standardEuler_restrict d (openImage_mono h)
  bracket_restrict h := standardBracket_restrict (openImage_mono h)
  parity_euler _ := parity_standardEuler d
  parity_bracket _ := parity_standardBracket
  euler_mul _ := standardEuler_mul d
  euler_bracket _ := standardEuler_standardBracket d
  bracket_comm_of_even _ _ b ha := standardBracket_comm_of_even b ha
  bracket_comm_of_odd _ _ b ha := standardBracket_comm_of_odd b ha
  bracket_mul_of_even _ _ b c ha := standardBracket_mul_of_even b c ha
  bracket_mul_of_odd _ _ b c ha := standardBracket_mul_of_odd b c ha
  exists_homogeneous := ⟨d, fun i => -1 - d i, fun _ => ⟨⊤, (superDomain n n ⊤).incl ⊤, trivial,
    isOpenEmbeddingOn_incl ⊤, standardEuler_evenFunction d, standardEuler_oddFunction d⟩⟩
  exists_darboux _ := ⟨⊤, n, (superDomain n n ⊤).incl ⊤, trivial, isOpenEmbeddingOn_incl ⊤,
    fun i j => ⟨standardBracket_even_odd i j, standardBracket_even_even i j,
      standardBracket_odd_odd i j⟩⟩

end QuantisationTheory.BVBFV
