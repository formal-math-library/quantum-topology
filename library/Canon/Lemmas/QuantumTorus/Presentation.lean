import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Skein.WeylOrdering
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# The presentation of a quantum torus of finite rank

Let `E` be a finite type and `ω` an antisymmetric biadditive integer form on the lattice `E → ℤ`
of integer weights on `E`, with matrix `σ i j = ω (Pi.single i 1) (Pi.single j 1)`. The quantum
torus of `ω` at a unit `q` is presented by the basis vectors `X i` of the basis weights, their
inverses and the relations `X i * X j = q ^ (2 * σ i j) • (X j * X i)`: for units `u i` of an
algebra `B` satisfying these relations there is exactly one algebra map to `B` sending every
`X i` to `u i`.

The map sends the basis vector of a weight `k` to the Weyl quantum ordering of the product of
the powers `u i ^ k i`. The proof goes through words in the letters `(i, n)`, read as `u i ^ n`:
the Weyl ordering of a word depends only on its weight.

## Main results

* `Skein.QuantumTorus.exists_algHom_single`: existence of the algebra map.
* `Skein.QuantumTorus.algHom_ext_single`: two algebra maps that agree on the basis vectors of
  the basis weights are equal.
* `Skein.QuantumTorus.existsUnique_algHom_single`: the presentation.
-/

namespace Skein

namespace QuantumTorus

variable {E : Type*} {R : Type*} [CommRing R] (q : Rˣ) (ω : (E → ℤ) →+ (E → ℤ) →+ ℤ)

/-- A biadditive form on the weights supported at single indices. -/
theorem form_single_single [DecidableEq E] (i j : E) (m n : ℤ) :
    ω (Pi.single i m) (Pi.single j n) = m * n * ω (Pi.single i 1) (Pi.single j 1) := by
  have hm : (Pi.single i m : E → ℤ) = m • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hn : (Pi.single j n : E → ℤ) = n • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hm, hn, map_zsmul, map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- An antisymmetric integer form vanishes on the diagonal. -/
theorem form_self_of_antisymm (hω : ∀ a b, ω b a = -ω a b) (a : E → ℤ) : ω a a = 0 := by
  have h := hω a a
  omega

section Presentation

variable {B : Type*} [Ring B] [Algebra R B]

/-- In a group, if `x * y = z ^ c * (y * x)` for a central element `z`, then
`x ^ m * y ^ n = z ^ (m * n * c) * (y ^ n * x ^ m)`. -/
theorem zpow_mul_zpow_of_central {G : Type*} [Group G] (z x y : G) (hz : ∀ g, Commute z g) (c : ℤ)
    (h : x * y = z ^ c * (y * x)) (m n : ℤ) :
    x ^ m * y ^ n = z ^ (m * n * c) * (y ^ n * x ^ m) := by
  have h1 : SemiconjBy x y (z ^ c * y) := by
    rw [SemiconjBy, h, mul_assoc]
  have h2 : x * y ^ n = z ^ (c * n) * y ^ n * x := by
    have := h1.zpow_right n
    rwa [((hz y).zpow_left c).mul_zpow, ← zpow_mul] at this
  have h3 : SemiconjBy (y ^ n) x (z ^ (-(c * n)) * x) := by
    rw [SemiconjBy, mul_assoc, h2, mul_assoc, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero,
      one_mul]
  have h4 : y ^ n * x ^ m = z ^ (-(c * n) * m) * x ^ m * y ^ n := by
    have := h3.zpow_right m
    rwa [((hz x).zpow_left _).mul_zpow, ← zpow_mul] at this
  have e : m * n * c + -(c * n) * m = 0 := by ring
  rw [h4, ← mul_assoc, ← mul_assoc, ← zpow_add, e, zpow_zero, one_mul]

/-- If two units of an algebra commute up to the scalar `q ^ c`, their powers commute up to
`q ^ (m * n * c)`. -/
theorem zpow_mul_zpow_of_mul (x y : Bˣ) (c : ℤ)
    (h : (x : B) * y = ((q ^ c : Rˣ) : R) • ((y : B) * x)) (m n : ℤ) :
    ((x ^ m : Bˣ) : B) * ((y ^ n : Bˣ) : B) =
      ((q ^ (m * n * c) : Rˣ) : R) • (((y ^ n : Bˣ) : B) * ((x ^ m : Bˣ) : B)) := by
  set z : Bˣ := Units.map (algebraMap R B : R →* B) q with hz_def
  have hz : ∀ g : Bˣ, Commute z g := fun g => Units.ext (Algebra.commutes (q : R) (g : B))
  have hzk : ∀ k : ℤ, ((z ^ k : Bˣ) : B) = algebraMap R B ((q ^ k : Rˣ) : R) := fun k => by
    rw [hz_def, ← map_zpow, Units.coe_map]
    rfl
  have h' : x * y = z ^ c * (y * x) := Units.ext (by
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hzk, h, Algebra.smul_def])
  have := congrArg Units.val (zpow_mul_zpow_of_central z x y hz c h' m n)
  rwa [Units.val_mul, Units.val_mul, Units.val_mul, hzk, ← Algebra.smul_def] at this

variable [DecidableEq E]

/-- The weight of a word in the letters `(i, n)`: the sum of the weights `n` at the indices
`i`. -/
def wordWeight (L : List (E × ℤ)) : E → ℤ :=
  (L.map fun p => (Pi.single p.1 p.2 : E → ℤ)).sum

/-- The value in an algebra `B` of a word in the letters `(i, n)`, read as the powers `u i ^ n` of
a family of units `u` of `B`: the Weyl quantum ordering of the product of these powers. -/
noncomputable def wordValue (u : E → Bˣ) (L : List (E × ℤ)) : B :=
  weylWord q
    (fun p p' => p.2 * p'.2 * ω (Pi.single p.1 1) (Pi.single p'.1 1))
    (fun p => ((u p.1 ^ p.2 : Bˣ) : B)) L

/-- The weight of the empty word is zero. -/
theorem wordWeight_nil : wordWeight ([] : List (E × ℤ)) = 0 := rfl

/-- The weight of a word with one more letter. -/
theorem wordWeight_cons (p : E × ℤ) (L : List (E × ℤ)) :
    wordWeight (p :: L) = Pi.single p.1 p.2 + wordWeight L := by
  rw [wordWeight, List.map_cons, List.sum_cons, wordWeight]

/-- The weight of a concatenation is the sum of the weights. -/
theorem wordWeight_append (L L' : List (E × ℤ)) :
    wordWeight (L ++ L') = wordWeight L + wordWeight L' := by
  rw [wordWeight, List.map_append, List.sum_append, wordWeight, wordWeight]

/-- The sum of the commutation exponents of a letter with the letters of a word. -/
theorem sum_map_form (p : E × ℤ) (L : List (E × ℤ)) :
    (L.map fun p' => p.2 * p'.2 * ω (Pi.single p.1 1) (Pi.single p'.1 1)).sum =
      ω (Pi.single p.1 p.2) (wordWeight L) := by
  rw [wordWeight, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p' _ => ?_
  exact (form_single_single ω p.1 p'.1 p.2 p'.2).symm

/-- The value of the empty word is `1`. -/
theorem wordValue_nil (u : E → Bˣ) : wordValue q ω u [] = 1 :=
  weylWord_nil _ _ _

/-- The value of a word with one more letter. -/
theorem wordValue_cons (u : E → Bˣ) (p : E × ℤ) (L : List (E × ℤ)) :
    wordValue q ω u (p :: L) =
      ((q ^ (-ω (Pi.single p.1 p.2) (wordWeight L)) : Rˣ) : R) •
        (((u p.1 ^ p.2 : Bˣ) : B) * wordValue q ω u L) := by
  rw [wordValue, weylWord_cons, sum_map_form]
  rfl

/-- The value of a word does not depend on the order of its letters. -/
theorem wordValue_perm (hω : ∀ a b, ω b a = -ω a b) (u : E → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * ω (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) • ((u j : B) * u i))
    {L L' : List (E × ℤ)} (h : L.Perm L') : wordValue q ω u L = wordValue q ω u L' := by
  refine weylWord_perm q _ _ (fun p p' => ?_) (fun p p' => ?_) h
  · rw [hω (Pi.single p.1 1) (Pi.single p'.1 1)]
    ring
  · have h := zpow_mul_zpow_of_mul q (u p.1) (u p'.1) _ (hu p.1 p'.1) p.2 p'.2
    have e : p.2 * p'.2 * (2 * ω (Pi.single p.1 1) (Pi.single p'.1 1)) =
        2 * (p.2 * p'.2 * ω (Pi.single p.1 1) (Pi.single p'.1 1)) := by ring
    rw [e] at h
    exact h

/-- Two adjacent letters at the same index may be merged. -/
theorem wordValue_merge (hω : ∀ a b, ω b a = -ω a b) (u : E → Bˣ) (i : E) (n m : ℤ)
    (L : List (E × ℤ)) :
    wordValue q ω u ((i, n) :: (i, m) :: L) = wordValue q ω u ((i, n + m) :: L) := by
  rw [wordValue_cons, wordValue_cons, wordValue_cons, wordWeight_cons, map_add,
    form_single_single, form_self_of_antisymm ω hω, mul_zero, zero_add, mul_smul_comm, smul_smul,
    ← Units.val_mul, ← zpow_add, ← mul_assoc, ← Units.val_mul, ← zpow_add, Pi.single_add, map_add,
    AddMonoidHom.add_apply, neg_add]

/-- A letter with exponent `0` may be dropped. -/
theorem wordValue_zero (u : E → Bˣ) (i : E) (L : List (E × ℤ)) :
    wordValue q ω u ((i, 0) :: L) = wordValue q ω u L := by
  rw [wordValue_cons, Pi.single_zero, map_zero, AddMonoidHom.zero_apply, neg_zero, zpow_zero,
    Units.val_one, one_smul, zpow_zero, Units.val_one, one_mul]

/-- The value of a word all of whose letters have exponent `0` is `1`. -/
theorem wordValue_map_zero (u : E → Bˣ) (s : List E) :
    wordValue q ω u (s.map fun j => (j, (0 : ℤ))) = 1 := by
  induction s with
  | nil => exact wordValue_nil q ω u
  | cons j s ih => rw [List.map_cons, wordValue_zero, ih]

/-- Adding a letter at an index `i` in front of the word with one letter `(j, k j)` for every
index `j` of a list without repetition that contains `i` gives the same value as changing the
exponent of the letter at `i`. -/
theorem wordValue_cons_map (hω : ∀ a b, ω b a = -ω a b) (u : E → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * ω (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) • ((u j : B) * u i))
    (s : List E) (hs : s.Nodup) (k : E → ℤ) (i : E) (hi : i ∈ s) (n : ℤ) :
    wordValue q ω u ((i, n) :: s.map fun j => (j, k j)) =
      wordValue q ω u (s.map fun j => (j, (Pi.single i n + k : E → ℤ) j)) := by
  have hperm : s.Perm (i :: s.erase i) := List.perm_cons_erase hi
  have h1 : ((i, n) :: s.map fun j => (j, k j)).Perm
      ((i, n) :: (i, k i) :: (s.erase i).map fun j => (j, k j)) :=
    List.Perm.cons _ (hperm.map _)
  have h2 : (s.map fun j => (j, (Pi.single i n + k : E → ℤ) j)).Perm
      ((i, (Pi.single i n + k : E → ℤ) i) ::
        (s.erase i).map fun j => (j, (Pi.single i n + k : E → ℤ) j)) :=
    hperm.map _
  have h3 : (s.erase i).map (fun j => (j, (Pi.single i n + k : E → ℤ) j)) =
      (s.erase i).map fun j => (j, k j) := by
    refine List.map_congr_left fun j hj => ?_
    have hji : j ≠ i := fun h => (List.Nodup.mem_erase_iff hs).mp hj |>.1 h
    rw [Pi.add_apply, Pi.single_eq_of_ne hji, zero_add]
  rw [wordValue_perm q ω hω u hu h1, wordValue_perm q ω hω u hu h2, wordValue_merge q ω hω, h3,
    Pi.add_apply, Pi.single_eq_same]

/-- The weight of the word with one letter `(j, k j)` for every index `j` is `k`. -/
theorem wordWeight_map_univ [Fintype E] (k : E → ℤ) :
    wordWeight (Finset.univ.toList.map fun j => (j, k j)) = k := by
  rw [wordWeight, List.map_map]
  exact (Finset.sum_map_toList Finset.univ fun i => (Pi.single i (k i) : E → ℤ)).trans
    (Finset.univ_sum_single k)

/-- The value of a word depends only on its weight. -/
theorem wordValue_eq_map_wordWeight [Fintype E] (hω : ∀ a b, ω b a = -ω a b) (u : E → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * ω (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) • ((u j : B) * u i))
    (L : List (E × ℤ)) :
    wordValue q ω u L =
      wordValue q ω u (Finset.univ.toList.map fun j => (j, wordWeight L j)) := by
  induction L with
  | nil =>
    rw [wordValue_nil]
    exact (wordValue_map_zero q ω u _).symm
  | cons p L ih =>
    have key := wordValue_cons q ω u p (Finset.univ.toList.map fun j => (j, wordWeight L j))
    rw [wordWeight_map_univ] at key
    rw [wordValue_cons, ih, ← key, wordWeight_cons]
    exact wordValue_cons_map q ω hω u hu _ (Finset.nodup_toList _) _ _
      (Finset.mem_toList.2 (Finset.mem_univ _)) _

/-- The product of the values of two words. -/
theorem wordValue_mul_wordValue (u : E → Bˣ) (L L' : List (E × ℤ)) :
    wordValue q ω u L * wordValue q ω u L' =
      ((q ^ ω (wordWeight L) (wordWeight L') : Rˣ) : R) • wordValue q ω u (L ++ L') := by
  induction L with
  | nil =>
    rw [wordValue_nil, one_mul, wordWeight_nil, map_zero, AddMonoidHom.zero_apply, zpow_zero,
      Units.val_one, one_smul, List.nil_append]
  | cons p L ih =>
    rw [List.cons_append, wordValue_cons, wordValue_cons, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, smul_smul, wordWeight_cons, wordWeight_append, map_add, map_add,
      AddMonoidHom.add_apply, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 3
    ring

/-- The quantum torus of an antisymmetric form on the weights on a finite type maps to any
algebra with units `u i` satisfying the relations `u i * u j = q ^ (2 * σ i j) • (u j * u i)`,
by an algebra map sending the basis vector of the basis weight of every index `i` to `u i`. -/
theorem exists_algHom_single [Fintype E] (hω : ∀ a b, ω b a = -ω a b) (u : E → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * ω (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) • ((u j : B) * u i)) :
    ∃ φ : QuantumTorus R q ω →ₐ[R] B, ∀ i, φ (e q ω (Pi.single i 1)) = u i := by
  have hf := wordValue_eq_map_wordWeight q ω hω u hu
  have hmul : ∀ k l : E → ℤ,
      wordValue q ω u (Finset.univ.toList.map fun j => (j, k j)) *
        wordValue q ω u (Finset.univ.toList.map fun j => (j, l j)) =
      ((q ^ ω k l : Rˣ) : R) •
        wordValue q ω u (Finset.univ.toList.map fun j => (j, (k + l) j)) := by
    intro k l
    have h := wordValue_mul_wordValue q ω u (Finset.univ.toList.map fun j => (j, k j))
      (Finset.univ.toList.map fun j => (j, l j))
    rw [wordWeight_map_univ, wordWeight_map_univ, hf (_ ++ _), wordWeight_append,
      wordWeight_map_univ, wordWeight_map_univ] at h
    exact h
  have h0 : wordValue q ω u (Finset.univ.toList.map fun j => (j, (0 : E → ℤ) j)) = 1 := by
    rw [← wordWeight_nil, ← hf, wordValue_nil]
  refine ⟨lift (fun k : E → ℤ => wordValue q ω u (Finset.univ.toList.map fun j => (j, k j)))
    hmul h0, fun i => ?_⟩
  have h1 : wordWeight [(i, (1 : ℤ))] = Pi.single i 1 := by
    rw [wordWeight_cons, wordWeight_nil, add_zero]
  have h2 := hf [(i, 1)]
  rw [h1, wordValue_cons, wordValue_nil, mul_one, wordWeight_nil, map_zero, neg_zero, zpow_zero,
    Units.val_one, one_smul, zpow_one] at h2
  rw [h2]
  exact lift_e _ hmul h0 (Pi.single i 1)

/-- Two algebra maps out of the quantum torus of a form on the weights on a finite type that
agree on the basis vectors of the basis weights are equal. -/
theorem algHom_ext_single [Finite E] {φ ψ : QuantumTorus R q ω →ₐ[R] B}
    (h : ∀ i, φ (e q ω (Pi.single i 1)) = ψ (e q ω (Pi.single i 1))) : φ = ψ := by
  cases nonempty_fintype E
  have hadd : ∀ a b : E → ℤ, φ (e q ω a) = ψ (e q ω a) → φ (e q ω b) = ψ (e q ω b) →
      φ (e q ω (a + b)) = ψ (e q ω (a + b)) := by
    intro a b ha hb
    have h1 : e q ω (a + b) = (((q ^ ω a b)⁻¹ : Rˣ) : R) • (e q ω a * e q ω b) := by
      rw [e_mul_e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [h1, map_smul, map_smul, map_mul, map_mul, ha, hb]
  have hneg : ∀ a : E → ℤ, φ (e q ω a) = ψ (e q ω a) → φ (e q ω (-a)) = ψ (e q ω (-a)) := by
    intro a ha
    have hu : IsUnit (φ (e q ω a)) := (isUnit_e (q := q) (ω := ω) a).map φ
    have h1 : φ (e q ω (-a)) * φ (e q ω a) = ψ (e q ω (-a)) * φ (e q ω a) := by
      nth_rewrite 2 [ha]
      rw [← map_mul, ← map_mul, e_neg_mul_e, map_smul, map_smul, map_one, map_one]
    exact hu.mul_right_cancel h1
  have hzero : φ (e q ω 0) = ψ (e q ω 0) := by rw [e_zero, map_one, map_one]
  refine algHom_ext fun a => ?_
  have hmem : a ∈ AddSubgroup.closure (Set.range fun i : E => (Pi.single i 1 : E → ℤ)) := by
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    have hi : (Pi.single i (a i) : E → ℤ) = a i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hi]
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  refine AddSubgroup.closure_induction (p := fun a _ => φ (e q ω a) = ψ (e q ω a)) ?_ hzero
    (fun a b _ _ ha hb => hadd a b ha hb) (fun a _ ha => hneg a ha) hmem
  rintro _ ⟨i, rfl⟩
  exact h i

/-- The presentation of the quantum torus of an antisymmetric form on the weights on a finite
type: for units `u i` of an algebra `B` with `u i * u j = q ^ (2 * σ i j) • (u j * u i)` there is
exactly one algebra map to `B` sending the basis vector of the basis weight of every index `i`
to `u i`. -/
theorem existsUnique_algHom_single [Fintype E] (hω : ∀ a b, ω b a = -ω a b) (u : E → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * ω (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) • ((u j : B) * u i)) :
    ∃! φ : QuantumTorus R q ω →ₐ[R] B, ∀ i, φ (e q ω (Pi.single i 1)) = u i := by
  obtain ⟨φ, hφ⟩ := exists_algHom_single q ω hω u hu
  exact ⟨φ, hφ, fun ψ hψ => algHom_ext_single q ω fun i => (hψ i).trans (hφ i).symm⟩

end Presentation

end QuantumTorus

end Skein
