import Canon.Lemmas.QuantumAffine.RankOne.SubsetAlgebra
import Canon.Lemmas.QuantumAffine.RankOne.Spectrum

/-!
# The lattice of the rank-one modules

Over a ring `O` inside a field `K`, with unit points `c j` distinct in `K`, the currents of
`Canon.Lemmas.QuantumAffine.RankOne.Currents` preserve the lattice `subsetAlgebra c`, and so do the
Cartan eigenvalues, which act on it by multiplication. Base change along a point of `O` then gives
the rank-one modules at coinciding points.
-/

open Polynomial

namespace QuantumAffine.RankOne

variable {ι k O K : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CommRing O] [Nontrivial O]
  [Algebra k O] [Field K] [Algebra O K] [Algebra k K] [IsScalarTower k O K] (c : ι → Oˣ)

/-- A function of a set and a point of it that is a polynomial in the point over
`subsetAlgebra`. -/
def IsPointFunction (F : Finset ι → ι → O) : Prop :=
  ∃ P : (subsetAlgebra c)[X], ∀ (T : Finset ι) (j : ι), j ∈ T →
    (P.map (evalAt c T).toRingHom).eval (c j : O) = F T j

namespace IsPointFunction

variable {c} {F G : Finset ι → ι → O}

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] in
/-- Products of point functions are point functions. -/
theorem mul (hF : IsPointFunction c F) (hG : IsPointFunction c G) :
    IsPointFunction c fun T j => F T j * G T j := by
  obtain ⟨P, hP⟩ := hF; obtain ⟨P', hP'⟩ := hG
  exact ⟨P * P', fun T j hj => by rw [Polynomial.map_mul, eval_mul, hP T j hj, hP' T j hj]⟩

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] in
/-- Sums of point functions are point functions. -/
theorem sum {α : Type*} (s : Finset α) (F : α → Finset ι → ι → O)
    (hF : ∀ a ∈ s, IsPointFunction c (F a)) :
    IsPointFunction c fun T j => ∑ a ∈ s, F a T j := by
  choose! P hP using hF
  exact ⟨∑ a ∈ s, P a, fun T j hj => by
    rw [Polynomial.map_sum, eval_finsetSum]
    exact Finset.sum_congr rfl fun a ha => hP a ha T j hj⟩

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] in
/-- Elements of `subsetAlgebra` are point functions. -/
theorem of_mem {g : Finset ι → O} (hg : g ∈ subsetAlgebra c) :
    IsPointFunction c fun T _ => g T :=
  ⟨C ⟨g, hg⟩, fun T j _ => by simp⟩

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] in
/-- Scalars are point functions. -/
theorem const (a : O) : IsPointFunction c fun _ _ => a :=
  ⟨C (algebraMap O _ a), fun T j _ => by simp⟩

/-- The values at the set without the point are point functions. -/
theorem erase {g : Finset ι → O} (hg : g ∈ subsetAlgebra c) :
    IsPointFunction c fun T j => g (T.erase j) :=
  exists_polynomial_erase c hg

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] in
/-- Powers of the point are point functions. -/
theorem pow (n : ℕ) : IsPointFunction c fun _ j => (c j : O) ^ n :=
  ⟨X ^ n, fun T j _ => by simp⟩

omit [DecidableEq ι] in
/-- Integral powers of the point are point functions. -/
theorem zpow (m : ℤ) : IsPointFunction c fun _ j => ((c j ^ m : Oˣ) : O) := by
  classical
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using pow (c := c) n
  · obtain ⟨P, hP⟩ := exists_polynomial_inv c
    refine ⟨P.map (algebraMap O _) ^ n, fun T j _ => ?_⟩
    rw [Polynomial.map_pow, Polynomial.map_map, eval_pow,
      show ((evalAt c T).toRingHom).comp (algebraMap O _) = RingHom.id O from
        RingHom.ext fun r => by simp, Polynomial.map_id, hP]
    simp

/-- The polynomial with the other points of the set as roots, at a multiple of the point. -/
theorem eval_nodal_erase (a : O) : IsPointFunction c fun T j =>
    ∏ r ∈ T.erase j, (a * (c j : O) - c r) := by
  have hdeg : ∀ (T : Finset ι) (j : ι),
      (Lagrange.nodal (T.erase j) fun r => (c r : O)).natDegree < Fintype.card ι + 1 := fun T j =>
    by rw [Lagrange.natDegree_nodal]; exact Nat.lt_succ_of_le (Finset.card_le_univ _)
  have h : (fun (T : Finset ι) (j : ι) => ∏ r ∈ T.erase j, (a * (c j : O) - c r)) = fun T j =>
      ∑ i ∈ Finset.range (Fintype.card ι + 1),
        nodalCoeff c i (T.erase j) * (a ^ i * (c j : O) ^ i) := by
    funext T j
    rw [← Lagrange.eval_nodal, eval_eq_sum_range' (hdeg T j)]
    simp only [nodalCoeff, mul_pow]
  rw [h]
  exact sum _ _ fun i _ => (erase (nodalCoeff_mem c i)).mul ((const _).mul (pow i))

end IsPointFunction

variable (K) in
/-- A function with values in `O`, read in `K`. -/
noncomputable def toField : (Finset ι → O) →ₗ[O] (Finset ι → K) :=
  (Algebra.linearMap O K).compLeft (Finset ι)

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] in
/-- The values of `toField`. -/
@[simp] theorem toField_apply (g : Finset ι → O) (T : Finset ι) :
    toField K g T = algebraMap O K (g T) :=
  rfl

variable (hinj : Function.Injective fun j => algebraMap O K (c j : O)) {q : k}

include hinj in
/-- The lowering current preserves the lattice. -/
theorem exists_mem_lowering (hq : q ≠ 0) (m : ℤ) {g : Finset ι → O}
    (hg : g ∈ subsetAlgebra c) :
    ∃ g' ∈ subsetAlgebra c, toField K g' =
      lowering (fun j => algebraMap O K (c j : O)) (algebraMap k K q) m (toField K g) := by
  have hpow : (fun T : Finset ι => algebraMap k O (q ^ (T.card - 1))) ∈ subsetAlgebra c :=
    exists_of_layers c _ (fun l => algebraMap O _ (algebraMap k O (q ^ (l - 1)))) fun S => rfl
  obtain ⟨P, hP⟩ := ((IsPointFunction.zpow (c := c) m).mul (IsPointFunction.erase hg)).mul
    ((IsPointFunction.of_mem hpow).mul
      (IsPointFunction.eval_nodal_erase (c := c) (algebraMap k O (q⁻¹ ^ 2))))
  obtain ⟨g', hg', hval⟩ := exists_mem_interpolation_sum c hinj P
  refine ⟨g', hg', funext fun T => ?_⟩
  rw [toField_apply, hval, lowering_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hP T j hj, edgeCoeff, Finset.prod_div_distrib, toField_apply]
  dsimp only
  rw [← Finset.card_erase_of_mem hj]
  have hnum : ∀ r, (algebraMap k K q)⁻¹ * algebraMap O K (c j : O) -
      algebraMap k K q * algebraMap O K (c r : O) = algebraMap k K q *
        ((algebraMap k K q)⁻¹ ^ 2 * algebraMap O K (c j : O) - algebraMap O K (c r : O)) :=
    fun r => by
      have : algebraMap k K q ≠ 0 := (_root_.map_ne_zero _).2 hq
      field_simp
  rw [Finset.prod_congr rfl fun r _ => hnum r, Finset.prod_mul_distrib, Finset.prod_const]
  simp only [map_mul, map_pow, map_prod, map_sub, map_inv₀,
    ← IsScalarTower.algebraMap_apply]
  rw [show algebraMap O K ((c j ^ m : Oˣ) : O) = algebraMap O K (c j : O) ^ m by
    exact (congrArg Units.val (map_zpow (Units.map (algebraMap O K : O →* K)) (c j) m)).trans
      (Units.val_zpow_eq_zpow_val _ m)]
  ring

include hinj in
/-- The raising current preserves the lattice. -/
theorem exists_mem_raising (hq : q ≠ 0) (m : ℤ) {g : Finset ι → O}
    (hg : g ∈ subsetAlgebra c) :
    ∃ g' ∈ subsetAlgebra c, toField K g' =
      raising (fun j => algebraMap O K (c j : O)) (algebraMap k K q) m (toField K g) := by
  obtain ⟨g', hg', hval⟩ := exists_mem_lowering c hinj (inv_ne_zero hq) m (compl_mem c hg)
  refine ⟨fun S => g' Sᶜ, compl_mem c hg', funext fun T => ?_⟩
  rw [raising_eq, ← map_inv₀]
  exact (congrFun hval Tᶜ)

variable [FaithfulSMul O K]

include hinj in
/-- The sums of integral powers of the points of a set lie in the lattice. -/
theorem powerSum_mem (m : ℤ) :
    (fun T : Finset ι => ∑ j ∈ T, ((c j ^ m : Oˣ) : O)) ∈ subsetAlgebra c := by
  obtain ⟨P, hP⟩ := (IsPointFunction.zpow (c := c) m).mul
    (IsPointFunction.eval_nodal_erase (c := c) (1 : O))
  obtain ⟨g, hg, hval⟩ := exists_mem_interpolation_sum c hinj P
  suffices h : (fun T : Finset ι => ∑ j ∈ T, ((c j ^ m : Oˣ) : O)) = g by rw [h]; exact hg
  refine funext fun T => FaithfulSMul.algebraMap_injective O K ?_
  rw [hval, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hP T j hj, map_mul, map_prod]
  simp only [one_mul, map_sub]
  rw [mul_div_assoc, div_self, mul_one]
  exact Finset.prod_ne_zero_iff.2 fun r hr =>
    sub_ne_zero.2 (hinj.ne (Finset.mem_erase.1 hr).1.symm)

end QuantumAffine.RankOne
