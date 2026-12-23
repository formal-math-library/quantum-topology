import Canon.Other.Proofs.Lemmas.Algebra.DoubleCrossing
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexBraid
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The double crossing of the braid operators of the associator

At a parameter in the domain, crossing the factor at the place `m` twice round the block of the
places before it, `B_{m-1} ⋯ B₀ B₀ ⋯ B_{m-1}` in the braid operators of the left-bracketed tensor
power, gives `exp (ℏ ∑_{a<m} t_am)`: the two hexagons, one crossing at a time.

## Main results

* `Canon.FiniteType.KZ.endPhi_hexagon`: the hexagon of the associators of operators.
* `Canon.FiniteType.KZ.doubleCrossing_assocBraid`: the double crossing.
* `Canon.FiniteType.KZ.prod_doubleCrossing_assocBraid`: the full twist of the first places.
-/

open scoped TensorProduct
open Set

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Canon.FiniteType.KZ

open LinearExpansion (mat)

open SimplePole

section Operators

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {A B : Module.End ℂ W} {ℏ : ℂ}

/-- The exponential of zero. -/
theorem endExp_zero : endExp (0 : Module.End ℂ W) = 1 := by
  rw [endExp, map_zero, NormedSpace.exp_zero, map_one]

/-- The exponential of a sum of commuting operators. -/
theorem endExp_add (h : Commute A B) : endExp (A + B) = endExp A * endExp B := by
  rw [endExp, endExp, endExp, ← map_mul, map_add,
    Matrix.exp_add_of_commute _ _ (h.map _)]

/-- The hexagon of the associators of operators whose sum commutes with them. -/
theorem endPhi_hexagon {a b c : Module.End ℂ W} (ha : Commute (a + b + c) a)
    (hb : Commute (a + b + c) b) (h₁ : ℏ / (2 * Real.pi * Complex.I) ∈ endNonResonant a)
    (h₂ : ℏ / (2 * Real.pi * Complex.I) ∈ endNonResonant b)
    (h₃ : ℏ / (2 * Real.pi * Complex.I) ∈ endNonResonant c) :
    endPhi ((ℏ / (2 * Real.pi * Complex.I)) • b) ((ℏ / (2 * Real.pi * Complex.I)) • c) *
          endExp ((ℏ / 2) • (a + c)) *
        endPhi ((ℏ / (2 * Real.pi * Complex.I)) • a) ((ℏ / (2 * Real.pi * Complex.I)) • b) =
      endExp ((ℏ / 2) • c) *
          endPhi ((ℏ / (2 * Real.pi * Complex.I)) • a) ((ℏ / (2 * Real.pi * Complex.I)) • c) *
        endExp ((ℏ / 2) • a) := by
  have e : ℏ / 2 = ℏ / (2 * Real.pi * Complex.I) * (Real.pi * Complex.I) := by
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have := complexPhi_hexagon (a := mat W a) (b := mat W b) (c := mat W c)
    (by simpa using ha.map (mat W)) (by simpa using hb.map (mat W)) ⟨h₁, h₂⟩
    ⟨h₂, h₃⟩ ⟨h₁, h₃⟩
  apply (mat W).injective
  simp only [endPhi, endExp, map_mul, map_smul, map_add, AlgEquiv.apply_symm_apply]
  simp only [smul_smul, ← e] at this
  exact this

end Operators

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {n : ℕ}
  {t : g ⊗[ℂ] g} {ℏ : ℂ}

/-- One crossing of the strand round its block, before and after, extends the block by one. -/
theorem assocBraid_mul_endExp_mul (ht : IsQuasitriangularTensor t)
    (hℏ : ℏ ∈ braidDomain V n t) (i : Fin (n - 1)) :
    assocBraid V t i ℏ *
          endExp (ℏ • blockSum V t (Finset.Iio (BraidGroup.left i)) {BraidGroup.left i}) *
        assocBraid V t i ℏ =
      endExp (ℏ • blockSum V t (Finset.Iio (BraidGroup.right i)) {BraidGroup.right i}) := by
  set l := BraidGroup.left i with hl
  set r := BraidGroup.right i with hr
  set S := Finset.Iio l with hS
  set z := ℏ / (2 * (Real.pi : ℂ) * Complex.I) with hz
  have hlr : l ≠ r := left_ne_right i
  have hSl : l ∉ S := by simp [hS]
  have hSr : r ∉ S := by simp [hS, hl, hr, Fin.lt_def, BraidGroup.left, BraidGroup.right]
  have eS : Finset.Iio r = S ∪ {l} := by
    ext a
    simp only [hS, Finset.mem_Iio, Finset.mem_union, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff,
      show (r : ℕ) = i + 1 from rfl, show (l : ℕ) = i from rfl]
    omega
  have dl : Disjoint S {l} := by simpa using hSl
  have dr : Disjoint S {r} := by simpa using hSr
  have dlr : Disjoint ({l} : Finset (Fin n)) {r} := by simpa using hlr
  set X := blockSum V t S {l} with hX
  set Y := blockSum V t S {r} with hY
  set C := chord V t l r with hC
  have hC' : blockSum V t {l} {r} = C := blockSum_singleton l r
  have nX : z ∈ endNonResonant X := mem_endNonResonant_blockSum hℏ dl
  have nY : z ∈ endNonResonant Y := mem_endNonResonant_blockSum hℏ dr
  have nC : z ∈ endNonResonant C := mem_endNonResonant_chord hℏ hlr
  -- the relations between the three sums
  have cX : Commute X (Y + C) := by
    rw [hY, ← hC', ← blockSum_union_left dl]
    exact commute_blockSum ht Finset.subset_union_left Finset.subset_union_right
      (Finset.disjoint_union_left.2 ⟨dr, dlr⟩)
  have cY : Commute Y (X + C) := by
    rw [hX, ← hC', blockSum_comm ht {l}, ← blockSum_union_left dr]
    exact commute_blockSum ht Finset.subset_union_left Finset.subset_union_right
      (Finset.disjoint_union_left.2 ⟨dl, dlr.symm⟩)
  have cC : Commute C (X + Y) := by
    rw [hX, hY, ← blockSum_union_right dlr, blockSum_comm ht S, ← hC']
    exact commute_blockSum ht Finset.subset_union_left Finset.subset_union_right
      (Finset.disjoint_union_left.2 ⟨dl.symm, dr.symm⟩)
  have tot : ∀ {a b : Module.End ℂ (⨂[ℂ] _ : Fin n, V)}, Commute a b → Commute (a + b) a :=
    fun h => (Commute.refl _).add_left h.symm
  have tX : Commute (X + Y + C) X := by rw [add_assoc]; exact tot cX
  have tY : Commute (X + Y + C) Y := by
    rw [show X + Y + C = Y + (X + C) by abel]; exact tot cY
  have tC : Commute (X + Y + C) C := by
    rw [show X + Y + C = C + (X + Y) by abel]; exact tot cC
  -- the exchange
  set s := exchange V i with hs
  have hss : s * s = 1 := exchange_mul_exchange i
  have mapS : S.map (Equiv.swap l r).toEmbedding = S := by
    ext a
    rw [Finset.mem_map_equiv, Equiv.symm_swap]
    rcases eq_or_ne a l with rfl | h₁
    · simp [hSl, hSr]
    rcases eq_or_ne a r with rfl | h₂
    · simp [hSl, hSr]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have sX : s * X = Y * s := by
    rw [hX, hs, exchange_mul_blockSum, mapS, Finset.map_singleton, Equiv.coe_toEmbedding,
      ← hl, ← hr, Equiv.swap_apply_left]
  have sC : s * C = C * s := (commute_exchange_chord ht i).eq
  have esC : s * endExp ((ℏ / 2) • C) = endExp ((ℏ / 2) • C) * s :=
    endExp_intertwine (by rw [mul_smul_comm, sC, smul_mul_assoc])
  have seX : s * endExp (ℏ • X) = endExp (ℏ • Y) * s :=
    endExp_intertwine (by rw [mul_smul_comm, sX, smul_mul_assoc])
  have sP₁ := endPhi_intertwine (z := z) sX sC nX nC nY nC
  have sP₂ := endPhi_intertwine (z := z) sC sX nC nX nC nY
  -- the two hexagons
  have hh₁ := endPhi_hexagon (ℏ := ℏ) (a := C) (b := X) (c := Y)
    (by rw [show C + X + Y = X + Y + C by abel]; exact tC)
    (by rw [show C + X + Y = X + Y + C by abel]; exact tX) nC nX nY
  have hh₂ := endPhi_hexagon (ℏ := ℏ) (a := Y) (b := X) (c := C)
    (by rw [show Y + X + C = X + Y + C by abel]; exact tY)
    (by rw [show Y + X + C = X + Y + C by abel]; exact tX) nY nX nC
  rw [← hz] at hh₁ hh₂
  rw [add_comm C Y] at hh₁
  have two : ∀ A : Module.End ℂ (⨂[ℂ] _ : Fin n, V),
      endExp (ℏ • A) = endExp ((ℏ / 2) • A) * endExp ((ℏ / 2) • A) := fun A => by
    rw [← endExp_add (Commute.refl _), ← add_smul, add_halves]
  have i₁ : endPhi (z • C) (z • X) * endPhi (z • X) (z • C) = 1 := endPhi_swap_mul nX nC
  have i₂ : endPhi (z • Y) (z • X) * endPhi (z • X) (z • Y) = 1 := endPhi_swap_mul nX nY
  have eβ : assocBraid V t i ℏ = endPhi (z • C) (z • X) * (s * endExp ((ℏ / 2) • C)) *
      endPhi (z • X) (z • C) := rfl
  have eR : blockSum V t (Finset.Iio r) {r} = Y + C := by
    rw [eS, blockSum_union_left dl, hC']
  rw [eβ, eR, two (Y + C)]
  generalize endPhi (z • C) (z • X) = P at hh₁ sP₂ i₁ ⊢
  generalize endPhi (z • X) (z • C) = P' at hh₂ sP₁ i₁ ⊢
  generalize endPhi (z • C) (z • Y) = Q at hh₁ sP₂
  generalize endPhi (z • Y) (z • C) = Q' at hh₂ sP₁
  generalize endPhi (z • X) (z • Y) = R at hh₁ i₂
  generalize endPhi (z • Y) (z • X) = R' at hh₂ i₂
  generalize endExp ((ℏ / 2) • (Y + C)) = E at hh₁ hh₂ ⊢
  generalize hec : endExp ((ℏ / 2) • C) = c at hh₁ hh₂ esC ⊢
  generalize hey : endExp ((ℏ / 2) • Y) = y at hh₁ hh₂
  have seX' : s * endExp (ℏ • X) = y * y * s := by rw [seX, two, hey]
  calc P * (s * c) * P' * endExp (ℏ • X) * (P * (s * c) * P')
      = P * c * (s * P') * endExp (ℏ • X) * (P * (s * c) * P') := by
        rw [esC]; simp only [mul_assoc]
    _ = P * c * Q' * (s * endExp (ℏ • X)) * P * (s * c) * P' := by
        rw [sP₁]; simp only [mul_assoc]
    _ = P * c * Q' * y * y * (s * P) * (s * c) * P' := by
        rw [seX']; simp only [mul_assoc]
    _ = P * c * Q' * y * y * Q * ((s * s) * c) * P' := by
        rw [sP₂]; simp only [mul_assoc]
    _ = P * (c * Q' * y) * (y * Q * c) * P' := by
        rw [hss, one_mul]; simp only [mul_assoc]
    _ = P * (P' * E * R') * (R * E * P) * P' := by rw [hh₁, hh₂]
    _ = (P * P') * E * (R' * R) * E * (P * P') := by simp only [mul_assoc]
    _ = E * E := by rw [i₁, i₂]; simp only [one_mul, mul_one]

/-- In the left-bracketed tensor power the double crossing of the place `m` round the places
before it is `exp (ℏ ∑_{a<m} t_am)`. -/
theorem doubleCrossing_assocBraid (ht : IsQuasitriangularTensor t)
    (hℏ : ℏ ∈ braidDomain V n t) {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin n, V)}
    (hB : ∀ (i : ℕ) (h : i < n - 1), B i = assocBraid V t ⟨i, h⟩ ℏ) (m : Fin n) :
    doubleCrossing B m = endExp (ℏ • blockSum V t (Finset.Iio m) {m}) := by
  obtain ⟨m, hm⟩ := m
  induction m with
  | zero =>
    have h : Finset.Iio (⟨0, hm⟩ : Fin n) = ∅ := by
      ext a; simp [Fin.lt_def]
    rw [doubleCrossing_zero, h, blockSum, Finset.sum_empty, smul_zero, endExp_zero]
  | succ m ih =>
    rw [doubleCrossing_succ, ih (by omega), hB m (by omega)]
    exact assocBraid_mul_endExp_mul ht hℏ ⟨m, by omega⟩

omit [FiniteDimensional ℂ V] in
/-- The chords inside a block and one further place. -/
theorem innerSum_insert {S : Finset (Fin n)} {m : Fin n} (h : ∀ a ∈ S, a < m) :
    innerSum V t (insert m S) = innerSum V t S + blockSum V t S {m} := by
  have hm : m ∉ S := fun e => lt_irrefl m (h m e)
  rw [innerSum, Finset.sum_insert hm, Finset.sum_eq_zero fun b hb => ?_, zero_add, innerSum,
    blockSum, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.filter_insert, if_pos (h a ha), Finset.sum_insert (by simp [hm]),
      Finset.sum_singleton, add_comm]
  · simp only [Finset.mem_filter, Finset.mem_insert] at hb
    rcases hb.1 with rfl | hb'
    · exact absurd hb.2 (lt_irrefl b)
    · exact absurd (hb.2.trans (h b hb')) (lt_irrefl m)

/-- In the left-bracketed tensor power the product of the double crossings of the first `m`
places is the full twist `exp (ℏ ∑_{a<b<m} t_ab)` of these places. -/
theorem prod_doubleCrossing_assocBraid (ht : IsQuasitriangularTensor t)
    (hℏ : ℏ ∈ braidDomain V n t) {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin n, V)}
    (hB : ∀ (i : ℕ) (h : i < n - 1), B i = assocBraid V t ⟨i, h⟩ ℏ) :
    ∀ m ≤ n, ((List.range m).map (doubleCrossing B)).prod =
      endExp (ℏ • innerSum V t ({a | (a : ℕ) < m} : Finset (Fin n)))
  | 0, _ => by simp [innerSum, endExp_zero]
  | m + 1, hm => by
    have eI : ({a | (a : ℕ) < m} : Finset (Fin n)) = Finset.Iio (⟨m, hm⟩ : Fin n) := by
      ext a; simp [Fin.lt_def]
    have eS : ({a | (a : ℕ) < m + 1} : Finset (Fin n)) =
        insert (⟨m, hm⟩ : Fin n) (Finset.Iio (⟨m, hm⟩ : Fin n)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Iio,
        Fin.lt_def, Fin.ext_iff]
      omega
    have hc : Commute (innerSum V t (Finset.Iio (⟨m, hm⟩ : Fin n)))
        (blockSum V t (Finset.Iio (⟨m, hm⟩ : Fin n)) {⟨m, hm⟩}) :=
      Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb =>
        commute_chord_blockSum ht ha (Finset.mem_filter.1 hb).1 (by simp)
    rw [List.range_succ, List.map_append, List.prod_append,
      prod_doubleCrossing_assocBraid ht hℏ hB m (by omega), List.map_singleton,
      List.prod_singleton, show doubleCrossing B m = doubleCrossing B (⟨m, hm⟩ : Fin n) from rfl,
      doubleCrossing_assocBraid ht hℏ hB, eI, eS, innerSum_insert fun a ha => by simpa using ha,
      smul_add, endExp_add ((hc.smul_left ℏ).smul_right ℏ)]

end Canon.FiniteType.KZ

end
