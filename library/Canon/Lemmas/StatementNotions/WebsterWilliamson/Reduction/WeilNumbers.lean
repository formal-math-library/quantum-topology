import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Chains
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.SpectralMaps
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Weights in a tower

An operator acts on the layers of a tower of long exact sequences by a scalar in every degree: by
`q ^ b` in degree `2 * b`. In odd degrees the layers vanish, and any number can be the scalar. We
choose one that is not a Weil number. Then the part of an even weight of the first groups of the
tower is the generalised eigenspace of the scalar of this degree. There are no odd weights, and no
weights below the degree.

## Main definitions

* `WebsterWilliamson.weilNumbers`: the Weil numbers of a weight.
* `StatementNotions.WebsterWilliamson.Edge.degreeScalar`: the scalar of a degree.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.isWeilNumber_degreeScalar_iff`: its weight.
* `StatementNotions.WebsterWilliamson.Edge.spectralPart_weilNumbers_eq`: the part of an even
  weight.
* `StatementNotions.WebsterWilliamson.Edge.spectralPart_open_eq_bot`: the groups of the open part have
  no weights below the degree.
-/

open CategoryTheory Polynomial

universe w' v u

noncomputable section

/-- The Weil numbers of a weight. -/
def WebsterWilliamson.weilNumbers (K : Type) [Field K] [CharZero K] (k : Type) [Field k] (v : ℤ) :
    Set K :=
  {α | IsWeilNumber (Nat.card k) v α}

open WebsterWilliamson

namespace StatementNotions.WebsterWilliamson.Edge

section Scalar

variable (K : Type) [Field K] (q : ℕ)

/-- The scalar by which the Frobenius automorphism acts in a degree: the power `q ^ b` in degree
`2 * b`. In odd degrees it is not a Weil number. -/
def degreeScalar (a : ℤ) : K := (if Even a then 1 else (q : K) + 1) * (q : K) ^ (a / 2)

theorem degreeScalar_two_mul (b : ℤ) : degreeScalar K q (2 * b) = (q : K) ^ b := by
  rw [degreeScalar, if_pos (even_two_mul b), one_mul, Int.mul_ediv_cancel_left b two_ne_zero]

theorem degreeScalar_two_mul_add_one (b : ℤ) :
    degreeScalar K q (2 * b + 1) = ((q : K) + 1) * (q : K) ^ b := by
  rw [degreeScalar, if_neg (Int.not_even_two_mul_add_one b), show (2 * b + 1) / 2 = b by omega]

variable {K q} [CharZero K]

theorem algebraMap_degreeScalar (a : ℤ) :
    algebraMap ℚ K (degreeScalar ℚ q a) = degreeScalar K q a := by
  rw [degreeScalar, degreeScalar]
  split_ifs <;> simp

theorem isWeilNumber_algebraMap_iff {v : ℤ} {r : ℚ} (hr : 0 < r) :
    IsWeilNumber q v (algebraMap ℚ K r) ↔ r ^ 2 = (q : ℚ) ^ v := by
  have h : ((q : ℝ) ^ ((v : ℝ) / 2)) ^ 2 = (q : ℝ) ^ v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q.cast_nonneg, Nat.cast_two,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_intCast]
  have h₁ : (r : ℝ) = (q : ℝ) ^ ((v : ℝ) / 2) ↔ (r : ℝ) ^ 2 = (q : ℝ) ^ v := by
    rw [← h]
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).symm
  have h₂ : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hr)]
  rw [IsWeilNumber, and_iff_right (isAlgebraic_algebraMap r), minpoly.eq_X_sub_C]
  simp only [map_sub, aeval_X, aeval_C, eq_ratCast, sub_eq_zero, forall_eq, h₂, h₁]
  rw [← Rat.cast_natCast, ← Rat.cast_pow, ← Rat.cast_zpow, Rat.cast_inj]

theorem isWeilNumber_degreeScalar_iff (hq : 1 < q) {v a : ℤ} :
    IsWeilNumber q v (degreeScalar K q a) ↔ Even a ∧ v = a := by
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have hpos : (0 : ℚ) < degreeScalar ℚ q a := by
    rw [degreeScalar]
    split_ifs <;> positivity
  rw [← algebraMap_degreeScalar, isWeilNumber_algebraMap_iff hpos]
  obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' a
  · rw [degreeScalar_two_mul, ← zpow_natCast, ← zpow_mul, zpow_right_inj₀ (by positivity) hq'.ne']
    simp [mul_comm b, eq_comm]
  · rw [degreeScalar_two_mul_add_one]
    simp only [Int.not_even_two_mul_add_one, false_and, iff_false]
    intro h
    have h' : ((q : ℚ) + 1) ^ 2 = (q : ℚ) ^ (v - 2 * b) := by
      rw [zpow_sub₀ (by positivity), ← h, mul_pow, mul_comm (2 : ℤ), zpow_mul]
      field_simp
    obtain hv | ⟨m, hm⟩ : v - 2 * b ≤ 0 ∨ ∃ m : ℕ, v - 2 * b = (m + 1 : ℕ) := by
      rcases le_or_gt (v - 2 * b) 0 with h | h
      · exact .inl h
      · exact .inr ⟨(v - 2 * b - 1).toNat, by omega⟩
    · have := zpow_le_one_of_nonpos₀ hq'.le hv
      nlinarith
    · rw [hm, zpow_natCast] at h'
      have h₁ : q ∣ (q + 1) ^ 2 := ⟨q ^ m, by rw [← pow_succ']; exact_mod_cast h'⟩
      have h₂ : q.Coprime (q + 1) := by simp
      exact hq.ne' ((h₂.pow_right 2).eq_one_of_dvd h₁)

theorem degreeScalar_injective (hq : 1 < q) : Function.Injective (degreeScalar K q) := by
  intro a a' h
  by_cases ha : Even a
  · have := (isWeilNumber_degreeScalar_iff (K := K) hq).2 ⟨ha, rfl⟩
    rw [h] at this
    exact ((isWeilNumber_degreeScalar_iff hq).1 this).2
  · have ha' : ¬ Even a' := fun ha' => by
      have := (isWeilNumber_degreeScalar_iff (K := K) hq).2 ⟨ha', rfl⟩
      rw [← h] at this
      exact ha ((isWeilNumber_degreeScalar_iff hq).1 this).1
    obtain ⟨b, rfl⟩ := Int.not_even_iff_odd.1 ha
    obtain ⟨b', rfl⟩ := Int.not_even_iff_odd.1 ha'
    rw [← algebraMap_degreeScalar (K := K), ← algebraMap_degreeScalar (K := K),
      (algebraMap ℚ K).injective.eq_iff, degreeScalar_two_mul_add_one,
      degreeScalar_two_mul_add_one, mul_right_inj' (by positivity),
      zpow_right_inj₀ (by positivity) (by exact_mod_cast hq.ne')] at h
    rw [h]

end Scalar

section Spectral

variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {t : Module.End K V}

/-- A polynomial that annihilates an operator vanishes at its eigenvalues. -/
theorem maxGenEigenspace_eq_bot {p : K[X]} (h : ∀ x, aeval t p x = 0) {α : K}
    (hα : p.eval α ≠ 0) : t.maxGenEigenspace α = ⊥ := by
  by_contra h'
  have : t.HasEigenvalue α := Module.End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one h'
  obtain ⟨x, hx⟩ := this.exists_hasEigenvector
  have h₁ := Module.End.aeval_apply_of_hasEigenvector (p := p) hx
  rw [h, eq_comm, smul_eq_zero] at h₁
  exact h₁.elim hα hx.2

variable [CharZero K] {k : Type} [Field k] [Finite k] {s v : ℤ} {m : ℕ}
  (h : ∀ x, aeval t (∏ i ∈ Finset.range m, (X - C (degreeScalar K (Nat.card k) (s + i)))) x = 0)

include h in
/-- The generalised eigenspace of a Weil number vanishes unless the number is the scalar of its
weight, and this weight is even and not smaller than the degree. -/
theorem maxGenEigenspace_eq_bot_of_mem_weilNumbers {α : K} (hα : α ∈ weilNumbers K k v)
    (hα' : α = degreeScalar K (Nat.card k) v → ¬ Even v ∨ v < s) : t.maxGenEigenspace α = ⊥ := by
  refine maxGenEigenspace_eq_bot h fun h' => ?_
  rw [eval_prod, Finset.prod_eq_zero_iff] at h'
  obtain ⟨i, -, hi⟩ := h'
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  subst hi
  obtain ⟨h₁, rfl⟩ := (isWeilNumber_degreeScalar_iff Finite.one_lt_card).1 hα
  obtain h' | h' := hα' rfl
  · exact h' h₁
  · omega

include h in
/-- There are no odd weights, and no weights below the degree. -/
theorem spectralPart_weilNumbers_eq_bot (hv : ¬ Even v ∨ v < s) :
    spectralPart (weilNumbers K k v) t = ⊥ :=
  iSup₂_eq_bot.2 fun _ hα => maxGenEigenspace_eq_bot_of_mem_weilNumbers h hα fun _ => hv

include h in
/-- The part of an even weight is the generalised eigenspace of the scalar of this weight. -/
theorem spectralPart_weilNumbers_eq (hv : Even v) :
    spectralPart (weilNumbers K k v) t = t.maxGenEigenspace (degreeScalar K (Nat.card k) v) := by
  refine le_antisymm (iSup₂_le fun α hα => ?_) (le_iSup₂_of_le _
    ((isWeilNumber_degreeScalar_iff Finite.one_lt_card).2 ⟨hv, rfl⟩ : _ ∈ weilNumbers K k v) le_rfl)
  by_cases h' : α = degreeScalar K (Nat.card k) v
  · rw [h']
  · rw [maxGenEigenspace_eq_bot_of_mem_weilNumbers h hα fun h'' => (h' h'').elim]
    exact bot_le

end Spectral

section Open

attribute [local instance] Abelian.hasFiniteBiproducts

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{w'} A] {R : Type} [CommRing R] [Linear R A] {K : Type} [Field K] [CharZero K]
  [Algebra R K] [Module.Flat R K] {k : Type} [Field k] [Finite k]
  {P : Finset (Coordinate w) ⥤ A} {L : Finset (Fin w.length) ⥤ DerivedCategory A} {t : P ⟶ P}
  (hP : ∀ J (p : ℤ), 0 < p → ((lociComplex P).obj J).ExactAt p)
  (ht : ∀ J I a (x : Maps R K (P.obj J) (L.obj I) a),
    Maps.map (t.app J) (𝟙 _) a x = degreeScalar K (Nat.card k) a • x)

include hP ht in
/-- The groups of the functions that vanish on the loci have no weights below the degree. -/
theorem spectralPart_open_eq_bot (J : Finset (Coordinate w)) (I : Finset (Fin w.length)) {s v : ℤ}
    (hv : v < s) : spectralPart (weilNumbers K k v) (Maps.map (R := R)
      (HomologicalComplex.cyclesMap ((lociComplexMap t).app J) 0) (𝟙 (L.obj I)) s) = ⊥ := by
  obtain ⟨m, hm⟩ := (layeredTower (hP J) (isZero_lociComplex P J)
    (degreeScalar_injective Finite.one_lt_card)
      (map_lociComplexMap ht J I)).exists_aeval_eq_zero 0 s
  exact spectralPart_weilNumbers_eq_bot hm (.inr hv)

end Open

end StatementNotions.WebsterWilliamson.Edge
