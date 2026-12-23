import Canon.Soergel.Hochschild
import Canon.Soergel.Rouquier
import Canon.Published3.Soergel.BottSamelsonSplitting

/-!
# The Koszul complex of the bimodule `B_i`

On `B_i` the variables other than `x_i` and `x_(i+1)` act in the same way from both sides, and so
does `x_i + x_(i+1)`. So the Koszul differential of `B_i` is made of the one operator
`θ m = x_i m - m x_i`.
-/

open TensorProduct

namespace Published3.Soergel

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The element `x_m ⊗ 1 - 1 ⊗ x_m` of `B_i`. -/
noncomputable def differenceElement (m : Fin n) :
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  (MvPolynomial.X m : MvPolynomial (Fin n) k) ⊗ₜ (1 : MvPolynomial (Fin n) k) -
    (1 : MvPolynomial (Fin n) k) ⊗ₜ (MvPolynomial.X m : MvPolynomial (Fin n) k)

theorem theta_soergel_apply (m : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (soergel k n i).theta m t = differenceElement k n i m * t :=
  (sub_mul _ _ t).symm

/-- The variables other than `x_i` and `x_(i+1)` act in the same way from both sides of `B_i`. -/
theorem differenceElement_of_ne {m : Fin n} (h : m ≠ lo n i) (h' : m ≠ hi n i) :
    differenceElement k n i m = 0 := by
  rw [differenceElement, tmul_one_eq_one_tmul k n i _ (X_mem_invariants k n i m h h'), sub_self]

/-- The sum `x_i + x_(i+1)` acts in the same way from both sides of `B_i`. -/
theorem differenceElement_hi :
    differenceElement k n i (hi n i) = -differenceElement k n i (lo n i) := by
  have h := tmul_one_eq_one_tmul k n i _ (X_add_X_mem_invariants k n i)
  rw [add_tmul, tmul_add (R := invariants k n i)] at h
  rw [differenceElement, differenceElement]
  linear_combination h

theorem leftSum_eq (p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    leftSum k n i p = p.1 ⊗ₜ 1 + p.2 ⊗ₜ 1 * 1 ⊗ₜ MvPolynomial.X (lo n i) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

/-- The product with `x_i ⊗ 1 - 1 ⊗ x_i` in the left coordinates of `B_i`. -/
theorem differenceElement_mul_leftSum (p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    differenceElement k n i (lo n i) * leftSum k n i p =
      leftSum k n i (MvPolynomial.X (lo n i) * (p.1 + p.2 * MvPolynomial.X (hi n i)),
        -(p.1 + p.2 * MvPolynomial.X (hi n i))) := by
  have h1 := tmul_one_eq_one_tmul k n i _ (X_add_X_mem_invariants k n i)
  have h2 := tmul_one_eq_one_tmul k n i _ (X_mul_X_mem_invariants k n i)
  have hm : ∀ f g : MvPolynomial (Fin n) k,
      ((f * g) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) = f ⊗ₜ 1 * g ⊗ₜ 1 := fun f g => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hm' : ∀ f g : MvPolynomial (Fin n) k,
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (f * g)) = 1 ⊗ₜ f * 1 ⊗ₜ g := fun f g => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [add_tmul, tmul_add (R := invariants k n i)] at h1
  rw [hm, hm'] at h2
  rw [leftSum_eq, leftSum_eq, differenceElement]
  simp only [hm, add_tmul, neg_tmul]
  linear_combination (p.2 ⊗ₜ 1 * 1 ⊗ₜ MvPolynomial.X (lo n i)) * h1 - (p.2 ⊗ₜ 1) * h2

theorem mem_soergel_piece (a : ℤ)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    t ∈ (soergel k n i).piece a 0 ↔ t ∈ soergelPiece k n i (a + 1) :=
  Iff.rfl

/-- A homogeneous element of `B_i` that is killed by the multiplication is a product with
`x_i ⊗ 1 - 1 ⊗ x_i`. -/
theorem exists_differenceElement_mul (a : ℤ)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (ht : t ∈ soergelPiece k n i a) (h : mulMap k n i t = 0) :
    ∃ u ∈ soergelPiece k n i (a - 2), differenceElement k n i (lo n i) * u = t := by
  obtain ⟨p, rfl⟩ := (leftSum_bijective k n i).2 t
  have hp := (leftSum_mem_soergelPiece_iff k n i a p).mp ht
  have h1 : p.1 + p.2 * MvPolynomial.X (lo n i) = 0 := by
    have h2 : leftSum k n i p = p.1 ⊗ₜ 1 + p.2 ⊗ₜ MvPolynomial.X (lo n i) := rfl
    rwa [h2, map_add, mulMap_tmul, mulMap_tmul, mul_one] at h
  refine ⟨leftSum k n i (-p.2, 0),
    (leftSum_mem_soergelPiece_iff k n i _ _).mpr ⟨neg_mem hp.2, zero_mem _⟩, ?_⟩
  rw [differenceElement_mul_leftSum]
  congr 1
  refine Prod.ext ?_ ?_
  · change MvPolynomial.X (lo n i) * (-p.2 + 0 * MvPolynomial.X (hi n i)) = p.1
    linear_combination -h1
  · change -(-p.2 + 0 * MvPolynomial.X (hi n i)) = p.2
    ring

/-- The map `R → B_i` in the left coordinates. -/
theorem unitMap_eq_leftSum (f : MvPolynomial (Fin n) k) :
    unitMap k n i f = leftSum k n i (-(f * MvPolynomial.X (hi n i)), f) := by
  have h1 := tmul_one_eq_one_tmul k n i _ (X_add_X_mem_invariants k n i)
  rw [add_tmul, tmul_add (R := invariants k n i)] at h1
  have hm : f ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) * (MvPolynomial.X (hi n i)) ⊗ₜ 1 =
      (f * MvPolynomial.X (hi n i)) ⊗ₜ 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [unitMap_apply, leftSum_eq, unitElement, neg_tmul]
  linear_combination (f ⊗ₜ 1) * h1 - hm

theorem unitMap_injective : Function.Injective (unitMap k n i) := by
  intro f g h
  rw [unitMap_eq_leftSum, unitMap_eq_leftSum] at h
  exact congrArg Prod.snd ((leftSum_bijective k n i).1 h)

/-- The image of the map `R → B_i` is killed by `x_i ⊗ 1 - 1 ⊗ x_i`. -/
theorem differenceElement_mul_unitMap (f : MvPolynomial (Fin n) k) :
    differenceElement k n i (lo n i) * unitMap k n i f = 0 := by
  rw [unitMap_eq_leftSum, differenceElement_mul_leftSum, neg_add_cancel, mul_zero, neg_zero]
  exact map_zero _

/-- A homogeneous element of `B_i` that is killed by `x_i ⊗ 1 - 1 ⊗ x_i` lies in the image of the
map `R → B_i`. -/
theorem exists_unitMap (a : ℤ)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (ht : t ∈ soergelPiece k n i a) (h : differenceElement k n i (lo n i) * t = 0) :
    ∃ f ∈ polyPiece k n (a - 2), unitMap k n i f = t := by
  obtain ⟨p, rfl⟩ := (leftSum_bijective k n i).2 t
  have hp := (leftSum_mem_soergelPiece_iff k n i a p).mp ht
  refine ⟨p.2, hp.2, ?_⟩
  rw [differenceElement_mul_leftSum, ← map_zero (leftSum k n i)] at h
  have h1 := congrArg Prod.snd ((leftSum_bijective k n i).1 h)
  rw [unitMap_eq_leftSum]
  refine congrArg _ (Prod.ext ?_ rfl)
  change -(p.1 + p.2 * MvPolynomial.X (hi n i)) = 0 at h1
  linear_combination h1

theorem mulMap_differenceElement_mul
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    mulMap k n i (differenceElement k n i (lo n i) * t) = 0 := by
  rw [mulMap_mul, differenceElement, map_sub, mulMap_tmul, mulMap_tmul, mul_one, one_mul, sub_self,
    zero_mul]

theorem lt_hi_iff (m : Fin n) : m < hi n i ↔ m < lo n i ∨ m = lo n i := by
  rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff]
  simp only [lo, hi]
  omega

/-- The set obtained from `S` by exchanging the indices `i` and `i + 1`. -/
def swapSet (S : Finset (Fin n)) : Finset (Fin n) :=
  S.map (Equiv.swap (lo n i) (hi n i)).toEmbedding

theorem mem_swapSet (S : Finset (Fin n)) (m : Fin n) :
    m ∈ swapSet n i S ↔ Equiv.swap (lo n i) (hi n i) m ∈ S := by
  rw [swapSet, Finset.mem_map_equiv, Equiv.symm_swap]

theorem lo_mem_swapSet (S : Finset (Fin n)) : lo n i ∈ swapSet n i S ↔ hi n i ∈ S := by
  rw [mem_swapSet, Equiv.swap_apply_left]

theorem hi_mem_swapSet (S : Finset (Fin n)) : hi n i ∈ swapSet n i S ↔ lo n i ∈ S := by
  rw [mem_swapSet, Equiv.swap_apply_right]

theorem card_swapSet (S : Finset (Fin n)) : (swapSet n i S).card = S.card :=
  Finset.card_map _

theorem swapSet_erase_hi (S : Finset (Fin n)) (h : lo n i ∉ S) :
    (swapSet n i S).erase (lo n i) = S.erase (hi n i) := by
  ext m
  rw [Finset.mem_erase, Finset.mem_erase, mem_swapSet]
  by_cases h1 : m = lo n i
  · subst h1
    simp [h]
  · by_cases h2 : m = hi n i
    · subst h2
      simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [h1, h2]

theorem swapSet_erase_lo (S : Finset (Fin n)) (h : lo n i ∈ S) (h' : hi n i ∈ S) :
    swapSet n i (S.erase (lo n i)) = S.erase (hi n i) := by
  ext m
  rw [Finset.mem_erase, mem_swapSet, Finset.mem_erase]
  by_cases h1 : m = lo n i
  · subst h1
    simp [h, h', (lo_ne_hi n i).symm, lo_ne_hi n i]
  · by_cases h2 : m = hi n i
    · subst h2
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [h1, h2]

/-- Away from the sets that contain both indices or none of them, the signs of the two indices in
sets exchanged by the transposition agree. -/
theorem koszulSign_swapSet (S : Finset (Fin n)) (h : lo n i ∉ S) :
    koszulSign (swapSet n i S) (lo n i) = koszulSign S (hi n i) := by
  rw [koszulSign, koszulSign]
  congr 2
  ext m
  rw [Finset.mem_filter, Finset.mem_filter, mem_swapSet, lt_hi_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Equiv.swap_apply_of_ne_of_ne h2.ne (h2.trans ((lt_hi_iff n i _).mpr (Or.inr rfl))).ne] at h1
    exact ⟨h1, Or.inl h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h2.ne (h2.trans ((lt_hi_iff n i _).mpr (Or.inr rfl))).ne]
      exact ⟨h1, h2⟩
    · exact absurd (h2 ▸ h1) h

theorem koszulSign_hi (S : Finset (Fin n)) (h : lo n i ∈ S) :
    koszulSign S (hi n i) = -koszulSign S (lo n i) := by
  have h1 : (S.filter fun m => m < hi n i) = insert (lo n i) (S.filter fun m => m < lo n i) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, lt_hi_iff]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl h2
    · rintro (h2 | ⟨h1, h2⟩)
      · exact ⟨h2 ▸ h, Or.inr h2⟩
      · exact ⟨h1, Or.inl h2⟩
  rw [koszulSign, koszulSign, h1, Finset.card_insert_of_notMem (by simp), pow_succ, mul_neg_one]

theorem koszulSign_mul_self (S : Finset (Fin n)) (m : Fin n) :
    koszulSign S m * koszulSign S m = 1 := by
  rw [koszulSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem differenceElement_hi_mul
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    differenceElement k n i (hi n i) * t = -(differenceElement k n i (lo n i) * t) := by
  rw [differenceElement_hi]
  ring

variable {k n} in
/-- The value of the Koszul differential at a set of variables. -/
theorem koszulD_apply_eq_sum (M : BimoduleComplex k n) (φ : Finset (Fin n) → M.carrier)
    (S : Finset (Fin n)) :
    M.koszulD φ S = ∑ m ∈ S, koszulSign S m • M.theta m (φ (S.erase m)) := by
  rw [koszulD, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

/-- The Koszul differential of `B_i`. -/
theorem koszulD_soergel_apply
    (φ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (S : Finset (Fin n)) :
    (soergel k n i).koszulD φ S =
      (if lo n i ∈ S then
        koszulSign S (lo n i) • (differenceElement k n i (lo n i) * φ (S.erase (lo n i))) else 0) -
      (if hi n i ∈ S then
        koszulSign S (hi n i) • (differenceElement k n i (lo n i) * φ (S.erase (hi n i)))
      else 0) := by
  have h0 : (soergel k n i).koszulD φ S =
      ∑ m ∈ S, koszulSign S m • (differenceElement k n i m * φ (S.erase m)) :=
    (koszulD_apply_eq_sum (soergel k n i) φ S).trans <| Finset.sum_congr rfl fun m _ =>
      congrArg (koszulSign S m • ·) (theta_soergel_apply k n i m _)
  have h1 : ∀ m, m ≠ lo n i → m ≠ hi n i →
      koszulSign S m • (differenceElement k n i m * φ (S.erase m)) = 0 := fun m h h' => by
    rw [differenceElement_of_ne k n i h h', zero_mul, smul_zero]
  have h2 : koszulSign S (hi n i) • (differenceElement k n i (hi n i) * φ (S.erase (hi n i))) =
      -(koszulSign S (hi n i) • (differenceElement k n i (lo n i) * φ (S.erase (hi n i)))) := by
    rw [differenceElement_hi_mul, smul_neg]
  rw [h0]
  by_cases hl : lo n i ∈ S <;> by_cases hh : hi n i ∈ S
  · rw [if_pos hl, if_pos hh, Finset.sum_eq_add_of_mem _ _ hl hh (lo_ne_hi n i)
      fun m _ hm => h1 m hm.1 hm.2, h2, sub_eq_add_neg]
  · rw [if_pos hl, if_neg hh, sub_zero, Finset.sum_eq_single_of_mem _ hl]
    exact fun m hm h => h1 m h fun h' => hh (h' ▸ hm)
  · rw [if_neg hl, if_pos hh, zero_sub, Finset.sum_eq_single_of_mem _ hh, h2]
    exact fun m hm h => h1 m (fun h' => hl (h' ▸ hm)) h
  · rw [if_neg hl, if_neg hh, sub_zero]
    exact Finset.sum_eq_zero fun m hm => h1 m (fun h' => hl (h' ▸ hm)) fun h' => hh (h' ▸ hm)

/-- The sum of the values of a cochain at the two sets that the transposition exchanges, taken at
the sets that contain only the second of the two indices. -/
noncomputable def foldedValue
    (φ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (S : Finset (Fin n)) : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  φ S + if hi n i ∈ S then φ (swapSet n i S) else 0

/-- The Koszul differential of `B_i` at a set that contains the first index. -/
theorem koszulD_soergel_of_mem
    (φ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (S : Finset (Fin n)) (h : lo n i ∈ S) :
    (soergel k n i).koszulD φ S = koszulSign S (lo n i) •
      (differenceElement k n i (lo n i) * foldedValue k n i φ (S.erase (lo n i))) := by
  rw [koszulD_soergel_apply, if_pos h, foldedValue]
  by_cases hh : hi n i ∈ S
  · rw [if_pos hh, if_pos (Finset.mem_erase.mpr ⟨(lo_ne_hi n i).symm, hh⟩), koszulSign_hi n i S h,
      swapSet_erase_lo n i S h hh, mul_add, smul_add, neg_smul, sub_neg_eq_add]
  · rw [if_neg hh, if_neg fun h' => hh (Finset.mem_of_mem_erase h'), sub_zero, add_zero]

/-- The Koszul differential of `B_i`, folded at a set that does not contain the first index. -/
theorem foldedValue_koszulD_soergel
    (φ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (S : Finset (Fin n)) (h : lo n i ∉ S) :
    foldedValue k n i ((soergel k n i).koszulD φ) S = 0 := by
  change (soergel k n i).koszulD φ S +
    (if hi n i ∈ S then (soergel k n i).koszulD φ (swapSet n i S) else 0) = 0
  rw [koszulD_soergel_apply, if_neg h]
  by_cases hh : hi n i ∈ S
  · rw [if_pos hh, if_pos hh, koszulD_soergel_apply, if_pos ((lo_mem_swapSet n i S).mpr hh),
      if_neg fun h' => h ((hi_mem_swapSet n i S).mp h'), swapSet_erase_hi n i S h,
      koszulSign_swapSet n i S h, zero_sub, sub_zero]
    exact neg_add_cancel _
  · rw [if_neg hh, if_neg hh, sub_zero]
    exact add_zero _

theorem swapSet_eq_insert (S : Finset (Fin n)) (h : lo n i ∉ S) (h' : hi n i ∈ S) :
    swapSet n i S = insert (lo n i) (S.erase (hi n i)) := by
  rw [← swapSet_erase_hi n i S h, Finset.insert_erase ((lo_mem_swapSet n i S).mpr h')]

/-- A cochain of `B_i` vanishes if it vanishes at the sets that contain the first index and if its
folded values at the other sets vanish. -/
theorem eq_zero_of_foldedValue_eq_zero
    {φ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (h1 : ∀ S, lo n i ∈ S → φ S = 0) (h2 : ∀ S, lo n i ∉ S → foldedValue k n i φ S = 0) :
    φ = 0 := by
  funext S
  by_cases h : lo n i ∈ S
  · exact h1 S h
  · have h3 := h2 S h
    rw [foldedValue] at h3
    by_cases hh : hi n i ∈ S
    · rwa [if_pos hh, h1 _ ((lo_mem_swapSet n i S).mpr hh), add_zero] at h3
    · rwa [if_neg hh, add_zero] at h3

theorem foldedValue_sub
    (φ ψ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (S : Finset (Fin n)) :
    foldedValue k n i (φ - ψ) S = foldedValue k n i φ S - foldedValue k n i ψ S := by
  rw [foldedValue, foldedValue, foldedValue]
  split_ifs
  · rw [Pi.sub_apply, Pi.sub_apply]
    abel
  · rw [Pi.sub_apply, add_zero, add_zero, add_zero]

/-- Cochains of `B_i` with the same values at the sets that contain the first index and with the
same folded values at the other sets are equal. -/
theorem eq_of_foldedValue_eq
    {φ ψ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (h1 : ∀ S, lo n i ∈ S → φ S = ψ S)
    (h2 : ∀ S, lo n i ∉ S → foldedValue k n i φ S = foldedValue k n i ψ S) : φ = ψ := by
  refine sub_eq_zero.mp (eq_zero_of_foldedValue_eq_zero k n i (fun S h => ?_) fun S h => ?_)
  · rw [Pi.sub_apply, h1 S h, sub_self]
  · rw [foldedValue_sub, h2 S h, sub_self]

/-- A cochain of `B_i` is a coboundary if its values at the sets that contain the first index are
killed by the multiplication and its folded values at the other sets vanish. -/
theorem exists_koszulD_eq (a j : ℤ)
    (ρ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (h0 : ∀ S, ρ S ∈ soergelPiece k n i (a + 2 * j + 1)) (h0' : ∀ S, (S.card : ℤ) ≠ j → ρ S = 0)
    (h1 : ∀ S, lo n i ∈ S → mulMap k n i (ρ S) = 0)
    (h2 : ∀ S, lo n i ∉ S → foldedValue k n i ρ S = 0) :
    ∃ ψ ∈ (soergel k n i).hochschildCochain a (j - 1) 0, (soergel k n i).koszulD ψ = ρ := by
  have h3 : ∀ S, lo n i ∈ S → ∃ w ∈ soergelPiece k n i (a + 2 * (j - 1) + 1),
      differenceElement k n i (lo n i) * w = ρ S ∧ ((S.card : ℤ) ≠ j → w = 0) := by
    intro S h
    by_cases hj : (S.card : ℤ) = j
    · obtain ⟨w, hw, hw'⟩ := exists_differenceElement_mul k n i _ _ (h0 S) (h1 S h)
      refine ⟨w, ?_, hw', fun h' => absurd hj h'⟩
      rwa [show a + 2 * j + 1 - 2 = a + 2 * (j - 1) + 1 by ring] at hw
    · exact ⟨0, zero_mem _, by rw [mul_zero, h0' S hj], fun _ => rfl⟩
  choose! w hw hw' hw0 using h3
  let ψ : Finset (Fin n) → MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
    fun S => if lo n i ∈ S then 0 else
      koszulSign (insert (lo n i) S) (lo n i) • w (insert (lo n i) S)
  have hψ : ∀ S, lo n i ∈ S → ψ S = 0 := fun S h => if_pos h
  have hψ' : ∀ S, lo n i ∉ S → ψ S =
      koszulSign (insert (lo n i) S) (lo n i) • w (insert (lo n i) S) := fun S h => if_neg h
  refine ⟨ψ, fun S => ⟨?_, fun hS => ?_⟩, ?_⟩
  · change ψ S ∈ soergelPiece k n i (a + 2 * (j - 1) + 1)
    by_cases h : lo n i ∈ S
    · rw [hψ S h]
      exact zero_mem _
    · rw [hψ' S h]
      exact Submodule.smul_of_tower_mem _ _ (hw _ (Finset.mem_insert_self _ _))
  · change ψ S = 0
    by_cases h : lo n i ∈ S
    · exact hψ S h
    · rw [hψ' S h, hw0 _ (Finset.mem_insert_self _ _), smul_zero]
      rw [Finset.card_insert_of_notMem h]
      push_cast
      exact fun h' => hS (by linarith)
  · refine eq_of_foldedValue_eq k n i (fun S h => ?_) fun S h => ?_
    · refine (koszulD_soergel_of_mem k n i ψ S h).trans ?_
      have h4 : foldedValue k n i ψ (S.erase (lo n i)) = koszulSign S (lo n i) • w S := by
        rw [foldedValue, hψ' _ (Finset.notMem_erase _ S), Finset.insert_erase h]
        split_ifs with hh
        · rw [hψ _ ((lo_mem_swapSet n i _).mpr hh), add_zero]
        · rw [add_zero]
      rw [h4, mul_smul_comm, smul_smul, koszulSign_mul_self, one_smul, hw' S h]
    · rw [h2 S h]
      exact foldedValue_koszulD_soergel k n i ψ S h

end Published3.Soergel
