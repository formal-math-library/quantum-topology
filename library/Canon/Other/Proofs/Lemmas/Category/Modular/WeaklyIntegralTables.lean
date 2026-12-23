import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Fusion tables with given squared dimensions and at most five labels

Counting dimensions determines or constrains the fusion numbers of a commutative fusion table once
the squared dimensions are one of the few multisets allowed in the weakly integral case.
-/

namespace Canon

variable {r : ℕ} [NeZero r]

/-- The laws of the fusion numbers `T i j l` of a commutative fusion ring with unit label `0`,
duality `du` and squared dimensions `v`. -/
structure IsSqDimFusionTable (v : Fin r → ℕ) (du : Fin r → Fin r)
    (T : Fin r → Fin r → Fin r → ℕ) : Prop where
  unit_left : ∀ j l, T 0 j l = if j = l then 1 else 0
  comm : ∀ i j l, T i j l = T j i l
  unit_right : ∀ i j, T i j 0 = if du i = j then 1 else 0
  frobenius : ∀ i j l, T (du i) j l = T i l j
  du_du : ∀ i, du (du i) = i
  sqDim_du : ∀ i, v (du i) = v i
  sum_sqrt : ∀ i j, ∑ l, T i j l * Nat.sqrt (v l * (v i * v j)) = v i * v j
  isSquare : ∀ i j l, T i j l ≠ 0 → IsSquare (v l * (v i * v j))

/-- The fusion numbers of the Ising category, in the numbering `1, ψ, σ`. -/
def isingFusion : Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]],
    ![![0, 0, 1], ![0, 0, 1], ![1, 1, 0]]]

/-- The fusion numbers of `SU(2)` at level four, in the numbering of the spins
`0, 2, 1, 1/2, 3/2`. -/
def suTwoLevelFourFusion : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]],
    ![![0, 0, 1, 0, 0], ![0, 0, 1, 0, 0], ![1, 1, 1, 0, 0], ![0, 0, 0, 1, 1], ![0, 0, 0, 1, 1]],
    ![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 1], ![1, 0, 1, 0, 0], ![0, 1, 1, 0, 0]],
    ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 1, 1, 0, 0], ![1, 0, 1, 0, 0]]]

/-- Two symmetric functions of three labels agree if they agree on sorted labels. -/
theorem eq_of_eq_of_le {ι : Type*} [LinearOrder ι] {f g : ι → ι → ι → ℕ}
    (hf : ∀ i j l, f i j l = f j i l) (hf' : ∀ i j l, f i j l = f i l j)
    (hg : ∀ i j l, g i j l = g j i l) (hg' : ∀ i j l, g i j l = g i l j)
    (h : ∀ i j l, i ≤ j → j ≤ l → f i j l = g i j l) : f = g := by
  funext i j l
  rcases le_total i j with hij | hji <;> rcases le_total j l with hjl | hlj <;>
    rcases le_total i l with hil | hli
  · exact h i j l hij hjl
  · exact h i j l hij hjl
  · rw [hf', hg']
    exact h i l j hil hlj
  · rw [hf' i j, hf l i j |>.symm, hg' i j, hg l i j |>.symm]
    exact h l i j hli hij
  · rw [hf i j, hg i j]
    exact h j i l hji hil
  · rw [hf i j, hf' j i, hg i j, hg' j i]
    exact h j l i hjl hli
  · rw [hf i j, hf' j i, hf j l, hg i j, hg' j i, hg j l]
    exact h l j i hlj hji
  · rw [hf i j, hf' j i, hf j l, hg i j, hg' j i, hg j l]
    exact h l j i hlj hji

namespace IsSqDimFusionTable

variable {v : Fin r → ℕ} {du : Fin r → Fin r} {T : Fin r → Fin r → Fin r → ℕ}

theorem du_zero (h : IsSqDimFusionTable v du T) : du 0 = 0 := by
  have h0 := h.unit_right 0 0
  rw [h.unit_left, if_pos rfl] at h0
  by_contra hne
  rw [if_neg hne] at h0
  exact one_ne_zero h0

/-- A label of dimension one sends a label to a single label if some label of the same dimension
occurs in the product. -/
theorem eq_ite_of_ne_zero (h : IsSqDimFusionTable v du T) (hv : ∀ l, 0 < v l) {i j w : Fin r}
    (hi : v i = 1) (hw : v w = v j) (hT : T i j w ≠ 0) (z : Fin r) :
    T i j z = if z = w then 1 else 0 := by
  have hs := h.sum_sqrt i j
  simp only [hi, one_mul] at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), hw, Nat.sqrt_eq] at hs
  have h1 : T i j w = 1 := by
    have h2 : v j ≤ T i j w * v j := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hT)
    exact Nat.eq_of_mul_eq_mul_right (hv j) (show T i j w * v j = 1 * v j by omega)
  rw [h1] at hs
  split_ifs with hz
  · rw [hz, h1]
  · by_contra hne
    have hterm : 0 < T i j z * Nat.sqrt (v z * v j) :=
      Nat.mul_pos (Nat.pos_of_ne_zero hne) (Nat.sqrt_pos.2 (Nat.mul_pos (hv z) (hv j)))
    have := Finset.single_le_sum (f := fun l => T i j l * Nat.sqrt (v l * v j))
      (fun l _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩)
    omega

theorem symm_of_du_eq (h : IsSqDimFusionTable v du T) (hdu : ∀ i, du i = i) (i j l : Fin r) :
    T i j l = T i l j := by
  rw [← h.frobenius i j l, hdu]

end IsSqDimFusionTable

/-- Squared dimensions `1, 1, 2` force the Ising fusion rules. -/
theorem eq_isingFusion {du : Fin 3 → Fin 3} {T : Fin 3 → Fin 3 → Fin 3 → ℕ}
    (h : IsSqDimFusionTable ![1, 1, 2] du T) : T = isingFusion := by
  have key : ∀ f : Fin 3 → Fin 3, f 0 = 0 → (∀ i, f (f i) = i) →
      (∀ i, (![1, 1, 2] : Fin 3 → ℕ) (f i) = ![1, 1, 2] i) → ∀ i, f i = i := by decide +kernel
  have hdu := key du h.du_zero h.du_du h.sqDim_du
  have hs := h.symm_of_du_eq hdu
  have hz : ∀ i j l : Fin 3, ¬ IsSquare (![1, 1, 2] l * (![1, 1, 2] i * ![1, 1, 2] j)) →
      T i j l = 0 := fun i j l hn => by_contra fun h0 => hn (h.isSquare i j l h0)
  have z1 := hz 1 1 2 (by decide +kernel)
  have z2 := hz 2 2 2 (by decide +kernel)
  have q : Nat.sqrt 4 = 2 := by decide +kernel
  have e1 := h.sum_sqrt 1 1
  have e2 := h.sum_sqrt 1 2
  simp [Fin.sum_univ_three, h.unit_right, hdu, hs 1 2 1, z1, q] at e1 e2
  refine eq_of_eq_of_le h.comm hs (by decide) (by decide) ?_
  intro i j l hij hjl
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
    | exact absurd hij (by decide)
    | exact absurd hjl (by decide)
    | exact (h.unit_left _ _).trans rfl
    | exact e1
    | exact e2
    | exact z1
    | exact z2

/-- With squared dimensions `1, 1, 4, 6` the invertible label fixes both others. -/
theorem ne_zero_of_one_one_four_six {du : Fin 4 → Fin 4} {T : Fin 4 → Fin 4 → Fin 4 → ℕ}
    (h : IsSqDimFusionTable ![1, 1, 4, 6] du T) : T 1 2 2 ≠ 0 ∧ T 1 3 3 ≠ 0 := by
  have key : ∀ f : Fin 4 → Fin 4, f 0 = 0 → (∀ i, f (f i) = i) →
      (∀ i, (![1, 1, 4, 6] : Fin 4 → ℕ) (f i) = ![1, 1, 4, 6] i) → ∀ i, f i = i := by
    decide +kernel
  have hdu := key du h.du_zero h.du_du h.sqDim_du
  have hs := h.symm_of_du_eq hdu
  have hz : ∀ i j l : Fin 4, ¬ IsSquare (![1, 1, 4, 6] l * (![1, 1, 4, 6] i * ![1, 1, 4, 6] j)) →
      T i j l = 0 := fun i j l hn => by_contra fun h0 => hn (h.isSquare i j l h0)
  have q : Nat.sqrt 16 = 4 ∧ Nat.sqrt 64 = 8 ∧ Nat.sqrt 36 = 6 := by decide +kernel
  have e1 := h.sum_sqrt 1 3
  have e2 := h.sum_sqrt 2 2
  simp [Fin.sum_univ_four, h.unit_right, hdu, hz 1 3 1 (by decide +kernel),
    hz 1 3 2 (by decide +kernel), hz 2 2 3 (by decide +kernel), hs 2 2 1, h.comm 2 1 2, q] at e1 e2
  omega

/-- With squared dimensions `1, 1, 4, 4, 10` the invertible label fixes the label of dimension
`√10` and one of the others. -/
theorem ne_zero_of_one_one_four_four_ten {du : Fin 5 → Fin 5}
    {T : Fin 5 → Fin 5 → Fin 5 → ℕ} (h : IsSqDimFusionTable ![1, 1, 4, 4, 10] du T) :
    (T 1 2 2 ≠ 0 ∨ T 1 3 3 ≠ 0) ∧ T 1 4 4 ≠ 0 := by
  have key : ∀ f : Fin 5 → Fin 5, f 0 = 0 → (∀ i, f (f i) = i) →
      (∀ i, (![1, 1, 4, 4, 10] : Fin 5 → ℕ) (f i) = ![1, 1, 4, 4, 10] i) →
      f 1 = 1 ∧ f 4 = 4 ∧ (f 2 = 2 ∧ f 3 = 3 ∨ f 2 = 3 ∧ f 3 = 2) := by decide +kernel
  obtain ⟨h1, h4, h23⟩ := key du h.du_zero h.du_du h.sqDim_du
  have hz : ∀ i j l : Fin 5,
      ¬ IsSquare (![1, 1, 4, 4, 10] l * (![1, 1, 4, 4, 10] i * ![1, 1, 4, 4, 10] j)) →
      T i j l = 0 := fun i j l hn => by_contra fun h0 => hn (h.isSquare i j l h0)
  have q : Nat.sqrt 16 = 4 ∧ Nat.sqrt 64 = 8 ∧ Nat.sqrt 100 = 10 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have e := h.sum_sqrt 2 2
      have h0 := h.frobenius 2 2 1
      rw [h2, h.comm 2 1 2] at h0
      simp [Fin.sum_univ_five, h.unit_right, h2, h0, hz 2 2 4 (by decide +kernel), q] at e
      omega
    · have e := h.sum_sqrt 2 3
      have h0 := h.frobenius 3 3 1
      rw [h3, h.comm 3 1 3] at h0
      simp [Fin.sum_univ_five, h.unit_right, h2, h0, hz 2 3 4 (by decide +kernel), q] at e
      omega
  · have e := h.sum_sqrt 1 4
    simp [Fin.sum_univ_five, hz 1 4 0 (by decide +kernel), hz 1 4 1 (by decide +kernel),
      hz 1 4 2 (by decide +kernel), hz 1 4 3 (by decide +kernel), q] at e
    omega

/-- With squared dimensions `1, 1, 1, 3` no invertible label but the unit is self-dual. -/
theorem du_ne_of_one_one_one_three {du : Fin 4 → Fin 4} {T : Fin 4 → Fin 4 → Fin 4 → ℕ}
    (h : IsSqDimFusionTable ![1, 1, 1, 3] du T) : du 1 ≠ 1 ∧ du 2 ≠ 2 := by
  have key : ∀ f : Fin 4 → Fin 4, f 0 = 0 → (∀ i, f (f i) = i) →
      (∀ i, (![1, 1, 1, 3] : Fin 4 → ℕ) (f i) = ![1, 1, 1, 3] i) →
      f 1 = 1 ∧ f 2 = 2 ∨ f 1 ≠ 1 ∧ f 2 ≠ 2 := by decide +kernel
  refine (key du h.du_zero h.du_du h.sqDim_du).resolve_left fun ⟨h1, h2⟩ => ?_
  have hz : ∀ i j l : Fin 4, ¬ IsSquare (![1, 1, 1, 3] l * (![1, 1, 1, 3] i * ![1, 1, 1, 3] j)) →
      T i j l = 0 := fun i j l hn => by_contra fun h0 => hn (h.isSquare i j l h0)
  have e11 := h.sum_sqrt 1 1
  have e22 := h.sum_sqrt 2 2
  have e12 := h.sum_sqrt 1 2
  have f1 := h.frobenius 1 2 1
  have f2 := h.frobenius 2 2 1
  rw [h1] at f1
  rw [h2, h.comm 2 1 2] at f2
  simp [Fin.sum_univ_four, h.unit_right, h1, h2, f1, hz 1 1 3 (by decide +kernel),
    hz 2 2 3 (by decide +kernel), hz 1 2 3 (by decide +kernel)] at e11 e22 e12
  omega

/-- With squared dimensions `1, 1, 1, 1, 4` the invertible labels fix the last one, whose square
is their sum. -/
theorem fusion_of_four_units {du : Fin 5 → Fin 5} {T : Fin 5 → Fin 5 → Fin 5 → ℕ}
    (h : IsSqDimFusionTable ![1, 1, 1, 1, 4] du T) :
    (∀ g, g ≠ 4 → T g 4 4 ≠ 0) ∧ ∀ l, T 4 4 l = if l = 4 then 0 else 1 := by
  have key : ∀ f : Fin 5 → Fin 5, (∀ i, (![1, 1, 1, 1, 4] : Fin 5 → ℕ) (f i) =
      ![1, 1, 1, 1, 4] i) → f 4 = 4 ∧ ∀ i, i ≠ 4 → f i ≠ 4 := by decide +kernel
  obtain ⟨h4, hne⟩ := key du h.sqDim_du
  have q : Nat.sqrt 4 = 2 ∧ Nat.sqrt 16 = 4 ∧ Nat.sqrt 64 = 8 := by decide +kernel
  have hv : ∀ i : Fin 5, i ≠ 4 → (![1, 1, 1, 1, 4] : Fin 5 → ℕ) i = 1 := by decide
  have h0 : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 → T a b 4 = 0 := fun a b ha hb => by
    have e := h.sum_sqrt a b
    simp [Fin.sum_univ_five, hv a ha, hv b hb, q] at e
    omega
  have hg : ∀ g, g ≠ 4 → T g 4 4 = 1 := fun g hg => by
    have e := h.sum_sqrt g 4
    have hz : ∀ l, l ≠ 4 → T g 4 l = 0 := fun l hl => by
      rw [← h.du_du g, h.frobenius]
      exact h0 _ _ (hne g hg) hl
    simp [Fin.sum_univ_five, hv g hg, hz, q] at e
    omega
  refine ⟨fun g hg' => by rw [hg g hg']; exact one_ne_zero, fun l => ?_⟩
  have hl : ∀ l, l ≠ 4 → T 4 4 l = 1 := fun l hl => by
    have := h.frobenius 4 4 l
    rw [h4, h.comm 4 l 4, hg l hl] at this
    exact this
  split_ifs with hl4
  · subst hl4
    have e := h.sum_sqrt 4 4
    simp [Fin.sum_univ_five, hl, q] at e
    omega
  · exact hl l hl4

/-- With squared dimensions `1, 1, 4, 3, 3` the invertible label fixes the label of dimension two
and sends that of dimension `√3` to itself or to the other one. -/
theorem ne_zero_of_suTwoLevelFour {du : Fin 5 → Fin 5} {T : Fin 5 → Fin 5 → Fin 5 → ℕ}
    (h : IsSqDimFusionTable ![1, 1, 4, 3, 3] du T) :
    T 1 2 2 ≠ 0 ∧ (T 1 3 3 ≠ 0 ∨ T 1 3 4 ≠ 0) := by
  have key : ∀ f : Fin 5 → Fin 5, f 0 = 0 → (∀ i, f (f i) = i) →
      (∀ i, (![1, 1, 4, 3, 3] : Fin 5 → ℕ) (f i) = ![1, 1, 4, 3, 3] i) →
      f 1 = 1 ∧ f 2 = 2 := by decide +kernel
  obtain ⟨h1, h2⟩ := key du h.du_zero h.du_du h.sqDim_du
  have hz : ∀ i j l : Fin 5,
      ¬ IsSquare (![1, 1, 4, 3, 3] l * (![1, 1, 4, 3, 3] i * ![1, 1, 4, 3, 3] j)) →
      T i j l = 0 := fun i j l hn => by_contra fun h0 => hn (h.isSquare i j l h0)
  have q : Nat.sqrt 16 = 4 ∧ Nat.sqrt 64 = 8 ∧ Nat.sqrt 9 = 3 := by decide +kernel
  have e := h.sum_sqrt 2 2
  have e' := h.sum_sqrt 1 3
  have h0 := h.frobenius 2 2 1
  rw [h2, h.comm 2 1 2] at h0
  simp [Fin.sum_univ_five, h.unit_right, h1, h2, h0, hz 2 2 3 (by decide +kernel),
    hz 2 2 4 (by decide +kernel), hz 1 3 1 (by decide +kernel),
    hz 1 3 2 (by decide +kernel), q] at e e'
  omega

/-- Squared dimensions `1, 1, 4, 3, 3`, with the labels of dimension `√3` self-dual and exchanged by
the invertible one, force the fusion rules of `SU(2)` at level four. -/
theorem eq_suTwoLevelFourFusion {du : Fin 5 → Fin 5} {T : Fin 5 → Fin 5 → Fin 5 → ℕ}
    (h : IsSqDimFusionTable ![1, 1, 4, 3, 3] du T) (h3 : du 3 = 3) (h134 : T 1 3 4 ≠ 0) :
    T = suTwoLevelFourFusion := by
  have key : ∀ f : Fin 5 → Fin 5, f 0 = 0 → f 3 = 3 → (∀ i, f (f i) = i) →
      (∀ i, (![1, 1, 4, 3, 3] : Fin 5 → ℕ) (f i) = ![1, 1, 4, 3, 3] i) → ∀ i, f i = i := by
    decide +kernel
  have hdu := key du h.du_zero h3 h.du_du h.sqDim_du
  have hs := h.symm_of_du_eq hdu
  have hz : ∀ i j l : Fin 5,
      ¬ IsSquare (![1, 1, 4, 3, 3] l * (![1, 1, 4, 3, 3] i * ![1, 1, 4, 3, 3] j)) →
      T i j l = 0 := fun i j l hn => by_contra fun h0 => hn (h.isSquare i j l h0)
  have hv : ∀ l, 0 < (![1, 1, 4, 3, 3] : Fin 5 → ℕ) l := by decide
  have g2 := h.eq_ite_of_ne_zero hv (i := 1) (j := 2) (w := 2) rfl rfl
    (ne_zero_of_suTwoLevelFour h).1
  have g3 := h.eq_ite_of_ne_zero hv (i := 1) (j := 3) (w := 4) rfl rfl h134
  have g4 := h.eq_ite_of_ne_zero hv (i := 1) (j := 4) (w := 3) rfl rfl
    (by rwa [hs 1 4 3])
  have z11 : T 1 1 1 = 0 ∧ T 1 1 2 = 0 := ⟨by
    have e := h.sum_sqrt 1 1
    simp [Fin.sum_univ_five, h.unit_right, hdu, hz 1 1 3 (by decide +kernel),
      hz 1 1 4 (by decide +kernel)] at e
    omega, by rw [hs, g2]; simp⟩
  have q : Nat.sqrt 16 = 4 ∧ Nat.sqrt 64 = 8 ∧ Nat.sqrt 9 = 3 ∧ Nat.sqrt 36 = 6 := by
    decide +kernel
  have e22 := h.sum_sqrt 2 2
  have e33 := h.sum_sqrt 3 3
  have e34 := h.sum_sqrt 3 4
  have e44 := h.sum_sqrt 4 4
  simp [Fin.sum_univ_five, h.unit_right, hdu, hs 2 2 1, h.comm 2 1 2, hs 3 3 1, h.comm 3 1 3,
    hs 3 4 1, h.comm 3 1 4, hs 4 4 1, h.comm 4 1 4, g2, g3, g4, hs 3 3 2, h.comm 3 2 3, hs 3 4 2,
    h.comm 3 2 4, hs 4 4 2, h.comm 4 2 4, hz 2 2 3 (by decide +kernel),
    hz 2 2 4 (by decide +kernel), hz 3 3 3 (by decide +kernel), hz 3 3 4 (by decide +kernel),
    hz 3 4 3 (by decide +kernel), hz 3 4 4 (by decide +kernel), hz 4 4 3 (by decide +kernel),
    hz 4 4 4 (by decide +kernel), q] at e22 e33 e34 e44
  have t : T 2 2 2 = 1 ∧ T 2 3 3 = 1 ∧ T 2 3 4 = 1 ∧ T 2 4 4 = 1 := by omega
  refine eq_of_eq_of_le h.comm hs (by decide +kernel) (by decide +kernel) ?_
  intro i j l hij hjl
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
    | exact absurd hij (by decide)
    | exact absurd hjl (by decide)
    | exact hz _ _ _ (by decide +kernel)
    | exact (h.unit_left _ _).trans rfl
    | exact z11.1
    | exact z11.2
    | exact (g2 _).trans rfl
    | exact (g3 _).trans rfl
    | exact (g4 _).trans rfl
    | exact t.1
    | exact t.2.1
    | exact t.2.2.1
    | exact t.2.2.2

end Canon
