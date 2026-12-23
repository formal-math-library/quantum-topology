/-
Primality of the modular categories of rank four among the categories of quantum groups: a
criterion on the dimensions and twists of the weights of the alcove.
-/
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.LowRank.PrimeRankFour
import Canon.Lemmas.Tilting.LowRank.Pointed
import Canon.Lemmas.Tilting.LowRank.Twist

/-!
# Prime modular categories of rank four from quantum groups

A modular category of rank four is prime unless it has a modular subcategory of rank two, and
such a subcategory consists of the unit object and a self-dual simple object `y` whose dimension
`d` satisfies `d ^ 2 = 1 + m d` for a natural number `m`, with `θ_y ^ 2 = -1` if `m = 0`
(`TensorCat.IsModular.isPrimeModular_of_rank_eq_four`).  For the category of a quantum group at
`q = exp(πi/(dκ))` the dimensions are Weyl's quotients and the twists are the numbers
`q ^ (x, x + 2ρ)` of the weights `x` of the alcove, so the criterion is a finite check.

* `Tilting.quantumGroupCategory.isPrimeModular_of_rank_eq_four`: the criterion for the category
  of a quantum group.
* `Tilting.quantumGroupCategory.integerWeight.isPrimeModular_of_rank_eq_four`: the criterion for
  its subcategory of integer weights, with any right duals.
* `Tilting.quantumGroupCategory.isPrimeModular_typeA_three_levelRMatrixRoot_one`,
  `Tilting.quantumGroupCategory.isPrimeModular_typeD4_levelRMatrixRoot_one`: the categories of the
  types `A₃` and `D₄` at the level `1` are prime when they are modular; all dimensions are `1`
  and no twist has the square `-1`.
* `Tilting.quantumGroupCategory.integerWeight.isPrimeModular_typeA_one_levelRMatrixRoot_seven`:
  so is the subcategory of integer weights of type `A₁` at the level `7`; its dimensions
  `sin (kπ / 9) / sin (π / 9)`, `k = 3`, `5`, `7`, solve no equation `d ^ 2 = 1 + m d`.
-/

universe v

/-! ### The quotients of sines at `π / 9` -/

namespace Real

/-- No natural number `m` has `d ^ 2 = 1 + m d` for a positive real number `d` such that
`d - 1 / d` lies strictly between two consecutive natural numbers. -/
theorem sq_ne_one_add_mul_of_lt_of_lt {d : ℝ} (hd : 0 < d) (j : ℕ) (h1 : 1 + j * d < d ^ 2)
    (h2 : d ^ 2 < 1 + (j + 1) * d) (m : ℕ) : d ^ 2 ≠ 1 + m * d := by
  intro h
  have hj : (j : ℝ) < m := lt_of_mul_lt_mul_right (by linarith) hd.le
  have hm : (m : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith) hd.le
  have hj' : j < m := by exact_mod_cast hj
  have hm' : m < j + 1 := by exact_mod_cast hm
  omega

/-- The number `c = cos (π / 9)` is greater than `93 / 100` and is a root of
`4 c ^ 3 - 3 c = 1 / 2`. -/
theorem cos_pi_div_nine :
    93 / 100 < cos (π / 9) ∧ 4 * cos (π / 9) ^ 3 - 3 * cos (π / 9) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · have h := one_sub_sq_div_two_le_cos (x := π / 9)
    have hπ := pi_lt_d2
    have hπ0 := pi_pos
    have h2 : (π / 9) ^ 2 < (35 / 100) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    linarith
  · rw [← cos_three_mul, show 3 * (π / 9) = π / 3 by ring, cos_pi_div_three]

/-- `sin (3π / 9) = (4 c ^ 2 - 1) sin (π / 9)` for `c = cos (π / 9)`. -/
theorem sin_pi_mul_three_div_nine :
    sin (π * 3 / 9) = (4 * cos (π / 9) ^ 2 - 1) * sin (π / 9) := by
  rw [show π * 3 / 9 = 3 * (π / 9) by ring, sin_three_mul]
  linear_combination (-4 * sin (π / 9)) * sin_sq_add_cos_sq (π / 9)

/-- `sin (5π / 9) = (2 c + 1) sin (π / 9)` for `c = cos (π / 9)`. -/
theorem sin_pi_mul_five_div_nine :
    sin (π * 5 / 9) = (2 * cos (π / 9) + 1) * sin (π / 9) := by
  rw [show π * 5 / 9 = π - 2 * (2 * (π / 9)) by ring, sin_pi_sub, sin_two_mul, sin_two_mul,
    cos_two_mul]
  linear_combination (2 * sin (π / 9)) * cos_pi_div_nine.2

/-- `sin (7π / 9) = 2 c sin (π / 9)` for `c = cos (π / 9)`. -/
theorem sin_pi_mul_seven_div_nine : sin (π * 7 / 9) = 2 * cos (π / 9) * sin (π / 9) := by
  rw [show π * 7 / 9 = π - 2 * (π / 9) by ring, sin_pi_sub, sin_two_mul]
  ring

end Real

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **Primality of a category of a quantum group of rank four.**  Let `C` be the Cartan datum of
a simple Lie algebra, `κ` at least the dual Coxeter number and `s = exp(πi/(dκD))`, and let the
category of the quantum group at `q = s ^ D`, with the ribbon structure of the R-matrix, be
modular of rank four.  Suppose that for every weight `x` of the Weyl alcove at `dκ`, Weyl's
quotient `d(x)` satisfies `d(x) ^ 2 = 1 + m d(x)` for no natural number `m` but `m = 0`, and in
that case the square of `s ^ (D (x, x) + 2 D (x, ρ))` is not `-1`.  Then the category is
prime. -/
theorem quantumGroupCategory.isPrimeModular_of_rank_eq_four (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ)
    (h4 : TensorCat.rank (quantumGroupCategory C (s ^ C.index)) = 4)
    (h : ∀ x ∈ C.alcove (C.lacingNumber * κ), ∀ m : ℕ,
      C.sinWeylDim (C.lacingNumber * κ) x ^ 2 = 1 + m * C.sinWeylDim (C.lacingNumber * κ) x →
        m = 0 ∧
          ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) ^ 2 ≠ -1) :
    TensorCat.IsPrimeModular ℂ θ := by
  refine hmod.isPrimeModular_of_rank_eq_four ℂ h4 fun X hX _ m hm => ?_
  obtain ⟨x, hx, T, hT, ⟨e⟩, hθX⟩ :=
    quantumGroupCategory.exists_twistScalar_eq_of_eq_exp C hC hκ hs hθ X hX
  rw [TensorCat.ribbonScalarDim_eq_of_iso ℂ θ e,
    quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim C hC hκ hs hθ hx hT] at hm
  rw [hθX]
  exact h x hx m (by exact_mod_cast hm)

/-- **Primality of a subcategory of integer weights of rank four.**  Let `C` be the Cartan datum
of a simple Lie algebra, `κ` at least the dual Coxeter number and `s = exp(πi/(dκD))`, and let
the subcategory of integer weights of the category of the quantum group at `q = s ^ D`, with
any right duals and the restriction of the ribbon structure of the R-matrix, be modular of rank
four.  Suppose that for every weight `x` of the Weyl alcove at `dκ` that lies in the root
lattice, Weyl's quotient `d(x)` satisfies `d(x) ^ 2 = 1 + m d(x)` for no natural number `m` but
`m = 0`, and in that case the square of `s ^ (D (x, x) + 2 D (x, ρ))` is not `-1`.  Then the
subcategory is prime. -/
theorem quantumGroupCategory.integerWeight.isPrimeModular_of_rank_eq_four (hC : C.IsSimple)
    {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ)
    (hmod : TensorCat.IsModular ℂ
      (TensorCat.restrictTwist (quantumGroupCategory.integerWeight C (s ^ C.index)) θ))
    (h4 : TensorCat.rank (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory = 4)
    (h : ∀ x ∈ C.alcove (C.lacingNumber * κ),
      x ∈ AddSubgroup.closure (Set.range C.simpleRoot) → ∀ m : ℕ,
      C.sinWeylDim (C.lacingNumber * κ) x ^ 2 = 1 + m * C.sinWeylDim (C.lacingNumber * κ) x →
        m = 0 ∧
          ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) ^ 2 ≠ -1) :
    TensorCat.IsPrimeModular ℂ
      (TensorCat.restrictTwist (quantumGroupCategory.integerWeight C (s ^ C.index)) θ) := by
  have hord := (orderOf_of_eq_exp C hC hκ hs).2
  have h1 : ¬ C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.coxeterNumber ≤ orderOf ((s ^ C.index) ^ 2) :=
    fun hn => absurd (hord ▸ Dvd.intro κ rfl) hn
  have h2 : C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.dualCoxeterNumber ≤ orderOf ((s ^ C.index) ^ 2) / C.lacingNumber :=
    fun _ => by rw [hord, Nat.mul_div_cancel_left κ hC.lacingNumber_pos]; exact hκ
  have hfus := (quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs).1
  have hthick := quantumGroupCategory.isThickMonoidal_integerWeight C (s ^ C.index) hC h1 h2
  refine hmod.isPrimeModular_of_rank_eq_four ℂ h4 fun X hX _ m hm => ?_
  -- `X` is simple in the category of the quantum group, the class of a weight of the alcove
  have hXobj : Simple X.obj := (SemisimpleAbelian.simple_fullSubcategory_iff ℂ
    (quantumGroupCategory.integerWeight C (s ^ C.index)) X).1 hX
  obtain ⟨x, hx, T, hT, ⟨e⟩, hθX⟩ :=
    quantumGroupCategory.exists_twistScalar_eq_of_eq_exp C hC hκ hs hθ X.obj hXobj
  have hxQ : x ∈ AddSubgroup.closure (Set.range C.simpleRoot) :=
    (quantumGroupCategory.integerWeight_functor_obj_iff C (s ^ C.index) hC h1 h2
      (by rw [hord]; exact hx) T hT).1
      ((quantumGroupCategory.integerWeight C (s ^ C.index)).prop_of_iso e X.property)
  -- the twist and the dimension of `X` are those of its underlying object
  have htw : TensorCat.twistScalar ℂ
      (TensorCat.restrictTwist (quantumGroupCategory.integerWeight C (s ^ C.index)) θ) X =
        TensorCat.twistScalar ℂ θ X.obj :=
    TensorCat.endScalar_fullSubcategory ℂ _ _
  let rG : RigidCategory (quantumGroupCategory C (s ^ C.index)) :=
    TensorCat.IsMultitensor.rigidCategory ℂ _
  have hdual : ∀ Y : quantumGroupCategory C (s ^ C.index),
      quantumGroupCategory.integerWeight C (s ^ C.index) Y →
        quantumGroupCategory.integerWeight C (s ^ C.index) Yᘁ :=
    fun Y hY => TensorCat.IsThickMonoidal.prop_rightDual ℂ _ hY
  have hdim : TensorCat.ribbonScalarDim ℂ
      (TensorCat.restrictTwist (quantumGroupCategory.integerWeight C (s ^ C.index)) θ) X =
        TensorCat.ribbonScalarDim ℂ θ X.obj := by
    rw [TensorCat.ribbonScalarDim_eq_of_rightRigid ℂ _
      ((quantumGroupCategory.integerWeight C (s ^ C.index)).rightRigidFullSubcategory hdual)]
    exact TensorCat.endScalar_fullSubcategory ℂ _ _
  rw [hdim, TensorCat.ribbonScalarDim_eq_of_iso ℂ θ e,
    quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim C hC hκ hs hθ hx hT] at hm
  rw [htw, hθX]
  exact h x hx hxQ m (by exact_mod_cast hm)

/-! ### The entries of rank four -/

open CartanDatum

/-- If the square of a power `s ^ n` of a complex unit is `-1`, the order of `s` divides `4 n`
and does not divide `2 n`. -/
theorem orderOf_dvd_of_sq_zpow_eq_neg_one {s : ℂˣ} {n : ℤ}
    (h : ((s ^ n : ℂˣ) : ℂ) ^ 2 = -1) :
    (orderOf s : ℤ) ∣ 4 * n ∧ ¬ (orderOf s : ℤ) ∣ 2 * n := by
  have hu : (s ^ n) ^ 2 = (-1 : ℂˣ) := Units.ext (by simpa using h)
  have h2 : s ^ (2 * n) = -1 := by rw [mul_comm, zpow_mul, zpow_ofNat, hu]
  constructor
  · rw [orderOf_dvd_iff_zpow_eq_one, show (4 : ℤ) * n = 2 * n + 2 * n by ring, zpow_add, h2]
    simp
  · rw [orderOf_dvd_iff_zpow_eq_one, h2]
    intro h1
    have h1' : ((-1 : ℂˣ) : ℂ) = 1 := congrArg Units.val h1
    norm_num at h1'

/-- **The category of type `A₃` at the level `1` is prime.**  For any braiding, right duals and
automorphism `θ` of the identity functor that are the ribbon structure of the R-matrix, if the
category of the quantum group of type `A₃` at the level `1` is modular, it is a prime modular
category: its four simple objects have the dimension `1` and the twists `1`, `e^{3πi/4}`, `-1`,
`e^{3πi/4}`, none of which has the square `-1`. -/
theorem quantumGroupCategory.isPrimeModular_typeA_three_levelRMatrixRoot_one
    [BraidedCategory
      (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index))]
    [RightRigidCategory
      (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index))]
    {θ : 𝟭 (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index)) ≅
      𝟭 (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (typeA 3) ((typeA 3).levelRMatrixRoot 1) θ)
    (hmod : TensorCat.IsModular ℂ θ) : TensorCat.IsPrimeModular ℂ θ := by
  have hn : 1 ≤ 3 := by norm_num
  have hC := isSimple_typeA hn
  have hl := typeA_lacingNumber hn
  have hd := typeA_dualCoxeterNumber 3
  have hκ : (typeA 3).dualCoxeterNumber ≤ 1 + (typeA 3).dualCoxeterNumber := Nat.le_add_left _ _
  have hℓ : (typeA 3).lacingNumber * (1 + (typeA 3).dualCoxeterNumber) = 3 + 2 := by
    rw [hl, hd]
  have hord : orderOf ((typeA 3).levelRMatrixRoot 1) = 40 := by
    rw [hC.orderOf_levelRMatrixRoot 1, hl, hd, show (typeA 3).index = 4 by decide]
    rfl
  refine quantumGroupCategory.isPrimeModular_of_rank_eq_four (typeA 3) hC hκ
    (levelRMatrixRoot_val_add _ 1) hθ hmod
    (quantumGroupCategory.rank_typeA_levelRMatrixRoot_one hn) fun x hx m hm => ?_
  have h0 := zero_mem_alcove_lacingNumber_mul hC hκ
  rw [hℓ] at hx hm h0
  have hpos := hC.sinWeylProduct_add_rho_pos (fun i => one_dvd _) h0
  rw [zero_add] at hpos
  have hdim : (typeA 3).sinWeylDim (3 + 2) x = 1 := by
    rw [sinWeylDim, sinWeylProduct_typeA_add_two hn (by norm_num) hx, div_self hpos.ne']
  rw [hdim] at hm
  refine ⟨by exact_mod_cast (by linarith : (m : ℝ) = 0), fun h2 => ?_⟩
  have hdvd := orderOf_dvd_of_sq_zpow_eq_neg_one h2
  rw [hord] at hdvd
  have hval : ∀ i : Fin 3, (typeA 3).scaledWeightForm (Pi.single i 1) (Pi.single i 1) +
      2 * (typeA 3).scaledWeightForm (Pi.single i 1) (typeA 3).rho = if i = 1 then 20 else 15 := by
    decide
  rw [alcove_typeA_add_two hn] at hx
  rcases hx with rfl | ⟨i, rfl⟩
  · have h00 : (typeA 3).scaledWeightForm 0 0 + 2 * (typeA 3).scaledWeightForm 0 (typeA 3).rho =
        0 := by decide
    rw [h00] at hdvd
    exact hdvd.2 (by norm_num)
  · rw [hval i] at hdvd
    fin_cases i <;> norm_num at hdvd

/-- **The category of type `D₄` at the level `1` is prime.**  For any braiding, right duals and
automorphism `θ` of the identity functor that are the ribbon structure of the R-matrix, if the
category of the quantum group of type `D₄` at the level `1` is modular, it is a prime modular
category: its four simple objects have the dimension `1` and the twists `1`, `-1`, `-1`, `-1`,
none of which has the square `-1`. -/
theorem quantumGroupCategory.isPrimeModular_typeD4_levelRMatrixRoot_one
    [BraidedCategory (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index))]
    [RightRigidCategory (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index))]
    {θ : 𝟭 (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index)) ≅
      𝟭 (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon typeD4 (typeD4.levelRMatrixRoot 1) θ)
    (hmod : TensorCat.IsModular ℂ θ) : TensorCat.IsPrimeModular ℂ θ := by
  have hC := isSimple_typeD4
  have hl := typeD4_lacingNumber
  have hd := typeD4_dualCoxeterNumber
  have hκ : typeD4.dualCoxeterNumber ≤ 1 + typeD4.dualCoxeterNumber := Nat.le_add_left _ _
  have hℓ : typeD4.lacingNumber * (1 + typeD4.dualCoxeterNumber) = 7 := by rw [hl, hd]
  have hord : orderOf (typeD4.levelRMatrixRoot 1) = 56 := by
    rw [hC.orderOf_levelRMatrixRoot 1, hl, hd, typeD4_index]
    rfl
  refine quantumGroupCategory.isPrimeModular_of_rank_eq_four typeD4 hC hκ
    (levelRMatrixRoot_val_add _ 1) hθ hmod
    quantumGroupCategory.rank_typeD4_levelRMatrixRoot_one fun x hx m hm => ?_
  have h0 := zero_mem_alcove_lacingNumber_mul hC hκ
  rw [hℓ] at hx hm h0
  have hpos := hC.sinWeylProduct_add_rho_pos (fun i => one_dvd _) h0
  rw [zero_add] at hpos
  have hdim : typeD4.sinWeylDim 7 x = 1 := by
    rw [sinWeylDim, sinWeylProduct_typeD4_seven hx, div_self hpos.ne']
  rw [hdim] at hm
  refine ⟨by exact_mod_cast (by linarith : (m : ℝ) = 0), fun h2 => ?_⟩
  have hdvd := orderOf_dvd_of_sq_zpow_eq_neg_one h2
  rw [hord] at hdvd
  have hval : ∀ x ∈ ({0, Pi.single 0 1, Pi.single 2 1, Pi.single 3 1} : Finset (Fin 4 → ℤ)),
      (56 : ℤ) ∣ 2 * (typeD4.scaledWeightForm x x + 2 * typeD4.scaledWeightForm x typeD4.rho) := by
    decide
  rw [alcove_typeD4_seven] at hx
  exact hdvd.2 (hval x (by simpa using hx))

/-- **The integer-weight part of type `A₁` at the level `7` is prime.**  For any braiding of
the category of the quantum group of type `A₁` at the level `7`, any right duals of its
subcategory of integer weights and an automorphism `θ` of the identity functor that is the twist
of the R-matrix, if the subcategory, which has rank four, is modular for the restriction of `θ`,
it is a prime modular category: the dimensions of its simple objects other than the unit object are
`sin (kπ / 9) / sin (π / 9)` for `k = 3`, `5`, `7`, and none of these numbers `d` satisfies
`d ^ 2 = 1 + m d` for a natural number `m`. -/
theorem quantumGroupCategory.integerWeight.isPrimeModular_typeA_one_levelRMatrixRoot_seven
    [BraidedCategory
      (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index))]
    [RightRigidCategory (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)).FullSubcategory]
    {θ : 𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)) ≅
      𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (typeA 1) ((typeA 1).levelRMatrixRoot 7) θ)
    (hmod : TensorCat.IsModular ℂ (TensorCat.restrictTwist (quantumGroupCategory.integerWeight
      (typeA 1) ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)) θ)) :
    TensorCat.IsPrimeModular ℂ (TensorCat.restrictTwist (quantumGroupCategory.integerWeight
      (typeA 1) ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)) θ) := by
  have hC := isSimple_typeA (n := 1) le_rfl
  have hl := typeA_lacingNumber (n := 1) le_rfl
  have hd := typeA_dualCoxeterNumber 1
  have hκ : (typeA 1).dualCoxeterNumber ≤ 7 + (typeA 1).dualCoxeterNumber := Nat.le_add_left _ _
  have hℓ : (typeA 1).lacingNumber * (7 + (typeA 1).dualCoxeterNumber) = 9 := by rw [hl, hd]
  refine quantumGroupCategory.integerWeight.isPrimeModular_of_rank_eq_four (typeA 1) hC hκ
    (levelRMatrixRoot_val_add _ 7) hθ hmod
    (quantumGroupCategory.rank_integerWeight_typeA_one_levelRMatrixRoot 7) fun x hx hxQ m hm => ?_
  rw [hℓ] at hx hm
  -- the weight is `0`, `2`, `4` or `6`
  obtain ⟨hx0, hx9⟩ := (mem_alcove_typeA le_rfl 9 x).1 hx
  have hx0' := hx0 0
  simp only [Fin.sum_univ_one] at hx9
  obtain ⟨a, ha⟩ := (mem_closure_range_simpleRoot_typeA_one_iff x).1 hxQ
  -- Weyl's quotient is a quotient of sines
  have hsin : 0 < Real.sin (Real.pi / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hdim : (typeA 1).sinWeylDim 9 x =
      Real.sin (Real.pi * ((x 0 : ℝ) + 1) / 9) / Real.sin (Real.pi / 9) := by
    rw [sinWeylDim, sinWeylProduct_typeA_one, sinWeylProduct_typeA_one]
    simp [rho]
  obtain ⟨hc, -⟩ := Real.cos_pi_div_nine
  have hc1 := Real.cos_le_one (Real.pi / 9)
  rw [hdim] at hm
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl
  · -- the unit object
    have hx' : x = 0 := funext fun i => by
      rw [Subsingleton.elim i 0, ha]
      rfl
    subst hx'
    have hone : Real.sin (Real.pi * (((0 : Fin 1 → ℤ) 0 : ℤ) + 1) / 9) / Real.sin (Real.pi / 9) =
        1 := by
      rw [Pi.zero_apply, Int.cast_zero, zero_add, mul_one, div_self hsin.ne']
    rw [hone] at hm
    refine ⟨by exact_mod_cast (by linarith : (m : ℝ) = 0), fun h2 => ?_⟩
    have hdvd := orderOf_dvd_of_sq_zpow_eq_neg_one h2
    have h00 : (typeA 1).scaledWeightForm 0 0 + 2 * (typeA 1).scaledWeightForm 0 (typeA 1).rho =
        0 := by decide
    rw [h00] at hdvd
    exact hdvd.2 (by simp)
  · -- the dimension `sin (3π / 9) / sin (π / 9)`
    have hval : Real.sin (Real.pi * ((x 0 : ℝ) + 1) / 9) / Real.sin (Real.pi / 9) =
        4 * Real.cos (Real.pi / 9) ^ 2 - 1 := by
      rw [ha, div_eq_iff hsin.ne', ← Real.sin_pi_mul_three_div_nine]
      norm_num
    rw [hval] at hm
    have hlo : 245 / 100 < 4 * Real.cos (Real.pi / 9) ^ 2 - 1 := by nlinarith
    have hhi : 4 * Real.cos (Real.pi / 9) ^ 2 - 1 ≤ 3 := by nlinarith
    generalize 4 * Real.cos (Real.pi / 9) ^ 2 - 1 = d at hm hlo hhi
    exact absurd hm (Real.sq_ne_one_add_mul_of_lt_of_lt (by linarith) 2
      (by push_cast; nlinarith [sq_nonneg (d - 245 / 100)])
      (by push_cast; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) (sub_nonneg.2 hhi)]) m)
  · -- the dimension `sin (5π / 9) / sin (π / 9)`
    have hval : Real.sin (Real.pi * ((x 0 : ℝ) + 1) / 9) / Real.sin (Real.pi / 9) =
        2 * Real.cos (Real.pi / 9) + 1 := by
      rw [ha, div_eq_iff hsin.ne', ← Real.sin_pi_mul_five_div_nine]
      norm_num
    rw [hval] at hm
    have hlo : 245 / 100 < 2 * Real.cos (Real.pi / 9) + 1 := by linarith
    have hhi : 2 * Real.cos (Real.pi / 9) + 1 ≤ 3 := by linarith
    generalize 2 * Real.cos (Real.pi / 9) + 1 = d at hm hlo hhi
    exact absurd hm (Real.sq_ne_one_add_mul_of_lt_of_lt (by linarith) 2
      (by push_cast; nlinarith [sq_nonneg (d - 245 / 100)])
      (by push_cast; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) (sub_nonneg.2 hhi)]) m)
  · -- the dimension `sin (7π / 9) / sin (π / 9)`
    have hval : Real.sin (Real.pi * ((x 0 : ℝ) + 1) / 9) / Real.sin (Real.pi / 9) =
        2 * Real.cos (Real.pi / 9) := by
      rw [ha, div_eq_iff hsin.ne', ← Real.sin_pi_mul_seven_div_nine]
      norm_num
    rw [hval] at hm
    have hlo : 186 / 100 < 2 * Real.cos (Real.pi / 9) := by linarith
    have hhi : 2 * Real.cos (Real.pi / 9) ≤ 2 := by linarith
    generalize 2 * Real.cos (Real.pi / 9) = d at hm hlo hhi
    exact absurd hm (Real.sq_ne_one_add_mul_of_lt_of_lt (by linarith) 1
      (by push_cast; nlinarith [sq_nonneg (d - 186 / 100)])
      (by push_cast; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) (sub_nonneg.2 hhi)]) m)

end Tilting
