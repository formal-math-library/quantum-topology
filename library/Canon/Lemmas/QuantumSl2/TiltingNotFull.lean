/-
Morphisms of weight modules of quantum `sl₂` between tilting modules that do not commute with the
divided powers.
-/
import Canon.Lemmas.QuantumSl2.TiltingGenuine

/-!
# The divided powers are further data on the tensor powers of the fundamental module

On the `n`-th tensor power of the fundamental module `V` of quantum `sl₂` the divided power
`E^(n)` carries the vector `v₁ ⊗ ⋯ ⊗ v₁` of lowest weight to a non-zero multiple of the vector
`v₀ ⊗ ⋯ ⊗ v₀` of highest weight, for every `q`
(`QuantumSl2.LusztigModule.divE_tensorPow_std_ne_zero`), although `E ^ n = [n]! E^(n)` vanishes
when the quantum factorial does.

At `q ^ 2 = -1` the module `V ⊗ V ⊗ V` has an endomorphism commuting with `E`, `F` and `K` that
does not commute with `E^(3)` (`QuantumSl2.LusztigModule.exists_hom_mul_divE_ne`): the
projection onto the two-dimensional submodule spanned by `v₀ ⊗ v₀ ⊗ v₀` and its image under `F`.
Hence the functor from the tilting modules to the weight modules that forgets the divided powers
is not full (`QuantumSl2.TiltingCat.not_full_toFundamental`).
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

namespace WeightModuleB

variable {q : kˣ}

/-- On a weight module on which `E ^ 2 = 0` and `F ^ 2 = 0`, a basis vector `a` of highest weight
with `[wt a] ≠ 0` spans with its image under `F` a direct summand: the matrix of the map
`w ↦ ⟨a, w⟩ a + [wt a]⁻¹ ⟨a, E w⟩ F a` is a morphism of weight modules. -/
theorem vecMulVec_add_mem_homSubmodule (M : WeightModuleB q) (a : M.ι)
    (hmax : ∀ i, M.wt i ≤ M.wt a) (hE : M.E * M.E = 0) (hF : M.F * M.F = 0)
    (hc : QuantumGroup.qInt q (M.wt a) ≠ 0) :
    Matrix.vecMulVec (Pi.single a (1 : k)) (Pi.single a (1 : k)) +
        (QuantumGroup.qInt q (M.wt a))⁻¹ •
          Matrix.vecMulVec (fun i => M.F i a) (fun j => M.E a j) ∈ homSubmodule M M := by
  have hEa : ∀ i, M.E i a = 0 := fun i => by
    by_contra h
    have h1 := M.E_wt i a h
    have h2 := hmax i
    omega
  have hFa : ∀ j, M.F a j = 0 := fun j => by
    by_contra h
    have h1 := M.F_wt a j h
    have h2 := hmax j
    omega
  have hEFcol : Matrix.mulVec M.E (fun i => M.F i a) =
      QuantumGroup.qInt q (M.wt a) • Pi.single a (1 : k) := by
    funext i
    have h1 := congrFun (congrFun M.comm i) a
    have h2 : (M.F * M.E) i a = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ => by rw [hEa l, mul_zero]
    rw [Matrix.sub_apply, h2, sub_zero, Matrix.diagonal_apply] at h1
    change (M.E * M.F) i a = _
    rw [h1, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hia : i = a
    · rw [if_pos hia, if_pos hia, mul_one, hia]
    · rw [if_neg hia, if_neg hia, mul_zero]
  have hEFrow : Matrix.vecMul (fun j => M.E a j) M.F =
      QuantumGroup.qInt q (M.wt a) • Pi.single a (1 : k) := by
    funext j
    have h1 := congrFun (congrFun M.comm a) j
    have h2 : (M.F * M.E) a j = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ => by rw [hFa l, zero_mul]
    rw [Matrix.sub_apply, h2, sub_zero, Matrix.diagonal_apply] at h1
    change (M.E * M.F) a j = _
    rw [h1, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hja : j = a
    · rw [if_pos hja, if_pos hja.symm, mul_one]
    · rw [if_neg hja, if_neg (Ne.symm hja), mul_zero]
  have hEErow : Matrix.vecMul (fun j => M.E a j) M.E = 0 := by
    funext j
    exact congrFun (congrFun hE a) j
  have hFFcol : Matrix.mulVec M.F (fun i => M.F i a) = 0 := by
    funext i
    exact congrFun (congrFun hF i) a
  have hEcol : Matrix.mulVec M.E (Pi.single a (1 : k)) = 0 := by
    rw [Matrix.mulVec_single_one]
    funext i
    exact hEa i
  have hFrow : Matrix.vecMul (Pi.single a (1 : k)) M.F = 0 := by
    rw [Matrix.single_one_vecMul]
    funext j
    exact hFa j
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul,
      Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hEErow, hEcol, hEFcol,
      Matrix.single_one_vecMul, Matrix.vecMulVec_zero, Matrix.zero_vecMulVec, smul_zero,
      add_zero, zero_add, Matrix.smul_vecMulVec, inv_smul_smul₀ hc]
    rfl
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul,
      Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hFFcol, hFrow, hEFrow,
      Matrix.mulVec_single_one, Matrix.vecMulVec_zero, Matrix.zero_vecMulVec, smul_zero,
      add_zero, zero_add, Matrix.vecMulVec_smul, inv_smul_smul₀ hc]
    rfl
  · intro i j h
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
      Pi.single_apply, Pi.single_apply] at h
    by_cases hia : i = a
    · by_cases hja : j = a
      · rw [hia, hja]
      · rw [hia, hFa a] at h
        simp [hja] at h
    · by_cases hF' : M.F i a = 0
      · simp [hia, hF'] at h
      · by_cases hE' : M.E a j = 0
        · simp [hia, hE'] at h
        · have h1 := M.F_wt i a hF'
          have h2 := M.E_wt a j hE'
          omega

/-- On a weight module on which `E ^ 2 = 0` and `F ^ 2 = 0`, with a basis vector `a` of highest
weight such that `[wt a] ≠ 0` and a basis vector `d` of weight less than `wt a - 2`, no matrix
with a non-zero entry from `d` to `a` commutes with all the endomorphisms. -/
theorem exists_hom_mul_ne (M : WeightModuleB q) (a d : M.ι) (hmax : ∀ i, M.wt i ≤ M.wt a)
    (hE : M.E * M.E = 0) (hF : M.F * M.F = 0) (hc : QuantumGroup.qInt q (M.wt a) ≠ 0)
    (hd : M.wt d + 2 < M.wt a) (D : Matrix M.ι M.ι k) (hD : D a d ≠ 0) :
    ∃ φ : M ⟶ M, φ.1 * D ≠ D * φ.1 := by
  refine ⟨⟨_, vecMulVec_add_mem_homSubmodule M a hmax hE hF hc⟩, fun h => hD ?_⟩
  have hFa : M.F a a = 0 := by
    by_contra h'
    have h1 := M.F_wt a a h'
    omega
  have hEad : M.E a d = 0 := by
    by_contra h'
    have h1 := M.E_wt a d h'
    omega
  have hda : d ≠ a := by
    rintro rfl
    omega
  have h1 := congrFun (congrFun h a) d
  rw [Matrix.mul_apply, Matrix.mul_apply] at h1
  have hl : ∀ j, (Matrix.vecMulVec (Pi.single a (1 : k)) (Pi.single a (1 : k)) +
      (QuantumGroup.qInt q (M.wt a))⁻¹ •
        Matrix.vecMulVec (fun i => M.F i a) (fun j => M.E a j)) a j * D j d =
      if j = a then D a d else 0 := by
    intro j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
      hFa, Pi.single_eq_same, Pi.single_apply, zero_mul, smul_zero, add_zero, one_mul]
    split_ifs with hj
    · rw [hj, one_mul]
    · rw [zero_mul]
  have hr : ∀ j, D a j * (Matrix.vecMulVec (Pi.single a (1 : k)) (Pi.single a (1 : k)) +
      (QuantumGroup.qInt q (M.wt a))⁻¹ •
        Matrix.vecMulVec (fun i => M.F i a) (fun j => M.E a j)) j d = 0 := by
    intro j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
      hEad, Pi.single_apply, Pi.single_apply, if_neg hda]
    simp
  rw [Finset.sum_congr rfl fun j _ => hl j, Finset.sum_congr rfl fun j _ => hr j,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ a), Finset.sum_const_zero] at h1
  exact h1

end WeightModuleB

namespace LusztigModule

variable (q : kˣ)

/-- The index of the vector `v₀ ⊗ ⋯ ⊗ v₀` of highest weight of the `n`-th tensor power of the
fundamental module. -/
def topIndex : (n : ℕ) → (BraidRep.tensorPow (std q) n).obj.ι
  | 0 => ()
  | n + 1 => (((0 : Fin 2), topIndex n) : Fin 2 × (BraidRep.tensorPow (std q) n).obj.ι)

/-- The index of the vector `v₁ ⊗ ⋯ ⊗ v₁` of lowest weight of the `n`-th tensor power of the
fundamental module. -/
def botIndex : (n : ℕ) → (BraidRep.tensorPow (std q) n).obj.ι
  | 0 => ()
  | n + 1 => (((1 : Fin 2), botIndex n) : Fin 2 × (BraidRep.tensorPow (std q) n).obj.ι)

/-- The vector `v₀ ⊗ ⋯ ⊗ v₀` of the `n`-th tensor power has weight `n`. -/
theorem wt_topIndex (n : ℕ) :
    (BraidRep.tensorPow (std q) n).obj.wt (topIndex q n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (![1, -1] : Fin 2 → ℤ) 0 + (BraidRep.tensorPow (std q) n).obj.wt (topIndex q n) =
      ((n + 1 : ℕ) : ℤ)
    rw [ih]
    push_cast
    simp [add_comm]

/-- The vector `v₁ ⊗ ⋯ ⊗ v₁` of the `n`-th tensor power has weight `-n`. -/
theorem wt_botIndex (n : ℕ) :
    (BraidRep.tensorPow (std q) n).obj.wt (botIndex q n) = -n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (![1, -1] : Fin 2 → ℤ) 1 + (BraidRep.tensorPow (std q) n).obj.wt (botIndex q n) =
      -((n + 1 : ℕ) : ℤ)
    rw [ih]
    push_cast
    simp

/-- The weights of the `n`-th tensor power of the fundamental module are at most `n`. -/
theorem wt_tensorPow_std_le (n : ℕ) (i : (BraidRep.tensorPow (std q) n).obj.ι) :
    (BraidRep.tensorPow (std q) n).obj.wt i ≤ n := by
  induction n with
  | zero => exact le_of_eq rfl
  | succ n ih =>
    obtain ⟨a, j⟩ : Fin 2 × (BraidRep.tensorPow (std q) n).obj.ι := i
    change (![1, -1] : Fin 2 → ℤ) a + (BraidRep.tensorPow (std q) n).obj.wt j ≤ ((n + 1 : ℕ) : ℤ)
    have h := ih j
    push_cast
    fin_cases a <;> simp <;> omega

/-- On the `n`-th tensor power of the fundamental module the divided powers `E^(r)` with `r > n`
vanish. -/
theorem divE_tensorPow_std_eq_zero (n r : ℕ) (h : n < r) :
    (BraidRep.tensorPow (std q) n).divE r = 0 := by
  induction n generalizing r with
  | zero =>
    change (if r = 0 then (1 : Matrix Unit Unit k) else 0) = 0
    rw [if_neg (by omega)]
  | succ n ih =>
    change tensorDivE (std q) (BraidRep.tensorPow (std q) n) r = 0
    rw [tensorDivE_std]
    exact stepE_eq_zero _ _ n ih r h

/-- The divided power `E^(n+1)` on the `(n+1)`-st tensor power of the fundamental module is
`q ^ n E ⊗ E^(n) K ^ n`. -/
theorem divE_tensorPow_std_succ (n : ℕ) :
    (BraidRep.tensorPow (std q) (n + 1)).divE (n + 1) =
      (q : k) ^ n • (stdE q ⊗ₖ ((BraidRep.tensorPow (std q) n).divE n *
        (BraidRep.tensorPow (std q) n).obj.K)) := by
  change tensorDivE (std q) (BraidRep.tensorPow (std q) n) (n + 1) = _
  rw [tensorDivE_std]
  change (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ (BraidRep.tensorPow (std q) n).divE (n + 1) +
    (q : k) ^ n • (stdE q ⊗ₖ ((BraidRep.tensorPow (std q) n).divE n *
      (BraidRep.tensorPow (std q) n).obj.K)) = _
  rw [divE_tensorPow_std_eq_zero q n (n + 1) (Nat.lt_succ_self n), Matrix.kronecker_zero,
    zero_add]

/-- On the `n`-th tensor power of the fundamental module the divided power `E^(n)` carries
`v₁ ⊗ ⋯ ⊗ v₁` to a non-zero multiple of `v₀ ⊗ ⋯ ⊗ v₀`. -/
theorem divE_tensorPow_std_apply_ne_zero (n : ℕ) :
    (BraidRep.tensorPow (std q) n).divE n (topIndex q n) (botIndex q n) ≠ 0 := by
  induction n with
  | zero =>
    change (if (0 : ℕ) = 0 then (1 : Matrix Unit Unit k) else 0) () () ≠ 0
    simp
  | succ n ih =>
    rw [divE_tensorPow_std_succ]
    change (q : k) ^ n * (stdE q 0 1 * ((BraidRep.tensorPow (std q) n).divE n *
      (BraidRep.tensorPow (std q) n).obj.K) (topIndex q n) (botIndex q n)) ≠ 0
    have hK : (BraidRep.tensorPow (std q) n).obj.K = Matrix.diagonal fun i =>
        ((q ^ (BraidRep.tensorPow (std q) n).obj.wt i : kˣ) : k) := rfl
    have hE01 : stdE q 0 1 = (1 : k) := rfl
    rw [hK, Matrix.mul_diagonal, hE01, one_mul]
    exact mul_ne_zero (pow_ne_zero n q.ne_zero) (mul_ne_zero ih (Units.ne_zero _))

/-- For every `q` the divided power `E^(n)` does not vanish on the `n`-th tensor power of the
fundamental module. -/
theorem divE_tensorPow_std_ne_zero (n : ℕ) : (BraidRep.tensorPow (std q) n).divE n ≠ 0 :=
  fun h => divE_tensorPow_std_apply_ne_zero q n (by rw [h]; rfl)

/-- At `q ^ 2 = -1` the module `V ⊗ V ⊗ V` has an endomorphism commuting with `E`, `F` and `K`
that does not commute with the divided power `E^(3)`. -/
theorem exists_hom_mul_divE_ne (s : kˣ) (hs : (s : k) ^ 4 = -1) :
    ∃ φ : (BraidRep.tensorPow (std (s ^ 2)) 3).obj ⟶ (BraidRep.tensorPow (std (s ^ 2)) 3).obj,
      φ.1 * (BraidRep.tensorPow (std (s ^ 2)) 3).divE 3 ≠
        (BraidRep.tensorPow (std (s ^ 2)) 3).divE 3 * φ.1 := by
  have h2 : QuantumGroup.qInt (s ^ 2) 2 = (0 : k) := by
    rw [QuantumGroup.qInt_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    have hs0 : (s : k) ^ 2 ≠ 0 := pow_ne_zero 2 s.ne_zero
    field_simp
    linear_combination hs
  have hfac : QuantumGroup.qFactorial (s ^ 2) 2 = (0 : k) := by
    rw [QuantumGroup.qFactorial_two, ← QuantumGroup.qInt_two]
    exact h2
  have h3 : QuantumGroup.qInt (s ^ 2) 3 = (-1 : k) := by
    have h := QuantumGroup.qInt_two_mul (s ^ 2) (R := k) 2
    have e1 : (2 : ℤ) - 1 = 1 := by norm_num
    have e3 : (2 : ℤ) + 1 = 3 := by norm_num
    rw [e1, e3, h2, zero_mul, QuantumGroup.qInt_one] at h
    linear_combination -h
  have hgen := (isTilting_tensorPow (s ^ 2) 3).isGenuine
  have hE : (BraidRep.tensorPow (std (s ^ 2)) 3).obj.E *
      (BraidRep.tensorPow (std (s ^ 2)) 3).obj.E = 0 := by
    rw [← pow_two, ← hgen.1 2, hfac, zero_smul]
  have hF : (BraidRep.tensorPow (std (s ^ 2)) 3).obj.F *
      (BraidRep.tensorPow (std (s ^ 2)) 3).obj.F = 0 := by
    rw [← pow_two, ← hgen.2.1 2, hfac, zero_smul]
  have hwa := wt_topIndex (s ^ 2) 3
  have hwd := wt_botIndex (s ^ 2) 3
  refine exists_hom_mul_ne _ (topIndex (s ^ 2) 3) (botIndex (s ^ 2) 3) (fun i => ?_) hE hF ?_ ?_ _
    (divE_tensorPow_std_apply_ne_zero (s ^ 2) 3)
  · rw [hwa]
    exact wt_tensorPow_std_le (s ^ 2) 3 i
  · rw [hwa]
    have : QuantumGroup.qInt (s ^ 2) ((3 : ℕ) : ℤ) = (-1 : k) := h3
    rw [this]
    norm_num
  · rw [hwa, hwd]
    norm_num

end LusztigModule

namespace TiltingCat

/-- At `q ^ 2 = -1` the functor from the tilting modules of quantum `sl₂` to the category
generated by the fundamental module that forgets the divided powers is not full: `V ⊗ V ⊗ V` has
an endomorphism commuting with `E`, `F`, `K` that is not a morphism of tilting modules. -/
theorem not_full_toFundamental (s : kˣ) (hs : (s : k) ^ 4 = -1) :
    ¬ (toFundamental (s ^ 2) : TiltingCat (s ^ 2) ⥤ FundamentalCat (s ^ 2)).Full := by
  intro hfull
  obtain ⟨φ, hφ⟩ := LusztigModule.exists_hom_mul_divE_ne s hs
  let X : TiltingCat (s ^ 2) :=
    ⟨BraidRep.tensorPow (LusztigModule.std (s ^ 2)) 3, isTilting_tensorPow (s ^ 2) 3⟩
  obtain ⟨f, hf⟩ := (toFundamental (s ^ 2)).map_surjective
    (ObjectProperty.homMk φ : (toFundamental (s ^ 2)).obj X ⟶ (toFundamental (s ^ 2)).obj X)
  have h1 : f.hom.1 = φ := congrArg (fun g => g.hom) hf
  exact hφ (h1 ▸ LusztigModule.hom_mul_divE f.hom 3)

end TiltingCat

end QuantumSl2
