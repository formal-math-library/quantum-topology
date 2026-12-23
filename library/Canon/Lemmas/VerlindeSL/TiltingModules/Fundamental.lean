/-
The indecomposable tilting modules of the fundamental weights of type A are direct summands of
tensor powers of the vector representation.
-/
import Canon.Lemmas.RootSystem.Walls.Racah
import Canon.Lemmas.Tilting.Spherical
import Canon.Lemmas.Tilting.Spine.Summand
import Canon.Lemmas.VerlindeSL.TiltingModules.VectorModule
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.Tilting.RankOneExistence

/-!
# Fundamental weights in tensor powers of the vector representation

Let `ϖ_0, …, ϖ_(n-1)` be the fundamental weights of type `A_n` and `T(x)` the indecomposable tilting
module of highest weight `x` of the restricted quantum group at a complex unit `ζ`.

* `QuantumGroup.CartanDatum.IsLinkedAt.dvd_sub`: for a simply laced datum, the square lengths of
  linked weights, shifted by `ρ`, agree modulo `2 ℓ`.
* `QuantumGroup.CartanDatum.IsLinkedAt.eq_fundamental`: hence no dominant weight between `ϖ_(i+1)`
  and `ϖ_i + ϖ_0` other than `ϖ_(i+1)` is linked to `ϖ_(i+1)` when `ℓ > i + 2`.
* `VerlindeSL.exists_iso_prod_tensor_vectorModule`: so `T(ϖ_(i+1))` is a direct summand of the
  tensor product of `T(ϖ_i)` and the vector representation when the order of `ζ ^ 2` is larger than
  `i + 2`.  In the generic case this is the exterior power of degree `i + 2`.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting

universe u

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The square length of the root lattice is even. -/
theorem two_dvd_rootNorm (β : I → ℤ) : 2 ∣ C.rootNorm β := by
  rw [← Finset.univ_sum_single β]
  refine Finset.sum_induction _ (fun γ => 2 ∣ C.rootNorm γ) (fun a b ha hb => ?_) ?_ fun i _ => ?_
  · rw [rootNorm_add]
    omega
  · rw [rootNorm_zero]
    exact dvd_zero 2
  · rw [show (Pi.single i (β i) : I → ℤ) = β i • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], rootNorm_smul, rootNorm_single]
    exact (dvd_mul_right 2 _).mul_left _

/-- The square length of a weight moved by an element of the root lattice. -/
theorem scaledWeightForm_add_toWeight_self (y β : I → ℤ) :
    C.scaledWeightForm (y + C.toWeight β) (y + C.toWeight β) =
      C.scaledWeightForm y y + C.index * (2 * C.form β y + C.rootNorm β) := by
  have h : C.form β (C.toWeight β) = C.rootNorm β := rfl
  rw [scaledWeightForm_add_left, scaledWeightForm_add_right, scaledWeightForm_add_right,
    C.scaledWeightForm_comm y (C.toWeight β), scaledWeightForm_toWeight_left,
    scaledWeightForm_toWeight_left, h]
  ring

variable {C}

/-- For a simply laced datum, the square lengths of linked weights, shifted by `ρ`, are congruent
modulo `2 ℓ`. -/
theorem IsLinkedAt.dvd_sub (hd : ∀ i, C.d i = 1) {ℓ : ℕ} {x y : I → ℤ}
    (h : C.IsLinkedAt ℓ x y) : C.index * (2 * ℓ) ∣
      C.scaledWeightForm (y + C.rho) (y + C.rho) - C.scaledWeightForm (x + C.rho) (x + C.rho) := by
  obtain ⟨w, hw, c, hc, hwc⟩ := h
  obtain ⟨c', rfl⟩ : ∃ c' : I → ℤ, c = (ℓ : ℤ) • c' := by
    choose c' hc' using fun i => by simpa [hd i] using hc i
    exact ⟨c', funext hc'⟩
  obtain ⟨m, hm⟩ := C.two_dvd_rootNorm c'
  rw [hwc, scaledWeightForm_add_toWeight_self, C.scaledWeightForm_apply_apply hw, rootNorm_smul, hm,
    add_sub_cancel_left]
  refine mul_dvd_mul_left _ ⟨C.form c' (w (x + C.rho)) + ℓ * m, ?_⟩
  rw [form_smul_left]
  ring

/-- The pairing of a weight of type `A_n` in coordinates with the root `ε_a - ε_b`. -/
theorem scaledWeightForm_typeAWeight_single_sub_single {n : ℕ} (f : Fin (n + 1) → ℤ)
    (a b : Fin (n + 1)) :
    (typeA n).scaledWeightForm (typeAWeight n f)
      (typeAWeight n (Pi.single a 1 - Pi.single b 1)) = (n + 1) * (f a - f b) := by
  rw [scaledWeightForm_typeAWeight]
  simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]

/-- **Separation of the fundamental weights.**  Let `ϖ_i` and `ϖ_j`, `j = i + 1`, be neighbouring
fundamental weights of type `A_n`, numbered from `0`, and let `ℓ` be `0` or larger than `j + 1`.  A
dominant weight between `ϖ_j` and `ϖ_i + ϖ_0` that is linked to `ϖ_j` at `ℓ` is `ϖ_j`. -/
theorem IsLinkedAt.eq_fundamental {n : ℕ} {i j : Fin n} (hij : j.val = i.val + 1) {ℓ : ℕ}
    (hℓ : ℓ = 0 ∨ j.val + 1 < ℓ) {κ : Fin n → ℤ} (hκ : (typeA n).IsDominant κ)
    (h : (typeA n).IsLinkedAt ℓ (Pi.single j 1) κ)
    (h1 : κ - Pi.single j 1 ∈ AddSubmonoid.closure (Set.range (typeA n).simpleRoot))
    (h2 : Pi.single i 1 + typeAWeight n (Pi.single 0 1) - κ ∈
      AddSubmonoid.closure (Set.range (typeA n).simpleRoot)) : κ = Pi.single j 1 := by
  have hC : (typeA n).IsFiniteType := isFiniteType_typeA n
  have hρ : (typeA n).IsDominant (typeA n).rho := fun _ => zero_le_one
  have hdom : ∀ l : Fin n, (typeA n).IsDominant (Pi.single l 1) := fun l =>
    (Pi.single_nonneg.2 zero_le_one : (0 : Fin n → ℤ) ≤ Pi.single l 1)
  have hadd : ∀ {y z : Fin n → ℤ}, (typeA n).IsDominant y → (typeA n).IsDominant z →
      (typeA n).IsDominant (y + z) := fun hy hz i => add_nonneg (hy i) (hz i)
  -- the coordinates of `ϖ_j + ρ` and of `ϖ_i + ϖ_0 + ρ`
  let f : Fin (n + 1) → ℤ := fun a => (if a.val ≤ j.val then 1 else 0) + typeADelta n a
  have hf : typeAWeight n f = Pi.single j 1 + (typeA n).rho := by
    rw [← typeAWeight_typeADelta]
    funext l
    simp only [f, typeAWeight_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ]
    split_ifs <;> omega
  have hν : Pi.single i 1 + typeAWeight n (Pi.single 0 1) + (typeA n).rho =
      typeAWeight n f + typeAWeight n (Pi.single 0 1 - Pi.single j.castSucc 1) := by
    rw [hf, map_sub]
    funext l
    simp only [typeAWeight_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have h3 := hC.scaledWeightForm_le_of_sub_mem_closure (typeA n)
    (γ := κ + (typeA n).rho) (γ' := Pi.single j 1 + (typeA n).rho) (hadd hκ hρ)
    (hadd (hdom j) hρ) (by rwa [add_sub_add_right_eq_sub])
  have h4 := hC.scaledWeightForm_le_of_sub_mem_closure (typeA n)
    (γ := Pi.single i 1 + typeAWeight n (Pi.single 0 1) + (typeA n).rho)
    (γ' := κ + (typeA n).rho) (hadd (hadd (hdom i) fun l => by
      rw [typeAWeight_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero l), sub_zero]
      exact (Pi.single_nonneg.2 zero_le_one : (0 : Fin (n + 1) → ℤ) ≤ Pi.single 0 1) _) hρ)
    (hadd hκ hρ) (by rwa [add_sub_add_right_eq_sub])
  -- the square lengths of these two differ by `2 (n + 1) (j + 1)`
  have hj0 : (0 : Fin (n + 1)) ≠ j.castSucc := fun h0 => by
    have := congrArg Fin.val h0
    simp at this
    omega
  have hfj : f 0 - f j.castSucc = j := by
    have := j.isLt
    simp only [f, typeADelta, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> omega
  have h5 : (typeA n).scaledWeightForm
      (Pi.single i 1 + typeAWeight n (Pi.single 0 1) + (typeA n).rho)
      (Pi.single i 1 + typeAWeight n (Pi.single 0 1) + (typeA n).rho) =
      (typeA n).scaledWeightForm (Pi.single j 1 + (typeA n).rho) (Pi.single j 1 + (typeA n).rho) +
        (n + 1) * (2 * (j + 1)) := by
    rw [hν, ← hf, scaledWeightForm_add_left, scaledWeightForm_add_right, scaledWeightForm_add_right,
      (typeA n).scaledWeightForm_comm (typeAWeight n (Pi.single 0 1 - _)) (typeAWeight n f),
      scaledWeightForm_typeAWeight_single_sub_single,
      scaledWeightForm_typeAWeight_single_sub_single, hfj]
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj0.symm]
    ring
  have h6 := h.dvd_sub fun _ => rfl
  have hn : (0 : ℤ) < n + 1 := by omega
  rw [index_typeA] at h6
  have h7 := hℓ.elim (fun h0 => zero_dvd_iff.1 (by simpa [h0] using h6)) fun hlt =>
    Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.2 h3)
      ((sub_le_iff_le_add'.2 (h4.trans_eq h5)).trans_lt
        (mul_lt_mul_of_pos_left (by omega : 2 * ((j : ℤ) + 1) < 2 * ℓ) hn)) h6
  obtain ⟨β, hβ, hβeq⟩ := (typeA n).mem_closure_range_simpleRoot_iff.1 h1
  rw [show κ + (typeA n).rho = Pi.single j 1 + (typeA n).rho + (typeA n).toWeight β by
    rw [← hβeq]; abel, scaledWeightForm_add_toWeight_self, add_sub_cancel_left, index_typeA,
    mul_eq_zero, or_iff_right hn.ne'] at h7
  have h8 := (typeA n).form_nonneg hβ (hadd (hdom j) hρ)
  have h9 := hC.rootNorm_nonneg β
  rw [hC.eq_zero_of_rootNorm_eq_zero (β := β) (by omega), toWeight_zero] at hβeq
  exact sub_eq_zero.1 hβeq

end QuantumGroup.CartanDatum

namespace VerlindeSL

section Factors

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (ζ : kˣ)

/-- The highest weight of a Weyl factor of a tilting module is dominant, and a weight of the
module. -/
theorem weightSpace_ne_bot_of_weylMultiplicity_ne_zero (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M)
    {κ : I → ℤ} (h : C.weylMultiplicity (RestrictedUq.character M.ρ) κ ≠ 0) :
    C.IsDominant κ ∧ RestrictedUq.weightSpace M.ρ κ ≠ ⊥ := by
  obtain ⟨n, y, hy, hch⟩ := exists_character_eq_sum_of_isTilting C ζ hC hM
  rw [hch, C.weylMultiplicity_sum_weylCharacter_ne_zero_iff hC y hy] at h
  obtain ⟨j, rfl⟩ := h
  refine ⟨hy j, fun h0 => ?_⟩
  have h1 := RestrictedUq.coeff_character M.ρ (y j)
  rw [h0, finrank_bot, Nat.cast_zero, hch, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply] at h1
  have hnn : ∀ i, 0 ≤ (C.weylCharacter (y i)).coeff (y j) := fun i => by
    have := finite_weylModule C hC ζ (hy i)
    rw [← character_weylModule C ζ hC (hy i), RestrictedUq.coeff_character]
    exact Int.natCast_nonneg _
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 h1 j (Finset.mem_univ j)
  rw [hC.coeff_weylCharacter_self (hy j)] at h2
  exact one_ne_zero h2

end Factors

variable {n : ℕ}

/-- The weights of the vector representation are conjugate under the Weyl group. -/
theorem exists_weylGroup_apply_single (a : Fin (n + 1)) :
    ∃ w ∈ (CartanDatum.typeA n).weylGroup, w (CartanDatum.typeAWeight n (Pi.single 0 1)) =
      CartanDatum.typeAWeight n (Pi.single a 1) := by
  induction a using Fin.induction with
  | zero => exact ⟨1, one_mem _, rfl⟩
  | succ i ih =>
    obtain ⟨w, hw, h⟩ := ih
    refine ⟨(CartanDatum.typeA n).simpleReflectionEquiv i * w,
      mul_mem (Subgroup.subset_closure ⟨i, fun _ => rfl⟩) hw, ?_⟩
    rw [LinearEquiv.mul_apply, h, CartanDatum.simpleReflectionEquiv_apply,
      CartanDatum.simpleReflection_typeAWeight, Pi.single_comp_equiv, Equiv.symm_swap,
      Equiv.swap_apply_left]

/-- **The next exterior power.**  Let `ϖ_i` and `ϖ_j`, `j = i + 1`, be neighbouring fundamental
weights of type `A_n`, numbered from `0`, and let the order of `ζ ^ 2` be infinite or larger than
`j + 1`.  The indecomposable tilting module of highest weight `ϖ_j` is a direct summand of the
tensor product of the one of highest weight `ϖ_i` and the vector representation. -/
theorem exists_iso_prod_tensor_vectorModule {i j : Fin n} (hij : j.val = i.val + 1) (ζ : ℂˣ)
    (hℓ : orderOf (ζ ^ 2) = 0 ∨ j.val + 1 < orderOf (ζ ^ 2))
    {M N : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ ζ)}
    (hM : IsIndecomposableTilting (CartanDatum.typeA n) ζ (Pi.single i 1) M)
    (hN : IsIndecomposableTilting (CartanDatum.typeA n) ζ (Pi.single j 1) N) :
    ∃ R, Nonempty (M ⊗ vectorModule n ζ ≅ Hopf.FDRep.prod N R) := by
  have hC : (CartanDatum.typeA n).IsFiniteType := CartanDatum.isFiniteType_typeA n
  obtain ⟨s, rfl⟩ := exists_zpow_index_eq (CartanDatum.typeA n) hC ζ
  have hV := isIndecomposableTilting_vectorModule (n := n) (by omega)
    (s ^ (CartanDatum.typeA n).index)
  have hMV := isTilting_tensorObj_of_isFiniteType _ _ hC hM.1 hV.1
  obtain ⟨w, hw, hwj⟩ := exists_weylGroup_apply_single j.castSucc
  have hdom := fun {x T} => isDominant_of_isIndecomposableTilting_of_isFiniteType
    (CartanDatum.typeA n) (s ^ (CartanDatum.typeA n).index) (x := x) (M := T) hC
  have hsub : CartanDatum.typeAWeight n (Pi.single j.castSucc 1) =
      Pi.single j 1 - Pi.single i 1 := by
    funext l
    simp only [CartanDatum.typeAWeight_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hj : (CartanDatum.typeA n).weylMultiplicity
      (RestrictedUq.character (M ⊗ vectorModule n _).ρ) (Pi.single j 1) ≠ 0 := by
    rw [character_tensorObj _ _ _ _ hM.1.1 hV.1.1, mul_comm,
      ← character_tensorObj _ _ _ _ hV.1.1 hM.1.1]
    refine weylMultiplicity_character_tensorObj_ne_zero _ _ hC hV.1 hM.1
      (a := CartanDatum.typeAWeight n (Pi.single 0 1)) (b := Pi.single i 1) ?_ ?_ ?_
    · rw [(weylMultiplicity_character_of_isIndecomposableTilting _ _ hC hV).1]
      exact one_ne_zero
    · rw [(weylMultiplicity_character_of_isIndecomposableTilting _ _ hC hM).1]
      exact one_ne_zero
    · rw [hC.tensorMultiplicity_eq_one_of_apply_eq_sub (hdom hV) (hdom hM) (hdom hN) hw
        (hwj.trans hsub)]
      exact one_ne_zero
  obtain ⟨T, R, hT, ⟨e⟩⟩ := exists_iso_prod_of_weylMultiplicity_character_ne_zero
    (CartanDatum.typeA n) s hC hMV hj fun κ hκ hlink hge => by
      obtain ⟨h1, h2⟩ := weightSpace_ne_bot_of_weylMultiplicity_ne_zero _ _ hC hMV hκ
      exact hlink.eq_fundamental hij hℓ h1 hge
        ((RestrictedUq.weightSpace_tensorRep_add_ne_bot_and_sub_mem_closure hM.1.1 hV.1.1
          hM.2.2.1 hM.2.2.2 hV.2.2.1 hV.2.2.2).2 κ h2)
  obtain ⟨e'⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType _ _ hC hT hN
  exact ⟨R, ⟨e ≪≫ Hopf.FDRep.prodIso e' (Iso.refl R)⟩⟩

end VerlindeSL
