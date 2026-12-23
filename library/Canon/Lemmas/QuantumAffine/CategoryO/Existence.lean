import Canon.Lemmas.QuantumAffine.CategoryO.Simple
import Canon.Lemmas.QuantumGroup.GTL.LogCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple

/-!
# Existence of the simple module of a given highest ℓ-weight

The module of lowering words gives, for series of constant term `1`, a vector of the loop algebra
killed by the raising modes on which the `φ⁺_{i,m}` act by their coefficients.  Twisting the action
of the Borel algebra by `k_i ↦ t_i k_i` multiplies them by `t_i`.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.twist_phi`: the twist multiplies `φ⁺_{i,m}` by `t_i`.
* `QuantumGroup.QuantumAffine.CategoryO.exists_simple_of_twist`: existence of `L(Ψ)`.
-/

open Module
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] in
/-- **A loop module with given series of constant term one.** -/
theorem exists_loop_highest_of_constant_one (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (Φ : I → PowerSeries ℂ) (hΦ : ∀ i, PowerSeries.constantCoeff (Φ i) = 1) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (ρ : QuantumLoop C q →ₐ[ℂ] Module.End ℂ W) (w : W), w ≠ 0 ∧
      (∀ i r, ρ (toLoop C q (x C q 1 i r)) w = 0) ∧
      ∀ (i : I) (m : ℕ),
        ρ (toLoop C q (phi C q 1 i m)) w = PowerSeries.coeff m (Φ i) • w := by
  classical
  set δ : I → ℂ := fun i => (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hδ : ∀ i, δ i ≠ 0 := fun i => by
    show (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  set S : I → ℕ → ℂ := fun i n => PowerSeries.coeff n (Φ i)
  set η : I → ℤ → ℂ := fun i r => (δ i)⁻¹ * GTL.logCoeff (S i) r.toNat
  set e : Basis (List (I × ℤ)) ℂ (List (I × ℤ) →₀ ℂ) := Finsupp.basisSingleOne
  set π := LoweringWord.toEnd (C := C) (q := q) (wt := 0) (η := η) (e := e)
  have hπ : π (cHalf C q 1) = 1 := LoweringWord.toEnd_cHalf
  let ρ : QuantumLoop C q →ₐ[ℂ] Module.End ℂ _ := RingQuot.liftAlgHom ℂ ⟨π, by
    rintro u v ⟨rfl, rfl⟩
    rw [hπ, map_one]⟩
  have hρ : ∀ u, ρ (toLoop C q u) = π u := fun u =>
    RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _
  set w := LoweringWord.vacBar C q 0 η e
  refine ⟨_, inferInstance, inferInstance, ρ, w, LoweringWord.vacBar_ne_zero, fun i r => ?_,
    fun i m => ?_⟩
  · rw [hρ, LoweringWord.toEnd_x, if_pos rfl]
    show LoweringWord.raiseBar C q 0 η e i r (Submodule.Quotient.mk (e [])) = 0
    rw [LoweringWord.raiseBar_mk, LoweringWord.raise_basis_nil]
    rfl
  rw [hρ]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with - | m
  · rw [Nat.cast_zero, phi_zero, LoweringWord.toEnd_k,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hΦ, one_smul]
    show Submodule.Quotient.mk (LoweringWord.kOp C q 0 e 1 i (e [])) = w
    rw [LoweringWord.kOp_basis]
    simp [w, LoweringWord.vacBar]
  have hh : ∀ t : ℕ, π (h C q i ⟨((t + 1 : ℕ) : ℤ), by omega⟩) w =
      ((δ i)⁻¹ * GTL.logCoeff (S i) (t + 1)) • w := by
    intro t
    show LoweringWord.toEnd (C := C) (q := q) (wt := 0) (η := η) (e := e) _ _ = _
    rw [LoweringWord.toEnd, QuantumAffine.h, lift_mk, freeH, FreeAlgebra.lift_ι_apply]
    show Submodule.Quotient.mk (LoweringWord.imag C q η e i ((t + 1 : ℕ) : ℤ) (e [])) = _
    rw [show LoweringWord.imag C q η e i ((t + 1 : ℕ) : ℤ) (e []) =
      η i ((t + 1 : ℕ) : ℤ) • e [] by simp [LoweringWord.imag, LoweringWord.imagWord]]
    rfl
  have h1 := congrArg (fun f : Module.End ℂ _ => f w) (map_phi_recursion hπ i m)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply] at h1
  rw [Finset.sum_congr rfl fun t ht => by
    rw [ih (m - t) (by omega), map_smul, hh, smul_smul, smul_smul], ← Finset.sum_smul] at h1
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  rw [← inv_smul_smul₀ hm (π (phi C q 1 i ((m + 1 : ℕ) : ℤ)) w), h1, smul_smul]
  congr 1
  have h2 := GTL.logCoeff_spec (S := S i)
    (by simpa [S, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hΦ i) (m + 1)
  rw [Finset.sum_range_succ'] at h2
  simp only [smul_eq_mul, Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_add_right] at h2
  show ((m + 1 : ℕ) : ℂ)⁻¹ * _ = S i (m + 1)
  rw [← inv_mul_cancel_left₀ hm (S i (m + 1)), h2]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  show _ = ((t + 1 : ℕ) : ℂ) * (GTL.logCoeff (S i) (t + 1) * S i (m - t))
  have := hδ i
  simp only [δ] at this ⊢
  field_simp
  exact mul_comm _ _

/-- The scalar `t^μ`. -/
noncomputable def torusScalar (t : I → ℂˣ) (μ : I → ℤ) : ℂˣ :=
  ∏ i, t i ^ μ i

omit [DecidableEq I] in
/-- The scalars multiply. -/
theorem torusScalar_add (t : I → ℂˣ) (μ ν : I → ℤ) :
    torusScalar t (μ + ν) = torusScalar t μ * torusScalar t ν := by
  simp [torusScalar, zpow_add, Finset.prod_mul_distrib]

/-- The scalar of a simple root. -/
theorem torusScalar_single (t : I → ℂˣ) (i : I) (n : ℤ) :
    torusScalar t (Pi.single i n) = t i ^ n := by
  rw [torusScalar, Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (by simp), Pi.single_eq_same]

variable {t : I → ℂˣ} {τ : borel C q →ₐ[ℂ] borel C q}

/-- The twist on the monomials in the `k_i`. -/
theorem twist_kMonomial
    (hk : ∀ s i, τ (Borel.k C q s i) = ((t i ^ (s : ℤ) : ℂˣ) : ℂ) • Borel.k C q s i) (μ : I →₀ ℤ) :
    τ ⟨_, toLoop_kMonomial_mem_borel C q μ⟩ =
      ((torusScalar t μ : ℂˣ) : ℂ) • (⟨_, toLoop_kMonomial_mem_borel C q μ⟩ : borel C q) := by
  induction μ using Finsupp.induction with
  | zero =>
    rw [show (⟨_, toLoop_kMonomial_mem_borel C q 0⟩ : borel C q) = 1 from
      Subtype.ext (by simp), map_one]
    simp [torusScalar]
  | single_add i n ν _ _ ih =>
    have hsplit : (⟨_, toLoop_kMonomial_mem_borel C q (Finsupp.single i n + ν)⟩ : borel C q) =
        ⟨_, toLoop_kMonomial_mem_borel C q (Finsupp.single i n)⟩ *
          ⟨_, toLoop_kMonomial_mem_borel C q ν⟩ :=
      Subtype.ext (by simp [kMonomial_add])
    have hsingle : τ ⟨_, toLoop_kMonomial_mem_borel C q (Finsupp.single i n)⟩ =
        ((t i ^ n : ℂˣ) : ℂ) •
          (⟨_, toLoop_kMonomial_mem_borel C q (Finsupp.single i n)⟩ : borel C q) := by
      rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
      · rw [show (⟨_, toLoop_kMonomial_mem_borel C q (Finsupp.single i (m : ℤ))⟩ : borel C q) =
          Borel.k C q 1 i ^ m from Subtype.ext (by
            simp only [kMonomial_single, zpow_natCast, Units.val_pow_eq_pow_val, map_pow,
              SubmonoidClass.coe_pow]
            rfl), map_pow, hk, smul_pow, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one,
          zpow_one]
      · rw [show (⟨_, toLoop_kMonomial_mem_borel C q (Finsupp.single i (-(m : ℤ)))⟩ : borel C q) =
          Borel.k C q (-1) i ^ m from Subtype.ext (by
            simp only [kMonomial_single, zpow_neg, zpow_natCast, ← inv_pow,
              Units.val_pow_eq_pow_val, map_pow, SubmonoidClass.coe_pow]
            rfl), map_pow, hk, smul_pow, zpow_neg, zpow_natCast, ← inv_pow,
          Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, zpow_neg_one]
    rw [hsplit, map_mul, hsingle, ih, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul]
    congr 2
    rw [← torusScalar_single t i n, ← torusScalar_add]
    congr 1
    funext j
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

variable (C q) in
/-- The data of a twist: `k_i ↦ t_i k_i`, the other generators fixed. -/
structure IsTwist (t : I → ℂˣ) (τ : borel C q →ₐ[ℂ] borel C q) : Prop where
  /-- The values on the `k_i^{±1}`. -/
  k : ∀ s i, τ (Borel.k C q s i) = ((t i ^ (s : ℤ) : ℂˣ) : ℂ) • Borel.k C q s i
  /-- The `e_i` are fixed. -/
  e : ∀ i, τ (Borel.e C q i) = Borel.e C q i
  /-- The `e_0` are fixed. -/
  eZero : ∀ (l : List I) (j : I) (hlj : IsHighestRootPath C l j),
    τ ⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hlj, rfl⟩))⟩ =
      (⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hlj, rfl⟩))⟩ : borel C q)

variable (hB : BorelModes C q) (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  (hind : C.IsIndecomposable) (hτ : IsTwist C q t τ)
include hB hC hq hind hτ

omit hB in
/-- The twist multiplies `x⁻_{i,1}` by `t_i`. -/
theorem twist_x_one (m : I) (hm : toLoop C q (x C q (-1) m 1) ∈ borel C q) :
    τ ⟨_, hm⟩ = ((t m : ℂˣ) : ℂ) • (⟨_, hm⟩ : borel C q) := by
  have hπ := toLoop_cHalf_one C q
  obtain ⟨l, j, -, -, hpath, -⟩ := exists_path_commutator.{0} hC hind hq
  obtain ⟨hZ, hZw, -⟩ := top_lowering (π := toLoop C q) hπ hC hind hq hpath
  let T : (I → ℤ) → Submodule ℂ (QuantumLoop C q) := fun μ =>
    (LinearMap.ker (τ.toLinearMap - ((torusScalar t (-μ) : ℂˣ) : ℂ) • LinearMap.id)).map
      (borel C q).val.toLinearMap ⊓ adWeight C (qPow C q) (kImage (toLoop C q)) μ
  have hT : ∀ (μ : I → ℤ) (y : QuantumLoop C q), y ∈ T μ ↔
      (∃ hy : y ∈ borel C q, τ ⟨y, hy⟩ = ((torusScalar t (-μ) : ℂˣ) : ℂ) • ⟨y, hy⟩) ∧
        y ∈ adWeight C (qPow C q) (kImage (toLoop C q)) μ := by
    intro μ y
    simp only [T, Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, sub_eq_zero]
    refine and_congr_left fun _ => ⟨?_, fun ⟨hy, h⟩ => ⟨⟨y, hy⟩, h, rfl⟩⟩
    rintro ⟨⟨b, hb⟩, h, rfl⟩
    exact ⟨hb, h⟩
  set S := ⨆ μ, T μ
  have hup : ∀ i, ∀ y ∈ S,
      adRaise (toLoop C q (x C q 1 i 0)) (kImage (toLoop C q) i) y ∈ S := by
    intro i
    refine (iSup_le fun μ y hy => ?_ : S ≤ S.comap _)
    obtain ⟨⟨hyb, hyτ⟩, hyw⟩ := (hT μ y).1 hy
    refine Submodule.mem_iSup_of_mem (μ + Pi.single i 1)
      ((hT _ _).2 ⟨⟨?_, ?_⟩, (chevalleyTriples (toLoop C q)).adRaise_mem i hyw⟩)
    · rw [adRaise_apply]
      exact mul_mem (sub_mem (mul_mem (Borel.e C q i).2 hyb) (mul_mem hyb (Borel.e C q i).2))
        (Borel.k C q (-1) i).2
    · have e : ∀ hmem, (⟨adRaise (toLoop C q (x C q 1 i 0)) (kImage (toLoop C q) i) y, hmem⟩ :
          borel C q) = (Borel.e C q i * ⟨y, hyb⟩ - ⟨y, hyb⟩ * Borel.e C q i) * Borel.k C q (-1) i :=
        fun hmem => Subtype.ext (adRaise_apply _ _ _)
      rw [e]
      simp only [map_mul, map_sub, hτ.e, hτ.k, hyτ, mul_smul_comm, smul_mul_assoc, ← smul_sub,
        smul_smul, ← Units.val_mul]
      congr 2
      rw [neg_add, torusScalar_add, ← Pi.single_neg, torusScalar_single, mul_comm]
      simp
  have hZmem : l.foldr (fun i => adLower (toLoop C q (x C q (-1) i 0)) (kImage (toLoop C q) i))
      (toLoop C q (x C q (-1) j 1)) ∈ S := by
    rw [← hZ]
    refine Submodule.mem_iSup_of_mem (-pathSum l j) ((hT _ _).2 ⟨⟨?_, ?_⟩, hZw⟩)
    · rw [map_mul]
      exact mul_mem (Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hpath, rfl⟩)))
        (toLoop_kMonomial_mem_borel C q _)
    · have e : ∀ hmem, (⟨toLoop C q (eZero C q l j * kTheta C q l j 1), hmem⟩ : borel C q) =
          ⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hpath, rfl⟩))⟩ *
            ⟨_, toLoop_kMonomial_mem_borel C q
              (Finsupp.equivFunOnFinite.symm fun x => ((1 : ℤˣ) : ℤ) * pathSum l j x)⟩ :=
        fun hmem => Subtype.ext (map_mul _ _ _)
      rw [e, map_mul, hτ.eZero l j hpath, twist_kMonomial hτ.k, mul_smul_comm]
      congr 3
      funext x
      simp
  have hmemS := exists_preimage_lowering hπ hq hC hind hpath hup hZmem m
  have hmw : toLoop C q (x C q (-1) m 1) ∈
      adWeight C (qPow C q) (kImage (toLoop C q)) (-Pi.single m 1) := by
    simpa using map_x_mem_adWeight (toLoop C q) (-1) m 1
  change _ ∈ ⨆ μ, T μ at hmemS
  rw [iSup_split_single T (-Pi.single m 1), Submodule.mem_sup] at hmemS
  obtain ⟨y, hy, z, hz, hyz⟩ := hmemS
  have hz0 : z = 0 := by
    refine Submodule.disjoint_def.1
      (iSupIndep_adWeight hC hq (kImage_comm (toLoop C q)) (-Pi.single m 1)) z ?_ ?_
    · rw [eq_sub_of_add_eq' hyz]
      exact sub_mem hmw ((hT _ _).1 hy).2
    · exact (iSup₂_mono fun μ _ => inf_le_right :
        (⨆ μ, ⨆ _ : μ ≠ -Pi.single m 1, T μ) ≤ _) hz
  rw [hz0, add_zero] at hyz
  subst hyz
  obtain ⟨⟨_, hτy⟩, -⟩ := (hT _ _).1 hy
  rw [neg_neg, torusScalar_single, zpow_one] at hτy
  exact hτy

/-- **The twist multiplies `φ⁺_{i,m}` by `t_i`.** -/
theorem twist_phi (i : I) (m : ℕ) (h : toLoop C q (phi C q 1 i (m : ℤ)) ∈ borel C q) :
    τ ⟨_, h⟩ = ((t i : ℂˣ) : ℂ) • (⟨_, h⟩ : borel C q) := by
  have hπ := toLoop_cHalf_one C q
  set δ : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hδ : δ ≠ 0 := by
    show (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  rcases m with - | m
  · have e : (⟨_, h⟩ : borel C q) = Borel.k C q 1 i := Subtype.ext <| by
      show toLoop C q (phi C q 1 i ((0 : ℕ) : ℤ)) = toLoop C q (k C q 1 i)
      simp [phi_zero]
    rw [e, hτ.k]
    simp
  have hxm : ∀ n : ℕ, toLoop C q (x C q (-1) i ((n + 1 : ℕ) : ℤ)) ∈ borel C q := fun n =>
    hB.negative_le (Submodule.subset_span ⟨_, _, NegMonomial.gen i n⟩)
  set H : borel C q := ⟨_, hB.h_mem i 0⟩
  have hH : τ H = H := by
    have e : H = (Borel.e C q i * ⟨_, hxm 0⟩ - ⟨_, hxm 0⟩ * Borel.e C q i) * Borel.k C q (-1) i :=
      Subtype.ext <| by
        refine ((adRaise_lowering hπ hq i).symm.trans (adRaise_apply _ _ _)).trans ?_
        rfl
    have hx1 : τ ⟨_, hxm 0⟩ = ((t i : ℂˣ) : ℂ) • (⟨_, hxm 0⟩ : borel C q) :=
      twist_x_one hC hq hind hτ i (hxm 0)
    rw [e, map_mul, map_sub, map_mul, map_mul, hτ.e, hτ.k, hx1]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, ← Units.val_mul]
    simp
  have hx : ∀ n : ℕ, τ ⟨_, hxm n⟩ = ((t i : ℂˣ) : ℂ) • (⟨_, hxm n⟩ : borel C q) := by
    intro n
    induction n with
    | zero => exact twist_x_one hC hq hind hτ i (hxm 0)
    | succ n ih =>
      have e : H * ⟨_, hxm n⟩ - ⟨_, hxm n⟩ * H =
          (-qInt (qPow C q i) 2) • (⟨_, hxm (n + 1)⟩ : borel C q) := Subtype.ext <| by
        have h := map_h_commutator_x hπ (-1) i i ⟨1, one_ne_zero⟩ ((n + 1 : ℕ) : ℤ)
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, inv_one, mul_one,
          neg_mul, one_mul, C.cartan_diag,
          show (1 : ℤ) + ((n + 1 : ℕ) : ℤ) = ((n + 1 + 1 : ℕ) : ℤ) by omega] at h
        exact h
      have h' := congrArg τ e
      simp only [map_sub, map_mul, map_smul, hH, ih, mul_smul_comm, smul_mul_assoc,
        ← smul_sub] at h'
      rw [e, smul_comm] at h'
      exact (smul_right_injective _ (neg_ne_zero.2 (qInt_two_ne_zero (hq i))) h').symm
  have e : Borel.e C q i * ⟨_, hxm m⟩ - ⟨_, hxm m⟩ * Borel.e C q i =
      δ⁻¹ • (⟨_, h⟩ : borel C q) := Subtype.ext <| by
    have h := map_x_commutator hπ i 0 ((m + 1 : ℕ) : ℤ)
    rw [zero_add, phi_eq_zero i (s := -1) (n := ((m + 1 : ℕ) : ℤ)) (by simp; omega), map_zero,
      sub_zero] at h
    exact h
  have h' := congrArg τ e
  simp only [map_sub, map_mul, map_smul, hτ.e, hx, mul_smul_comm, smul_mul_assoc, ← smul_sub] at h'
  rw [e, smul_comm] at h'
  exact (smul_right_injective _ (inv_ne_zero hδ) h').symm

omit hτ in
/-- **Existence of `L(Ψ)`.** -/
theorem exists_simple_of_twist
    (htw : ∀ t : I → ℂˣ, ∃ τ : borel C q →ₐ[ℂ] borel C q, IsTwist C q t τ)
    (Ψ : I → PowerSeries ℂ) (hΨ : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0) :
    ∃ L : ModuleCat.{0} (borel C q), IsSimpleModule (borel C q) L ∧
      ∃ v : L, v ≠ 0 ∧ IsHighestVector C q Ψ v := by
  set t : I → ℂˣ := fun i => Units.mk0 _ (hΨ i)
  obtain ⟨τ, hτ⟩ := htw t
  obtain ⟨W, _, _, ρ, w, hw0, hx, hphi⟩ := exists_loop_highest_of_constant_one (C := C) (q := q) hq
    (fun i => PowerSeries.C (PowerSeries.constantCoeff (Ψ i))⁻¹ * Ψ i)
    (fun i => by simp [hΨ i])
  set σ : borel C q →ₐ[ℂ] Module.End ℂ W := (ρ.comp (borel C q).val).comp τ
  set V := RepModule.cat σ
  set u : V := RepModule.toCat σ w
  have hu : IsHighestVector C q Ψ u := by
    refine ⟨fun i => ?_, fun i m h => ?_⟩
    · rw [RepModule.smul_toCat]
      show RepModule.toCat σ (ρ (τ (Borel.e C q i) : QuantumLoop C q) w) = 0
      rw [hτ.e, Borel.e, hx, map_zero]
    · rw [RepModule.smul_toCat, ← map_smul (RepModule.toCat σ)]
      congr 1
      show ρ (τ ⟨_, h⟩ : QuantumLoop C q) w = _
      rw [twist_phi hB hC hq hind hτ i m h, Subalgebra.coe_smul, map_smul, LinearMap.smul_apply,
        hphi, smul_smul, PowerSeries.coeff_C_mul, ← mul_assoc,
        show ((t i : ℂˣ) : ℂ) = PowerSeries.constantCoeff (Ψ i) from rfl,
        mul_inv_cancel₀ (hΨ i), one_mul]
  set M := Submodule.span (borel C q) {u}
  set u' : M := ⟨u, Submodule.mem_span_singleton_self u⟩
  have hu' : IsHighestVector C q Ψ u' :=
    ⟨fun i => Subtype.ext (hu.1 i), fun i m h => Subtype.ext (hu.2 i m h)⟩
  have hgen : Submodule.span (borel C q) {u'} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ -
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hy
    exact Submodule.mem_span_singleton.2 ⟨b, Subtype.ext hb⟩
  have h0 : u' ≠ 0 := fun h => hw0 <| by
    have := congrArg Subtype.val h
    exact (RepModule.toCat σ).map_eq_zero_iff.1 this
  obtain ⟨N, hN, hsimple⟩ := exists_isSimpleModule_quotient hB hC hq hu'
    (hu'.mem_weightSpace hB (ω := t) fun i => rfl) hgen h0
  refine ⟨ModuleCat.of (borel C q) (M ⧸ N), hsimple, Submodule.Quotient.mk u', ?_, fun i => ?_,
    fun i m h => ?_⟩
  · exact fun h => hN ((Submodule.Quotient.mk_eq_zero N).1 h)
  · exact (Submodule.Quotient.mk_smul N _ u').symm.trans (by rw [hu'.1 i]; rfl)
  · refine (Submodule.Quotient.mk_smul N _ u').symm.trans ?_
    rw [hu'.2 i m h, Submodule.Quotient.mk_smul]

end QuantumGroup.QuantumAffine.CategoryO
