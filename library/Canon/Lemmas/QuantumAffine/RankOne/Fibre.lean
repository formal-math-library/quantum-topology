import Canon.Lemmas.QuantumAffine.RankOne.LatticeModule
import Canon.Lemmas.QuantumAffine.RankOne.Specialisation
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The special fibre of a rank-one lattice module

Base change of the lattice of a configuration along `O → k` gives operators on the space
`k ⊗[O] D.Lattice` which satisfy the relations of the quantum loop algebra of `sl₂`, also when
the specialised points coincide. The top vector is killed by the raising currents, its Cartan
eigenvalues are the series of the empty set, and every product of more lowering operators than
there are points is zero.

## Main statements

* `QuantumAffine.RankOne.Configuration.slTwoRelations_fibre`.
* `QuantumAffine.RankOne.Configuration.list_prod_fibreLower_eq_zero`.
* `QuantumAffine.RankOne.Configuration.finrank_iInf_maxGenEigenspace_fibreCartan`.
-/

open TensorProduct Module

namespace QuantumAffine.RankOne

/-- The relations of the quantum loop algebra of `sl₂` with trivial central charge for elements
`xp m` and `xm m` (the modes of the currents), `h r`, and `ψp s`, `ψm s` (for `ψ⁺ s`,
`ψ⁻ (-s)`) of an algebra, for instance of operators. -/
structure SlTwoRelations {k A : Type*} [Field k] [Ring A] [Algebra k A] (q : k)
    (xp xm h : ℤ → A) (ψp ψm : ℕ → A) : Prop where
  /-- The modes of `ψ⁺` commute. -/
  plus_comm : ∀ s t, Commute (ψp s) (ψp t)
  /-- The modes of `ψ⁻` commute. -/
  minus_comm : ∀ s t, Commute (ψm s) (ψm t)
  /-- The modes of `ψ⁺` and `ψ⁻` commute. -/
  plus_minus_comm : ∀ s t, Commute (ψp s) (ψm t)
  /-- The imaginary root vectors commute. -/
  imag_comm : ∀ r s, Commute (h r) (h s)
  /-- The imaginary root vectors commute with `ψ⁺`. -/
  imag_plus_comm : ∀ r s, Commute (h r) (ψp s)
  /-- The imaginary root vectors commute with `ψ⁻`. -/
  imag_minus_comm : ∀ r s, Commute (h r) (ψm s)
  /-- The zero modes are mutually inverse. -/
  minus_zero_mul_plus_zero : ψm 0 * ψp 0 = 1
  /-- `k` conjugates `x⁻` by `q⁻²`. -/
  plus_zero_lowering : ∀ l, ψp 0 * xm l = (q ^ 2)⁻¹ • (xm l * ψp 0)
  /-- `k` conjugates `x⁺` by `q²`. -/
  plus_zero_raising : ∀ l, ψp 0 * xp l = q ^ 2 • (xp l * ψp 0)
  /-- `ψ⁺` is `k` times the exponential of the positive imaginary root vectors. -/
  natCast_smul_plus : ∀ s : ℕ, (s : k) • ψp s = ∑ t ∈ Finset.range s,
    ((q - q⁻¹) * (t + 1 : ℕ)) • (h (t + 1 : ℕ) * ψp (s - 1 - t))
  /-- `ψ⁻` is `k⁻¹` times the exponential of the negative imaginary root vectors. -/
  natCast_smul_minus : ∀ s : ℕ, (s : k) • ψm s = ∑ t ∈ Finset.range s,
    ((q⁻¹ - q) * (t + 1 : ℕ)) • (h (-(t + 1 : ℕ)) * ψm (s - 1 - t))
  /-- The imaginary root vectors shift the modes of `x⁻`. -/
  imag_lowering : ∀ r l : ℤ, r ≠ 0 → h r * xm l - xm l * h r =
    -(((q ^ 2) ^ r - ((q ^ 2)⁻¹) ^ r) / ((q - q⁻¹) * r)) • xm (l + r)
  /-- The imaginary root vectors shift the modes of `x⁺`. -/
  imag_raising : ∀ r l : ℤ, r ≠ 0 → h r * xp l - xp l * h r =
    (((q ^ 2) ^ r - ((q ^ 2)⁻¹) ^ r) / ((q - q⁻¹) * r)) • xp (l + r)
  /-- The exchange relation of `x⁻`. -/
  lowering_exchange : ∀ a l : ℤ, xm (a + 1) * xm l - (q ^ 2)⁻¹ • (xm l * xm (a + 1)) =
    (q ^ 2)⁻¹ • (xm a * xm (l + 1)) - xm (l + 1) * xm a
  /-- The exchange relation of `x⁺`. -/
  raising_exchange : ∀ a l : ℤ, xp (a + 1) * xp l - q ^ 2 • (xp l * xp (a + 1)) =
    q ^ 2 • (xp a * xp (l + 1)) - xp (l + 1) * xp a
  /-- The commutator of the two currents. -/
  commutator : ∀ a b : ℤ, xp a * xm b - xm b * xp a = (q - q⁻¹)⁻¹ •
    ((if 0 ≤ a + b then ψp (a + b).toNat else 0) -
      if a + b ≤ 0 then ψm (-(a + b)).toNat else 0)

/-- A series with parameters in a ring maps to `ratioSeries` in every field. -/
theorem map_ratioSeries_lift {ι O H : Type*} [Fintype ι] [CommRing O] [Field H] (u : O →+* H)
    (x α : ι → O) (c : O) :
    PowerSeries.map u (PowerSeries.C c *
      ∏ r, (1 - PowerSeries.C (α r) * PowerSeries.X) * PowerSeries.mk fun n => x r ^ n) =
        PowerSeries.C (u c) * ratioSeries (fun r => u (x r)) fun r => u (α r) := by
  simp only [ratioSeries, map_mul, map_prod, map_sub, map_one, PowerSeries.map_C,
    PowerSeries.map_X]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  congr 1
  ext n
  simp [geometricSeries]

/-- An identity between a scalar and a coefficient of `ratioSeries` with parameters in a ring
holds after every ring homomorphism to a field if it holds after an injective one. -/
theorem eq_coeff_ratioSeries_of_injective {ι O F E : Type*} [Fintype ι] [CommRing O] [Field F]
    [Field E] {f : O →+* F} (hf : Function.Injective f) (g : O →+* E) {x α : ι → O} {c a : O}
    {N : ℕ}
    (h : f a = PowerSeries.coeff N
      (PowerSeries.C (f c) * ratioSeries (fun r => f (x r)) fun r => f (α r))) :
    g a = PowerSeries.coeff N
      (PowerSeries.C (g c) * ratioSeries (fun r => g (x r)) fun r => g (α r)) := by
  rw [← map_ratioSeries_lift f, PowerSeries.coeff_map] at h
  rw [← map_ratioSeries_lift g, PowerSeries.coeff_map, ← hf h]

variable {k O K ι : Type*} [Field k] [CommRing O] [Algebra k O] [Field K] [Algebra O K]
  [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k K] [IsScalarTower k O K]
  [FaithfulSMul O K]

namespace Configuration

variable (D : Configuration k O K ι)

/-- The indicator of the empty set, as an element of the lattice. -/
noncomputable def topElt : D.Lattice :=
  ⟨layer 0, layer_mem D.point 0⟩

/-- The raising currents kill the top element. -/
theorem raiseOp_topElt (m : ℤ) : D.raiseOp m D.topElt = 0 := by
  refine D.ext_toField (funext fun T => ?_)
  rw [toField_raiseOp, raising_apply]
  refine (Finset.sum_eq_zero fun j _ => ?_).trans (by simp)
  simp [topElt, layer]

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k O] [Algebra k K]
  [IsScalarTower k O K] [FaithfulSMul O K] in
/-- Multiplication by a lattice element acts on the top element by its value at the empty set. -/
theorem mul_topElt (g : D.Lattice) : g * D.topElt = (g : Finset ι → O) ∅ • D.topElt := by
  refine Subtype.ext (funext fun T => ?_)
  by_cases hT : T = ∅
  · simp [hT, topElt, layer]
  · simp [topElt, layer, hT]

/-- A product of lowering operators takes only values on sets at least as large as its
length. -/
theorem toField_list_prod_lowerOp (L : List ℤ) (g : D.Lattice) {T : Finset ι}
    (hT : T.card < L.length) :
    toField K (((L.map D.lowerOp).prod g : D.Lattice) : Finset ι → O) T = 0 := by
  induction L generalizing T with
  | nil => simp at hT
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, toField_lowerOp, lowering_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ih (by rw [Finset.card_erase_of_mem hj]; simp at hT; have := Finset.card_pos.2 ⟨j, hj⟩
               omega), mul_zero]

/-- A product of more lowering operators than there are points is zero. -/
theorem list_prod_lowerOp_eq_zero {L : List ℤ} (hL : Fintype.card ι < L.length) :
    (L.map D.lowerOp).prod = 0 :=
  LinearMap.ext fun g => D.ext_toField <| funext fun T =>
    (D.toField_list_prod_lowerOp L g ((Finset.card_le_univ T).trans_lt hL)).trans (by simp)

variable [CharZero K]

omit [CharZero K] in
/-- The commutator in every total mode, in terms of the two Cartan series. -/
theorem smul_commutatorElt (hq : D.q - D.q⁻¹ ≠ 0) (N : ℤ) :
    algebraMap k O (D.q - D.q⁻¹) • D.commutatorElt N =
      (if 0 ≤ N then D.plusElt N.toNat else 0) -
        if N ≤ 0 then D.minusElt (-N).toNat else 0 := by
  rcases lt_trichotomy N 0 with hN | rfl | hN
  · rw [if_neg (by omega), if_pos hN.le, minusElt, if_neg (by omega), zero_sub, neg_smul, neg_neg,
      Int.toNat_of_nonneg (by omega), neg_neg]
  · simpa [plusElt, minusElt] using D.smul_commutatorElt_zero hq
  · rw [if_pos hN.le, if_neg (by omega), plusElt, if_neg (by omega), sub_zero,
      Int.toNat_of_nonneg hN.le]

variable [Algebra O k]

/-- An operator of the lattice, on the special fibre. -/
noncomputable def fibreHom : End O D.Lattice →ₐ[O] End k (k ⊗[O] D.Lattice) :=
  Module.End.baseChangeHom O k D.Lattice

/-- Multiplication by a lattice element, on the special fibre. -/
noncomputable def fibreMul : D.Lattice →ₐ[O] End k (k ⊗[O] D.Lattice) :=
  D.fibreHom.comp (Algebra.lmul O D.Lattice)

/-- The mode `m` of `x⁻` on the special fibre. -/
noncomputable def fibreLower (m : ℤ) : End k (k ⊗[O] D.Lattice) :=
  D.fibreHom (D.lowerOp m)

/-- The mode `m` of `x⁺` on the special fibre. -/
noncomputable def fibreRaise (m : ℤ) : End k (k ⊗[O] D.Lattice) :=
  D.fibreHom (D.raiseOp m)

/-- The top vector of the special fibre. -/
noncomputable def fibreTop : k ⊗[O] D.Lattice :=
  1 ⊗ₜ D.topElt

/-- The specialised points. -/
noncomputable def fibrePoint (j : ι) : k :=
  algebraMap O k (D.point j : O)

variable [IsScalarTower k O k]

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k K] [IsScalarTower k O K]
  [FaithfulSMul O K] [CharZero K] in
/-- Scalars of `k` pass to the special fibre. -/
theorem fibreHom_smul (a : k) (f : End O D.Lattice) :
    D.fibreHom (algebraMap k O a • f) = a • D.fibreHom f := by
  rw [map_smul, ← algebraMap_smul k (algebraMap k O a), ← IsScalarTower.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k K] [IsScalarTower k O K]
  [FaithfulSMul O K] [CharZero K] in
/-- Scalars of `k` pass to the special fibre. -/
theorem fibreMul_smul (a : k) (g : D.Lattice) :
    D.fibreMul (algebraMap k O a • g) = a • D.fibreMul g := by
  rw [map_smul, ← algebraMap_smul k (algebraMap k O a), ← IsScalarTower.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

omit [Algebra k O] [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k K]
  [IsScalarTower k O K] [FaithfulSMul O K] [CharZero K] [IsScalarTower k O k] in
/-- Multiplication operators on the special fibre come from the lattice. -/
theorem fibreMul_apply (g : D.Lattice) : D.fibreMul g = D.fibreHom (LinearMap.mulLeft O g) :=
  rfl

omit [Algebra k O] [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k K]
  [IsScalarTower k O K] [FaithfulSMul O K] [CharZero K] [IsScalarTower k O k] in
/-- Differences pass to the special fibre. -/
theorem fibreHom_sub (f f' : End O D.Lattice) :
    D.fibreHom (f - f') = D.fibreHom f - D.fibreHom f' :=
  map_sub D.fibreHom f f'

/-- **The relations on the special fibre.** -/
theorem slTwoRelations_fibre (hq : D.q - D.q⁻¹ ≠ 0) :
    SlTwoRelations D.q D.fibreRaise D.fibreLower (fun r => D.fibreMul (D.imagElt r))
      (fun s => D.fibreMul (D.plusElt s)) (fun s => D.fibreMul (D.minusElt s)) where
  plus_comm s t := (Commute.all _ _).map D.fibreMul
  minus_comm s t := (Commute.all _ _).map D.fibreMul
  plus_minus_comm s t := (Commute.all _ _).map D.fibreMul
  imag_comm r s := (Commute.all _ _).map D.fibreMul
  imag_plus_comm r s := (Commute.all _ _).map D.fibreMul
  imag_minus_comm r s := (Commute.all _ _).map D.fibreMul
  minus_zero_mul_plus_zero := by
    rw [← map_mul, plusElt, minusElt, if_pos rfl, if_pos rfl, mul_comm, weightElt_mul_weightInvElt,
      map_one]
  plus_zero_lowering l := by
    simp only [fibreMul_apply, fibreLower, plusElt, ↓reduceIte]
    rw [← map_mul, ← map_mul, weightElt_mul_lowerOp, fibreHom_smul, inv_pow]
  plus_zero_raising l := by
    simp only [fibreMul_apply, fibreRaise, plusElt, ↓reduceIte]
    rw [← map_mul, ← map_mul, weightElt_mul_raiseOp, fibreHom_smul]
  natCast_smul_plus s := by
    have h := congrArg D.fibreMul (D.natCast_smul_plusElt hq s)
    rw [← map_natCast (algebraMap k O), fibreMul_smul, map_sum] at h
    simp only [fibreMul_smul] at h
    simpa only [map_mul] using h
  natCast_smul_minus s := by
    have h := congrArg D.fibreMul (D.natCast_smul_minusElt hq s)
    rw [← map_natCast (algebraMap k O), fibreMul_smul, map_neg, map_sum] at h
    simp only [fibreMul_smul] at h
    simp only [map_mul] at h
    refine h.trans (neg_eq_of_add_eq_zero_left ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun t _ => by rw [← add_smul, ← add_mul]; simp
  imag_lowering r l _ := by
    have h := congrArg D.fibreHom (D.imagElt_commutator_lowerOp r l)
    rw [← map_neg (algebraMap k O), fibreHom_smul, inv_pow, mul_comm (r : k)] at h
    simpa only [fibreHom_sub, map_mul, fibreMul_apply, fibreLower, fibreRaise] using h
  imag_raising r l _ := by
    have h := congrArg D.fibreHom (D.imagElt_commutator_raiseOp r l)
    rw [fibreHom_smul, inv_pow, mul_comm (r : k)] at h
    simpa only [fibreHom_sub, map_mul, fibreMul_apply, fibreLower, fibreRaise] using h
  lowering_exchange a l := by
    have h := congrArg D.fibreHom (D.lowerOp_exchange a l)
    simpa only [fibreHom_sub, map_mul, fibreHom_smul, inv_pow, fibreLower] using h
  raising_exchange a l := by
    have h := congrArg D.fibreHom (D.raiseOp_exchange a l)
    simpa only [fibreHom_sub, map_mul, fibreHom_smul, fibreRaise] using h
  commutator a b := by
    have h := congrArg D.fibreMul (D.smul_commutatorElt hq (a + b))
    rw [fibreMul_smul, ← eq_inv_smul_iff₀ hq, map_sub, apply_ite D.fibreMul,
      apply_ite D.fibreMul, map_zero] at h
    rw [← h, fibreMul_apply, ← raiseOp_lowerOp_commutator, fibreHom_sub, map_mul, map_mul]
    rfl

omit [CharZero K] [IsScalarTower k O k] in
/-- The raising currents kill the top vector. -/
theorem fibreRaise_fibreTop (m : ℤ) : D.fibreRaise m D.fibreTop = 0 := by
  change LinearMap.baseChange k (D.raiseOp m) _ = 0
  rw [fibreTop, LinearMap.baseChange_tmul, raiseOp_topElt, TensorProduct.tmul_zero]

omit [Nontrivial O] [Algebra k K] [IsScalarTower k O K] [FaithfulSMul O K] [CharZero K]
  [IsScalarTower k O k] [Algebra k O] [Fintype ι] [DecidableEq ι] in
/-- A multiplication operator acts on the top vector by the value at the empty set. -/
theorem fibreMul_fibreTop (g : D.Lattice) :
    D.fibreMul g D.fibreTop = algebraMap O k ((g : Finset ι → O) ∅) • D.fibreTop := by
  rw [fibreMul_apply, fibreHom, fibreTop]
  change LinearMap.baseChange k (LinearMap.mulLeft O g) _ = _
  rw [LinearMap.baseChange_tmul, LinearMap.mulLeft_apply, mul_topElt, TensorProduct.tmul_smul,
    algebraMap_smul]

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k K] [IsScalarTower k O K]
  [FaithfulSMul O K] [CharZero K] [IsScalarTower k O k] [Algebra k O] in
/-- The top vector is not zero. -/
theorem fibreTop_ne_zero : D.fibreTop ≠ 0 := by
  intro h
  have := congrArg (fun v => TensorProduct.AlgebraTensorModule.rid O k k
    ((evalAt D.point ∅).toLinearMap.baseChange k v)) h
  simp [fibreTop, topElt, layer] at this

omit [CharZero K] [IsScalarTower k O k] in
/-- A product of more lowering operators than there are points is zero on the special fibre. -/
theorem list_prod_fibreLower_eq_zero {L : List ℤ} (hL : Fintype.card ι < L.length) :
    (L.map D.fibreLower).prod = 0 := by
  rw [show L.map D.fibreLower = (L.map D.lowerOp).map D.fibreHom by
      rw [List.map_map]; rfl, ← map_list_prod, list_prod_lowerOp_eq_zero D hL, map_zero]

/-- The specialised values of `ψ⁺`. -/
theorem algebraMap_plusElt (hq : D.q - D.q⁻¹ ≠ 0) (N : ℕ) (T : Finset ι) :
    algebraMap O k ((D.plusElt N : Finset ι → O) T) =
      PowerSeries.coeff N (plusSeries D.fibrePoint D.q T) := by
  have hk : ∀ b : k, algebraMap O k (algebraMap k O b) = b := fun b => by
    rw [← IsScalarTower.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hK : ∀ b : k, algebraMap O K (algebraMap k O b) = algebraMap k K b := fun b =>
    (IsScalarTower.algebraMap_apply k O K b).symm
  have key := eq_coeff_ratioSeries_of_injective (N := N)
    (a := (D.plusElt N : Finset ι → O) T) (FaithfulSMul.algebraMap_injective O K)
    (algebraMap O k) (x := fun r => (D.point r : O))
    (α := fun r => algebraMap k O (if r ∈ T then D.q ^ 2 else D.q⁻¹ ^ 2) * (D.point r : O))
    (c := algebraMap k O (weightValue D.q T))
  simp only [map_mul, hk, hK] at key
  refine key ?_
  rw [← toField_apply (K := K), toField_plusElt D hq, plusSeries]
  have hw : weightValue D.param T = algebraMap k K (weightValue D.q T) := by
    simp [weightValue, param, map_prod, apply_ite (algebraMap k K)]
  have hz : zeroPoint D.node D.param T = fun r =>
      algebraMap k K (if r ∈ T then D.q ^ 2 else D.q⁻¹ ^ 2) * D.node r := by
    funext r
    simp [zeroPoint, param, apply_ite (algebraMap k K)]
  rw [hw, hz]
  rfl

/-- The specialised values of `ψ⁻`. -/
theorem algebraMap_minusElt (hq : D.q - D.q⁻¹ ≠ 0) (N : ℕ) (T : Finset ι) :
    algebraMap O k ((D.minusElt N : Finset ι → O) T) =
      PowerSeries.coeff N (minusSeries D.fibrePoint D.q T) := by
  have hk : ∀ b : k, algebraMap O k (algebraMap k O b) = b := fun b => by
    rw [← IsScalarTower.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hK : ∀ b : k, algebraMap O K (algebraMap k O b) = algebraMap k K b := fun b =>
    (IsScalarTower.algebraMap_apply k O K b).symm
  have hinvk : ∀ r, algebraMap O k (((D.point r)⁻¹ : Oˣ) : O) = (D.fibrePoint r)⁻¹ := fun r =>
    eq_inv_of_mul_eq_one_left (by rw [fibrePoint, ← map_mul, Units.inv_mul, map_one])
  have hinvK : ∀ r, algebraMap O K (((D.point r)⁻¹ : Oˣ) : O) = (D.node r)⁻¹ := fun r =>
    eq_inv_of_mul_eq_one_left (by rw [node, ← map_mul, Units.inv_mul, map_one])
  have key := eq_coeff_ratioSeries_of_injective (N := N)
    (a := (D.minusElt N : Finset ι → O) T) (FaithfulSMul.algebraMap_injective O K)
    (algebraMap O k) (x := fun r => (((D.point r)⁻¹ : Oˣ) : O))
    (α := fun r => algebraMap k O (if r ∈ T then D.q ^ 2 else D.q⁻¹ ^ 2)⁻¹ *
      (((D.point r)⁻¹ : Oˣ) : O))
    (c := algebraMap k O (weightValue D.q T)⁻¹)
  simp only [map_mul, hk, hK, hinvk, hinvK] at key
  have hzk : (fun r => (zeroPoint D.fibrePoint D.q T r)⁻¹) = fun r =>
      (if r ∈ T then D.q ^ 2 else D.q⁻¹ ^ 2)⁻¹ * (D.fibrePoint r)⁻¹ :=
    funext fun r => mul_inv _ _
  have hzK : (fun r => (zeroPoint D.node D.param T r)⁻¹) = fun r =>
      algebraMap k K (if r ∈ T then D.q ^ 2 else D.q⁻¹ ^ 2)⁻¹ * (D.node r)⁻¹ := funext fun r => by
    rw [zeroPoint, mul_inv, map_inv₀, apply_ite (algebraMap k K)]
    simp [param]
  have hw : weightValue D.param T = algebraMap k K (weightValue D.q T) := by
    simp [weightValue, param, map_prod, apply_ite (algebraMap k K)]
  rw [minusSeries, hzk]
  refine key ?_
  rw [← toField_apply (K := K), toField_minusElt D hq, minusSeries, hzK, hw,
    ← map_inv₀ (algebraMap k K)]

/-- The eigenvalues of the two Cartan series at a set. -/
noncomputable def fibreEigen (T : Finset ι) : ℕ ⊕ ℕ → k :=
  Sum.elim (fun N => PowerSeries.coeff N (plusSeries D.fibrePoint D.q T))
    fun N => PowerSeries.coeff N (minusSeries D.fibrePoint D.q T)

/-- **The spectrum of the special fibre.** The multiplicity of a joint generalised eigenvalue of
the Cartan series is the number of sets with that eigenvalue. -/
theorem finrank_iInf_maxGenEigenspace_fibreCartan [IsPrincipalIdealRing O] [IsAlgClosed k] [DecidableEq (ℕ ⊕ ℕ → k)] (hq : D.q - D.q⁻¹ ≠ 0) (γ : ℕ ⊕ ℕ → k) :
    finrank k (⨅ a, Module.End.maxGenEigenspace
      (D.fibreMul (Sum.elim D.plusElt D.minusElt a)) (γ a) :
        Submodule k (k ⊗[O] D.Lattice)) =
      (Finset.univ.filter fun S : Finset ι => D.fibreEigen S = γ).card := by
  have : IsDomain O := (FaithfulSMul.algebraMap_injective O K).isDomain (algebraMap O K)
  refine (finrank_iInf_maxGenEigenspace_fibre k
    (fun i j h => D.point_injective (congrArg (algebraMap O K) h))
    (Sum.elim D.plusElt D.minusElt) γ).trans ?_
  congr 1
  refine Finset.filter_congr fun S _ => iff_of_eq (congrArg (· = γ) (funext fun a => ?_))
  rcases a with N | N <;> simp [fibreEigen, algebraMap_plusElt, algebraMap_minusElt, hq]

omit [DecidableEq ι] [Nontrivial O] [Algebra k K] [IsScalarTower k O K]
  [CharZero K] [IsScalarTower k O k] [Algebra k O] in
/-- The special fibre has dimension `2 ^ n`. -/
theorem finrank_fibre [IsPrincipalIdealRing O] :
    finrank k (k ⊗[O] D.Lattice) = 2 ^ Fintype.card ι := by
  classical
  have : IsDomain O := (FaithfulSMul.algebraMap_injective O K).isDomain (algebraMap O K)
  have := subsetAlgebra_finite (c := D.point)
  have := subsetAlgebra_free (c := D.point)
  rw [Module.finrank_baseChange]
  exact finrank_subsetAlgebra fun i j h => D.point_injective (congrArg (algebraMap O K) h)

end Configuration

end QuantumAffine.RankOne
