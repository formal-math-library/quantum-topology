import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeDescent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeLegs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps

/-!
# The adjoint action of `U_ℏ`

The adjoint action `a ▷ x = ∑ a₍₁₎ x S (a₍₂₎)` of `U_ℏ` of standard data on itself, by
`k⟦ℏ⟧`-linear maps.

## Main definitions

* `Canon.FormalQuantumGroup.IsStandardData.antipode`: the antipode of standard data.
* `Canon.FormalQuantumGroup.IsStandardData.adjoint`: the adjoint action.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.adjoint_H`, `adjoint_E`, `adjoint_F`: the generators.
* `Canon.FormalQuantumGroup.IsStandardData.adjoint_kSeries`: the group-likes act by conjugation.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (d : I → kˣ)

/-- `convolveRight` commutes with multiplication by scalar series in the argument. -/
theorem convolveRight_scalarSeries_mul (v : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (r : PowerSeries k) (z : PowerSeries (Free I k)) :
    convolveRight d v (scalarSeries r * z) = scalarSeries r * convolveRight d v z := by
  have e : ∀ z, convolveRight d (scalarSeries r) z = scalarSeries r * z := fun z ↦ by
    have h := convolveRight_legs d (scalarSeries r) 1 z
    rwa [map_one, mul_one, map_one, unop_one, mul_one, legSeries, mapAlgHom_scalarSeries] at h
  rw [← e z, ← Module.End.mul_apply, ← map_mul, ← (scalarSeries_commute r v).eq, map_mul,
    Module.End.mul_apply, e]

/-- `convolveRight` commutes with `ℏ`. -/
theorem convolveRight_X_mul (v : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (z : PowerSeries (Free I k)) :
    convolveRight d (PowerSeries.X * v) z = PowerSeries.X * convolveRight d v z := by
  have hX : ∀ (A : Type _) [Ring A] [Algebra k A],
      (PowerSeries.X : PowerSeries A) = scalarSeries (PowerSeries.X : PowerSeries k) :=
    fun A _ _ ↦ by simp [scalarSeries]
  have e : ∀ z, convolveRight d (scalarSeries (PowerSeries.X : PowerSeries k)) z =
      scalarSeries (PowerSeries.X : PowerSeries k) * z := fun z ↦ by
    have h := convolveRight_legs d (scalarSeries (PowerSeries.X : PowerSeries k)) 1 z
    rwa [map_one, mul_one, map_one, unop_one, mul_one, legSeries, mapAlgHom_scalarSeries] at h
  rw [map_mul, Module.End.mul_apply, hX (⨂[k] _ : Fin 2, Free I k), e, ← hX]

section Ideals

variable {a : I → I → ℤ} {d}

/-- `convolveRight` keeps the relations with a power of `ℏ` in its argument. -/
theorem convolveRight_mem_span {N : ℕ} (v : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    {z : PowerSeries (Free I k)}
    (hz : z ∈ TwoSidedIdeal.span ({r | Rel d a r} ∪ {PowerSeries.X ^ N})) :
    convolveRight d v z ∈ TwoSidedIdeal.span ({r | Rel d a r} ∪ {PowerSeries.X ^ N}) :=
  HAdic.apply_mem_of_apply_C_mem (convolveRight d).toLinearMap (convolveRight_X_mul d)
    (TwoSidedIdeal.subset_span (Or.inr rfl))
    (fun b w hw ↦ by
      change convolveRight d (PowerSeries.C b) w ∈ _
      induction b using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        rw [← smul_constant, map_smul, LinearMap.smul_apply]
        refine HAdic.smul_mem_ideal _ r ?_
        rw [C_tprod_two, convolveRight_legs]
        exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hw)
      | add x y hx hy =>
        rw [map_add, map_add, LinearMap.add_apply]
        exact TwoSidedIdeal.add_mem _ hx hy) v z hz

variable (hsym : ∀ i j, (d i : k) * (a i j : k) = (d j : k) * (a j i : k))
  (hoff : ∀ i j, i ≠ j → a i j ≤ 0)

include hsym hoff in
/-- `convolveRight` takes the relations of the square to operators into the relations. -/
theorem convolveRight_mem {u : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hu : u ∈ relationIdeal d a 2) (z : PowerSeries (Free I k)) :
    convolveRight d u z ∈ definingIdeal a d := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  set T := TwoSidedIdeal.span ({r | Rel d a r} ∪ {PowerSeries.X ^ N})
  let J : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin 2, Free I k)) :=
    .mk' {v | ∀ z, convolveRight d v z ∈ T}
      (fun z ↦ by simp [T.zero_mem]) (fun hx hy z ↦ by simpa using T.add_mem (hx z) (hy z))
      (fun hx z ↦ by simpa using T.neg_mem (hx z))
      (fun hy z ↦ by rw [map_mul, Module.End.mul_apply]; exact convolveRight_mem_span _ (hy z))
      (fun hx z ↦ by rw [map_mul, Module.End.mul_apply]; exact hx _)
  have hJ : TwoSidedIdeal.span
      ({x | ∃ (i : Fin 2) (r : _), Rel d a r ∧ legSeries (k := k) i r = x} ∪
        {PowerSeries.X ^ N}) ≤ J := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ (⟨i, r, hr, rfl⟩ | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk'] <;> intro z
    · fin_cases i
      · have e := convolveRight_legs d r 1 z
        rw [map_one, mul_one, map_one, unop_one, mul_one] at e
        exact e.symm ▸ T.mul_mem_right _ _ (TwoSidedIdeal.subset_span (Or.inl hr))
      · have e := convolveRight_legs d 1 r z
        rw [map_one, one_mul, one_mul] at e
        exact e.symm ▸ T.mul_mem_left _ _ ((TwoSidedIdeal.mem_iInf _).1
          (antipodeSeries_mem hsym hoff (HAdic.subset_closedSpan _ hr)) N)
    · have hpow : ∀ M : ℕ, convolveRight d (PowerSeries.X ^ M) z = PowerSeries.X ^ M * z := by
        intro M
        induction M with
        | zero => simp
        | succ M ih => rw [pow_succ', convolveRight_X_mul, ih, ← mul_assoc, ← pow_succ']
      rw [hpow]
      exact T.mul_mem_right _ _ (TwoSidedIdeal.subset_span (Or.inr rfl))
  have h := hJ ((TwoSidedIdeal.mem_iInf _).1 hu N)
  rw [TwoSidedIdeal.mem_mk'] at h
  exact h z

end Ideals

section Standard

variable {D : CartanDatum I} {d} {w : List I}
  (h : IsStandardData D d w)

/-- The antipode of `U_ℏ` of standard data, as a homomorphism into the opposite algebra. -/
def IsStandardData.antipode :
    FormalQuantumGroup D.a d →ₐ[PowerSeries k] (FormalQuantumGroup D.a d)ᵐᵒᵖ :=
  antipodeHom h.symmetric fun _ _ hij ↦ D.a_nonpos hij

/-- The operator of a series in the symbols on `U_ℏ`. -/
def adjointOperator (D : CartanDatum I) (u : PowerSeries (Free I k)) :
    Module.End (PowerSeries k) (FormalQuantumGroup D.a d) where
  toFun := Quotient.lift
    (fun z ↦ mk D.a d (convolveRight d (HAdic.extend (comul d) u) z))
    fun x y hxy ↦ mk_eq_mk_iff.2 (by
      rw [← map_sub]
      exact (TwoSidedIdeal.mem_iInf _).2 fun N ↦ convolveRight_mem_span _
        ((TwoSidedIdeal.mem_iInf _).1 ((TwoSidedIdeal.rel_iff _ _ _).1 hxy) N))
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    change FormalQuantumGroup.mk D.a d (convolveRight d _ (x + y)) =
      FormalQuantumGroup.mk D.a d (convolveRight d _ x) + FormalQuantumGroup.mk D.a d
        (convolveRight d _ y)
    rw [map_add, map_add]
  map_smul' := by
    rintro r ⟨x⟩
    change FormalQuantumGroup.mk D.a d (convolveRight d _ (scalarSeries r * x)) =
      FormalQuantumGroup.mk D.a d (scalarSeries r) * FormalQuantumGroup.mk D.a d
        (convolveRight d _ x)
    rw [convolveRight_scalarSeries_mul, map_mul]

/-- The adjoint action `a ▷ x = ∑ a₍₁₎ x S (a₍₂₎)` of `U_ℏ` of standard data on itself. -/
def IsStandardData.adjoint :
    FormalQuantumGroup D.a d →ₐ[PowerSeries k]
      Module.End (PowerSeries k) (FormalQuantumGroup D.a d) where
  toFun := Quotient.lift (adjointOperator D) fun u v huv ↦ LinearMap.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
    change FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) u) z) =
      FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) v) z)
    rw [mk_eq_mk_iff, ← LinearMap.sub_apply, ← map_sub, ← map_sub]
    exact convolveRight_mem h.symmetric (fun _ _ hij ↦ D.a_nonpos hij)
      (extend_comul_mem h.symmetric D.a_self (fun _ _ hij ↦ D.a_nonpos hij)
        ((TwoSidedIdeal.rel_iff _ _ _).1 huv)) z
  map_one' := LinearMap.ext <| by
    rintro ⟨z⟩
    change FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) 1) z) =
      FormalQuantumGroup.mk D.a d z
    rw [map_one, map_one, Module.End.one_apply]
  map_mul' := by
    rintro ⟨u⟩ ⟨v⟩
    refine LinearMap.ext ?_
    rintro ⟨z⟩
    change FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) (u * v)) z) =
      FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) u)
        (convolveRight d (HAdic.extend (comul d) v) z))
    rw [map_mul, map_mul, Module.End.mul_apply]
  map_zero' := LinearMap.ext <| by
    rintro ⟨z⟩
    change FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) 0) z) = 0
    rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
  map_add' := by
    rintro ⟨u⟩ ⟨v⟩
    refine LinearMap.ext ?_
    rintro ⟨z⟩
    change FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) (u + v)) z) =
      FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) u) z) +
        FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) v) z)
    rw [map_add, map_add, LinearMap.add_apply, map_add]
  commutes' r := LinearMap.ext <| by
    rintro ⟨z⟩
    change FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d)
      (scalarSeries r)) z) =
      r • FormalQuantumGroup.mk D.a d z
    have e := convolveRight_legs d (scalarSeries r) 1 z
    rw [map_one, mul_one, map_one, unop_one, mul_one, legSeries, mapAlgHom_scalarSeries] at e
    rw [HAdic.extend_scalarSeries, e, map_mul]
    rfl

/-- The adjoint action on classes. -/
theorem IsStandardData.adjoint_mk (u z : PowerSeries (Free I k)) :
    h.adjoint (FormalQuantumGroup.mk D.a d u) (FormalQuantumGroup.mk D.a d z) =
      FormalQuantumGroup.mk D.a d (convolveRight d (HAdic.extend (comul d) u) z) :=
  rfl

/-- The antipode on classes. -/
theorem IsStandardData.unop_antipode_mk (u : PowerSeries (Free I k)) :
    (h.antipode (FormalQuantumGroup.mk D.a d u)).unop = FormalQuantumGroup.mk D.a d
      (antipodeSeries d u).unop :=
  rfl

variable (i : I) (x : FormalQuantumGroup D.a d)

/-- `H_i ▷ x = H_i x - x H_i`. -/
theorem IsStandardData.adjoint_H : h.adjoint (H D.a d i) x = H D.a d i * x - x * H D.a d i := by
  obtain ⟨z, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
  change h.adjoint (H D.a d i) (FormalQuantumGroup.mk D.a d z) = H D.a d i *
    FormalQuantumGroup.mk D.a d z - FormalQuantumGroup.mk D.a d z * H D.a d i
  rw [H, adjoint_mk, HAdic.extend_apply_C,
    show comul d (freeH i) = legSeries 0 (PowerSeries.C (freeH i)) * legSeries 1 1 +
      legSeries 0 1 * legSeries 1 (PowerSeries.C (freeH i)) by simp [comul, freeH],
    map_add (convolveRight d), LinearMap.add_apply, convolveRight_legs, convolveRight_legs,
      antipodeSeries_H,
    map_one, unop_one]
  simp [sub_eq_add_neg]

/-- `E_i ▷ x = E_i x + K_i x S (E_i)`. -/
theorem IsStandardData.adjoint_E : h.adjoint (E D.a d i) x = E D.a d i * x +
    FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) * x * (h.antipode (E D.a d i)).unop := by
  obtain ⟨z, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
  change h.adjoint (E D.a d i) (FormalQuantumGroup.mk D.a d z) = E D.a d i *
    FormalQuantumGroup.mk D.a d z +
    FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) * FormalQuantumGroup.mk D.a d z *
      (h.antipode (E D.a d i)).unop
  rw [E, adjoint_mk, HAdic.extend_apply_C, unop_antipode_mk,
    show comul d (freeE i) = legSeries 0 (PowerSeries.C (freeE i)) * legSeries 1 1 +
      legSeries 0 (kSeries d i (freeH i)) * legSeries 1 (PowerSeries.C (freeE i)) by
        simp [comul, freeE],
    map_add (convolveRight d), LinearMap.add_apply, convolveRight_legs, convolveRight_legs, map_one,
      unop_one,
    mul_one, map_add, map_mul, map_mul, map_mul]

/-- `F_i ▷ x = F_i x K_i + x S (F_i)`. -/
theorem IsStandardData.adjoint_F : h.adjoint (F D.a d i) x = F D.a d i * x *
    FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) +
    x * (h.antipode (F D.a d i)).unop := by
  obtain ⟨z, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
  change h.adjoint (F D.a d i) (FormalQuantumGroup.mk D.a d z) =
    F D.a d i * FormalQuantumGroup.mk D.a d z * FormalQuantumGroup.mk D.a d
      (kSeries d i (freeH i)) +
      FormalQuantumGroup.mk D.a d z * (h.antipode (F D.a d i)).unop
  rw [F, adjoint_mk, HAdic.extend_apply_C, unop_antipode_mk,
    show comul d (freeF i) =
      legSeries 0 (PowerSeries.C (freeF i)) * legSeries 1 (kSeries d i (-freeH i)) +
        legSeries 0 1 * legSeries 1 (PowerSeries.C (freeF i)) by simp [comul, freeF],
    map_add (convolveRight d), LinearMap.add_apply, convolveRight_legs, convolveRight_legs,
    (antipodeSeries_kSeries d i).2, one_mul, map_add, map_mul, map_mul, map_mul]

/-- The group-like series of a multiple of `H_i` is one. -/
theorem extend_comul_expSeries_H (c : k) :
    HAdic.extend (comul d) (expSeries (k := k) (c • freeH i)) =
      legSeries 0 (expSeries (k := k) (c • freeH i)) *
        legSeries 1 (expSeries (k := k) (c • freeH i)) := by
  have e : comul d (c • freeH i) = PowerSeries.C
      (inLeg (0 : Fin 2) (c • freeH i) + inLeg (1 : Fin 2) (c • freeH i)) := by
    rw [map_smul, show comul d (freeH i) = legSeries 0 (PowerSeries.C (freeH i)) +
        legSeries 1 (PowerSeries.C (freeH i)) by simp [comul, freeH],
      legSeries_C_apply, legSeries_C_apply, ← map_add, smul_constant, smul_add,
      map_smul, map_smul]
  rw [extend_expSeries_of_apply _ e, expSeries_add_of_commute (commute_inLeg _ _), legSeries,
    legSeries, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply]

/-- `K_i ▷ x = K_i x K_i⁻¹` and `K_i⁻¹ ▷ x = K_i⁻¹ x K_i`. -/
theorem IsStandardData.adjoint_kSeries :
    h.adjoint (FormalQuantumGroup.mk D.a d (kSeries d i (freeH i))) x =
        FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) * x * FormalQuantumGroup.mk D.a d
          (kSeries d i (-freeH i)) ∧
      h.adjoint (FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i))) x =
        FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i)) * x * FormalQuantumGroup.mk D.a d
          (kSeries d i (freeH i)) := by
  obtain ⟨z, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
  change h.adjoint _ (FormalQuantumGroup.mk D.a d z) = _ * FormalQuantumGroup.mk D.a d z * _ ∧
    h.adjoint _ (FormalQuantumGroup.mk D.a d z) = _ * FormalQuantumGroup.mk D.a d z * _
  have hk : ∀ y : Free I k, kSeries d i y = expSeries (k := k) (half d i • y) := fun _ ↦ rfl
  constructor
  · rw [adjoint_mk, hk (freeH i), extend_comul_expSeries_H, convolveRight_legs, ← hk,
      (antipodeSeries_kSeries d i).1, map_mul, map_mul]
  · rw [adjoint_mk, hk (-freeH i), smul_neg, ← neg_smul, extend_comul_expSeries_H,
      convolveRight_legs, neg_smul, ← smul_neg, ← hk, (antipodeSeries_kSeries d i).2, map_mul,
      map_mul]

/-- `S (E_i) ▷ x = (S (E_i) x - x S (E_i)) K_i`. -/
theorem IsStandardData.adjoint_antipode_E : h.adjoint (h.antipode (E D.a d i)).unop x =
    ((h.antipode (E D.a d i)).unop * x - x * (h.antipode (E D.a d i)).unop) *
      FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) := by
  have hKK : FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i)) * FormalQuantumGroup.mk D.a d
    (kSeries d i (freeH i)) = 1 := by
    rw [← map_mul, kSeries, kSeries, smul_neg, expSeries_neg_mul, map_one]
  set s := (h.antipode (E D.a d i)).unop with hs
  have hsE : s = -(FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i)) * E D.a d i) :=
    antipodeHom_E _ _ i
  conv_lhs => rw [hsE, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply, h.adjoint_E,
    ← hs, (h.adjoint_kSeries i _).2]
  rw [hsE]
  simp only [mul_add, add_mul, sub_mul, neg_mul, mul_neg, ← mul_assoc, hKK, one_mul]
  abel

/-- `S (F_i) ▷ x = S (F_i) x - K_i x K_i⁻¹ S (F_i)`. -/
theorem IsStandardData.adjoint_antipode_F : h.adjoint (h.antipode (F D.a d i)).unop x =
    (h.antipode (F D.a d i)).unop * x -
      FormalQuantumGroup.mk D.a d (kSeries d i (freeH i)) * x * FormalQuantumGroup.mk D.a d
        (kSeries d i (-freeH i)) *
        (h.antipode (F D.a d i)).unop := by
  have hKK : FormalQuantumGroup.mk D.a d (kSeries d i (-freeH i)) * FormalQuantumGroup.mk D.a d
    (kSeries d i (freeH i)) = 1 := by
    rw [← map_mul, kSeries, kSeries, smul_neg, expSeries_neg_mul, map_one]
  set s := (h.antipode (F D.a d i)).unop with hs
  have hsF : s = -(F D.a d i * FormalQuantumGroup.mk D.a d (kSeries d i (freeH i))) :=
    antipodeHom_F _ _ i
  conv_lhs => rw [hsF, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply, h.adjoint_F,
    ← hs, (h.adjoint_kSeries i _).1]
  rw [hsF]
  simp only [mul_assoc, hKK, mul_one, neg_mul, mul_neg, neg_add_rev, neg_neg, sub_neg_eq_add]
  abel

end Standard

end Canon.FormalQuantumGroup

end
