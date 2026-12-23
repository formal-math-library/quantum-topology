import Canon.Lemmas.QuantumAffine.RankOne.Modules

/-!
# The monomials of the rank-one modules

For points `a r` the spectrum of the rank-one module at the points `a r q` consists of the
`2 ^ n` monomials of `∏ r, (Y (a r) + Y (a r q²)⁻¹)`, one for each subset.
-/

open Module

namespace QuantumAffine.RankOne

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- The exponent of the monomial with `Y (a r)` for `r` outside the subset and `Y (a r q²)⁻¹` for
`r` inside. -/
noncomputable def subsetExponent (q : kˣ) (a : ι → kˣ) (S : Finset ι) : Unit × kˣ →₀ ℤ :=
  ∑ r, if r ∈ S then -Finsupp.single ((), a r * q ^ 2) 1 else Finsupp.single ((), a r) 1

/-- The series at infinity of the rank-one spectrum are those at zero for inverse parameters. -/
theorem minusSeries_eq_plusSeries (x : ι → k) (q : k) (T : Finset ι) :
    minusSeries x q T = plusSeries (fun r => (x r)⁻¹) q⁻¹ T := by
  rw [minusSeries, plusSeries]
  congr 2
  · rw [weightValue, weightValue, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun r _ => apply_ite Inv.inv _ _ _
  · funext r
    simp [zeroPoint, mul_comm, apply_ite Inv.inv]

omit [Fintype ι] [DecidableEq ι] in
/-- The inverse of a linear series is the geometric series. -/
theorem coe_inv_linearUnit (b : kˣ) :
    (((linearUnit b)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) = geometricSeries (b : k) :=
  Units.inv_eq_of_mul_eq_one_right (by rw [coe_linearUnit, mul_comm, geometricSeries_mul])

/-- The series at zero of a subset monomial. -/
theorem monomialSeries_subsetExponent (q : kˣ) (a : ι → kˣ) (S : Finset ι) :
    (((monomialSeries (fun _ : Unit => q) () (subsetExponent q a S)).toMul :
      (PowerSeries k)ˣ) : PowerSeries k) =
        plusSeries (fun r => ((a r * q : kˣ) : k)) (q : k) S := by
  rw [subsetExponent, map_sum, toMul_sum, Units.coe_prod, plusSeries, weightValue, ratioSeries,
    map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h1 : ∀ b : kˣ, (monomialSeries (fun _ : Unit => q) () (Finsupp.single ((), b) 1)).toMul =
      variableSeries q b := fun b => by
    rw [monomialSeries_single, one_zsmul, if_pos rfl, toMul_ofMul]
  by_cases hr : r ∈ S
  · rw [zeroPoint, if_pos hr, if_pos hr, if_pos hr, map_neg, toMul_neg, h1, variableSeries,
      mul_inv, mul_inv, inv_inv, ← constUnit_inv, Units.val_mul, Units.val_mul, coe_constUnit,
      coe_inv_linearUnit, coe_linearUnit, Units.val_inv_eq_inv_val, mul_assoc]
    congr 1
    rw [mul_comm (geometricSeries _)]
    congr 2
    · congr 1
      push_cast
      ring_nf
    · push_cast
      have := q.ne_zero
      field_simp
  · rw [zeroPoint, if_neg hr, if_neg hr, if_neg hr, h1, variableSeries, Units.val_mul,
      Units.val_mul, coe_constUnit, coe_inv_linearUnit, coe_linearUnit, mul_assoc]
    congr 4
    push_cast
    have := q.ne_zero
    field_simp

/-- Inverting the points of a subset monomial. -/
theorem invertPoints_subsetExponent (q : kˣ) (a : ι → kˣ) (S : Finset ι) :
    invertPoints (subsetExponent q a S) = subsetExponent q⁻¹ (fun r => (a r)⁻¹) S := by
  rw [subsetExponent, subsetExponent, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [map_neg]
    simp [invertPoints, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, mul_comm,
      inv_pow]
  · simp [invertPoints, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]

/-- The eigenvalues of a subset monomial. -/
theorem monomialEigen_subsetExponent (q : kˣ) (a : ι → kˣ) (S : Finset ι) :
    monomialEigen slTwoSymmetriser q (subsetExponent q a S) =
      Sum.elim (fun x => PowerSeries.coeff x.2
          (plusSeries (fun r => ((a r * q : kˣ) : k)) (q : k) S))
        fun x => PowerSeries.coeff x.2
          (minusSeries (fun r => ((a r * q : kˣ) : k)) (q : k) S) := by
  funext x
  have hd : (fun i : Unit => q ^ slTwoSymmetriser i) = fun _ => q :=
    funext fun i => pow_one q
  have hd' : (fun i : Unit => (q ^ slTwoSymmetriser i)⁻¹) = fun _ => q⁻¹ :=
    funext fun i => congrArg Inv.inv (pow_one q)
  rcases x with ⟨⟨⟩, N⟩ | ⟨⟨⟩, N⟩
  · simp only [monomialEigen, Sum.elim_inl, hd, monomialSeries_subsetExponent]
  · simp only [monomialEigen, Sum.elim_inr, monomialSeriesInfty, AddMonoidHom.comp_apply, hd',
      invertPoints_subsetExponent, monomialSeries_subsetExponent, minusSeries_eq_plusSeries]
    congr 2
    · funext r
      rw [← mul_inv, Units.val_inv_eq_inv_val]
    · exact Units.val_inv_eq_inv_val q

/-- The zero mode of a subset monomial is `q` to the power of the number of points outside minus
the number of those inside. -/
theorem monomialEigen_subsetExponent_zero (q : kˣ) (a : ι → kˣ) (S : Finset ι) :
    monomialEigen slTwoSymmetriser q (subsetExponent q a S) (.inl ((), 0)) =
      (q : k) ^ ((Fintype.card ι : ℤ) - 2 * S.card) := by
  have hg : ∀ b : k, PowerSeries.constantCoeff (geometricSeries b) = 1 := fun b => by
    simp [geometricSeries]
  have hc : Fintype.card ι = Sᶜ.card + S.card := by
    rw [Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ _)]
  rw [monomialEigen_subsetExponent, Sum.elim_inl, plusSeries, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul, PowerSeries.constantCoeff_C, ratioSeries, map_prod,
    Finset.prod_eq_one (fun r _ => by simp [hg]), mul_one, weightValue,
    ← Finset.prod_compl_mul_prod S,
    Finset.prod_congr rfl (fun r hr => if_neg (Finset.mem_compl.1 hr)),
    Finset.prod_congr rfl (fun r hr => if_pos hr), Finset.prod_const, Finset.prod_const, inv_pow,
    hc, Nat.cast_add, show (Sᶜ.card : ℤ) + S.card - 2 * S.card = Sᶜ.card - S.card by ring,
    zpow_sub₀ q.ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv]

variable [CharZero k] {q : kˣ}

/-- The eigenspaces of the action on one node, indexed by the modes alone. -/
theorem lSpace_toLoopAction {V : Type*} [AddCommGroup V] [Module k V]
    {xp xm h : ℤ → End k V} {ψp ψm : ℕ → End k V} (H : SlTwoRelations (q : k) xp xm h ψp ψm)
    (hk : ψp 0 * ψm 0 = 1) (hq : (q : k) - (q : k)⁻¹ ≠ 0) (p : CartanIndex Unit → k) :
    (H.toLoopAction hk hq).lSpace p = ⨅ b : ℕ ⊕ ℕ, End.maxGenEigenspace (Sum.elim ψp ψm b)
      (p (Sum.map (Prod.mk ()) (Prod.mk ()) b)) := by
  simp only [LoopAction.lSpace, iInf_sum, iInf_prod, iInf_unique]
  rfl

/-- A rank-one module as a type-one module over the relations. -/
noncomputable def RankOneModule.toSlTwoModule {hq : (q : k) - (q : k)⁻¹ ≠ 0} {a : ι → kˣ}
    (M : RankOneModule (q : k) fun r => ((a r * q : kˣ) : k)) :
    SlTwoModule q hq (Finset ι → k) where
  raise := M.raise
  lower := M.lower
  imag := M.imag
  plus := M.plus
  minus := M.minus
  relations := M.relations
  plus_zero_mul_minus_zero :=
    (M.relations.plus_minus_comm 0 0).eq.trans M.relations.minus_zero_mul_plus_zero
  weight p hp := by
    rw [lSpace_toLoopAction, Ne, ← Submodule.finrank_eq_zero, M.finrank_eigenspace] at hp
    obtain ⟨S, hS⟩ := (Nat.card_ne_zero.1 hp).1.some
    have h0 := congrFun hS (.inl 0)
    refine ⟨(Fintype.card ι : ℤ) - 2 * S.card, ?_⟩
    rw [← monomialEigen_subsetExponent_zero q a S, monomialEigen_subsetExponent]
    simp only [Sum.elim_inl, Sum.map_inl] at h0 ⊢
    exact h0.symm

/-- The spectrum of a rank-one module. -/
theorem RankOneModule.finrank_lSpace {hq : (q : k) - (q : k)⁻¹ ≠ 0} {a : ι → kˣ}
    (M : RankOneModule (q : k) fun r => ((a r * q : kˣ) : k)) (p : CartanIndex Unit → k) :
    finrank k ((M.toSlTwoModule (hq := hq)).action.lSpace p) =
      Nat.card {S : Finset ι // monomialEigen slTwoSymmetriser q (subsetExponent q a S) = p} := by
  rw [SlTwoModule.action, lSpace_toLoopAction]
  refine (M.finrank_eigenspace _).trans ?_
  refine Nat.card_congr (Equiv.subtypeEquivRight fun S => ?_)
  rw [monomialEigen_subsetExponent]
  constructor
  · intro h
    funext x
    rcases x with ⟨⟨⟩, N⟩ | ⟨⟨⟩, N⟩
    exacts [congrFun h (.inl N), congrFun h (.inr N)]
  · intro h
    funext b
    rcases b with N | N
    exacts [congrFun h (.inl ((), N)), congrFun h (.inr ((), N))]

end QuantumAffine.RankOne
