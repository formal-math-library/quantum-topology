/-
The Weyl characters and the alternants of a Cartan datum of finite type in the group ring of the
weight lattice.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.RootSystem.Alcove
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Products of Weyl characters and alternants

For a Cartan datum `C`, the Weyl group acts on the group ring of the weight lattice.  The
alternants `A_μ` are skew and the Weyl characters `χ_x` are invariant under this action.  In
finite type the alternants of the strictly dominant weights are a basis of the skew elements,
and this expands every product `χ_x χ_y` in the Weyl characters of the dominant weights.

## Main results

* `CartanDatum.mapDomain_weylAlternant`, `CartanDatum.mapDomain_weylCharacter`: the alternants
  are skew and the Weyl characters are invariant under the Weyl group.
* `CartanDatum.coeff_weylCharacter_mul_weylAlternant`: the coefficient of `χ_x A_μ` at `ν` is
  `∑ w, sgn(w) χ_x(w ν - μ)`.
* `CartanDatum.IsFiniteType.coeff_weylAlternant_of_pos`: the alternant of a strictly dominant
  weight `ν` has coefficient `1` at `ν` and `0` at the other strictly dominant weights.
* `CartanDatum.IsFiniteType.eq_sum_coeff_smul_weylAlternant`: a skew element is the combination
  of the alternants of the strictly dominant weights with its coefficients at these weights.
* `CartanDatum.IsFiniteType.weylCharacter_mul_weylCharacter_eq_sum`: the formula of Racah for
  the product of two Weyl characters.
* `CartanDatum.IsFiniteType.eq_zero_of_sum_smul_weylCharacter_eq_zero`: the Weyl characters of
  the dominant weights are linearly independent.
-/

namespace QuantumGroup

namespace CartanDatum

section Action

variable {I : Type*} (C : CartanDatum I)

/-- When the Weyl group is finite, the alternant is the alternating sum over it. -/
theorem weylAlternant_eq_sum [Fintype C.weylGroup] (x : I → ℤ) :
    C.weylAlternant x = ∑ w : C.weylGroup,
      AddMonoidAlgebra.single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
        ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) :=
  finsum_eq_sum_of_fintype _

/-- The sign of an element of the Weyl group squares to `1`. -/
theorem det_mul_self (w : C.weylGroup) :
    ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- The alternants are skew under the action of the Weyl group on the group ring of the weight
lattice: an element `w` multiplies them by its sign. -/
theorem mapDomain_weylAlternant (w : C.weylGroup) (x : I → ℤ) :
    AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) (C.weylAlternant x) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) • C.weylAlternant x := by
  have h1 := AddEquiv.map_finsum
    (AddMonoidAlgebra.mapDomainAddEquiv ℤ (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).toEquiv)
    fun u : C.weylGroup => AddMonoidAlgebra.single ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
      ((LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ)
  have h2 := finsum_comp_equiv (Equiv.mulLeft w) (f := fun u : C.weylGroup =>
    ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) •
      AddMonoidAlgebra.single ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
        ((LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ))
  rw [weylAlternant, smul_finsum, ← h2]
  refine h1.trans (finsum_congr fun u => ?_)
  simp only [AddMonoidAlgebra.mapDomainAddEquiv_single, LinearEquiv.coe_toEquiv,
    Equiv.coe_mulLeft, Subgroup.coe_mul, LinearEquiv.mul_apply, map_mul, Units.val_mul,
    AddMonoidAlgebra.smul_single, smul_eq_mul]
  rw [← mul_assoc, det_mul_self, one_mul]

/-- The Weyl characters are invariant under the action of the Weyl group on the group ring of
the weight lattice. -/
theorem mapDomain_weylCharacter (w : C.weylGroup) (x : I → ℤ) :
    AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) (C.weylCharacter x) =
      C.weylCharacter x := by
  by_cases h : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)
  · obtain ⟨hρ, χ, hχ⟩ := h
    rw [C.weylCharacter_eq_of_weylAlternant_mul_eq hρ hχ]
    have h1 := congrArg (AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)))) hχ
    rw [AddMonoidAlgebra.mapDomain_mul, mapDomain_weylAlternant, mapDomain_weylAlternant,
      smul_mul_assoc] at h1
    exact mul_left_cancel₀ hρ ((smul_right_injective (AddMonoidAlgebra ℤ (I → ℤ))
      (Units.ne_zero (LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)))) h1).trans hχ.symm)
  · rw [weylCharacter, dif_neg h]
    exact AddMonoidAlgebra.mapDomain_zero _

end Action

section Character

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In finite type, an element of the Weyl group that moves a strictly dominant weight to a
strictly dominant weight is the identity, and the two weights are equal. -/
theorem IsFiniteType.eq_one_of_apply_pos (hC : C.IsFiniteType)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {ν ν' : I → ℤ} (hν : ∀ i, 0 < ν i)
    (hν' : ∀ i, 0 < ν' i) (h : w ν = ν') : w = 1 ∧ ν = ν' := by
  have H := hC.weylLowers
  obtain ⟨a, ha, h1⟩ := H ν (fun i => (hν i).le) w hw
  obtain ⟨b, hb, h2⟩ := H ν' (fun i => (hν' i).le) w⁻¹ (inv_mem hw)
  have h3 : w⁻¹ ν' = ν := by
    rw [← h, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]
  rw [h] at h1
  rw [h3] at h2
  have e : C.toWeight (a + b) = C.toWeight 0 := by
    rw [toWeight_add, toWeight_zero]
    linear_combination h1 + h2
  have hsum : a + b = 0 := hC.toWeight_injective e
  have ha0 : a = 0 := by
    funext i
    have h4 := ha i
    have h5 := hb i
    have h6 := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at h4 h5 h6 ⊢
    omega
  have hνν' : ν = ν' := by
    rw [h1, ha0, toWeight_zero, sub_zero]
  exact ⟨eq_one_of_apply_eq hC H hw hν (h.trans hνν'.symm), hνν'⟩

/-- In finite type, the alternant of a strictly dominant weight `ν` has coefficient `1` at `ν`
and `0` at every other strictly dominant weight. -/
theorem IsFiniteType.coeff_weylAlternant_of_pos (hC : C.IsFiniteType) {ν ν' : I → ℤ}
    (hν : ∀ i, 0 < ν i) (hν' : ∀ i, 0 < ν' i) [Decidable (ν = ν')] :
    (C.weylAlternant ν).coeff ν' = if ν = ν' then 1 else 0 := by
  classical
  split_ifs with h
  · subst h
    exact coeff_weylAlternant_self hC hC.weylLowers hν
  · have := hC.finite_weylGroup
    have : Fintype C.weylGroup := Fintype.ofFinite _
    rw [weylAlternant, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro hw
    exact h (hC.eq_one_of_apply_pos w.2 hν hν' hw).2

/-- In finite type, an element of the group ring of the weight lattice that is alternating
under the Weyl group and has coefficient `0` at every strictly dominant weight is `0`. -/
theorem IsFiniteType.eq_zero_of_alternating (hC : C.IsFiniteType)
    {E : AddMonoidAlgebra ℤ (I → ℤ)}
    (hskew : ∀ w : C.weylGroup, ∀ μ : I → ℤ, E.coeff ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) μ) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) * E.coeff μ)
    (h0 : ∀ ν : I → ℤ, (∀ i, 0 < ν i) → E.coeff ν = 0) : E = 0 := by
  apply AddMonoidAlgebra.coeff_injective
  ext μ
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  obtain ⟨u, hu, hdom⟩ := hC.exists_weylGroup_apply_nonneg μ
  have h1 := hskew ⟨u, hu⟩ μ
  have hz : E.coeff (u μ) = 0 := by
    by_cases hex : ∃ i, u μ i = 0
    · obtain ⟨i, hi⟩ := hex
      have h2 := hskew ⟨_, C.simpleReflectionEquiv_mem i⟩ (u μ)
      have h3 : C.simpleReflection i (u μ) = u μ := by
        rw [simpleReflection, hi, zero_smul, sub_zero]
      simp only [simpleReflectionEquiv_apply, det_simpleReflectionEquiv, h3] at h2
      simp only [Units.val_neg, Units.val_one] at h2
      omega
    · exact h0 _ fun i => lt_of_le_of_ne (hdom i) (Ne.symm (not_exists.mp hex i))
  simp only [hz] at h1
  rcases Int.units_eq_one_or (LinearEquiv.det u) with h | h
  · rw [h] at h1
    simpa using h1.symm
  · rw [h] at h1
    simpa using h1.symm

omit [Fintype I] in
/-- The coefficients of a Weyl character are invariant under the Weyl group. -/
theorem coeff_weylCharacter_apply (w : C.weylGroup) (x η : I → ℤ) :
    (C.weylCharacter x).coeff ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) η) = (C.weylCharacter x).coeff η := by
  have h := mapDomain_weylCharacter C w x
  have h2 : (AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)))
      (C.weylCharacter x)).coeff ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) η) = (C.weylCharacter x).coeff η :=
    Finsupp.mapDomain_apply (LinearEquiv.injective _) _ _
  rw [h] at h2
  exact h2

omit [Fintype I] in
/-- An element of the group ring of the weight lattice on which an element `w` of the Weyl
group acts by its sign has coefficients alternating under `w`. -/
theorem coeff_apply_of_mapDomain_eq (w : C.weylGroup) {E : AddMonoidAlgebra ℤ (I → ℤ)}
    (h : AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) E =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) • E) (μ : I → ℤ) :
    E.coeff ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) μ) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) * E.coeff μ := by
  have h2 : (AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) E).coeff
      ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) μ) = E.coeff μ :=
    Finsupp.mapDomain_apply (LinearEquiv.injective _) _ _
  rw [h, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  rw [← h2, ← mul_assoc, det_mul_self, one_mul]

omit [Fintype I] in
/-- The coefficients of the product of a Weyl character and an alternant, for a finite Weyl
group: the coefficient of `χ_x A_μ` at `ν` is `∑ w, sgn(w) χ_x(w ν - μ)`. -/
theorem coeff_weylCharacter_mul_weylAlternant [Fintype C.weylGroup] (x μ ν : I → ℤ) :
    (C.weylCharacter x * C.weylAlternant μ).coeff ν =
      ∑ w : C.weylGroup, ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
        (C.weylCharacter x).coeff ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) ν - μ) := by
  rw [weylAlternant_eq_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_mul_single_apply]
  rw [← Equiv.sum_comp (Equiv.inv C.weylGroup)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (ν + -((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) μ) =
      (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) ν - μ := by
    rw [map_add, map_neg, ← LinearEquiv.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel,
      Subgroup.coe_one, LinearEquiv.coe_one, id_eq, sub_eq_add_neg]
  have h2 : ((LinearEquiv.det ((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) := by
    rw [Subgroup.coe_inv, map_inv, Int.units_inv_eq_self]
  rw [Equiv.inv_apply, h2, ← h1, coeff_weylCharacter_apply, mul_comm]

omit [Fintype I] in
/-- The product of a Weyl character and an alternant is alternating under the Weyl group. -/
theorem mapDomain_weylCharacter_mul_weylAlternant (w : C.weylGroup) (x μ : I → ℤ) :
    AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)))
        (C.weylCharacter x * C.weylAlternant μ) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) •
        (C.weylCharacter x * C.weylAlternant μ) := by
  rw [AddMonoidAlgebra.mapDomain_mul, mapDomain_weylCharacter, mapDomain_weylAlternant,
    mul_smul_comm]

/-- In finite type, an element of the group ring of the weight lattice that is alternating
under the Weyl group is the combination of the alternants of the strictly dominant weights with
its coefficients at these weights. -/
theorem IsFiniteType.eq_sum_coeff_smul_weylAlternant (hC : C.IsFiniteType)
    {E : AddMonoidAlgebra ℤ (I → ℤ)}
    (hskew : ∀ w : C.weylGroup, ∀ μ : I → ℤ, E.coeff ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) μ) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) * E.coeff μ)
    (T : Finset (I → ℤ)) (hT : ∀ ν ∈ T, ∀ i, 0 < ν i)
    (hE : ∀ ν : I → ℤ, (∀ i, 0 < ν i) → ν ∉ T → E.coeff ν = 0) :
    E = ∑ ν ∈ T, E.coeff ν • C.weylAlternant ν := by
  classical
  rw [← sub_eq_zero]
  refine hC.eq_zero_of_alternating ?_ ?_
  · intro w μ
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hskew, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [coeff_apply_of_mapDomain_eq w (mapDomain_weylAlternant C w ν)]
    ring
  · intro ν' hν'
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    have h : ∀ ν ∈ T, E.coeff ν * (C.weylAlternant ν).coeff ν' =
        if ν = ν' then E.coeff ν' else 0 := by
      intro ν hν
      rw [hC.coeff_weylAlternant_of_pos (hT ν hν) hν']
      split_ifs with h
      · rw [h, mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
    split_ifs with h
    · exact sub_self _
    · rw [sub_zero]
      exact hE ν' hν' h

/-- **The formula of Racah for the product of two Weyl characters.** In finite type, the
product `χ_x χ_y` is the combination `∑ z, N_z χ_z` of the Weyl characters of dominant weights,
where `N_z = ∑ w, sgn(w) χ_x(w · z - y)` is the alternating sum over the Weyl group of
coefficients of `χ_x`; the sum runs over a finite set `S` of dominant weights outside which
`N_z = 0`. -/
theorem IsFiniteType.weylCharacter_mul_weylCharacter_eq_sum (hC : C.IsFiniteType)
    (x y : I → ℤ) (S : Finset (I → ℤ)) (hS : ∀ z ∈ S, C.IsDominant z)
    (hsupp : ∀ z : I → ℤ, C.IsDominant z → z ∉ S →
      ∑ᶠ w : C.weylGroup, ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
        (C.weylCharacter x).coeff (C.dotAction (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) z - y) = 0) :
    C.weylCharacter x * C.weylCharacter y =
      ∑ z ∈ S, (∑ᶠ w : C.weylGroup, ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
        (C.weylCharacter x).coeff (C.dotAction (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) z - y)) •
          C.weylCharacter z := by
  classical
  have := hC.finite_weylGroup
  have : Fintype C.weylGroup := Fintype.ofFinite _
  have hcoef : ∀ z : I → ℤ,
      (C.weylCharacter x * C.weylAlternant (y + C.rho)).coeff (z + C.rho) =
        ∑ᶠ w : C.weylGroup, ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
          (C.weylCharacter x).coeff (C.dotAction (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) z - y) := by
    intro z
    rw [coeff_weylCharacter_mul_weylAlternant, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dotAction]
    congr 2
    abel
  have hexp := hC.eq_sum_coeff_smul_weylAlternant
    (E := C.weylCharacter x * C.weylAlternant (y + C.rho))
    (fun w μ => coeff_apply_of_mapDomain_eq w (mapDomain_weylCharacter_mul_weylAlternant w x _) μ)
    (S.image (· + C.rho)) ?_ ?_
  · rw [Finset.sum_image fun a _ b _ h => add_right_cancel h] at hexp
    simp only [hcoef] at hexp
    apply mul_left_cancel₀ hC.weylAlternant_rho_ne_zero
    rw [Finset.mul_sum]
    calc C.weylAlternant C.rho * (C.weylCharacter x * C.weylCharacter y)
        = C.weylCharacter x * (C.weylAlternant C.rho * C.weylCharacter y) := by ring
      _ = C.weylCharacter x * C.weylAlternant (y + C.rho) := by
        rw [hC.weylAlternant_rho_mul_weylCharacter]
      _ = _ := hexp
      _ = _ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_smul_comm, hC.weylAlternant_rho_mul_weylCharacter]
  · intro ν hν i
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hν
    have := hS z hz i
    simp only [Pi.add_apply, rho]
    omega
  · intro ν hν hνS
    have hd : C.IsDominant (ν - C.rho) := fun i => by
      have := hν i
      simp only [Pi.sub_apply, rho]
      omega
    have hz : ν - C.rho ∉ S := fun h =>
      hνS (Finset.mem_image.mpr ⟨ν - C.rho, h, sub_add_cancel _ _⟩)
    have h := hcoef (ν - C.rho)
    rw [sub_add_cancel] at h
    rw [h]
    exact hsupp _ hd hz

/-- In finite type, the Weyl characters of the dominant weights are linearly independent. -/
theorem IsFiniteType.eq_zero_of_sum_smul_weylCharacter_eq_zero (hC : C.IsFiniteType)
    (S : Finset (I → ℤ)) (hS : ∀ z ∈ S, C.IsDominant z) (c : (I → ℤ) → ℤ)
    (h : ∑ z ∈ S, c z • C.weylCharacter z = 0) {z₀ : I → ℤ} (hz₀ : z₀ ∈ S) : c z₀ = 0 := by
  classical
  have hpos : ∀ z ∈ S, ∀ i, 0 < (z + C.rho) i := fun z hz i => by
    have := hS z hz i
    simp only [Pi.add_apply, rho]
    omega
  have h1 : ∑ z ∈ S, c z • C.weylAlternant (z + C.rho) = 0 := by
    have h2 := congrArg (fun a => C.weylAlternant C.rho * a) h
    simp only [Finset.mul_sum, mul_smul_comm, hC.weylAlternant_rho_mul_weylCharacter,
      mul_zero] at h2
    exact h2
  have h3 := congrArg (fun a : AddMonoidAlgebra ℤ (I → ℤ) => a.coeff (z₀ + C.rho)) h1
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h3
  have h4 : ∀ z ∈ S, c z * (C.weylAlternant (z + C.rho)).coeff (z₀ + C.rho) =
      if z = z₀ then c z₀ else 0 := by
    intro z hz
    rw [hC.coeff_weylAlternant_of_pos (hpos z hz) (hpos z₀ hz₀)]
    by_cases hzz : z = z₀
    · rw [if_pos (by rw [hzz]), if_pos hzz, hzz, mul_one]
    · rw [if_neg fun h => hzz (add_right_cancel h), if_neg hzz, mul_zero]
  rw [Finset.sum_congr rfl h4, Finset.sum_ite_eq', if_pos hz₀] at h3
  exact h3

end Character

end CartanDatum

end QuantumGroup
