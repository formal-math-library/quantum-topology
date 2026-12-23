/-
The functions and loop elements of a representation under an algebra map.
-/
import Canon.Lemmas.QuantumGroup.GTL.Expansion
import Canon.Lemmas.QuantumGroup.GTL.Generation

/-!
# Naturality of the loop elements in the algebra

An algebra map `Φ` sends the Cartan subalgebra, the regularised products, the monodromy, the loop
currents and the coefficients of the expansions of a representation `ρ` to those of `Φ ∘ ρ`.

## Main results

* `QuantumGroup.GTL.IsPoleBound.map_loopX`
* `QuantumGroup.GTL.IsPoleBound.map_loopPsi`
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ}
  {K : ℕ}

/-- The Cartan subalgebra maps into that of the composite. -/
def cartanMap (ρ : Yangian C ħ →ₐ[ℂ] A) (Φ : A →ₐ[ℂ] B) : cartan ρ →ₐ[ℂ] cartan (Φ.comp ρ) :=
  (Φ.comp (cartan ρ).val).codRestrict _ fun x => by
    have h : (cartan ρ).map Φ = cartan (Φ.comp ρ) := by
      rw [cartan, cartan, AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    exact h ▸ Subalgebra.mem_map.2 ⟨x, x.2, rfl⟩

/-- Its value in the algebra. -/
@[simp]
theorem coe_cartanMap (Φ : A →ₐ[ℂ] B) (x : cartan ρ) : (cartanMap ρ Φ x : B) = Φ x :=
  rfl

variable (Φ : A →ₐ[ℂ] B)

/-- The parts of the currents. -/
theorem map_xPart (s : Bool) (i : I) (p : ℂ) (l : ℕ) :
    Φ (xPart ρ P K s i p l) = xPart (Φ.comp ρ) P K s i p l :=
  map_part Φ.toLinearMap p l

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
/-- The parts of the series of `ξ_i(u)`. -/
theorem cartanMap_part (i : I) (p : ℂ) (l : ℕ) :
    cartanMap ρ Φ (part (xiElt ρ i) (P i) K p l) = part (xiElt (Φ.comp ρ) i) (P i) K p l :=
  map_part (cartanMap ρ Φ).toLinearMap p l

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
/-- The residue at infinity. -/
theorem cartanMap_xiResidue (i : I) : cartanMap ρ Φ (xiResidue ρ i) = xiResidue (Φ.comp ρ) i := by
  rw [xiResidue, map_smul]
  rfl

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
/-- The function `ξ_i(u)`. -/
theorem cartanMap_xiCartan (i : I) (u : ℂ) :
    cartanMap ρ Φ (xiCartan ρ P K i u) = xiCartan (Φ.comp ρ) P K i u := by
  simp only [xiCartan, map_add, map_one, map_smul, map_sum, cartanMap_part]

omit [FiniteDimensional ℂ B] in
/-- **The regularised products.** -/
theorem IsPoleBound.cartanMap_gCartan (h : IsPoleBound ρ P K) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (i : I) {u : ℂ} (hu : u ∈ regSet η (P i)) :
    cartanMap ρ Φ (gCartan ρ P K η i u) = gCartan (Φ.comp ρ) P K η i u := by
  set φ := cartanMap ρ Φ
  set L : cartan ρ →L[ℂ] cartan (Φ.comp ρ) := LinearMap.toContinuousLinearMap φ.toLinearMap
  refine (Tendsto.limUnder_eq ?_).symm
  refine ((L.continuous.tendsto _).comp
    ((h.isRegular_xiCartan i).tendsto_regProd hη hu)).congr fun N => ?_
  let := NormedAlgebra.restrictScalars ℚ ℂ (cartan ρ)
  let := NormedAlgebra.restrictScalars ℚ ℂ (cartan (Φ.comp ρ))
  change φ (regPartial η _ _ N u) = _
  simp only [regPartial, map_mul, map_prod, NormedSpace.map_exp φ L.continuous, map_smul]
  rw [show φ (xiResidue ρ i) = xiResidue (Φ.comp ρ) i from cartanMap_xiResidue Φ i]
  simp only [φ, cartanMap_xiCartan]

omit [FiniteDimensional ℂ B] in
/-- **The monodromy.** -/
theorem IsPoleBound.cartanMap_sCartan (h : IsPoleBound ρ P K) (i : I) {u : ℂ}
    (hu : u ∈ perSet (P i)) :
    cartanMap ρ Φ (sCartan ρ P K i u) = sCartan (Φ.comp ρ) P K i u := by
  rw [sCartan, sCartan, ← (h.isRegular_xiCartan i).monodromy_map (cartanMap ρ Φ) hu]
  congr 1
  exact funext fun z => cartanMap_xiCartan Φ i z

omit [FiniteDimensional ℂ B] in
/-- **The loop currents.** -/
theorem IsPoleBound.map_loopX (h : IsPoleBound ρ P K) (c : Bool → I → ℂ) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) (ε : Bool) (k : ℤ) :
    Φ (loopX ρ P K c ε i k) = loopX (Φ.comp ρ) P K c ε i k := by
  simp only [loopX, applyFun, map_smul, map_sum, map_mul, map_xPart]
  refine congrArg _ (sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_)
  congr 1
  set L : A →L[ℂ] B := LinearMap.toContinuousLinearMap Φ.toLinearMap
  have hη := sgn_eq_one_or ε
  have ha : AnalyticAt ℂ (fun u => (current ρ P K ε i k u : A)) p :=
    analyticAt_incl (((analyticAt_cycExp _).comp_of_eq (f := fun u => (k : ℂ) * u) (by fun_prop)
      rfl).fun_smul ((h.isRegular_xiCartan i).analyticAt_regProd hη (mem_regSet_of_mem hP hη hp)))
  refine (jet_clm L ha l).symm.trans (jet_congr ?_ l)
  filter_upwards [(isOpen_regSet hη (P i)).mem_nhds (mem_regSet_of_mem hP hη hp)] with u hu
  simp only [current, ← h.cartanMap_gCartan Φ hη i hu, L, SetLike.val_smul,
    LinearMap.coe_toContinuousLinearMap', AlgHom.toLinearMap_apply, map_smul, coe_cartanMap]

omit [FiniteDimensional ℂ B] in
/-- **The coefficients of the expansions of the monodromy.** -/
theorem IsPoleBound.map_loopPsi (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) (s : Bool) (n : ℕ) :
    cartanMap ρ Φ (loopPsi ρ P K s i n) = loopPsi (Φ.comp ρ) P K s i n := by
  set φ := cartanMap ρ Φ
  set L : cartan ρ →L[ℂ] cartan (Φ.comp ρ) := LinearMap.toContinuousLinearMap φ.toLinearMap
  simp only [loopPsi]
  split_ifs
  · let := NormedAlgebra.restrictScalars ℚ ℂ (cartan ρ)
    let := NormedAlgebra.restrictScalars ℚ ℂ (cartan (Φ.comp ρ))
    rw [NormedSpace.map_exp φ L.continuous, map_smul, cartanMap_xiResidue]
  all_goals
    simp only [residueSum, φ, map_smul, map_sum, map_mul, cartanMap_part]
    refine congrArg _ (sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_)
    congr 1
    have hg : ∀ {η : ℂ}, η = 1 ∨ η = -1 → AnalyticAt ℂ (gCartan ρ P K η i) p := fun hη =>
      (h.isRegular_xiCartan i).analyticAt_regProd hη (mem_regSet_of_mem hP hη hp)
    refine (jet_clm L (((analyticAt_cycExp _).comp_of_eq (f := fun u => (_ : ℂ) * u) (by fun_prop)
      rfl).fun_smul ((hg (.inl rfl)).fun_mul (hg (.inr rfl)))) l).symm.trans (jet_congr ?_ l)
    filter_upwards [(isOpen_regSet (.inl rfl) (P i)).mem_nhds (mem_regSet_of_mem hP (.inl rfl) hp),
      (isOpen_regSet (.inr rfl) (P i)).mem_nhds (mem_regSet_of_mem hP (.inr rfl) hp)]
      with u hu hu'
    simp only [← h.cartanMap_gCartan Φ (.inl rfl) i hu, ← h.cartanMap_gCartan Φ (.inr rfl) i hu',
      L, φ, Function.comp_apply, LinearMap.coe_toContinuousLinearMap', AlgHom.toLinearMap_apply, map_smul, map_mul]

end QuantumGroup.GTL

end
