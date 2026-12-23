import Canon.Other.Proofs.Lemmas.Algebra.CompletedCongruence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Completeness
import Canon.Other.Proofs.Lemmas.QuantumGroup.FormalRelationKernel

/-!
# Carrying the bialgebra structure of the quantum group along an isomorphism

An isomorphism of `U_ℏ` with `A[[ℏ]]` given by its values on the symbols carries the
comultiplication and the counit to `A`, where the comultiplication is coassociative and counital,
and carries every universal R-matrix of the symbols modulo the relations to one of `A[[ℏ]]`.

## Main statements

* `Canon.FormalQuantumGroup.isCompatible_of_symmetrised`
* `Canon.FormalQuantumGroup.exists_transport`
* `Canon.FormalQuantumGroup.coassoc_of_preservesComul`,
  `Canon.FormalQuantumGroup.counit_of_preservesComul`
* `Canon.FormalQuantumGroup.isUniversalRMatrix_transport`
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

universe u

variable {I : Type} {k : Type u} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-- The counit kills the relators. -/
theorem mapAlgHom_counit_rel {I : Type*} {a : I → I → ℤ} {d : I → kˣ}
    {r : PowerSeries (Free I k)} (hr : Rel d a r) : mapAlgHom (counit I k) r = 0 := by
  have h0 : ∀ i, counit I k (freeH i) = 0 ∧ counit I k (freeE i) = 0 ∧ counit I k (freeF i) = 0 :=
    fun i ↦ ⟨FreeAlgebra.lift_ι_apply _ _, FreeAlgebra.lift_ι_apply _ _,
      FreeAlgebra.lift_ι_apply _ _⟩
  have hC : ∀ x, mapAlgHom (counit I k) (PowerSeries.C x) = PowerSeries.C (counit I k x) :=
    fun x ↦ by rw [mapAlgHom_apply, PowerSeries.map_C]; rfl
  have hk : ∀ i, mapAlgHom (counit I k) (kRatio d i (freeH i)) = 0 := fun i ↦ by
    rw [mapAlgHom_kRatio, (h0 i).1]
    refine qDiff_mul_left_cancel d i ?_
    rw [qDiff_mul_kRatio, neg_zero, sub_self, mul_zero]
  have hserre : ∀ (g : I → Free I k), (∀ i, counit I k (g i) = 0) → ∀ i j, i ≠ j →
      mapAlgHom (counit I k) (serre d a (fun l ↦ PowerSeries.C (g l)) i j) = 0 :=
    fun g hg i j hij ↦ by
      rw [serre, map_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp only [map_mul, map_pow, hC, hg, map_zero, mul_zero, zero_mul]
  cases hr with
  | H_H i j => rw [hC]; simp [h0]
  | H_E i j => rw [hC]; simp [h0]
  | H_F i j => rw [hC]; simp [h0]
  | E_F i j =>
    rw [map_sub, hC]
    split <;> simp [h0, hk]
  | serre_E i j hij => exact hserre _ (fun i ↦ (h0 i).2.1) i j hij
  | serre_F i j hij => exact hserre _ (fun i ↦ (h0 i).2.2) i j hij

omit [Algebra ℚ k] in
/-- The counit applied to the same leg of a series. -/
theorem mapAlgHom_counitLeg_legSeries_self {A : Type*} [Ring A] [Algebra k A] (ε : A →ₐ[k] k)
    {n : ℕ} (j : Fin (n + 1)) (u : PowerSeries A) :
    mapAlgHom (HAdic.counitLeg ε j) (legSeries j u) =
      mapAlgHom ((Algebra.ofId k (⨂[k] _ : Fin n, A)).comp ε) u := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [legSeries, mapAlgHom_apply, coeff_map]
  change HAdic.counitLeg ε j
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ A) j (coeff N u)) = _
  rw [HAdic.counitLeg, tensorPowerLift_single, Fin.insertNth_apply_same]
  rfl

omit [Algebra ℚ k] in
/-- The counit applied to another leg of a series. -/
theorem mapAlgHom_counitLeg_legSeries_succAbove {A : Type*} [Ring A] [Algebra k A] (ε : A →ₐ[k] k)
    {n : ℕ} (j : Fin (n + 1)) (i : Fin n) (u : PowerSeries A) :
    mapAlgHom (HAdic.counitLeg ε j) (legSeries (j.succAbove i) u) = legSeries i u := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [legSeries, mapAlgHom_apply, coeff_map]
  change HAdic.counitLeg ε j (PiTensorProduct.singleAlgHom (R := k)
    (A := fun _ : Fin (n + 1) ↦ A) (j.succAbove i) (coeff N u)) = _
  rw [HAdic.counitLeg, tensorPowerLift_single, Fin.insertNth_apply_succAbove]
  rfl

/-- On the symbols the counit is neutral for the comultiplication. -/
theorem mapAlgHom_counitLeg_comul (j : Fin 2) (x : Free I k) :
    mapAlgHom (HAdic.counitLeg (counit I k) j) (comul d x) = legSeries 0 (PowerSeries.C x) := by
  refine DFunLike.congr_fun (?_ : (mapAlgHom (HAdic.counitLeg (counit I k) j)).comp (comul d) =
    (legSeries 0).comp (constSeries k (Free I k))) x
  have hC : ∀ g, mapAlgHom ((Algebra.ofId k (⨂[k] _ : Fin 1, Free I k)).comp (counit I k))
      (PowerSeries.C (FreeAlgebra.ι k g)) = 0 := fun g ↦ by
    rw [mapAlgHom_apply, PowerSeries.map_C]
    simp [counit]
  have hK : ∀ (i : I) (c : k), mapAlgHom ((Algebra.ofId k (⨂[k] _ : Fin 1, Free I k)).comp
      (counit I k)) (expSeries (k := k) (c • freeH i)) = 1 := fun i c ↦ by
    rw [mapAlgHom_expSeries_apply, map_smul]
    simp [counit, freeH, expSeries_zero_eq_one]
  refine FreeAlgebra.hom_ext (funext fun g ↦ ?_)
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have hself := fun u ↦ mapAlgHom_counitLeg_legSeries_self (counit I k) (0 : Fin 2) u
    have hother := fun u ↦ mapAlgHom_counitLeg_legSeries_succAbove (counit I k) (0 : Fin 2) 0 u
    rw [show Fin.succAbove (0 : Fin 2) (0 : Fin 1) = 1 from rfl] at hother
    rcases g with i | i | i <;>
      simp only [Function.comp_apply, AlgHom.comp_apply]
    · rw [show FreeAlgebra.ι k (Sum.inl i) = freeH i from rfl, (comul_generators d i).1, map_add,
        hself, hother, freeH, hC, zero_add]
      rfl
    · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inl i)) = freeE i from rfl,
        (comul_generators d i).2.1, map_add, map_mul, hself, hself, hother, kSeries, hK, freeE, hC,
        zero_add, one_mul]
      rfl
    · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inr i)) = freeF i from rfl,
        (comul_generators d i).2.2, map_add, map_mul, hself, hother, hother, freeF, hC, zero_mul,
        zero_add]
      rfl
  · have hself := fun u ↦ mapAlgHom_counitLeg_legSeries_self (counit I k) (1 : Fin 2) u
    have hother := fun u ↦ mapAlgHom_counitLeg_legSeries_succAbove (counit I k) (1 : Fin 2) 0 u
    rw [show Fin.succAbove (1 : Fin 2) (0 : Fin 1) = 0 from rfl] at hother
    rcases g with i | i | i <;>
      simp only [Function.comp_apply, AlgHom.comp_apply]
    · rw [show FreeAlgebra.ι k (Sum.inl i) = freeH i from rfl, (comul_generators d i).1, map_add,
        hself, hother, freeH, hC, add_zero]
      rfl
    · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inl i)) = freeE i from rfl,
        (comul_generators d i).2.1, map_add, map_mul, hother, hother, hself, freeE, hC, mul_zero,
        add_zero]
      rfl
    · have e : half d i • (-freeH i) = (-half d i) • (freeH i : Free I k) := by module
      rw [show FreeAlgebra.ι k (Sum.inr (Sum.inr i)) = freeF i from rfl,
        (comul_generators d i).2.2, map_add, map_mul, hother, hself, hself, kSeries, e, hK, freeF,
        hC, mul_one, add_zero]
      rfl

section Symmetrised

variable (hsym : ∀ i j, (d i : k) * (a i j : k) = (d j : k) * (a j i : k))
  (hdiag : ∀ i, a i i = 2) (hoff : ∀ i j, i ≠ j → a i j ≤ 0)

include hsym hdiag hoff in
/-- For a symmetrised Cartan matrix comultiplication and counit respect the relations. -/
theorem isCompatible_of_symmetrised : IsCompatible a d :=
  ⟨fun _ hr ↦ extend_comul_rel hsym hdiag hoff hr, fun _ hr ↦ mapAlgHom_counit_rel hr⟩

end Symmetrised

variable {A : Type*} [Ring A] [Algebra k A] {e : FormalQuantumGroup a d ≃ₐ[k] PowerSeries A}
  (he : ∀ u, e (mk a d u) = HAdic.extend (symbolMap e) u)

include he in
/-- A continuous map of series in the symbols that kills the relations factors through the
isomorphism. -/
theorem exists_factor {B : Type*} [Ring B] [Algebra k B]
    (G : PowerSeries (Free I k) →ₐ[k] PowerSeries B) (hX : G X = X)
    (hG : ∀ u ∈ definingIdeal a d, G u = 0) :
    ∃ Γ : A →ₐ[k] PowerSeries B, ∀ u,
      HAdic.extend Γ (HAdic.extend (symbolMap e) u) = G u := by
  let Gbar : FormalQuantumGroup a d →ₐ[k] PowerSeries B :=
    (definingIdeal a d).ringCon.liftₐ G fun u v h ↦ by
      change G u = G v
      rw [← sub_eq_zero, ← map_sub]
      exact hG _ ((TwoSidedIdeal.rel_iff _ _ _).1 h)
  refine ⟨Gbar.comp (e.symm.toAlgHom.comp (constSeries k A)), fun u ↦ ?_⟩
  have hall : HAdic.extend (Gbar.comp (e.symm.toAlgHom.comp (constSeries k A))) =
      Gbar.comp e.symm.toAlgHom := by
    refine seriesHom_ext _ _ (fun x ↦ by rw [HAdic.extend_apply_C]; rfl) (HAdic.extend_X _) ?_
    have : e.symm X = mk a d X := by rw [AlgEquiv.symm_apply_eq, he, HAdic.extend_X]
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, this]
    exact hX
  rw [hall, ← he, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  rfl

include he in
/-- The comultiplication and the counit of `U_ℏ` are carried to `A`. -/
theorem exists_transport (h : IsCompatible a d) :
    ∃ (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)) (ε : A →ₐ[k] PowerSeries k),
      PreservesComul d (symbolMap e) Δ ∧ PreservesCounit (symbolMap e) ε := by
  obtain ⟨Δ, hΔ⟩ := exists_factor he
    ((HAdic.extend (powerMap (symbolMap e) 2)).comp (HAdic.extend (comul d)))
    (by rw [AlgHom.comp_apply, HAdic.extend_X, HAdic.extend_X]) fun u hu ↦
    (extend_powerMap_eq_zero_iff he).2
      (HAdic.map_mem_closedSpan (HAdic.extend (comul d)).toRingHom (HAdic.extend_X _) h.1 hu)
  obtain ⟨ε, hε⟩ := exists_factor he (mapAlgHom (counit I k))
    (by rw [mapAlgHom_apply, PowerSeries.map_X]) fun u hu ↦
    HAdic.map_eq_zero_of_mem_closedSpan (mapAlgHom (counit I k)).toRingHom h.2
      (fun N m hm ↦ by
        change coeff m (mapAlgHom (counit I k) (X ^ N)) = 0
        rw [map_pow, mapAlgHom_apply, PowerSeries.map_X, coeff_X_pow, if_neg hm.ne]) hu
  exact ⟨Δ, ε, fun u ↦ (hΔ u).symm, fun u ↦ hε u⟩

variable {Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)}

include he in
/-- The carried comultiplication is coassociative. -/
theorem coassoc_of_preservesComul (hΔ : PreservesComul d (symbolMap e) Δ) (x : A) :
    HAdic.extend (comulFirst Δ) (Δ x) = HAdic.extend (comulSecond Δ) (Δ x) := by
  obtain ⟨u, hu⟩ := extend_symbolMap_surjective he (PowerSeries.C x)
  have hx : Δ x = HAdic.extend (powerMap (symbolMap e) 2) (HAdic.extend (comul d) u) := by
    rw [hΔ u, hu, HAdic.extend_apply_C]
  rw [hx, ← extend_powerMap_comulFirst hΔ, ← extend_powerMap_comulSecond hΔ,
    ← HAdic.extend_extend (comulFirst (comul d)), ← HAdic.extend_extend (comulSecond (comul d))]
  refine congrArg _ (congrArg (HAdic.extend · u) ?_)
  exact AlgHom.ext fun y ↦ comul_coassoc y

include he in
/-- The carried counit is neutral for the carried comultiplication. -/
theorem counit_of_preservesComul {ε : A →ₐ[k] k} (hΔ : PreservesComul d (symbolMap e) Δ)
    (hε : PreservesCounit (symbolMap e) ((Algebra.ofId k (PowerSeries k)).comp ε)) (j : Fin 2)
    (x : A) :
    mapAlgHom (HAdic.counitLeg ε j) (Δ x) = legSeries 0 (PowerSeries.C x) := by
  obtain ⟨u, hu⟩ := extend_symbolMap_surjective he (PowerSeries.C x)
  have hx : Δ x = HAdic.extend (powerMap (symbolMap e) 2) (HAdic.extend (comul d) u) := by
    rw [hΔ u, hu, HAdic.extend_apply_C]
  have hofId : (Algebra.ofId k (PowerSeries k)).comp ε = (constSeries k k).comp ε :=
    AlgHom.ext fun y ↦ by simp [constSeries]
  have h : ∀ y, mapAlgHom ε (symbolMap e y) = PowerSeries.C (counit I k y) := fun y ↦ by
    have := hε (PowerSeries.C y)
    rw [hofId, HAdic.extend_constSeries_comp, HAdic.extend_apply_C, mapAlgHom_apply (counit I k),
      PowerSeries.map_C] at this
    exact this
  rw [hx, HAdic.mapAlgHom_counitLeg_extend_powerMap _ h, ← HAdic.extend_map_left,
    show (mapAlgHom (HAdic.counitLeg (counit I k) j)).comp (comul d) =
      (legSeries 0).comp (constSeries k (Free I k)) from
        AlgHom.ext (mapAlgHom_counitLeg_comul j),
    legSeries, HAdic.extend_map_left, ← AlgHom.comp_id (constSeries k (Free I k)),
    HAdic.extend_constSeries_comp, show mapAlgHom (AlgHom.id k (Free I k)) u = u from
      PowerSeries.ext fun N ↦ by simp [mapAlgHom_apply],
    ← legSeries, HAdic.extend_powerMap_legSeries, hu]

include he in
/-- A universal R-matrix of the symbols modulo the relations is carried to one of `A[[ℏ]]`. -/
theorem isUniversalRMatrix_transport (hΔ : PreservesComul d (symbolMap e) Δ)
    {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hR : HAdic.IsUniversalRMatrix (relationIdeal d a) (comul d) R) :
    HAdic.IsUniversalRMatrix (fun _ ↦ ⊥) Δ (HAdic.extend (powerMap (symbolMap e) 2) R) := by
  have hbot : ∀ {n} {x y : PowerSeries (⨂[k] _ : Fin n, A)},
      x = y → x - y ∈ (⊥ : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin n, A))) :=
    fun h ↦ (TwoSidedIdeal.mem_bot _).2 (sub_eq_zero.2 h)
  obtain ⟨R', h₁, h₂⟩ := hR.isUnit
  refine ⟨⟨HAdic.extend (powerMap (symbolMap e) 2) R', hbot ?_, hbot ?_⟩, fun x ↦ hbot ?_,
    hbot ?_, hbot ?_⟩
  · rw [← map_mul, ← map_one (HAdic.extend (powerMap (symbolMap e) 2)),
      ← sub_mem_relationIdeal_iff he]
    exact h₁
  · rw [← map_mul, ← map_one (HAdic.extend (powerMap (symbolMap e) 2)),
      ← sub_mem_relationIdeal_iff he]
    exact h₂
  · obtain ⟨u, hu⟩ := extend_symbolMap_surjective he (PowerSeries.C x)
    have hx : Δ x = HAdic.extend (powerMap (symbolMap e) 2) (HAdic.extend (comul d) u) := by
      rw [hΔ u, hu, HAdic.extend_apply_C]
    rw [hx, HAdic.flip, ← HAdic.extend_powerMap_placeLegs, ← map_mul, ← map_mul,
      ← sub_mem_relationIdeal_iff he, ← HAdic.extend_map_left]
    exact HAdic.extend_mul_sub_mul_extend_mem_closedSpan
      (S := {x | ∃ (i : Fin 2) (r : _), Rel d a r ∧ legSeries i r = x})
      (F := (mapAlgHom (placeLegs ⟨![1, 0], by decide⟩)).comp (comul d))
      (fun y ↦ hR.flip_comul_mul y) u
  · rw [← extend_powerMap_comulFirst hΔ, HAdic.leg13, HAdic.leg23,
      ← HAdic.extend_powerMap_placeLegs, ← HAdic.extend_powerMap_placeLegs, ← map_mul,
      ← sub_mem_relationIdeal_iff he]
    exact hR.comul_first
  · rw [← extend_powerMap_comulSecond hΔ, HAdic.leg13, HAdic.leg12,
      ← HAdic.extend_powerMap_placeLegs, ← HAdic.extend_powerMap_placeLegs, ← map_mul,
      ← sub_mem_relationIdeal_iff he]
    exact hR.comul_second

end Canon.FormalQuantumGroup

end
