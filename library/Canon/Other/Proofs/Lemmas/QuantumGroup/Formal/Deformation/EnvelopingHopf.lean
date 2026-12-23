import Canon.Other.Proofs.Lemmas.Algebra.Lie.SerreBaseChange
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.ComulTrivialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Enveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.Transport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TensorRep

/-!
# The bialgebra structure of the quantum group on series over the enveloping algebra

The isomorphism of `U_ℏ` with `U(g)[[ℏ]]` that fixes the `H i` carries the comultiplication to a
coassociative deformation of `Δ₀` which does not deform the `H i`, and the counit to the counit of
`U(g)`. A universal R-matrix of the symbols goes to one of `U(g)[[ℏ]]` of constant term `1`, of
counits `1` and commuting with the undeformed comultiplication of the `H i`.

## Main statements

* `Canon.FormalQuantumGroup.exists_envelopingHopf`
* `Canon.FormalQuantumGroup.coeff_zero_transport_rMatrix`,
  `Canon.FormalQuantumGroup.counit_transport_rMatrix`,
  `Canon.FormalQuantumGroup.commute_transport_rMatrix`,
  `Canon.FormalQuantumGroup.exists_transport_mul_quasiRMatrix`
-/

open scoped TensorProduct
open PowerSeries CartanMatrix Canon.FiniteType Canon.FormalQuantumGroup.Classical

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FormalQuantumGroup

universe u

variable {I : Type} [DecidableEq I] {D : CartanDatum I} (hD : D.IsFiniteType) {k : Type u}
  [CommRing k] [Algebra ℚ k] {d : I → kˣ}
  (hd : ∀ i j, (d i : k) * (D.a i j : k) = d j * (D.a j i : k))

omit [Algebra ℚ k] [DecidableEq I] in
/-- The coproduct of an element of `g` is constant and diagonal. -/
theorem envelopingComul_ι_eq {g : Type u} [LieRing g] [LieAlgebra k g] (x : g) :
    envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) =
      PowerSeries.C (leg (k := k) 0 x + leg 1 x) := by
  simp [envelopingComul, constSeries, EnvelopingPower.legFibre_apply,
    show (![some (0 : Fin 1), some 0] : Fin 2 → Option (Fin 1)) = fun _ ↦ some 0 from
      funext fun i ↦ by fin_cases i <;> rfl, Fin.sum_univ_two]

include hD hd in
/-- The isomorphism with `U(g)[[ℏ]]` can be chosen with the comultiplication carried to a
coassociative counital deformation of `Δ₀` fixed on the `H i`, and the counit to that of `U(g)`. -/
theorem exists_envelopingHopf :
    ∃ (e : FormalQuantumGroup D.a d ≃ₐ[k]
        PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k)))
      (Δ : UniversalEnvelopingAlgebra k (D.lieAlgebra k) →ₐ[k]
        PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k (D.lieAlgebra k))),
      (∀ u, e (mk D.a d u) = HAdic.extend (symbolMap e) u) ∧
      (∀ x, constantCoeff (symbolMap e x) = envelopingEquiv D k (Classical.mk D.a k x)) ∧
      (∀ i, symbolMap e (freeH i) =
        PowerSeries.C (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) ∧
      (∀ i j n, UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) *
          coeff n (symbolMap e (freeE j)) -
        coeff n (symbolMap e (freeE j)) * UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
          (D.a i j : k) • coeff n (symbolMap e (freeE j))) ∧
      (∀ i j n, UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) *
          coeff n (symbolMap e (freeF j)) -
        coeff n (symbolMap e (freeF j)) * UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
          -(D.a i j : k) • coeff n (symbolMap e (freeF j))) ∧
      PreservesComul d (symbolMap e) Δ ∧
      PreservesCounit (symbolMap e)
        ((Algebra.ofId k (PowerSeries k)).comp (envelopingCounit k (D.lieAlgebra k))) ∧
      (∀ x, HAdic.extend (comulFirst Δ) (Δ x) = HAdic.extend (comulSecond Δ) (Δ x)) ∧
      (∀ j x, mapAlgHom (HAdic.counitLeg (envelopingCounit k (D.lieAlgebra k)) j) (Δ x) =
        legSeries 0 (PowerSeries.C x)) ∧
      (∀ x, coeff 0 (Δ x) = coeff 0 (envelopingComul k (D.lieAlgebra k) x)) ∧
      ∀ i, Δ (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))) =
        envelopingComul k (D.lieAlgebra k)
          (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))) := by
  have : Finite I := hD.1
  obtain ⟨s, e, hes, hs0, hsH, hsE, hsF⟩ := exists_envelopingEquiv hD hd
  have hs : symbolMap e = s := AlgHom.ext fun x ↦ by
    simp only [symbolMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    exact (hes _).trans (HAdic.extend_apply_C s x)
  have he : ∀ u, e (mk D.a d u) = HAdic.extend (symbolMap e) u := fun u ↦ by rw [hs, hes]
  have hcompat : IsCompatible D.a d :=
    isCompatible_of_symmetrised hd D.a_self fun _ _ h ↦ D.a_nonpos h
  obtain ⟨Δ, ε, hΔ, hε⟩ := exists_transport he hcompat
  have : FiniteDimensional ℚ (D.lieAlgebra ℚ) := Canon.SerreAlgebra.finiteDimensional hD
  have : LieAlgebra.IsKilling ℚ (D.lieAlgebra ℚ) := Canon.SerreAlgebra.isKilling hD
  obtain ⟨j, hja, hjs, hjl, hjspan, -⟩ :=
    SerreBaseChange.exists_baseChange (Matrix.of D.a) ℚ k
  have hεeq : ε = (Algebra.ofId k (PowerSeries k)).comp (envelopingCounit k (D.lieAlgebra k)) :=
    UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ by
      change ε (UniversalEnvelopingAlgebra.ι k x) =
        Algebra.ofId k (PowerSeries k) (envelopingCounit k _ (UniversalEnvelopingAlgebra.ι k x))
      rw [ComulTrivialisation.algHom_ι_eq_zero j hja hjs hjl hjspan ε x]
      simp [envelopingCounit])
  rw [hεeq] at hε
  refine ⟨e, Δ, he, fun x ↦ by rw [hs]; exact hs0 x, fun i ↦ by rw [hs]; exact hsH i,
    by rw [hs]; exact hsE, by rw [hs]; exact hsF, hΔ, hε,
    coassoc_of_preservesComul he hΔ, counit_of_preservesComul he hΔ hε, ?_, fun i ↦ ?_⟩
  · -- both constant terms are algebra maps, equal on the generators
    let c₀ : PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k (D.lieAlgebra k)) →ₐ[k]
        ⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k (D.lieAlgebra k) :=
      { PowerSeries.constantCoeff with
        commutes' := fun r ↦ by simp [PowerSeries.algebraMap_apply] }
    let E : Classical D.a k →ₐ[k] UniversalEnvelopingAlgebra k (D.lieAlgebra k) :=
      (envelopingEquiv D k).toAlgHom
    have hgen : ∀ (g : I ⊕ I ⊕ I) (x : D.lieAlgebra k),
        envelopingEquiv D k (Classical.mk D.a k (FreeAlgebra.ι k g)) =
          UniversalEnvelopingAlgebra.ι k x →
        coeff 0 (Δ (UniversalEnvelopingAlgebra.ι k x)) =
          coeff 0 (envelopingComul k (D.lieAlgebra k) (UniversalEnvelopingAlgebra.ι k x)) :=
      fun g x hx ↦ by
        have h0 : coeff 0 (symbolMap e (FreeAlgebra.ι k g)) = UniversalEnvelopingAlgebra.ι k x := by
          rw [coeff_zero_eq_constantCoeff_apply, hs, hs0, hx]
        have hg := congrArg (coeff 0) (hΔ (PowerSeries.C (FreeAlgebra.ι k g)))
        rw [HAdic.extend_apply_C, HAdic.extend_apply_C, HAdic.coeff_zero_extend,
          HAdic.coeff_zero_extend, h0, coeff_zero_comul_symbol, map_add, HAdic.powerMap_single,
          HAdic.powerMap_single] at hg
        rw [← hg, envelopingComul_ι_eq, coeff_zero_C, map_add, legSeries, legSeries,
          mapAlgHom_apply, mapAlgHom_apply, PowerSeries.coeff_map, PowerSeries.coeff_map, h0]
        rfl
    have hall : (c₀.comp Δ).comp E = (c₀.comp (envelopingComul k _)).comp E := by
      ext i <;>
        simp only [c₀, E, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, envelopingEquiv_H,
          envelopingEquiv_E, envelopingEquiv_F]
      · exact (coeff_zero_eq_constantCoeff_apply _).symm.trans
          ((hgen (Sum.inl i) _ (envelopingEquiv_H D k i)).trans
            (coeff_zero_eq_constantCoeff_apply _))
      · exact (coeff_zero_eq_constantCoeff_apply _).symm.trans
          ((hgen (Sum.inr (Sum.inl i)) _ (envelopingEquiv_E D k i)).trans
            (coeff_zero_eq_constantCoeff_apply _))
      · exact (coeff_zero_eq_constantCoeff_apply _).symm.trans
          ((hgen (Sum.inr (Sum.inr i)) _ (envelopingEquiv_F D k i)).trans
            (coeff_zero_eq_constantCoeff_apply _))
    intro x
    have hx := DFunLike.congr_fun hall ((envelopingEquiv D k).symm x)
    simp only [c₀, E, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at hx
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    exact hx
  · have h := hΔ (PowerSeries.C (freeH i))
    rw [HAdic.extend_apply_C, HAdic.extend_apply_C, (comul_generators d i).1, map_add,
      HAdic.extend_powerMap_legSeries, HAdic.extend_powerMap_legSeries, HAdic.extend_apply_C, hs,
      hsH, HAdic.extend_apply_C] at h
    rw [← h, envelopingComul_ι_eq, legSeries_C_apply, legSeries_C_apply, map_add]
    rfl

section RMatrix

variable {A : Type*} [Ring A] [Algebra k A] (s : Free I k →ₐ[k] PowerSeries A)
  {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}

omit [Algebra ℚ k] [DecidableEq I] in
/-- The image of an R-matrix of constant term `1` has constant term `1`. -/
theorem coeff_zero_transport_rMatrix (hR : coeff 0 R = 1) :
    coeff 0 (HAdic.extend (powerMap s 2) R) = 1 := by
  rw [HAdic.coeff_zero_extend, hR, map_one, PowerSeries.coeff_one, if_pos rfl]

omit [Algebra ℚ k] [DecidableEq I] in
/-- The image of an R-matrix of counit `1` in a leg has counit `1` in that leg. -/
theorem counit_transport_rMatrix {ε : A →ₐ[k] k}
    (hε : PreservesCounit s ((Algebra.ofId k (PowerSeries k)).comp ε)) {j : Fin 2}
    (hR : mapAlgHom (HAdic.counitLeg (counit I k) j) R = 1) :
    mapAlgHom (HAdic.counitLeg ε j) (HAdic.extend (powerMap s 2) R) = 1 := by
  have hofId : (Algebra.ofId k (PowerSeries k)).comp ε = (constSeries k k).comp ε :=
    AlgHom.ext fun y ↦ by simp [constSeries]
  rw [HAdic.mapAlgHom_counitLeg_extend_powerMap s (ε₀ := counit I k) (fun y ↦ ?_), hR, map_one]
  have := hε (PowerSeries.C y)
  rwa [hofId, HAdic.extend_constSeries_comp, HAdic.extend_apply_C, mapAlgHom_apply (counit I k),
    PowerSeries.map_C] at this

omit [Algebra ℚ k] [DecidableEq I] in
/-- An R-matrix commutes with every primitive element whose comultiplication is not deformed. -/
theorem commute_transport_rMatrix {g : Type u} [LieRing g] [LieAlgebra k g]
    {Δ : UniversalEnvelopingAlgebra k g →ₐ[k]
      PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g)}
    {R : PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g)}
    (hR : HAdic.IsUniversalRMatrix (fun _ ↦ ⊥) Δ R) {x : g}
    (hx : Δ (UniversalEnvelopingAlgebra.ι k x) =
      envelopingComul k g (UniversalEnvelopingAlgebra.ι k x)) (n : ℕ) :
    Commute (coeff n R) (leg (k := k) 0 x + leg 1 x) := by
  have h := sub_eq_zero.1
    ((TwoSidedIdeal.mem_bot _).1 (hR.flip_comul_mul (UniversalEnvelopingAlgebra.ι k x)))
  rw [hx, envelopingComul_ι_eq] at h
  have hflip : HAdic.flip (PowerSeries.C (leg (k := k) (0 : Fin 2) x + leg 1 x)) =
      PowerSeries.C (leg (k := k) (0 : Fin 2) x + leg 1 x) := by
    rw [HAdic.flip, mapAlgHom_apply, PowerSeries.map_C]
    refine congrArg PowerSeries.C ?_
    have e : ∀ i : Fin 2, placeLegs (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2) (leg (k := k) i x) =
        leg (k := k) ((![1, 0] : Fin 2 → Fin 2) i) x := fun i ↦ tensorPowerLift_single _ _ i _
    simp only [RingHom.coe_coe, map_add, e, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact add_comm _ _
  rw [hflip] at h
  have := congrArg (coeff n) h
  rw [coeff_C_mul, coeff_mul_C] at this
  exact this.symm

end RMatrix

section Cartan

variable [Fintype I] {A : Type*} [Ring A] [Algebra k A]

omit [DecidableEq I] in
/-- The image of the Cartan factor, when the `H i` go to constants. -/
theorem extend_powerMap_cartanFactor (s : Free I k →ₐ[k] PowerSeries A) (C : Matrix I I k)
    {h : I → A} (hH : ∀ i, s (freeH i) = PowerSeries.C (h i)) :
    HAdic.extend (powerMap s 2) (cartanFactor C) = expSeries (k := k) (algebraMap ℚ k (1 / 2) •
      ∑ i, ∑ j, C i j • (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 0 (h i) *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 1 (h j))) := by
  refine extend_expSeries_of_apply _ ?_
  rw [map_smul, map_sum, ← smul_constant, map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← smul_constant, cartanPair, map_mul, HAdic.powerMap_single, HAdic.powerMap_single,
    hH, hH, legSeries_C_apply, legSeries_C_apply, map_mul]

/-- The image of the universal R-matrix times that of the quasi-R-matrix is the exponential of
the Cartan part. -/
theorem exists_transport_mul_quasiRMatrix {a : I → I → ℤ}
    {e : FormalQuantumGroup a d ≃ₐ[k] PowerSeries A}
    (he : ∀ u, e (mk a d u) = HAdic.extend (symbolMap e) u) {h : I → A}
    (hH : ∀ i, symbolMap e (freeH i) = PowerSeries.C (h i))
    {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)} (hR : IsStandardRMatrix a d R) :
    ∃ C : Matrix I I k, gramMatrix a d * C = 1 ∧
      ∀ (D : CartanDatum I) (w : List I), D.a = a → D.IsLongestWord w →
        HAdic.extend (powerMap (symbolMap e) 2) R *
            HAdic.extend (powerMap (symbolMap e) 2) (quasiRMatrix a d w) =
          expSeries (k := k) (algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C i j •
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 0 (h i) *
              PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 1 (h j))) := by
  obtain ⟨C, hC, hmul⟩ := hR.mul_quasiRMatrix
  refine ⟨C, hC, fun D w hDa hw ↦ ?_⟩
  rw [← map_mul, (sub_mem_relationIdeal_iff he).1 (hmul D w hDa hw),
    extend_powerMap_cartanFactor _ C hH]

end Cartan

end Canon.FormalQuantumGroup

end
