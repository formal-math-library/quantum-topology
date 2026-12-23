/-
The coproduct of the quantum group with the two factors exchanged, as a twisted coproduct.
-/
import Canon.Lemmas.DrinfeldCategory.BaseChange
import Canon.Lemmas.Hadic.TensorSquareBijective
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.TensorComparison
import Canon.Published5.DeformationFunctor

/-!
# The exchanged coproduct of the quantum group is a twist

An `EnvelopingTrivialisation` is an isomorphism from the quantum group `U_ħ` to the series over the
enveloping algebra `U(g)`.  If the series `F` twists the coproduct of `U(g)` to that of `U_ħ`, then
the inverse of `F` with the factors exchanged is a twist in the sense of `Published5.IsTwistedBy`,
for the coproduct of `U_ħ` with the factors exchanged.  This is the coproduct by which `U_ħ` acts on
the tensor products of weight representations.

## Main definitions

* `Links5.DeformationFunctor.trivialisation τ`: the isomorphism, as one of algebras over `k⟦X⟧`.
* `Links5.DeformationFunctor.IsExchangedComul Δ`: the values of the exchanged coproduct at the
  generators.

## Main results

* `Links5.DeformationFunctor.exists_isExchangedComul`: there is such a coproduct.
* `Links5.DeformationFunctor.isTwistedBy_trivialisation`: the exchanged series twists it.
-/

noncomputable section

open scoped TensorProduct PowerSeries
open Canon Canon.FiniteType Canon.FormalQuantumGroup
open PowerSeries (X C)

set_option maxSynthPendingDepth 3

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Links5.DeformationFunctor

universe u

section Enveloping

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- Series in the two legs commute. -/
theorem commute_legSeries (u v : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    Commute (legSeries (k := k) (0 : Fin 2) u) (legSeries 1 v) :=
  HAdic.commute_of_coeff fun i j => by
    simp only [legSeries, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
    exact commute_singleAlgHom (k := k) (by decide : (0 : Fin 2) ≠ 1) _ _

/-- The coproduct of the enveloping algebra, extended to series. -/
theorem extend_envelopingComul (v : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    HAdic.extend (envelopingComul k g) v =
      PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom v := by
  rw [show envelopingComul k g = (constSeries k _).comp (UniversalEnvelopingAlgebra.comul k g) from
    UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_), HAdic.extend_constSeries_comp]
  · rfl
  · refine (envelopingComul_ι x).trans (congrArg C ?_)
    change _ = UniversalEnvelopingAlgebra.comul k g (UniversalEnvelopingAlgebra.ι k x)
    rw [UniversalEnvelopingAlgebra.comul, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.legSum_apply, Fin.sum_univ_two]
    rfl

/-- A twisted coproduct with the factors exchanged is twisted by the exchanged series. -/
theorem flip_extend_twistComul (F : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (v : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    HAdic.flip (HAdic.extend (HAdic.twistComul (envelopingComul k g) F) v) =
      PowerSeries.extend (HAdic.twistComul (envelopingComul k g)
        (legUnit ![some 1, some 0] F)).toRingHom v :=
  ((Units.eq_mul_inv_iff_mul_eq _).2 (flip_extend_twistComul_mul_swap F v)).trans
    ((HAdic.extend_conj _ (HAdic.twistComul (envelopingComul k g) (legUnit ![some 1, some 0] F))
      _ _ (fun _ => rfl) v).symm.trans (PowerSeries.ext fun _ =>
        (HAdic.coeff_extend _ _ _).trans (PowerSeries.coeff_extend _ _ _).symm))

/-- The completed tensor square of an isomorphism is an isomorphism. -/
theorem bijective_completedTensorMap {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
    [Algebra k⟦X⟧ B] (e : A ≃ₐ[k⟦X⟧] B) :
    Function.Bijective (Hadic.completedTensorMap k e.toAlgHom e.toAlgHom) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨Hadic.completedTensorMap k e.symm.toAlgHom e.symm.toAlgHom, fun z => ?_, fun z => ?_⟩
  · rw [← AlgHom.comp_apply, ← Hadic.completedTensorMap_comp,
      show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k⟦X⟧ A from AlgHom.ext e.symm_apply_apply,
      Hadic.completedTensorMap_id, AlgHom.id_apply]
  · rw [← AlgHom.comp_apply, ← Hadic.completedTensorMap_comp,
      show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k⟦X⟧ B from AlgHom.ext e.apply_symm_apply,
      Hadic.completedTensorMap_id, AlgHom.id_apply]

end Enveloping

variable {k : Type u} [Field k] [CharZero k] {I : Type} [DecidableEq I] {D : CartanDatum I}
  {d : I → kˣ} (τ : EnvelopingTrivialisation D d)

/-- The isomorphism from the quantum group to the series over the enveloping algebra, linear over
`k⟦X⟧`. -/
def trivialisation : FormalQuantumGroup D.a d ≃ₐ[k⟦X⟧]
    Hadic.FormalSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k)) :=
  AlgEquiv.ofRingEquiv (f := τ.equiv.toRingEquiv.trans Hadic.FormalSeries.toPowerSeries.symm)
    fun r => Hadic.FormalSeries.toPowerSeries.injective <| by
      rw [Hadic.FormalSeries.algebraMap_apply]
      exact (τ.equiv_mk (scalarSeries r)).trans (HAdic.extend_scalarSeries τ.series r)

/-- The isomorphism at the class of a series in the symbols. -/
theorem toPowerSeries_trivialisation (u : PowerSeries (Free I k)) :
    Hadic.FormalSeries.toPowerSeries (trivialisation τ (mk D.a d u)) = HAdic.extend τ.series u :=
  τ.equiv_mk u

/-- The map from the completed tensor square of the quantum group to the series over
`U(g) ⊗ U(g)`. -/
def square : Hadic.completedTensor k (FormalQuantumGroup D.a d) (FormalQuantumGroup D.a d) →ₐ[k⟦X⟧]
    Hadic.FormalSeries (EnvelopingPower k (D.lieAlgebra k) 2) :=
  (Hadic.FormalSeries.tensorSquare k _).comp
    (Hadic.completedTensorMap k (trivialisation τ).toAlgHom (trivialisation τ).toAlgHom)

/-- The series of a product. -/
theorem square_tmul (u v : PowerSeries (Free I k)) :
    Hadic.FormalSeries.toPowerSeries (square τ (Hadic.tmul k (mk D.a d u) (mk D.a d v))) =
      legSeries 0 (HAdic.extend τ.series u) * legSeries 1 (HAdic.extend τ.series v) := by
  rw [square, AlgHom.comp_apply, Hadic.completedTensorMap_tmul,
    Hadic.FormalSeries.toPowerSeries_tensorSquare_tmul]
  change PowerSeries.map _ (Hadic.FormalSeries.toPowerSeries (trivialisation τ _)) *
    PowerSeries.map _ (Hadic.FormalSeries.toPowerSeries (trivialisation τ _)) = _
  rw [toPowerSeries_trivialisation, toPowerSeries_trivialisation]
  rfl

/-- The map to the series is an isomorphism. -/
theorem square_bijective : Function.Bijective (square τ) := by
  rw [square, AlgHom.coe_comp]
  exact (Hadic.FormalSeries.tensorSquare_bijective k (UniversalEnvelopingAlgebra k _)).comp
    (bijective_completedTensorMap (trivialisation τ))

/-- A coproduct has the values of that of the quantum group at the generators, with the two factors
exchanged. -/
structure IsExchangedComul (Δ : FormalQuantumGroup D.a d →ₐ[k⟦X⟧]
    Hadic.completedTensor k (FormalQuantumGroup D.a d) (FormalQuantumGroup D.a d)) : Prop where
  /-- The element `H i` goes to `H i ⊗ 1 + 1 ⊗ H i`. -/
  map_H : ∀ i, Δ (H D.a d i) = Hadic.tmul k (H D.a d i) 1 + Hadic.tmul k 1 (H D.a d i)
  /-- The element `E i` goes to `1 ⊗ E i + E i ⊗ K i`. -/
  map_E : ∀ i, Δ (E D.a d i) = Hadic.tmul k 1 (E D.a d i) +
    Hadic.tmul k (E D.a d i) (mk D.a d (kSeries d i (freeH i)))
  /-- The element `F i` goes to `K i⁻¹ ⊗ F i + F i ⊗ 1`. -/
  map_F : ∀ i, Δ (F D.a d i) = Hadic.tmul k (mk D.a d (kSeries d i (-freeH i))) (F D.a d i) +
    Hadic.tmul k (F D.a d i) 1

/-- Exchanging the factors exchanges the legs. -/
theorem flip_extend_legSeries (i : Fin 2) (v : PowerSeries (Free I k)) :
    HAdic.flip (HAdic.extend (powerMap τ.series 2) (legSeries i v)) =
      legSeries (![1, 0] i) (HAdic.extend τ.series v) := by
  rw [HAdic.extend_powerMap_legSeries, HAdic.flip, HAdic.mapAlgHom_placeLegs_legSeries]
  rfl

/-- The series of the exchanged values at the generators. -/
theorem square_exchanged (i : I) :
    (Hadic.FormalSeries.toPowerSeries (square τ (Hadic.tmul k (H D.a d i) 1 +
          Hadic.tmul k 1 (H D.a d i))) =
        HAdic.flip (HAdic.extend (powerMap τ.series 2) (comul d (freeH i)))) ∧
      (Hadic.FormalSeries.toPowerSeries (square τ (Hadic.tmul k 1 (E D.a d i) +
          Hadic.tmul k (E D.a d i) (mk D.a d (kSeries d i (freeH i))))) =
        HAdic.flip (HAdic.extend (powerMap τ.series 2) (comul d (freeE i)))) ∧
      (Hadic.FormalSeries.toPowerSeries (square τ (Hadic.tmul k
          (mk D.a d (kSeries d i (-freeH i))) (F D.a d i) + Hadic.tmul k (F D.a d i) 1)) =
        HAdic.flip (HAdic.extend (powerMap τ.series 2) (comul d (freeF i)))) := by
  rw [← map_one (mk D.a d), H, E, F]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_add, square_tmul, square_tmul, comul, freeH, FreeAlgebra.lift_ι_apply]
    simp only [Sum.elim_inl, map_add, flip_extend_legSeries, map_one, mul_one, one_mul]
    exact add_comm (G := PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2)) _ _
  · rw [map_add, map_add, square_tmul, square_tmul, comul, freeE, FreeAlgebra.lift_ι_apply]
    simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_mul, flip_extend_legSeries, map_one,
      one_mul]
    exact congrArg (_ + ·) (commute_legSeries _ _).eq
  · rw [map_add, map_add, square_tmul, square_tmul, comul, freeF, FreeAlgebra.lift_ι_apply]
    simp only [Sum.elim_inr, map_add, map_mul, flip_extend_legSeries, map_one, mul_one]
    exact congrArg (· + _) (commute_legSeries _ _).eq

variable {τ} {Δ : FormalQuantumGroup D.a d →ₐ[k⟦X⟧]
    Hadic.completedTensor k (FormalQuantumGroup D.a d) (FormalQuantumGroup D.a d)}

/-- The series of the exchanged coproduct of a generator. -/
theorem square_comul_ι (h : IsExchangedComul Δ) (x : I ⊕ I ⊕ I) :
    Hadic.FormalSeries.toPowerSeries (square τ (Δ (mk D.a d (C (FreeAlgebra.ι k x))))) =
      HAdic.flip (HAdic.extend (powerMap τ.series 2) (comul d (FreeAlgebra.ι k x))) := by
  rcases x with i | i | i
  · exact (congrArg (fun z => Hadic.FormalSeries.toPowerSeries (square τ z)) (h.map_H i)).trans
      (square_exchanged τ i).1
  · exact (congrArg (fun z => Hadic.FormalSeries.toPowerSeries (square τ z)) (h.map_E i)).trans
      (square_exchanged τ i).2.1
  · exact (congrArg (fun z => Hadic.FormalSeries.toPowerSeries (square τ z)) (h.map_F i)).trans
      (square_exchanged τ i).2.2

/-- The series of the exchanged coproduct of an element. -/
theorem square_comul (h : IsExchangedComul Δ) (u : PowerSeries (Free I k)) :
    Hadic.FormalSeries.toPowerSeries (square τ (Δ (mk D.a d u))) =
      HAdic.flip (HAdic.extend (powerMap τ.series 2) (HAdic.extend (comul d) u)) := by
  let Φ : PowerSeries (Free I k) →+* Hadic.FormalSeries (EnvelopingPower k (D.lieAlgebra k) 2) :=
    ((square τ).comp Δ).toRingHom.comp (mk D.a d).toRingHom
  let Ψ : PowerSeries (Free I k) →+* Hadic.FormalSeries (EnvelopingPower k (D.lieAlgebra k) 2) :=
    Hadic.FormalSeries.toPowerSeries.symm.toRingHom.comp
      ((HAdic.flip (k := k)).toRingHom.comp ((HAdic.extend (powerMap τ.series 2)).toRingHom.comp
        (HAdic.extend (comul d)).toRingHom))
  have hΦ : ∀ r : k⟦X⟧, Φ (scalarSeries r) = algebraMap k⟦X⟧ _ r := ((square τ).comp Δ).commutes
  have hΨ : ∀ r : k⟦X⟧, Ψ (scalarSeries r) = algebraMap k⟦X⟧ _ r := fun r => by
    refine Hadic.FormalSeries.toPowerSeries.injective ?_
    change HAdic.flip (HAdic.extend _ (HAdic.extend (comul d) (scalarSeries r))) = _
    rw [HAdic.extend_scalarSeries, HAdic.extend_scalarSeries, Hadic.FormalSeries.algebraMap_apply,
      HAdic.flip, PowerSeries.mapAlgHom_apply]
    ext n
    simp [scalarSeries]
  have hX : (X : PowerSeries (Free I k)) = scalarSeries (X : k⟦X⟧) := (PowerSeries.map_X _).symm
  have key : Φ = Ψ := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) Φ Ψ
      (by rw [hX, hΦ, Algebra.algebraMap_eq_smul_one])
      (by rw [hX, hΨ, Algebra.algebraMap_eq_smul_one]) fun x => ?_
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      rw [show (C (algebraMap k (Free I k) r) : PowerSeries (Free I k)) = scalarSeries (C r) from
        (PowerSeries.map_C _ _).symm, hΦ, hΨ]
    | grade1 x =>
      refine Hadic.FormalSeries.toPowerSeries.injective ((square_comul_ι h x).trans ?_)
      exact congrArg (fun v => HAdic.flip (HAdic.extend (powerMap τ.series 2) v))
        (HAdic.extend_apply_C _ _).symm
    | mul x y hx hy => simp only [map_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact congrArg Hadic.FormalSeries.toPowerSeries (RingHom.congr_fun key u)

variable {F : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ}
  (hs : PreservesComul d τ.series (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F))

include hs

/-- **If `F` twists the coproduct of the enveloping algebra to that of the quantum group, then the
inverse of the exchanged series is a twist for the exchanged coproduct.** -/
theorem isTwistedBy_trivialisation (h : IsExchangedComul Δ) :
    Published5.IsTwistedBy (trivialisation τ) Δ (legUnit ![some 1, some 0] F)⁻¹ := by
  intro a
  obtain ⟨u, rfl⟩ : ∃ u, mk D.a d u = a :=
    RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) a
  refine (square_comul h u).trans ?_
  rw [hs u, inv_inv, Units.eq_mul_inv_iff_mul_eq, flip_extend_twistComul_mul_swap,
    toPowerSeries_trivialisation, extend_envelopingComul]

/-- The quantum group has the exchanged coproduct. -/
theorem exists_isExchangedComul : ∃ Δ : FormalQuantumGroup D.a d →ₐ[k⟦X⟧]
    Hadic.completedTensor k (FormalQuantumGroup D.a d) (FormalQuantumGroup D.a d),
      IsExchangedComul Δ := by
  let e := AlgEquiv.ofBijective (square τ) (square_bijective τ)
  let Δ := e.symm.toAlgHom.comp ((Hadic.FormalSeries.extend (HAdic.twistComul
    (envelopingComul k (D.lieAlgebra k)) (legUnit ![some 1, some 0] F))).comp
      (trivialisation τ).toAlgHom)
  have hΔ : ∀ x : Free I k, square τ (Δ (mk D.a d (C x))) =
      Hadic.FormalSeries.toPowerSeries.symm
        (HAdic.flip (HAdic.extend (powerMap τ.series 2) (comul d x))) := fun x => by
    refine (e.apply_symm_apply _).trans (Hadic.FormalSeries.toPowerSeries.injective ?_)
    have hx := hs (C x)
    rw [HAdic.extend_apply_C] at hx
    rw [RingEquiv.apply_symm_apply, hx]
    change PowerSeries.extend _ (Hadic.FormalSeries.toPowerSeries
      (trivialisation τ (mk D.a d (C x)))) = _
    rw [toPowerSeries_trivialisation]
    exact (flip_extend_twistComul F _).symm
  have h (x : Free I k) (z) (hz : Hadic.FormalSeries.toPowerSeries (square τ z) =
      HAdic.flip (HAdic.extend (powerMap τ.series 2) (comul d x))) : Δ (mk D.a d (C x)) = z :=
    (square_bijective τ).1 ((hΔ x).trans ((RingEquiv.symm_apply_eq _).2 hz.symm))
  exact ⟨Δ, fun i => h _ _ (square_exchanged τ i).1, fun i => h _ _ (square_exchanged τ i).2.1,
    fun i => h _ _ (square_exchanged τ i).2.2⟩

end Links5.DeformationFunctor

end
