import Canon.Other.Proofs.Lemmas.QuantumGroup.DeformationUnique
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Deformation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialise

/-!
# Quantum deformations by weight multiplicities

Over the ring of regular parameters every finite-dimensional module has a lattice with its weight
multiplicities, which becomes the module at the parameter one. Where the weight multiplicities
determine a weight representation, as over a field of characteristic zero off the roots of unity
and over formal power series at a parameter of constant term one, the representations with the
multiplicities of a module are therefore its deformations. In particular there is a deformation at
every complex parameter that is no root of unity.

## Main results

* `Canon.WeightRepresentation.isQuantumDeformation_of_finrank`
* `Canon.WeightRepresentation.isQuantumDeformation_of_finrank_series`
* `Canon.WeightRepresentation.exists_isQuantumDeformation_exp`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation

open QuantumGroup SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} {D : CartanDatum I}

/-- Over a principal ideal domain a weight representation has a basis of weight vectors. -/
theorem exists_weightBasis {X : Type} [AddCommGroup X] {R : RootDatum D X} {A : Type}
    [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] {p : Aˣ} (F : WeightRepresentation R p) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) A F.space) (wt : Fin n → X),
      ∀ j, b j ∈ F.weightSpace (wt j) := by
  classical
  obtain ⟨t, ht⟩ := F.exists_weights
  have hint : DirectSum.IsInternal fun μ : t => F.weightSpace μ := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨F.weightSpace_indep.comp Subtype.val_injective, eq_top_iff.2 ?_⟩
    rw [← F.iSup_weightSpace]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ ∈ t
    · exact le_iSup (fun μ : t => F.weightSpace μ) ⟨μ, hμ⟩
    · rw [ht μ hμ]
      exact bot_le
  let w := fun μ : t => Module.finBasis A (F.weightSpace μ)
  refine ⟨_, (hint.collectedBasis w).reindex (Fintype.equivFin _),
    fun j => ((Fintype.equivFin _).symm j).1, fun j => ?_⟩
  rw [Module.Basis.reindex_apply, hint.collectedBasis_coe]
  exact (w _ _).2

/-- Isomorphic representations are linearly equivalent, compatibly with all their data. -/
theorem exists_linearEquiv_of_iso {S : Type} [CommRing S] {q : Sˣ}
    {U W : WeightRepresentation D.weightLattice q} (f : U ≅ W) :
    ∃ φ : U.space ≃ₗ[S] W.space, (∀ i x, φ (U.E i x) = W.E i (φ x)) ∧
      (∀ i x, φ (U.F i x) = W.F i (φ x)) ∧ ∀ μ, ∀ x ∈ U.weightSpace μ, φ x ∈ W.weightSpace μ :=
  ⟨LinearEquiv.ofLinearMap f.hom.toLinearMap f.inv.toLinearMap
    (congrArg Hom.toLinearMap f.inv_hom_id) (congrArg Hom.toLinearMap f.hom_inv_id),
    f.hom.comm_E, f.hom.comm_F, f.hom.map_mem⟩

/-- An extension of scalars carried along a linear equivalence is a fibre. -/
theorem isFibre_of_linearEquiv {A : Type} [CommRing A] {p : Aˣ}
    (F : WeightRepresentation D.weightLattice p) {n : ℕ} (b : Module.Basis (Fin n) A F.space)
    (wt : Fin n → I → ℤ) (hb : ∀ j, b j ∈ F.weightSpace (wt j)) {T : Type} [CommRing T]
    [Algebra A T] {M : Type*} [AddCommGroup M] [Module T M] {e f : I → Module.End T M}
    {N : (I → ℤ) → Submodule T M} (φ : (F.baseChange T).space ≃ₗ[T] M)
    (he : ∀ i x, φ ((F.baseChange T).E i x) = e i (φ x))
    (hf : ∀ i x, φ ((F.baseChange T).F i x) = f i (φ x))
    (hN : ∀ μ, ∀ x ∈ (F.baseChange T).weightSpace μ, φ x ∈ N μ) :
    F.IsFibre b wt (algebraMap A T) e f N := by
  have key : ∀ x : F.space, φ ((1 : T) ⊗ₜ[A] x) =
      ∑ l, algebraMap A T (b.repr x l) • φ ((1 : T) ⊗ₜ[A] b l) := fun x => by
    conv_lhs => rw [← b.sum_repr x, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul T (b.repr x l), map_smul]
  refine ⟨(Algebra.TensorProduct.basis T b).map φ, fun j => ⟨?_, fun i => ?_⟩⟩ <;>
    simp only [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  · exact hN _ _ (F.tmul_mem_baseChangeWeightSpace T 1 (hb j))
  · exact ⟨(he i _).symm.trans (key _), (hf i _).symm.trans (key _)⟩

variable [DecidableEq I] {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V]

/-- A representation at the parameter one with the weight multiplicities of a module is that
module. -/
theorem exists_linearEquiv_of_finrank_eq (hD : D.IsFiniteType) {r : ℂˣ} (hr : r = 1)
    (U : WeightRepresentation D.weightLattice r)
    (h : ∀ μ, Module.finrank ℂ (U.weightSpace μ) =
      Module.finrank ℂ (lieWeightSpace (D := D) V μ)) :
    ∃ e : U.space ≃ₗ[ℂ] V, (∀ i x, e (U.E i x) = ⁅genE ℂ (Matrix.of D.a) i, e x⁆) ∧
      (∀ i x, e (U.F i x) = ⁅genF ℂ (Matrix.of D.a) i, e x⁆) ∧
      ∀ μ, ∀ x ∈ U.weightSpace μ, e x ∈ lieWeightSpace (D := D) V μ := by
  subst hr
  obtain ⟨f⟩ := (U.isSingularlyGenerated_of_retraction hD
      fun T => T.exists_retraction_one hD rfl).nonempty_iso hD
    ((ofLieModule V hD).isSingularlyGenerated_of_retraction hD
      fun T => T.exists_retraction_one hD rfl) h
  exact exists_linearEquiv_of_iso f

/-- A representation with the weight multiplicities of a module is a deformation of it, if the
sums of the powers of the parameter are units and the multiplicities determine the
representation. -/
theorem isQuantumDeformation_of_determined (hD : D.IsFiniteType) {S : Type} [CommRing S]
    [IsDomain S] [Algebra ℚ S] {q : Sˣ} (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hu : ∀ n : ℕ, IsUnit (∑ j ∈ Finset.range (n + 1), (q : S) ^ j))
    {W : WeightRepresentation D.weightLattice q}
    (hW : ∀ μ, Module.finrank S (W.weightSpace μ) =
      Module.finrank ℂ (lieWeightSpace (D := D) V μ))
    (hdet : ∀ U : WeightRepresentation D.weightLattice q,
      (∀ μ, Module.finrank S (U.weightSpace μ) = Module.finrank S (W.weightSpace μ)) →
        Nonempty (U ≅ W)) :
    IsQuantumDeformation V W := by
  have h1 : ∀ n : ℕ, IsUnit (∑ j ∈ Finset.range (n + 1), ((1 : ℂˣ) : ℂ) ^ j) :=
    fun n => isUnit_geom_of_pow_ne_one (Or.inl rfl) n
  obtain ⟨F, hF⟩ := exists_finrank_weightSpace_eq V hD regularVar_pow_ne_one (regularHom 1 h1)
    (congrArg Units.val (map_regularVar (1 : ℂˣ) h1))
  obtain ⟨n, b, wt, hb⟩ := F.exists_weightBasis
  refine ⟨hD, fun m hm => hq m (Nat.pos_of_ne_zero hm), RegularRing, inferInstance, inferInstance,
    regularVar, F, n, b, wt, hb, ⟨regularHom 1 h1,
      congrArg Units.val (map_regularVar (1 : ℂˣ) h1), ?_⟩,
    regularHom q hu, congrArg Units.val (map_regularVar q hu), ?_⟩
  · let := (regularHom (1 : ℂˣ) h1).toAlgebra
    obtain ⟨φ, hE, hF', hw⟩ := exists_linearEquiv_of_finrank_eq (V := V) hD
      (map_regularVar (1 : ℂˣ) h1) (F.baseChange ℂ) fun μ =>
        (F.finrank_baseChangeWeightSpace ℂ μ).trans (hF μ)
    exact F.isFibre_of_linearEquiv b wt hb φ hE hF' hw
  · let := (regularHom q hu).toAlgebra
    have key : ∀ {r : Sˣ}, r = q → ∀ U : WeightRepresentation D.weightLattice r,
        (∀ μ, Module.finrank S (U.weightSpace μ) = Module.finrank S (W.weightSpace μ)) →
        ∃ φ : U.space ≃ₗ[S] W.space, (∀ i x, φ (U.E i x) = W.E i (φ x)) ∧
          (∀ i x, φ (U.F i x) = W.F i (φ x)) ∧
          ∀ μ, ∀ x ∈ U.weightSpace μ, φ x ∈ W.weightSpace μ := by
      rintro r rfl U hU
      exact exists_linearEquiv_of_iso (hdet U hU).some
    obtain ⟨φ, hE, hF', hw⟩ := key (map_regularVar q hu) (F.baseChange S) fun μ =>
      ((F.finrank_baseChangeWeightSpace S μ).trans (hF μ)).trans (hW μ).symm
    exact F.isFibre_of_linearEquiv b wt hb φ hE hF' hw

/-- Over a field of characteristic zero, off the roots of unity, the weight multiplicities of a
module make a deformation. -/
theorem isQuantumDeformation_of_finrank (hD : D.IsFiniteType) {S : Type} [Field S] [CharZero S]
    {q : Sˣ} (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {W : WeightRepresentation D.weightLattice q}
    (hW : ∀ μ, Module.finrank S (W.weightSpace μ) =
      Module.finrank ℂ (lieWeightSpace (D := D) V μ)) :
    IsQuantumDeformation V W :=
  isQuantumDeformation_of_determined hD hq (isUnit_geom_of_pow_ne_one (Or.inr hq)) hW
    fun U hU => nonempty_iso_of_finrank_eq hD hq U W hU

/-- Over formal power series, at a parameter off the roots of unity with constant term one, the
weight multiplicities of a module make a deformation. -/
theorem isQuantumDeformation_of_finrank_series (hD : D.IsFiniteType) {k : Type} [Field k]
    [CharZero k] {q : (PowerSeries k)ˣ} (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hq1 : PowerSeries.constantCoeff (q : PowerSeries k) = 1)
    {W : WeightRepresentation D.weightLattice q}
    (hW : ∀ μ, Module.finrank (PowerSeries k) (W.weightSpace μ) =
      Module.finrank ℂ (lieWeightSpace (D := D) V μ)) :
    IsQuantumDeformation V W := by
  refine isQuantumDeformation_of_determined hD hq (fun n => ?_) hW
    fun U hU => nonempty_iso_of_finrank_eq_series hD hq hq1 U W hU
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sum]
  simpa [hq1] using Nat.cast_add_one_ne_zero (R := k) n

variable (V) in
/-- At a complex parameter that is no root of unity every finite-dimensional module of the Lie
algebra has a deformation. -/
theorem exists_isQuantumDeformation_complex (hD : D.IsFiniteType) {q : ℂˣ}
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    ∃ W : WeightRepresentation D.weightLattice q, IsQuantumDeformation V W := by
  obtain ⟨F, hF⟩ := exists_finrank_weightSpace_eq V hD regularVar_pow_ne_one
    (regularHom 1 fun n => isUnit_geom_of_pow_ne_one (Or.inl rfl) n)
    (congrArg Units.val (map_regularVar (1 : ℂˣ)
      fun n => isUnit_geom_of_pow_ne_one (Or.inl rfl) n))
  let := (regularHom q fun n => isUnit_geom_of_pow_ne_one (Or.inr hq) n).toAlgebra
  have key : ∀ {p : ℂˣ}, p = q → ∀ A : WeightRepresentation D.weightLattice p,
      (∀ μ, Module.finrank ℂ (A.weightSpace μ) =
        Module.finrank ℂ (lieWeightSpace (D := D) V μ)) →
      ∃ W : WeightRepresentation D.weightLattice q, IsQuantumDeformation V W := by
    rintro p rfl A hA
    exact ⟨A, isQuantumDeformation_of_finrank hD hq hA⟩
  exact key (map_regularVar q _) (F.baseChange ℂ) fun μ =>
    (F.finrank_baseChangeWeightSpace ℂ μ).trans (hF μ)

variable (V) in
/-- At `q = exp (ℏ / 2)` for `ℏ` outside `πiℚ` every finite-dimensional module of the Lie algebra
has a deformation. -/
theorem exists_isQuantumDeformation_exp (hD : D.IsFiniteType) {ℏ : ℂ}
    (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r) :
    ∃ W : WeightRepresentation D.weightLattice
      (Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _)), IsQuantumDeformation V W :=
  exists_isQuantumDeformation_complex V hD (exp_half_pow_ne_one hℏ)

end Canon.WeightRepresentation

end
