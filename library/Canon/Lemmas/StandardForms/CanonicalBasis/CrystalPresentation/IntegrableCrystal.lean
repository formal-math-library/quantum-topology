/-
The crystal basis of a module isomorphic to `V(λ)`.
-/
import Canon.Crystal.HighestWeight
import Canon.Crystal.WeightLatticeCrystal
import Canon.Lemmas.Crystal.Loop.OutputTransport
import Canon.Lemmas.Crystal.TorusCrystal
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.StandardForms.CanonicalBasis.CrystalPresentation.CrystalTransport
import Canon.Lemmas.StandardForms.CanonicalBasis.CrystalPresentation.Presentation

/-!
# The crystal basis of a module isomorphic to `V(λ)`

An isomorphism of a module `M` with `V(λ)` commutes with Kashiwara's operators, as both modules
are integrable.  The crystal basis `(L(λ), B(λ))` of `V(λ)`, given by the grand loop for every
index set, is therefore carried to `M`.

## Main results

* `StandardForms.CanonicalBasis.CrystalPresentation.isCrystalBasis_crystal`: the crystal basis of
  `V(λ)`, also for an empty index set.
* `StandardForms.CanonicalBasis.CrystalPresentation.map_kashiwaraE`,
  `StandardForms.CanonicalBasis.CrystalPresentation.map_kashiwaraF`: the commutation.
* `StandardForms.CanonicalBasis.CrystalPresentation.crystal_transport`: the lattice, the classes
  and the crystal basis of `M`.
-/

namespace StandardForms.CanonicalBasis.CrystalPresentation

open scoped Pointwise
open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] {W : WeightLattice C P}
variable {lam : P} {hlam : W.IsDominant lam}

/-- `(L(λ), B(λ))` is a crystal basis of `V(λ)`, for every index set. -/
theorem isCrystalBasis_crystal (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam) :
    W.IsCrystalBasis (IntegrableModule W lam hlam) (IntegrableModule.crystalLattice W lam hlam)
      (IntegrableModule.crystal W lam hlam) := by
  rw [WeightLattice.IsCrystalBasis, isCrystalBasis_iff_ambient]
  refine IntegrableModule.crystal_induction W lam hlam (motive := fun L B =>
    Crystal.IsCrystalBasis _ _ _ L (Crystal.toAmbient L '' B)) ?_
  rw [IntegrableModule.kashiwaraE_eq, IntegrableModule.kashiwaraF_eq]
  have h := ((IntegrableModule.RootForm.loopOutput C).basis
    (IntegrableModule.labels W lam)).mono_weight
    (W' := weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum (IntegrableModule W lam hlam))
    fun ν => ⟨_, IntegrableModule.weightSpace_le_uq_weightSpace C
      (IntegrableModule.labels W lam) W.torusDatum
      (IntegrableModule.eval_torus_root W lam hlam) ν⟩
  rw [← IntegrableModule.RootForm.image_toAmbient_crystal] at h
  exact h

section Transport

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum) M]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum) M]

/-- An isomorphism with `V(λ)` commutes with `ẽ_i`. -/
theorem map_kashiwaraE
    (φ : M ≃ₗ[Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum]
      IntegrableModule W lam hlam) (i : I) (x : M) :
    φ (W.kashiwaraE M i x) = W.kashiwaraE (IntegrableModule W lam hlam) i (φ x) :=
  (Uq.kashiwaraE_map i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) (isTypeOne_of_linearEquiv φ)
    (exists_E_pow_smul_eq_zero_of_linearEquiv φ i) (exists_F_pow_smul_eq_zero_of_linearEquiv φ i)
    (IntegrableModule.isTypeOne_torus W lam hlam)
    (IntegrableModule.exists_torus_E_pow_smul_eq_zero W lam hlam i)
    (IntegrableModule.exists_torus_F_pow_smul_eq_zero W lam hlam i) φ.toLinearMap x).symm

/-- An isomorphism with `V(λ)` commutes with `f̃_i`. -/
theorem map_kashiwaraF
    (φ : M ≃ₗ[Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum]
      IntegrableModule W lam hlam) (i : I) (x : M) :
    φ (W.kashiwaraF M i x) = W.kashiwaraF (IntegrableModule W lam hlam) i (φ x) :=
  (Uq.kashiwaraF_map i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) (isTypeOne_of_linearEquiv φ)
    (exists_E_pow_smul_eq_zero_of_linearEquiv φ i) (exists_F_pow_smul_eq_zero_of_linearEquiv φ i)
    (IntegrableModule.isTypeOne_torus W lam hlam)
    (IntegrableModule.exists_torus_E_pow_smul_eq_zero W lam hlam i)
    (IntegrableModule.exists_torus_F_pow_smul_eq_zero W lam hlam i) φ.toLinearMap x).symm

/-- An isomorphism with `V(λ)` sending `v` to `v_λ` carries the lattice of the monomials
`f̃_{i₁} ⋯ f̃_{iᵣ} v` onto `L(λ)`; it induces a bijection of the classes modulo `q` that carries
the nonzero classes of the monomials onto `B(λ)`; and these form a crystal basis of `M`. -/
theorem crystal_transport [Module ℚ M] {v : M}
    (φ : M ≃ₗ[Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum]
      IntegrableModule W lam hlam)
    (hφ : φ v = IntegrableModule.vector W lam hlam)
    (L : Submodule Crystal.regularAtZero M)
    (hL : L = Submodule.span Crystal.regularAtZero
      (Set.range fun l : List I => (l.map (W.kashiwaraF M)).prod v))
    (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))
    (hB : B = {b | b ≠ 0 ∧ ∃ l : List I, ∃ x : L,
      (x : M) = (l.map (W.kashiwaraF M)).prod v ∧ Submodule.Quotient.mk x = b}) :
    φ '' L = IntegrableModule.crystalLattice W lam hlam ∧
      (∃ π : (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ≃
          (↥(IntegrableModule.crystalLattice W lam hlam) ⧸
            Submodule.comap (IntegrableModule.crystalLattice W lam hlam).subtype
              ((RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam)),
        (∀ (x : L) (y : IntegrableModule.crystalLattice W lam hlam), φ x = y →
          π (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
        Set.BijOn π B (IntegrableModule.crystal W lam hlam)) ∧
      W.IsCrystalBasis M L B := by
  let ψ : M ≃ₗ[RatFunc ℚ] IntegrableModule W lam hlam := φ.restrictScalars (RatFunc ℚ)
  have hmap : L.map (ψ.toLinearMap.restrictScalars Crystal.regularAtZero) =
      IntegrableModule.crystalLattice W lam hlam := by
    rw [hL]
    refine (map_span_range_monomial ψ (W.kashiwaraF M)
      (W.kashiwaraF (IntegrableModule W lam hlam)) (map_kashiwaraF φ) v).trans ?_
    rw [show ψ v = IntegrableModule.vector W lam hlam from hφ]
    rfl
  obtain ⟨π, hπ⟩ := exists_classEquiv ψ hmap
  have himage : π '' B = IntegrableModule.crystal W lam hlam := by
    rw [hB]
    refine (classEquiv_image_monomialClasses ψ (W.kashiwaraF M)
      (W.kashiwaraF (IntegrableModule W lam hlam)) (map_kashiwaraF φ) v hmap π hπ).trans ?_
    rw [show ψ v = IntegrableModule.vector W lam hlam from hφ]
    rfl
  refine ⟨?_, ⟨π.toEquiv, hπ, ?_⟩, ?_⟩
  · rw [← hmap]
    rfl
  · rw [← himage]
    exact π.injective.injOn.bijOn_image
  · exact isCrystalBasis_of_linearEquiv φ (map_kashiwaraE φ) (map_kashiwaraF φ) hmap π hπ himage
      (isCrystalBasis_crystal W lam hlam)

end Transport

end StandardForms.CanonicalBasis.CrystalPresentation
