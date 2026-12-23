/-
Shapiro's lemma for the group ring of a quotient group, with twisted coefficients.
-/
import Canon.Lemmas.TwistedAlexander.Group
import Canon.Lemmas.TwistedAlexander.Shapiro
import Canon.Lemmas.TwistedAlexander.CoveringShapiro

/-!
# Twisted coefficients in the group ring of a quotient

Let `φ : π → ℤ` be a homomorphism of groups, `α : π → G` a surjective homomorphism and `R` a
commutative ring. The group `π` acts on `R[G][t^{±1}] = R[t^{±1}] ⊗_R R[G]` by
`g • (p ⊗ x) = t^{φ(g)} p ⊗ α(g) x`. As a `π`-set the group `G` is the set of the cosets of the
kernel of `α`, so by Shapiro's lemma the homology of `π` with these coefficients is the homology
of the kernel of `α` with coefficients in `R[t^{±1}]`, twisted by the restriction of `φ`, as
modules over `R[t^{±1}]` and in every degree.

* `TwistedAlexanderB.groupModuleTrivialEquiv`: the homology with coefficients in
  `R[t^{±1}] ⊗_R R` for the trivial representation on `R` is the homology with coefficients in
  `R[t^{±1}]`, on which `g` acts as multiplication by `t^{φ(g)}`.
* `TwistedAlexanderB.groupModuleLeftRegularEquiv`: the homology of `π` with coefficients in
  `R[G][t^{±1}]` is the homology of the kernel of `α` with coefficients in `R[t^{±1}]`.
* `TwistedAlexanderB.nonempty_groupModule_leftRegular_linearEquiv`: the same over the integers,
  as the existence of an isomorphism.
-/

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

noncomputable section

namespace TwistedAlexanderB

variable {π R : Type} [Group π] [CommRing R] (φ : π →* Multiplicative ℤ)

/-- The homology of `π` with coefficients in `R[t^{±1}] ⊗_R R`, for the trivial representation on
`R` and the class `φ`, is the homology with coefficients in `R[t^{±1}]`, on which `g` acts as
multiplication by `t^{φ(g)}`. -/
def groupModuleTrivialEquiv (n : ℕ) :
    groupModule φ (Representation.trivial R π R) n ≃ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (weightRep (R := R) φ)) n :=
  (groupHomology.mapIso (A := Rep.of (coefficientRep φ (Representation.trivial R π R)))
    (B := Rep.of (weightRep (R := R) φ)) (MulEquiv.refl π)
    (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]) (fun g => by
      refine LinearMap.ext fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul p r =>
        change TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]
            (coefficientRep φ (Representation.trivial R π R) g (p ⊗ₜ[R] r))
          = weightRep φ g (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]
            (p ⊗ₜ[R] r))
        rw [coefficientRep_apply_tmul, Representation.trivial_apply,
          TensorProduct.AlgebraTensorModule.rid_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
          weightRep_apply, mul_smul_comm]) n).toLinearEquiv

variable {G : Type} [Group G] (α : π →* G)

/-- The group ring of the cosets of the kernel of a surjection `α : π → G` is the group ring of
`G`, as representations of `π` with the class `φ`. -/
def cosetKerRepEquiv (hα : Function.Surjective α) :
    (coefficientRep φ (Representation.ofMulAction R π (π ⧸ α.ker))).Equiv
      (coefficientRep φ ((Representation.leftRegular R G).comp α)) :=
  coefficientRepEquiv φ (MonoidAlgebra.mapDomainLinearEquiv R R
    (QuotientGroup.quotientKerEquivOfSurjective α hα).toEquiv) (fun g v => by
      induction v using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero]
      | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
      | single x r =>
        induction x using QuotientGroup.induction_on with
        | H z =>
          rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomainLinearEquiv_single,
            MonoidAlgebra.mapDomainLinearEquiv_single, MonoidHom.comp_apply,
            Representation.ofMulAction_single, MulAction.Quotient.smul_mk]
          change MonoidAlgebra.single (α (g * z)) r = MonoidAlgebra.single (α g • α z) r
          rw [map_mul, smul_eq_mul])

/-- **Shapiro's lemma for a surjection onto a group.**  For a surjective homomorphism
`α : π → G`, the homology of `π` with coefficients in `R[G][t^{±1}]`, on which `g` acts by
`g • (p ⊗ x) = t^{φ(g)} p ⊗ α(g) x`, is the homology of the kernel of `α` with coefficients in
`R[t^{±1}]`, twisted by the restriction of `φ`; in every degree. -/
def groupModuleLeftRegularEquiv (hα : Function.Surjective α) (n : ℕ) :
    groupModule φ ((Representation.leftRegular R G).comp α) n ≃ₗ[R[T;T⁻¹]]
      groupModule (φ.comp α.ker.subtype) (Representation.trivial R ↥α.ker R) n :=
  ((groupHomology.mapIso
        (A := Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ α.ker))))
        (B := Rep.of (coefficientRep φ ((Representation.leftRegular R G).comp α)))
        (MulEquiv.refl π) (cosetKerRepEquiv φ α hα).toLinearEquiv
        (cosetKerRepEquiv φ α hα).isIntertwining' n).toLinearEquiv.symm ≪≫ₗ
      cosetHomologyEquiv φ α.ker
        (coefficientRep φ (Representation.ofMulAction R π (π ⧸ α.ker)))
        (fun g p x => by rw [coefficientRep_apply_tmul, Representation.ofMulAction_single]) n) ≪≫ₗ
    (groupModuleTrivialEquiv (φ.comp α.ker.subtype) n).symm

/-- For a surjection `α : π → G` the homology of `π` with coefficients in `ℤ[G][t^{±1}]` is the
homology of the kernel of `α` with coefficients in `ℤ[t^{±1}]`, twisted by the restriction of
`φ`. -/
theorem nonempty_groupModule_leftRegular_linearEquiv {π : Type} [Group π]
    (φ : π →* Multiplicative ℤ) {G : Type} [Group G] (α : π →* G) (hα : Function.Surjective α)
    (i : ℕ) :
    Nonempty (groupModule φ ((Representation.leftRegular ℤ G).comp α) i ≃ₗ[ℤ[T;T⁻¹]]
      groupModule (φ.comp α.ker.subtype) (Representation.trivial ℤ ↥α.ker ℤ) i) :=
  ⟨groupModuleLeftRegularEquiv φ α hα i⟩

end TwistedAlexanderB
