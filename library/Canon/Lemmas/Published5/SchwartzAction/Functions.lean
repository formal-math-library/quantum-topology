import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.MappingClassProduct
import Canon.Lemmas.Published5.QuantumFunctions
import Canon.Lemmas.Published5.SchwartzAction.Coordinates
import Canon.Lemmas.Published5.SchwartzAction.Phase
import Canon.Lemmas.Published5.SchwartzAction.Symmetry
import Canon.Lemmas.Published5.SchwartzAction.SymmetryAction

/-!
# The functions on the quantum moduli space as Laurent polynomials

## Main definitions

* `Published5.SchwartzAction.inverseChart T`: the expression of functions in the inverses of the
  coordinates of the triangulation `T`.
* `Published5.SchwartzAction.phaseHom c`: the value of the formal parameter at a phase.

## Main results

* `Published5.SchwartzAction.isGlued_inverseChart`: the expressions of one function are glued by
  mutations.
* `Published5.SchwartzAction.repr_inverseChart_star`: the conjugate of a function.
* `Published5.SchwartzAction.exists_functionAction`: the action of a symmetry of the Farey set on
  functions.
-/

open Complex FareySet FareySet.IdealTriangulation Skein Skein.QuantumTorus
open scoped LaurentPolynomial Real

noncomputable section

namespace Published5.SchwartzAction

section Phase

/-- The value of the formal parameter at the phase `exp (π i c)`. -/
def phaseHom (c : ℂ) : ℤ[T;T⁻¹] →+* ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 (cexp (π * c * I)) (exp_ne_zero _))

/-- The value of a monomial. -/
theorem phaseHom_C_mul_T (c : ℂ) (r n : ℤ) :
    phaseHom c (LaurentPolynomial.C r * LaurentPolynomial.T n) = r * cexp (n * (π * c * I)) := by
  rw [phaseHom, LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    ← Complex.exp_int_mul]
  rfl

/-- The value of the formal parameter is the given phase. -/
theorem phaseHom_formalParameter (c : ℂ) :
    phaseHom c (formalParameter : ℤ[T;T⁻¹]ˣ) = cexp (π * c * I) := by
  have h := phaseHom_C_mul_T c 1 1
  rw [map_one, one_mul] at h
  refine h.trans ?_
  simp

/-- The values of a Laurent polynomial depend holomorphically on the parameter. -/
theorem differentiable_phaseHom (a : ℤ[T;T⁻¹]) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun s => phaseHom (f s) a :=
  LaurentPolynomial.differentiable_eval₂
    (u := fun s => Units.mk0 (cexp (π * f s * I)) (exp_ne_zero _)) (by
      simp only [Units.val_mk0]
      fun_prop) a

/-- Inverting the formal parameter gives the conjugate values. -/
theorem phaseHom_invert (c : ℝ) (a : ℤ[T;T⁻¹]) :
    phaseHom c (LaurentPolynomial.invert a) = (starRingEnd ℂ) (phaseHom c a) :=
  LaurentPolynomial.eval₂_invert_eq_conj (by simp) (by simp [← exp_conj, ← Complex.exp_neg]) a

end Phase

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

/-- The coefficients of a Laurent polynomial in the inverse coordinates. -/
theorem repr_inverseHom (T : IdealTriangulation G p cusp ι)
    (a : T.InnerChekhovFock ℤ[T;T⁻¹] formalParameter) :
    (basis _ _).repr (inverseHom formalParameter T a) =
      ((basis _ _).repr a).mapDomain (-T.innerExtend) := by
  rw [coeff_eq_repr, coeff_eq_repr, inverseHom, coeff_map]

variable [DecidableEq ι]

/-- The expression of functions in the inverse coordinates of a triangulation. -/
def inverseChart (T : NondegenerateTriangulation G p cusp ι) :
    QuantumFunctions G p cusp ι →+* T.1.ChekhovFock ℤ[T;T⁻¹] formalParameter :=
  (inverseHom formalParameter T.1 : _ →+* _).comp (QuantumFunctions.chart T)

/-- The expressions of a function in the coordinates of all triangulations. -/
theorem isGlued_inverseChart (A : QuantumFunctions G p cusp ι) :
    IsGlued G p cusp ι formalParameter fun T => inverseChart T A := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι ℤ[T;T⁻¹] formalParameter
  have h : ∀ T T' : NondegenerateTriangulation G p cusp ι,
      Θ T.1 T'.1 (toFractionField _ _ (QuantumFunctions.chart T' A)) =
        toFractionField _ _ (QuantumFunctions.chart T A) := fun T T' => by
    rw [QuantumFunctions.toFractionField_chart, QuantumFunctions.toFractionField_chart]
    exact (quantumTeichmullerSpace.apply_eq hΘ A.1 T.1 T'.1).symm
  exact ⟨fun {T T' k} hk => exists_isQuantumXMutation_inverseHom T.2 T'.2 hk hΘ (h T T'),
    fun {T T' σ} hσ m => repr_inverseHom_reindex hσ hΘ (h T T') m⟩

/-- The expression of the conjugate of a function. -/
theorem repr_inverseChart_star (T : NondegenerateTriangulation G p cusp ι)
    (A : QuantumFunctions G p cusp ι) (m : ι → ℤ) :
    (basis _ _).repr (inverseChart T (star A)) m =
      LaurentPolynomial.invert ((basis _ _).repr (inverseChart T A) m) := by
  show (basis _ _).repr (inverseHom formalParameter T.1 (QuantumFunctions.chart T (star A))) m =
    LaurentPolynomial.invert
      ((basis _ _).repr (inverseHom formalParameter T.1 (QuantumFunctions.chart T A)) m)
  rw [repr_inverseHom, repr_inverseHom, QuantumFunctions.chart_star, LinearEquiv.apply_symm_apply,
    Finsupp.mapDomain_mapRange _ _ _ _ (map_add _), Finsupp.mapRange_apply]

/-- The expression in the inverse coordinates determines the function. -/
theorem inverseChart_injective (T : NondegenerateTriangulation G p cusp ι) :
    Function.Injective (inverseChart T) :=
  (inverseHom_injective _ _).comp (QuantumFunctions.chart_injective T)

/-- A symmetry of the Farey set acts on the functions on the quantum moduli space, and only in one
way. -/
theorem exists_functionAction (Φ : orderNormalizer G C) :
    ∃ ψ : QuantumFunctions G p cusp ι →+* QuantumFunctions G p cusp ι, Function.Surjective ψ ∧
      (∀ A, ψ (star A) = star (ψ A)) ∧ (∀ (T : NondegenerateTriangulation G p cusp ι) A m,
        (basis _ _).repr (inverseChart ⟨Φ • T.1, isNondegenerate_smul Φ T.2⟩ (ψ A)) m =
          (basis _ _).repr (inverseChart T A) m) ∧
      ∀ (_ : NondegenerateTriangulation G p cusp ι) {Ψ}, IsMappingClassAction formalParameter Φ Ψ →
        ∀ A A' : QuantumFunctions G p cusp ι, A'.1 = Ψ A.1 → A' = ψ A := by
  obtain ⟨Ψ, hΨ⟩ := exists_isMappingClassAction (G := G) (p := p) (cusp := cusp) (ι := ι)
    formalParameter Φ
  have hmem : ∀ A, A ∈ universallyLaurent G p cusp ι ↔ Ψ A ∈ universallyLaurent G p cusp ι :=
    fun A => (mem_seedLaurent_iff hΨ A).symm
  have hrepr : ∀ {Ψ : quantumTeichmullerSpace G p cusp ι formalParameter ≃ₐ[ℤ[T;T⁻¹]]
      quantumTeichmullerSpace G p cusp ι formalParameter},
      IsMappingClassAction formalParameter Φ Ψ →
      ∀ {A A' : QuantumFunctions G p cusp ι}, A'.1 = Ψ A.1 →
      ∀ (T : NondegenerateTriangulation G p cusp ι) m,
        (basis _ _).repr (inverseChart ⟨Φ • T.1, isNondegenerate_smul Φ T.2⟩ A') m =
          (basis _ _).repr (inverseChart T A) m := fun {Ψ} hΨ {A A'} h T m => by
    have hA := QuantumFunctions.toFractionField_chart ⟨Φ • T.1, isNondegenerate_smul Φ T.2⟩ A'
    rw [h] at hA
    exact repr_inverseHom_map (σ := 1) (reindex_one (Φ • T.1)).symm hΨ
      (QuantumFunctions.toFractionField_chart T A) hA m
  let ψ : QuantumFunctions G p cusp ι →+* QuantumFunctions G p cusp ι :=
    { toFun := fun A => ⟨Ψ A.1, (hmem _).1 A.2⟩
      map_one' := Subtype.ext (map_one Ψ)
      map_mul' := fun A B => Subtype.ext (map_mul Ψ A.1 B.1)
      map_zero' := Subtype.ext (map_zero Ψ)
      map_add' := fun A B => Subtype.ext (map_add Ψ A.1 B.1) }
  exact ⟨ψ, fun A => ⟨⟨Ψ.symm A.1, (hmem _).2 (by rw [Ψ.apply_symm_apply]; exact A.2)⟩,
    Subtype.ext (Ψ.apply_symm_apply _)⟩, fun A => Subtype.ext (map_innerConj _ _ hΨ A.1),
    fun T A m => hrepr hΨ rfl T m, fun T Ψ' hΨ' A A' h => inverseChart_injective _
      ((basis _ _).repr.injective (Finsupp.ext fun m =>
        (hrepr hΨ' h T m).trans (hrepr hΨ rfl T m).symm))⟩

end Published5.SchwartzAction
