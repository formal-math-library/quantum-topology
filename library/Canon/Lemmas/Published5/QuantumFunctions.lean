import Canon.Published5.QuantumFunctions
import Canon.QuantumTeichmuller.MappingClassAction

/-!
# The ring of functions on the quantum moduli space

The functions on the quantum moduli space of a surface are a ∗-ring.  A function is a Laurent
polynomial in the coordinates of every triangulation, and it is determined by any one of them.

## Main definitions

* `Published5.QuantumFunctions.parameter`: the parameter `q` as a function.
* `Published5.QuantumFunctions.chart T`: the expression of functions in the coordinates of `T`.
-/

open FareySet FareySet.IdealTriangulation Skein Skein.QuantumTorus
open scoped LaurentPolynomial

noncomputable section

namespace Published5

section Conjugation

open MulOpposite

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [IsDomain R]
  {κ : Rˣ} {σ : R →+* R} (hσσ : Function.Involutive σ) (hσ : σ (κ : R) = ((κ⁻¹ : Rˣ) : R))
  [DecidableEq ι]

/-- Mapping classes commute with the conjugation. -/
theorem map_innerConj {φ : orderNormalizer G C}
    {Ψ : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ}
    (hΨ : IsMappingClassAction κ φ Ψ) (x : quantumTeichmullerSpace G p cusp ι κ) :
    Ψ ⟨_, innerConj_mem hσσ hσ x⟩ = ⟨_, innerConj_mem hσσ hσ (Ψ x)⟩ := by
  obtain ⟨B, hB, hB'⟩ := hΨ
  have key (U : IdealTriangulation G p cusp ι) : innerConjEquiv hσσ hσ (B U) = B U :=
    algEquiv_ext_innerFractionGen fun i hi => by
      have hi' : (U.map φ).IsInnerEdge i := (isInnerEdge_smul_iff φ U i).2 hi
      change unop (innerConj hσσ hσ _ (B U (unop (innerConj hσσ hσ U _)))) = _
      rw [innerConj_innerFractionGen, unop_op, hB U i hi hi', innerConj_innerFractionGen, unop_op]
  refine Subtype.ext (funext fun T => ?_)
  obtain ⟨U, rfl⟩ : ∃ U : IdealTriangulation G p cusp ι, U.map φ = T :=
    ⟨φ⁻¹ • T, smul_inv_smul φ T⟩
  rw [hB']
  change B U (unop (innerConj hσσ hσ U (x.1 U))) = unop (innerConj hσσ hσ _ ((Ψ x).1 (U.map φ)))
  rw [hB', ← DFunLike.congr_fun (key U)]
  change unop (innerConj hσσ hσ _ (B U (unop (innerConj hσσ hσ U _)))) = _
  rw [innerConj_innerConj]

end Conjugation

namespace QuantumFunctions

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The functions are a ∗-ring. -/
instance : StarRing (QuantumFunctions G p cusp ι) where
  star A := ⟨conj A.1, fun T ks => innerConj_mem_seedLaurent _ _ (A.2 T ks)⟩
  star_involutive A := Subtype.ext (Subtype.ext (funext fun T =>
    innerConj_innerConj _ _ T (A.1.1 T)))
  star_mul A B := Subtype.ext (Subtype.ext (funext fun T =>
    congrArg MulOpposite.unop (map_mul (innerConj _ _ T) (A.1.1 T) (B.1.1 T))))
  star_add A B := Subtype.ext (Subtype.ext (funext fun T =>
    congrArg MulOpposite.unop (map_add (innerConj _ _ T) (A.1.1 T) (B.1.1 T))))

/-- The parameter `q` as a function. -/
def parameter : QuantumFunctions G p cusp ι :=
  ⟨(LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • 1, fun _ _ => Subalgebra.smul_mem _ (one_mem _) _⟩

/-- In the coordinates of a triangulation a function is a Laurent polynomial. -/
theorem exists_toFractionField_eq (A : QuantumFunctions G p cusp ι)
    (T : NondegenerateTriangulation G p cusp ι) :
    ∃ a : T.1.InnerChekhovFock ℤ[T;T⁻¹] formalParameter,
      toFractionField formalParameter T.1.edgeFormInner a = A.1.1 T.1 :=
  (seedLaurent_nil (κ := formalParameter) T.1).le (A.2 T [])

/-- The expression of functions in the coordinates of a triangulation. -/
def chart (T : NondegenerateTriangulation G p cusp ι) :
    QuantumFunctions G p cusp ι →+* T.1.InnerChekhovFock ℤ[T;T⁻¹] formalParameter where
  toFun A := (A.exists_toFractionField_eq T).choose
  map_one' := toFractionField_injective
    ((exists_toFractionField_eq 1 T).choose_spec.trans (map_one _).symm)
  map_mul' A B := toFractionField_injective
    ((exists_toFractionField_eq (A * B) T).choose_spec.trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (A.exists_toFractionField_eq T).choose_spec
        (B.exists_toFractionField_eq T).choose_spec)).symm)
  map_zero' := toFractionField_injective
    ((exists_toFractionField_eq 0 T).choose_spec.trans (map_zero _).symm)
  map_add' A B := toFractionField_injective
    ((exists_toFractionField_eq (A + B) T).choose_spec.trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (A.exists_toFractionField_eq T).choose_spec
        (B.exists_toFractionField_eq T).choose_spec)).symm)

/-- The chart gives the representative in the fraction algebra. -/
theorem toFractionField_chart (T : NondegenerateTriangulation G p cusp ι)
    (A : QuantumFunctions G p cusp ι) :
    toFractionField formalParameter T.1.edgeFormInner (chart T A) = A.1.1 T.1 :=
  (A.exists_toFractionField_eq T).choose_spec

/-- The chart is the only Laurent polynomial with this property. -/
theorem chart_eq {T : NondegenerateTriangulation G p cusp ι} {A : QuantumFunctions G p cusp ι}
    {a : T.1.InnerChekhovFock ℤ[T;T⁻¹] formalParameter}
    (ha : toFractionField formalParameter T.1.edgeFormInner a = A.1.1 T.1) : chart T A = a :=
  toFractionField_injective ((toFractionField_chart T A).trans ha.symm)

/-- A function is determined by its expression in one triangulation. -/
theorem chart_injective (T : NondegenerateTriangulation G p cusp ι) :
    Function.Injective (chart T) := fun A B h =>
  Subtype.ext (quantumTeichmullerSpace.ext_of_apply_eq T.1 ((toFractionField_chart T A).symm.trans
    ((congrArg _ h).trans (toFractionField_chart T B))))

/-- The conjugate of a function in the fraction algebra of a triangulation. -/
theorem star_apply (A : QuantumFunctions G p cusp ι) (T : IdealTriangulation G p cusp ι) :
    (star A).1.1 T = MulOpposite.unop (innerConj (κ := formalParameter)
      (σ := LaurentPolynomial.invert.toRingHom) LaurentPolynomial.involutive_invert
      (LaurentPolynomial.invert_T 1) T (A.1.1 T)) :=
  rfl

/-- Conjugation fixes the monomials and inverts `q`. -/
theorem chart_star (T : NondegenerateTriangulation G p cusp ι) (A : QuantumFunctions G p cusp ι) :
    chart T (star A) = (basis formalParameter T.1.edgeFormInner).repr.symm
      (((basis formalParameter T.1.edgeFormInner).repr (chart T A)).mapRange
        LaurentPolynomial.invert (map_zero _)) := by
  refine chart_eq ?_
  have h := unop_innerConj_toFractionField (κ := formalParameter)
    (σ := LaurentPolynomial.invert.toRingHom)
    LaurentPolynomial.involutive_invert (LaurentPolynomial.invert_T 1) T.1 (chart T A)
  rw [star_apply, ← toFractionField_chart]
  exact h.symm

end QuantumFunctions

end Published5
