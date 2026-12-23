import Canon.ClassicalLanglands.DModule.OrderFiltration
import Canon.ClassicalLanglands.DModule.TopForm
import Canon.Lemmas.SatakeTheory.DModuleFoundations.OperatorSheaf

/-!
# The sheaf of vector fields

The vector fields on an open are the differential operators of order at most one that kill `1`.
On an affine open they are the derivations of the functions, they glue along open covers, and the
operators of order at most one are the sums of a function and a vector field in a unique way.

## Main results

* `ClassicalLanglands.vectorFieldsEquivDerivation`: `T_X(U) ≃ Der_k(O_X(U))` for an affine `U`.
* `ClassicalLanglands.existsUnique_vectorField_gluing`: vector fields form a sheaf.
* `ClassicalLanglands.orderOneEquiv`: `F₁ D_X(U) = O_X(U) ⊕ T_X(U)`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

/-- An operator of order at most one that kills `1` obeys the Leibniz rule. -/
theorem leibniz_of_isDifferentialOperatorLE_one {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {P : Module.End k A} (h : IsDifferentialOperatorLE A 1 P) (h1 : P 1 = 0)
    (a b : A) : P (a * b) = a * P b + b * P a := by
  have h' := h a b 1
  simp only [scalarCommutator_apply, smul_eq_mul, mul_one, h1, mul_zero, sub_zero] at h'
  linear_combination h'

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- The vector fields are the operators of order at most one that kill `1`. -/
theorem mem_vectorFields_iff {P : differentialOperatorsOn X U} :
    P ∈ vectorFields X U ↔ P ∈ orderFiltration X U 1 ∧ P.1 ⟨U, le_rfl⟩ 1 = 0 := by
  refine ⟨fun h => ⟨fun V a b m => ?_, ?_⟩, fun ⟨h, h1⟩ V a b => ?_⟩
  · simp only [scalarCommutator_apply, smul_eq_mul, h V]
    ring
  · simpa using h ⟨U, le_rfl⟩ 1 1
  · refine leibniz_of_isDifferentialOperatorLE_one (h V) ?_ a b
    rw [← map_one (restrictSections X V.2), ← P.2.1 ⟨U, le_rfl⟩ V V.2, h1, map_zero]

/-- The derivation of the functions given by a vector field. -/
def toDerivation (U : X.left.Opens) :
    vectorFields X U →ₗ[Γ(X.left, U)] Derivation k Γ(X.left, U) Γ(X.left, U) where
  toFun θ := Derivation.mk' (vectorFieldApply θ) fun a b => vectorFieldApply_mul θ a b
  map_add' _ _ := rfl
  map_smul' a θ := Derivation.ext fun b => mulOn_apply_self a (vectorFieldApply θ b)

theorem bijective_toDerivation (hU : IsAffineOpen U) : Function.Bijective (toDerivation U) := by
  refine ⟨fun θ ψ h => Subtype.ext (Subtype.ext ((bijOn_eval_of_isAffineOpen hU).injOn θ.1.2 ψ.1.2
    (LinearMap.ext fun a => DFunLike.congr_fun h a))), fun D => ?_⟩
  let P := (operatorsOnAffine hU).symm ⟨D, 1, D.isDifferentialOperatorLE_one⟩
  have hP : P.1 ⟨U, le_rfl⟩ = (D : Γ(X.left, U) →ₗ[k] Γ(X.left, U)) :=
    congrArg Subtype.val ((operatorsOnAffine hU).apply_symm_apply _)
  refine ⟨⟨P, mem_vectorFields_iff.2 ⟨isDifferentialOperatorLE_of_isAffineOpen hU P ?_, ?_⟩⟩,
    Derivation.ext fun a => LinearMap.congr_fun hP a⟩
  · rw [hP]
    exact D.isDifferentialOperatorLE_one
  · rw [hP]
    exact D.map_one_eq_zero

/-- On an affine open the vector fields are the derivations of the functions. -/
def vectorFieldsEquivDerivation (hU : IsAffineOpen U) :
    vectorFields X U ≃ₗ[Γ(X.left, U)] Derivation k Γ(X.left, U) Γ(X.left, U) :=
  LinearEquiv.ofBijective (toDerivation U) (bijective_toDerivation hU)

@[simp]
theorem vectorFieldsEquivDerivation_apply (hU : IsAffineOpen U) (θ : vectorFields X U)
    (a : Γ(X.left, U)) : vectorFieldsEquivDerivation hU θ a = vectorFieldApply θ a :=
  rfl

/-- Vector fields on the members of an open cover which agree on the overlaps are the restrictions
of exactly one vector field. -/
theorem existsUnique_vectorField_gluing {ι : Type u} (V : ι → X.left.Opens)
    (θ : ∀ i, vectorFields X (V i))
    (h : ∀ i j, restrictVectorField (inf_le_left : V i ⊓ V j ≤ V i) (θ i) =
      restrictVectorField inf_le_right (θ j)) :
    ∃! ψ : vectorFields X (iSup V), ∀ i, restrictVectorField (le_iSup V i) ψ = θ i := by
  obtain ⟨(P : differentialOperatorsOn X (iSup V)), hP, huniq⟩ :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).1 (differentialOperatorPresheaf_isSheaf X)
      V (fun i => (θ i).1) fun i j => congrArg Subtype.val (h i j)
  refine ⟨⟨P, fun W a b => ?_⟩, fun i => Subtype.ext (hP i),
    fun ψ hψ => Subtype.ext (huniq ψ.1 fun i => congrArg Subtype.val (hψ i))⟩
  refine X.left.sheaf.eq_of_locally_eq' (fun i => W.1 ⊓ V i) W.1 (fun i => homOfLE inf_le_left)
    (by rw [← inf_iSup_eq]; exact le_inf le_rfl W.2) _ _ fun i => ?_
  have hi (s : Γ(X.left, W.1)) : restrictSections X (inf_le_left : W.1 ⊓ V i ≤ W.1) (P.1 W s) =
      (θ i).1.1 ⟨W.1 ⊓ V i, inf_le_right⟩ (restrictSections X inf_le_left s) :=
    (P.2.1 W ⟨W.1 ⊓ V i, inf_le_left.trans W.2⟩ inf_le_left s).trans
      (congrArg (fun Q : differentialOperatorsOn X (V i) => Q.1 ⟨W.1 ⊓ V i, inf_le_right⟩ _) (hP i))
  have e := (θ i).2 ⟨W.1 ⊓ V i, inf_le_right⟩ (restrictSections X inf_le_left a)
    (restrictSections X inf_le_left b)
  rwa [← hi, ← hi, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← hi] at e

/-- The operators of order at most one are the sums of a function and a vector field. -/
def orderOneEquiv (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    Γ(X.left, U) × vectorFields X U ≃+ orderFiltration X U 1 where
  toFun p := ⟨mulOn X U p.1 + p.2.1, add_mem
    (orderFiltration_mono zero_le_one fun V => IsDifferentialOperatorLE.lsmul _)
    (mem_vectorFields_iff.1 p.2.2).1⟩
  invFun P := (P.1.1 ⟨U, le_rfl⟩ 1, ⟨P.1 - mulOn X U (P.1.1 ⟨U, le_rfl⟩ 1),
    mem_vectorFields_iff.2 ⟨sub_mem P.2
      (orderFiltration_mono zero_le_one fun V => IsDifferentialOperatorLE.lsmul _), by
        change P.1.1 ⟨U, le_rfl⟩ 1 - (mulOn X U (P.1.1 ⟨U, le_rfl⟩ 1)).1 ⟨U, le_rfl⟩ 1 = 0
        rw [mulOn_apply_self, mul_one, sub_self]⟩⟩)
  left_inv p := by
    have h : (mulOn X U p.1 + p.2.1).1 ⟨U, le_rfl⟩ 1 = p.1 := by
      change (mulOn X U p.1).1 ⟨U, le_rfl⟩ 1 + p.2.1.1 ⟨U, le_rfl⟩ 1 = p.1
      rw [mulOn_apply_self, (mem_vectorFields_iff.1 p.2.2).2, mul_one, add_zero]
    exact Prod.ext h (Subtype.ext ((congrArg (fun a => mulOn X U p.1 + p.2.1 - mulOn X U a) h).trans
      (add_sub_cancel_left (mulOn X U p.1) p.2.1)))
  right_inv P := Subtype.ext (add_sub_cancel (mulOn X U (P.1.1 ⟨U, le_rfl⟩ 1)) P.1)
  map_add' p q := Subtype.ext ((congrArg (· + (p.2.1 + q.2.1)) (map_add (mulOn X U) p.1 q.1)).trans
    (add_add_add_comm (mulOn X U p.1) (mulOn X U q.1) p.2.1 q.2.1))

end ClassicalLanglands
