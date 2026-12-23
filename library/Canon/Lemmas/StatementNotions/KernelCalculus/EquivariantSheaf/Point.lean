import Canon.AlgebraicGeometry.EquivariantSheaf.Basic

/-!
# Equivariant sheaves on a point

Modules on the point with trivial action are complex vector spaces graded by weight, the coherent
ones those of finite total dimension. So an object of the bounded derived category of equivariant
coherent sheaves on a point is determined up to isomorphism by the dimensions of its bigraded
cohomology, every finitely supported family of dimensions occurs, and the object is the finite sum
of lines of pure weight in single degrees.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.pointEquivalence`
-/

open CategoryTheory Limits LaurentPolynomial LaurentCoaction

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry.GradedRingDiagram

/-- The scalar of a morphism between weights of a point. -/
def pointScalar {A B : point.Site} (f : A ⟶ B) : ℂ := f.1

theorem pointScalar_comp {A B D : point.Site} (f : A ⟶ B) (g : B ⟶ D) :
    pointScalar (f ≫ g) = pointScalar f * pointScalar g :=
  (Site.compVal_eq f.2.2 g.1 le_rfl : _)

theorem pointScalar_id (A : point.Site) : pointScalar (𝟙 A) = 1 := rfl

theorem pointScalar_smul_add {A B : point.Site} (r : ℂ) (f g : A ⟶ B) :
    pointScalar (r • f + g) = r • pointScalar f + pointScalar g := rfl

/-- A morphism between two different weights is zero. -/
theorem pointScalar_eq_zero {A B : point.Site} (h : A.wt ≠ B.wt) (f : A ⟶ B) :
    pointScalar f = 0 := by
  have key : ∀ (r : ℂ) (d : ℤ), d ≠ 0 → Algebra.ofId ℂ ℂ[T;T⁻¹] r = C r * T d → r = 0 := by
    intro r d hd hr
    have h0 := congrArg (fun p : ℂ[T;T⁻¹] => p.coeff 0) hr
    simpa [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply, coeff_C_mul_T, Ne.symm hd]
      using h0
  exact key _ _ (by omega) ((mem_piece _).1 f.2.1)

/-- A morphism of the point between equal weights is a multiple of the identity. -/
theorem eq_pointScalar_smul_id {A : point.Site} (f : A ⟶ A) : f = pointScalar f • 𝟙 A :=
  Subtype.ext (mul_one (f.1 : ℂ)).symm

/-- Modules on a point take zero to zero. -/
theorem map_zero_point (M : point.Modules) {A B : point.Site} :
    M.obj.map (0 : A ⟶ B) = 0 := by
  have h := M.property (1 : ℂ) (0 : A ⟶ B) 0
  simpa using h

/-- The weight spaces of a module on a point. -/
def pointPieces : point.Modules ⥤ GradedObject ℤ (ModuleCat.{0} ℂ) where
  obj M j := M.obj.obj ⟨PUnit.unit, j⟩
  map φ j := φ.hom.app ⟨PUnit.unit, j⟩

/-- The module on a point with given weight spaces. -/
def pointModule : GradedObject ℤ (ModuleCat.{0} ℂ) ⥤ point.Modules where
  obj V :=
    { obj :=
        { obj := fun A => V A.wt
          map := fun {A B} f =>
            if h : A.wt = B.wt then pointScalar f • eqToHom (congrArg V h) else 0
          map_id := fun A => by simp [pointScalar_id]
          map_comp := fun {A B D} f g => by
            by_cases h : A.wt = B.wt
            · by_cases h' : B.wt = D.wt
              · rw [dif_pos h, dif_pos h', dif_pos (h.trans h'), pointScalar_comp]
                simp [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
              · rw [dif_neg h', comp_zero]
                split_ifs
                · rw [pointScalar_comp, pointScalar_eq_zero h' g, mul_zero, zero_smul]
                · rfl
            · rw [dif_neg h, zero_comp]
              split_ifs
              · rw [pointScalar_comp, pointScalar_eq_zero h f, zero_mul, zero_smul]
              · rfl }
      property := fun A B r f g => by
        by_cases h : A.wt = B.wt
        · simp only [dif_pos h, pointScalar_smul_add, add_smul, smul_assoc]
        · simp only [dif_neg h, smul_zero, add_zero] }
  map φ := ObjectProperty.homMk
    { app := fun A => φ A.wt
      naturality := fun A B f => by
        by_cases h : A.wt = B.wt
        · obtain ⟨u, a⟩ := A
          obtain ⟨v, b⟩ := B
          obtain rfl : a = b := h
          simp [Linear.smul_comp, Linear.comp_smul]
        · simp [dif_neg h] }

/-- **Modules on a point are graded vector spaces.** -/
def pointEquivalence : point.Modules ≌ GradedObject ℤ (ModuleCat.{0} ℂ) where
  functor := pointPieces
  inverse := pointModule
  unitIso := NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    (NatIso.ofComponents (fun A => Iso.refl (M.obj.obj A)) fun {A B} f => by
      obtain ⟨u, a⟩ := A
      obtain ⟨v, b⟩ := B
      by_cases h : a = b
      · subst h
        obtain rfl : u = v := Subsingleton.elim _ _
        have hM := M.property (pointScalar f) (𝟙 (⟨u, a⟩ : point.Site)) 0
        rw [add_zero, map_zero_point, add_zero, ← eq_pointScalar_smul_id] at hM
        simp [pointPieces, pointModule, hM]
      · have hf : f = 0 := Subtype.ext (pointScalar_eq_zero h f)
        subst hf
        simp [pointPieces, pointModule, map_zero_point, h]))
  counitIso := NatIso.ofComponents (fun V => GradedObject.isoMk _ _ fun j => Iso.refl (V j))

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
