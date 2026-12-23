import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.StatementNotions.WebsterWilliamson.DiagramStack

/-!
# The quotient stack of a labelled diagram is algebraic

A finite product of general linear groups is an affine algebraic group: its points have free entries
with invertible determinants.

## Main results

* `WebsterWilliamson.exists_corepresentableBy_generalLinear`: a product of general linear groups is
  an affine algebraic group.
* `WebsterWilliamson.diagramStack.isAlgebraic`: the quotient stack of a labelled diagram is
  algebraic.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {ι : Type} [Finite ι] (m : ι → ℕ) (k : Type) [Field k]

/-- A finite product of general linear groups is an affine algebraic group. -/
theorem exists_corepresentableBy_generalLinear {X : CommAlgCat.{0} k ⥤ Type}
    (e : ∀ A : CommAlgCat.{0} k, X.obj A ≃ ∀ i, GL (Fin (m i)) A)
    (he : ∀ (A B : CommAlgCat.{0} k) (f : A ⟶ B) (x : X.obj A) (i : ι),
      e B (X.map f x) i = GeneralLinearGroup.map f.hom.toRingHom (e A x i)) :
    ∃ H : CommAlgCat.{0} k, Algebra.Smooth k H ∧ Algebra.FiniteType k H ∧
      Nonempty (X.CorepresentableBy H) := by
  have := Fintype.ofFinite ι
  let P := MvPolynomial (Σ i, Fin (m i) × Fin (m i)) k
  let M (i : ι) : Matrix (Fin (m i)) (Fin (m i)) P := .of fun p q ↦ .X ⟨i, p, q⟩
  let H := Localization.Away (∏ i, (M i).det)
  let φ := algebraMap P H
  have hφ (i : ι) : IsUnit ((M i).map φ).det := by
    have h : IsUnit (φ (∏ i, (M i).det)) := IsLocalization.Away.algebraMap_isUnit _
    rw [map_prod, IsUnit.prod_univ_iff] at h
    exact φ.map_det (M i) ▸ h i
  refine ⟨.of k H, ?_, ?_, ⟨corepresentableByOfExistsUnique
    ((e (.of k H)).symm fun i ↦ .mk'' ((M i).map φ) (hφ i)) fun B y ↦ ?_⟩⟩
  · have : Algebra.Smooth k P := ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth P H := .of_isLocalization_Away (∏ i, (M i).det)
    exact .comp k P H
  · exact inferInstanceAs (Algebra.FiniteType k H)
  · let f : P →ₐ[k] B := MvPolynomial.aeval fun p ↦ (e B y p.1).1 p.2.1 p.2.2
    have hf (i : ι) : (M i).map f = (e B y i).1 := by
      ext p q
      exact MvPolynomial.aeval_X ..
    have h : IsUnit (f (∏ i, (M i).det)) := by
      rw [map_prod, IsUnit.prod_univ_iff]
      intro i
      rw [f.map_det, f.mapMatrix_apply, hf]
      exact (isUnit_iff_isUnit_det _).1 (e B y i).isUnit
    let g : H →ₐ[k] B := IsLocalization.liftAlgHom (M := .powers (∏ i, (M i).det)) (f := f) (by
      rintro ⟨_, n, rfl⟩
      simpa using h.pow n)
    have hg (p) : g (φ p) = f p := IsLocalization.lift_eq _ _
    refine ⟨CommAlgCat.ofHom g, (e B).injective (funext fun i ↦ Units.ext ?_), fun g' hg' ↦ ?_⟩
    · rw [he, Equiv.apply_symm_apply]
      ext p q
      exact (hg _).trans congr($(hf i) p q)
    · refine CommAlgCat.hom_ext (Localization.algHom_ext _ (MvPolynomial.algHom_ext fun p ↦ ?_))
      have h' := congr((e B $hg' p.1).1 p.2.1 p.2.2)
      rw [he, Equiv.apply_symm_apply] at h'
      exact Eq.trans h' ((hg _).trans (MvPolynomial.aeval_X ..)).symm

/-- The quotient stack of a labelled diagram is the quotient of an affine variety by an affine
algebraic group. -/
theorem diagramStack.exists_corepresentableBy (D : LabelledDiagram) : ∃ H A : CommAlgCat.{0} k,
    Algebra.Smooth k H ∧ Algebra.FiniteType k H ∧ Algebra.FiniteType k A ∧
      Nonempty (((diagramStack D k).group ⋙ forget GrpCat).CorepresentableBy H) ∧
        Nonempty ((diagramStack D k).space.CorepresentableBy A) := by
  have := D.finite
  have : Finite (D.Mark ⊕ D.Crossing) := .of_injective
    (fun v ↦ D.ending (v.map id fun c ↦ (c, 0))) (D.ending.injective.comp
      (Sum.map_injective.2 ⟨fun _ _ ↦ id, fun _ _ ↦ congrArg Prod.fst⟩))
  obtain ⟨H, h₁, h₂, h⟩ := exists_corepresentableBy_generalLinear D.label k
    (X := (diagramStack D k).group ⋙ forget GrpCat) (fun _ ↦ .refl _) fun _ _ _ _ _ ↦ rfl
  obtain ⟨A, -, h₃, h'⟩ := exists_corepresentableBy_generalLinear D.rank k
    (X := (diagramStack D k).space) (fun _ ↦ .refl _) fun _ _ _ _ _ ↦ rfl
  exact ⟨H, A, h₁, h₂, h₃, h, h'⟩

/-- The quotient stack of a labelled diagram is algebraic. -/
instance diagramStack.isAlgebraic (D : LabelledDiagram) : (diagramStack D k).IsAlgebraic :=
  let ⟨_, _, _, _, _, ⟨h⟩, ⟨h'⟩⟩ := diagramStack.exists_corepresentableBy k D
  .of_corepresentableBy h h'

end WebsterWilliamson
