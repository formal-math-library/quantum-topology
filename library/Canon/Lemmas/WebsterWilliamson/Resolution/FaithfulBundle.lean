import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroups.Representable
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.Lines

/-!
# Faithful vector bundles on quotient stacks

An affine algebraic group is a closed subgroup of a general linear group. So the quotient of a
variety by such a group has a vector bundle on which the group acts faithfully.
-/

open CategoryTheory Matrix Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k]

/-- A functor to groups that an algebra of finite type represents has an injective map to a general
linear group. -/
theorem exists_injective_generalLinear {G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    {H : (CommAlgCat.{0} k)ᵒᵖ} [Algebra.FiniteType k H.unop]
    (α : (G ⋙ forget GrpCat).CorepresentableBy H.unop) :
    ∃ (n : ℕ) (ρ : ∀ A : CommAlgCat.{0} k, G.obj A →* GL (Fin n) A),
      (∀ A, Function.Injective (ρ A)) ∧ ∀ {A B : CommAlgCat.{0} k} (f : A ⟶ B) (g : G.obj A),
        GeneralLinearGroup.map f.hom.toRingHom (ρ A g) = ρ B (G.map f g) := by
  let F : (CommAlgCat.{0} k)ᵒᵖᵒᵖ ⥤ GrpCat.{0} := unopUnop _ ⋙ G
  let β : (F ⋙ forget _).RepresentableBy H :=
    { homEquiv := (opEquiv _ H).trans α.homEquiv
      homEquiv_comp := fun f g ↦ α.homEquiv_comp f.unop g.unop }
  let := GrpObj.ofRepresentableBy H F β
  obtain ⟨n, c, h⟩ := HopfAlgebra.exists_injective_pointsToGeneralLinear.{0, 0, 0} k H.unop
  choose φ hφ hφ' using h
  let e : DerivedGeometry.affineGroupFunctor k H.unop ≅ G :=
    SatakeTheory.DerivedFoundations.affineGroupFunctorIso k H.unop ≪≫
      Functor.isoWhiskerLeft (opOp _) (yonedaGrpObjIsoOfRepresentableBy H F β)
  refine ⟨n, fun A ↦ (φ A).comp ((Units.coeHom _).comp (e.inv.app A).hom), fun A ↦
    (hφ A).comp (Units.val_injective.comp ?_), fun {A B} f g ↦ ?_⟩
  · exact (e.app A).groupIsoToMulEquiv.symm.injective
  · refine Units.ext (Matrix.ext fun i j ↦ ?_)
    refine (congrArg f.hom (hφ' A _ i j)).trans (.trans ?_ (hφ' B _ i j).symm)
    exact congr(($(e.inv.naturality f).hom g).val.ofConv (c i j)).symm

/-- The quotient of a variety by an affine algebraic group has a vector bundle on which the group
acts faithfully. -/
theorem exists_vectorBundle_injective (S : QuotientStack k) [S.IsAlgebraic] :
    ∃ (n : ℕ) (V : VectorBundle S (Fin n)), ∀ (A : Type) [CommRing A] [Algebra k A],
      Function.Injective (V.value A) := by
  obtain ⟨H, _, _, g, _, hg⟩ := FurtherNotions.WebsterWilliamson.exists_universal_group S
  obtain ⟨n, ρ, h, h'⟩ := exists_injective_generalLinear (H := op (.of k H))
    (corepresentableByOfExistsUnique (F := S.group ⋙ forget GrpCat) (X := .of k H) g fun B y ↦
      let ⟨f, hf, hf'⟩ := hg B y
      ⟨CommAlgCat.ofHom f, hf, fun f' h ↦ CommAlgCat.hom_ext (hf' f'.hom h)⟩)
  exact ⟨n, ⟨fun A _ _ ↦ ρ (.of k A), fun f ↦ h' (CommAlgCat.ofHom f)⟩, fun A _ _ ↦ h (.of k A)⟩

end WebsterWilliamson.QuotientStack
