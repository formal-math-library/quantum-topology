/-
The evaluation of a duality of finite tensor categories is an exact module category.
-/
import Canon.Lemmas.TensorCat.Dual.EvaluationRetract

/-!
# The evaluation of a duality is exact

Let `D` be a dual of a finite tensor category `C`, with evaluation `ev`. Then projective
objects `x` of `C ⊠ D` act on `ev` by projective objects, without semisimplicity and without
assuming any adjoints (`TensorCat.FinTensorCat.projective_evaluation_action_of_zigzags`).

Indeed `m ↦ x ⊙ₗ m` is a natural retract of `m ↦ Λ (a ⊗ S m)` with `a` projective and `S`,
`Λ` right exact (`TensorCat.FinTensorCat.exists_retract_evaluation_action`). For an epimorphism
`f : b ⟶ m` with `b` projective, the epimorphism `a ◁ S f` has a section, as `a ⊗ S m` is
projective, so `x ⊴ₗ f` has one and `x ⊙ₗ m` is a retract of the projective object `x ⊙ₗ b`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

namespace FinTensorCat

open FinBimodCat

variable {C D E E' : FinTensorCat.{w, w, w + 1} k}

/-- **The evaluation of a duality is exact.** If `D` is a dual of `C`, presented by the two
zigzags, then projective objects of `C ⊠ D` act on the evaluation by projective objects. -/
theorem projective_evaluation_action_of_zigzags {P : Product C D E} {P' : Product D C E'}
    {ev : FinBimodCat k E (vect k)} {coev : FinBimodCat k (vect k) E'}
    (hz : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct (regular C) coev U T I) ∧
          Nonempty (ExternalProduct ev (regular C) T' U' J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular C)))
    (hz' : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product D E W) (T' : Product E' D W)
      (U : Product D (vect k) D) (U' : Product (vect k) D D)
      (I : FinBimodCat k D W) (J : FinBimodCat k W D) (Z : FinBimodCat k D D),
      Product.IsAssociative P' P T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct coev (regular D) U' T' I) ∧
          Nonempty (ExternalProduct (regular D) ev T U J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular D)))
    (x : E.carrier) (m : ev.carrier) (hx : Projective x) : Projective (x ⊙ₗ m) := by
  obtain ⟨_⟩ := E.rigid
  obtain ⟨_⟩ := C.rigid
  obtain ⟨K, Λ, ν, ρ, -, -, hνρ, ⟨a, S, ha, hS, ⟨e⟩⟩, -⟩ :=
    exists_retract_evaluation_action hz hz' x hx
  have := ev.isFiniteAbelian.enoughProjectives
  let f : Projective.over m ⟶ m := Projective.π m
  -- `K f` has a section, since it is isomorphic to the epimorphism `a ◁ S f`
  have hK : ∃ s, s ≫ K.map f = 𝟙 (K.obj m) := by
    have := hS.2.2
    have := (C.tensor_bilinear.1 a).2.2
    have : PreservesFiniteColimits (tensorLeft a) := this
    have hepi : Epi ((S ⋙ tensorLeft a).map f) := inferInstance
    have ht : Projective ((S ⋙ tensorLeft a).obj m) :=
      projective_rightActionObj (D := C.carrier) (q := a) (S.obj m)
    refine ⟨e.hom.app m ≫ Projective.factorThru (𝟙 _) ((S ⋙ tensorLeft a).map f) ≫ e.inv.app _,
      ?_⟩
    rw [Category.assoc, Category.assoc, ← e.inv.naturality, Projective.factorThru_comp_assoc,
      Category.id_comp, Iso.hom_inv_id_app]
  obtain ⟨s, hs⟩ := hK
  let s' : x ⊙ₗ m ⟶ x ⊙ₗ Projective.over m := ν.app m ≫ Λ.map s ≫ ρ.app _
  have hs' : s' ≫ x ⊴ₗ f = 𝟙 (x ⊙ₗ m) := by
    have h₁ := ρ.naturality f
    have h₂ : ν.app m ≫ ρ.app m = 𝟙 _ := congrArg (fun t => t.app m) hνρ
    have h₃ : Λ.map s ≫ (K ⋙ Λ).map f = 𝟙 _ :=
      (Λ.map_comp _ _).symm.trans ((congrArg Λ.map hs).trans (Λ.map_id _))
    exact (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) ((Category.assoc _ _ _).trans
      ((congrArg (fun t => Λ.map s ≫ t) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ ρ.app m) h₃).trans (Category.id_comp _)))))).trans h₂)
  have hb : Projective (x ⊙ₗ Projective.over m) :=
    Ostrik.projective_actionObj (q := Projective.over m) x
  exact Retract.projective (p := hb) { i := s', r := x ⊴ₗ f, retract := hs' }

end FinTensorCat

end TensorCat
