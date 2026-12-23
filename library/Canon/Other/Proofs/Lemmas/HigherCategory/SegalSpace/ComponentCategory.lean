import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MorphismClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SimplexGlue
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionSlice

/-!
# The category of components of morphisms

In an injectively fibrant multi-simplicial space which is a Segal space in the first direction the
objects and the components of the morphisms between them form a category, with the composites
given by triangles with exact faces.

## Main definitions

* `Canon.MultiSimplicialSpace.componentCategory`.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {Y : MultiSimplicialSpace.{0} (n + 1)}

/-- The line along the first index is a Segal space when the first direction is. -/
theorem isSegalSpace_firstLine (hY : IsInjectivelyFibrant Y)
    (hS : ∀ l, (Y.direction 0 l).IsSegalSpace) : (firstLine Y).IsSegalSpace :=
  (hS (MultiSimplex.zero (n + 1))).of_levelwise_target
    (F := ((directionFirstIso Y).app (op (MultiSimplex.zero (n + 1)))).hom)
    (fun a ↦ IsWeakEquivalence.of_isIso
      (((directionFirstIso Y).app (op (MultiSimplex.zero (n + 1)))).hom.app a))
    fun _ ↦ IsInjectivelyFibrant.kanComplex_obj hY _

variable (hY : IsInjectivelyFibrant Y) (hS : ∀ l, (Y.direction 0 l).IsSegalSpace)

include hY hS in
private theorem existsUnique_comp {x y z : Y.Object}
    (φ : SSet.π₀ ((Hom x y).obj (op (MultiSimplex.zero n))))
    (ψ : SSet.π₀ ((Hom y z).obj (op (MultiSimplex.zero n)))) :
    ∃! χ : SSet.π₀ ((Hom x z).obj (op (MultiSimplex.zero n))), ∀ (f : (Hom x y).Object)
      (g : (Hom y z).Object) (h : (Hom x z).Object) σ, IsComposite f g h σ →
        SSet.π₀.mk f = φ → SSet.π₀.mk g = ψ → SSet.π₀.mk h = χ := by
  obtain ⟨f, rfl⟩ := φ.mk_surjective
  obtain ⟨g, rfl⟩ := ψ.mk_surjective
  obtain ⟨h, σ, hσ⟩ := exists_isComposite_of_isSegalSpace hY hS f g
  exact ⟨SSet.π₀.mk h,
    fun f' g' h' σ' hσ' hf hg ↦
      hσ'.π₀_mk_eq hY (isSegalSpace_firstLine hY hS) hσ hf hg,
    fun χ hχ ↦ (hχ f g h σ hσ rfl rfl).symm⟩

/-- The composite of components of morphisms. -/
noncomputable def componentComp {x y z : Y.Object}
    (φ : SSet.π₀ ((Hom x y).obj (op (MultiSimplex.zero n))))
    (ψ : SSet.π₀ ((Hom y z).obj (op (MultiSimplex.zero n)))) :
    SSet.π₀ ((Hom x z).obj (op (MultiSimplex.zero n))) :=
  (existsUnique_comp hY hS φ ψ).choose

/-- A triangle exhibits the composite of the components. -/
theorem componentComp_eq {x y z : Y.Object} {f : (Hom x y).Object} {g : (Hom y z).Object}
    {h : (Hom x z).Object} {σ : Y.Simplices 2} (hσ : IsComposite f g h σ) :
    componentComp hY hS (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk h :=
  ((existsUnique_comp hY hS _ _).choose_spec.1 f g h σ hσ rfl rfl).symm

include hY hS in
/-- The class of the composite of components is the composite class. -/
theorem exists_morphismClass_comp {x y z : Y.Object} (f : (Hom x y).Object)
    (g : (Hom y z).Object) :
    ∃ h : (Hom x z).Object,
      componentComp hY hS (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk h ∧
        morphismClass h = SimplicialSpace.HomClass.comp (isSegalSpace_firstLine hY hS)
          (morphismClass f) (morphismClass g) := by
  obtain ⟨h, σ, hσ⟩ := exists_isComposite_of_isSegalSpace hY hS f g
  exact ⟨h, componentComp_eq hY hS hσ, hσ.morphismClass_eq _⟩

/-- The category of objects and components of morphisms. -/
@[reducible]
noncomputable def componentCategory : Category.{0} Y.Object where
  Hom x y := SSet.π₀ ((Hom x y).obj (op (MultiSimplex.zero n)))
  id x := SSet.π₀.mk (identity x)
  comp φ ψ := componentComp hY hS φ ψ
  id_comp {x y} φ := by
    obtain ⟨f, rfl⟩ := φ.mk_surjective
    have := (isSegalSpace_firstLine hY hS).isKan
    obtain ⟨h, e, hc⟩ := exists_morphismClass_comp hY hS (identity x) f
    refine e.trans (π₀_mk_eq_of_morphismClass_eq hY ?_)
    rw [hc, morphismClass_identity, SimplicialSpace.HomClass.id_comp]
  comp_id {x y} φ := by
    obtain ⟨f, rfl⟩ := φ.mk_surjective
    have := (isSegalSpace_firstLine hY hS).isKan
    obtain ⟨h, e, hc⟩ := exists_morphismClass_comp hY hS f (identity y)
    refine e.trans (π₀_mk_eq_of_morphismClass_eq hY ?_)
    rw [hc, morphismClass_identity, SimplicialSpace.HomClass.comp_id]
  assoc {w x y z} φ ψ χ := by
    obtain ⟨f, rfl⟩ := φ.mk_surjective
    obtain ⟨g, rfl⟩ := ψ.mk_surjective
    obtain ⟨k, rfl⟩ := χ.mk_surjective
    obtain ⟨fg, e₁, c₁⟩ := exists_morphismClass_comp hY hS f g
    obtain ⟨gk, e₂, c₂⟩ := exists_morphismClass_comp hY hS g k
    obtain ⟨l, e₃, c₃⟩ := exists_morphismClass_comp hY hS fg k
    obtain ⟨r, e₄, c₄⟩ := exists_morphismClass_comp hY hS f gk
    refine Eq.trans ?_ (Eq.trans (π₀_mk_eq_of_morphismClass_eq hY (f := l) (g := r) ?_) ?_)
    · rw [e₁]; exact e₃
    · rw [c₃, c₄, c₁, c₂, SimplicialSpace.HomClass.assoc]
    · rw [e₂]; exact e₄.symm

end Canon.MultiSimplicialSpace
