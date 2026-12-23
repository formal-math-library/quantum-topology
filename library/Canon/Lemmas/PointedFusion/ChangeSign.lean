import Canon.CategoryTheory.Monoidal.Fusion.SVec.Bundled

/-!
# Changing the sign form of a category of graded matrices

The category `GMat σ` of finite-dimensional `A`-graded complex vector spaces in matrix form
depends on the sign form `σ` only through its braiding. This file records the functor
`GMat σ ⥤ GMat τ` that keeps objects and morphisms; it is strictly monoidal, additive and
linear. For the two sign forms on `ℤ/2` it sends the sign character of `Rep(ℤ/2)` to the odd
line of super vector spaces, whose self-braiding is `-1`, while the self-braiding of the sign
character is trivial: the functor is monoidal and not braided.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

namespace PointedFusion

open scoped PointedFusion.HMat PointedFusion.GMat

namespace GMat

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- The functor `GMat σ ⥤ GMat τ` that keeps the graded object and the matrix of a morphism and
only changes the sign form. -/
def changeSign (σ τ : SignForm A) : GMat σ ⥤ GMat τ where
  obj X := ⟨X.X, X.deg⟩
  map f := ⟨f.1, f.2⟩

variable (σ τ : SignForm A)

omit [Fintype A] in
/-- The functor `changeSign σ τ` keeps the field `X` of an object. -/
@[simp] theorem changeSign_obj_X (X : GMat σ) : ((changeSign σ τ).obj X).X = X.X := rfl

omit [Fintype A] in
/-- The functor `changeSign σ τ` keeps the degrees of an object. -/
@[simp] theorem changeSign_obj_deg (X : GMat σ) : ((changeSign σ τ).obj X).deg = X.deg := rfl

omit [Fintype A] in
/-- The functor `changeSign σ τ` keeps the matrix of a morphism. -/
@[simp] theorem changeSign_map_val {X Y : GMat σ} (f : X ⟶ Y) :
    ((changeSign σ τ).map f).1 = f.1 := rfl

/-- Changing the sign form is strictly monoidal: the unit and tensor comparison maps are
identities. -/
instance changeSignMonoidal : (changeSign σ τ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' => Subtype.ext (by
        show (f.1 ▷ X'.X) ≫ 𝟙 _ = 𝟙 _ ≫ (f.1 ▷ X'.X)
        rw [Category.comp_id, Category.id_comp])
      μIso_hom_natural_right := fun {X Y} X' f => Subtype.ext (by
        show (X'.X ◁ f.1) ≫ 𝟙 _ = 𝟙 _ ≫ (X'.X ◁ f.1)
        rw [Category.comp_id, Category.id_comp])
      associativity := fun X Y Z => Subtype.ext (by
        show (𝟙 (X.X ⊗ Y.X) ▷ Z.X) ≫ 𝟙 _ ≫ (α_ X.X Y.X Z.X).hom =
          (α_ X.X Y.X Z.X).hom ≫ (X.X ◁ 𝟙 (Y.X ⊗ Z.X)) ≫ 𝟙 _
        simp)
      left_unitality := fun X => Subtype.ext (by
        show (λ_ X.X).hom = (𝟙 (𝟙_ HMat) ▷ X.X) ≫ 𝟙 _ ≫ (λ_ X.X).hom
        simp)
      right_unitality := fun X => Subtype.ext (by
        show (ρ_ X.X).hom = (X.X ◁ 𝟙 (𝟙_ HMat)) ≫ 𝟙 _ ≫ (ρ_ X.X).hom
        simp) }

/-- Changing the sign form is additive. -/
instance changeSignAdditive : (changeSign σ τ).Additive :=
  ⟨fun {_ _ _ _} => Subtype.ext rfl⟩

/-- Changing the sign form is `ℂ`-linear. -/
instance changeSignLinear : (changeSign σ τ).Linear ℂ :=
  ⟨fun _ _ => Subtype.ext rfl⟩

omit [Fintype A] in
/-- The tensor comparison map of `changeSign` is the identity matrix. -/
theorem changeSign_μ_val (X Y : GMat σ) :
    (Functor.LaxMonoidal.μ (changeSign σ τ) X Y).1 = 𝟙 (X.X ⊗ Y.X) := rfl

omit [Fintype A] in
/-- The inverse tensor comparison map of `changeSign` is the identity matrix. -/
theorem changeSign_δ_val (X Y : GMat σ) :
    (Functor.OplaxMonoidal.δ (changeSign σ τ) X Y).1 = 𝟙 (X.X ⊗ Y.X) := rfl

end GMat

/-- The functor from `Rep(ℤ/2)` to super vector spaces that keeps the graded vector space. -/
abbrev repZ2ToSVec : RepZ2FD ⥤ SVecFD := GMat.changeSign trivialSign superSign

/-- It sends the sign character to the odd line. -/
theorem repZ2ToSVec_odd : repZ2ToSVec.obj RepZ2FD.odd = SVecFD.odd := rfl

/-- The functor `repZ2ToSVec` is monoidal but not braided: it sends the self-braiding of the
sign character, the identity, to the identity, while the self-braiding of the odd line is
`-1`. -/
theorem repZ2ToSVec_μ_comp_map_braiding_odd_ne :
    Functor.LaxMonoidal.μ repZ2ToSVec RepZ2FD.odd RepZ2FD.odd ≫
        repZ2ToSVec.map (β_ RepZ2FD.odd RepZ2FD.odd).hom ≠
      (β_ SVecFD.odd SVecFD.odd).hom ≫
        Functor.LaxMonoidal.μ repZ2ToSVec RepZ2FD.odd RepZ2FD.odd := by
  intro h
  have h1 := congrArg Subtype.val h
  rw [RepZ2FD.braiding_odd, SVecFD.braiding_odd] at h1
  have h2 : (𝟙 (SVecFD.odd ⊗ SVecFD.odd) : SVecFD.odd ⊗ SVecFD.odd ⟶ _).1 =
      -(𝟙 (SVecFD.odd ⊗ SVecFD.odd) : SVecFD.odd ⊗ SVecFD.odd ⟶ _).1 := by
    refine Eq.trans ?_ (h1.trans ?_)
    · show _ = 𝟙 (SVecFD.odd ⊗ SVecFD.odd).X ≫ 𝟙 _
      rw [Category.id_comp]
      rfl
    · show (-(𝟙 (SVecFD.odd ⊗ SVecFD.odd).X)) ≫ 𝟙 _ = _
      rw [Category.comp_id]
      rfl
  have h3 := congrFun (congrFun h2 (PUnit.unit, PUnit.unit)) (PUnit.unit, PUnit.unit)
  have h4 : ((𝟙 (SVecFD.odd ⊗ SVecFD.odd) : SVecFD.odd ⊗ SVecFD.odd ⟶ _).1 :
      Matrix _ _ ℂ) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) = 1 := by
    show (𝟙 (SVecFD.odd ⊗ SVecFD.odd).X : (SVecFD.odd ⊗ SVecFD.odd).X ⟶ _) _ _ = 1
    rw [HMat.id_apply, if_pos rfl]
  rw [show (-(𝟙 (SVecFD.odd ⊗ SVecFD.odd) : SVecFD.odd ⊗ SVecFD.odd ⟶ _).1)
    (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) = -1 from by
      show -((𝟙 (SVecFD.odd ⊗ SVecFD.odd) : SVecFD.odd ⊗ SVecFD.odd ⟶ _).1 _ _) = -1
      rw [h4], h4] at h3
  norm_num at h3

/-- The monoidal functor from `Rep(ℤ/2)` to the Drinfeld centre of super vector spaces that
keeps the graded vector space and gives it the half-braiding of the canonical embedding. -/
abbrev repZ2ToCenterSVec : RepZ2FD ⥤ Center SVecFD :=
  repZ2ToSVec ⋙ Center.ofReverseBraided SVecFD

/-- The monoidal functor `repZ2ToCenterSVec` is not braided for the braiding of the centre in
which the braiding of `A` with `B` is the inverse half-braiding of `B` at `A`: the square of
the braided condition fails at the sign character. -/
theorem repZ2ToCenterSVec_not_braided :
    letI : BraidedCategory (Center SVecFD) := reverseBraiding (Center SVecFD)
    Functor.LaxMonoidal.μ repZ2ToCenterSVec RepZ2FD.odd RepZ2FD.odd ≫
        repZ2ToCenterSVec.map (β_ RepZ2FD.odd RepZ2FD.odd).hom ≠
      (β_ (repZ2ToCenterSVec.obj RepZ2FD.odd) (repZ2ToCenterSVec.obj RepZ2FD.odd)).hom ≫
        Functor.LaxMonoidal.μ repZ2ToCenterSVec RepZ2FD.odd RepZ2FD.odd := by
  intro h
  have hβ : ∀ A B : Center SVecFD,
      (@BraidedCategory.braiding _ _ _ (reverseBraiding (Center SVecFD)) A B).hom.f =
        (B.2.β A.1).inv := fun A B => by
    show inv (B.2.β A.1).hom = _
    simp
  have h1 := congrArg Center.Hom.f h
  simp only [Center.comp_f, Functor.comp_map, Functor.LaxMonoidal.comp_μ, hβ] at h1
  refine repZ2ToSVec_μ_comp_map_braiding_odd_ne ?_
  have h2 : (𝟙 (repZ2ToSVec.obj RepZ2FD.odd ⊗ repZ2ToSVec.obj RepZ2FD.odd) ≫
      Functor.LaxMonoidal.μ repZ2ToSVec RepZ2FD.odd RepZ2FD.odd) ≫
        repZ2ToSVec.map (β_ RepZ2FD.odd RepZ2FD.odd).hom =
      (β_ (repZ2ToSVec.obj RepZ2FD.odd) (repZ2ToSVec.obj RepZ2FD.odd)).hom ≫
        𝟙 (repZ2ToSVec.obj RepZ2FD.odd ⊗ repZ2ToSVec.obj RepZ2FD.odd) ≫
          Functor.LaxMonoidal.μ repZ2ToSVec RepZ2FD.odd RepZ2FD.odd := h1
  rw [Category.id_comp] at h2
  exact h2

end PointedFusion
