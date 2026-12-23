import Canon.Other.Proofs.Category.Fusion.VecG.Pointed
import Canon.Other.Proofs.Category.Ribbon

/-!
# Pointed braided categories from bicharacters

For a commutative group `A` and a bicharacter `β` of `A` with values in the units of `k`, the
category of `A`-graded spaces with trivial associator is braided by `β` and the flip, and the
scalars `β a a` are a twist. For finite `A` and a field `k` this is the pointed braided category
`C(A, q)` of the quadratic form `q a = β a a`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Canon

/-- The category of finite-dimensional `A`-graded spaces with trivial associator, tagged by a
bicharacter `β` so that it can carry the braiding and the twist that `β` gives. Quadratic forms
not of the shape `a ↦ β a a` need a non-trivial three-cocycle and are not covered. -/
def PointedBraided {k : Type v} [CommRing k] {A : Type u} [CommGroup A] (_β : A →* A →* kˣ) :
    Type (u + 1) :=
  VecG (1 : ThreeCocycle A kˣ)

namespace PointedBraided

open GradedVect VecG

variable {k : Type v} [CommRing k] {A : Type u} [CommGroup A] (β : A →* A →* kˣ)

noncomputable instance instCategory : Category.{max u v} (PointedBraided β) :=
  inferInstanceAs (Category (VecG (1 : ThreeCocycle A kˣ)))

noncomputable instance instPreadditive : Preadditive (PointedBraided β) :=
  inferInstanceAs (Preadditive (VecG (1 : ThreeCocycle A kˣ)))

noncomputable instance instLinear : Linear k (PointedBraided β) :=
  inferInstanceAs (Linear k (VecG (1 : ThreeCocycle A kˣ)))

noncomputable instance instMonoidalCategory : MonoidalCategory (PointedBraided β) :=
  inferInstanceAs (MonoidalCategory (VecG (1 : ThreeCocycle A kˣ)))

noncomputable instance instMonoidalPreadditive : MonoidalPreadditive (PointedBraided β) :=
  inferInstanceAs (MonoidalPreadditive (VecG (1 : ThreeCocycle A kˣ)))

noncomputable instance instMonoidalLinear : MonoidalLinear k (PointedBraided β) :=
  inferInstanceAs (MonoidalLinear k (VecG (1 : ThreeCocycle A kˣ)))

noncomputable instance instRigidCategory : RigidCategory (PointedBraided β) :=
  inferInstanceAs (RigidCategory (VecG (1 : ThreeCocycle A kˣ)))

/-- The braiding on based spaces: exchange the bases and multiply by `β` of the two degrees. -/
noncomputable def braiding (X Y : GradedVect k A) : VecG.tensorObj X Y ≅ VecG.tensorObj Y X :=
  monomialIso (Equiv.prodComm _ _) (fun _ => mul_comm _ _)
    fun p => β (X.degree p.1) (Y.degree p.2)

/-- The twist on based spaces: `β g g` on a basis vector of degree `g`. -/
noncomputable def twist (X : GradedVect k A) : X ≅ X :=
  monomialIso (Equiv.refl _) (fun _ => rfl) fun s => β (X.degree s) (X.degree s)

variable {X Y Z : GradedVect k A}

theorem tensorHom_comp_braiding {X' Y' : GradedVect k A} (f : X ⟶ X') (g : Y ⟶ Y') :
    VecG.tensorHom f g ≫ (braiding β X' Y').hom = (braiding β X Y).hom ≫ VecG.tensorHom g f := by
  ext ⟨a, b⟩ ⟨b', a'⟩
  refine (comp_monomialIso_apply _ _ _).trans (Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm)
  show matrix f a a' * matrix g b b' * (β (X'.degree a') (Y'.degree b') : k) =
    (β (X.degree a) (Y.degree b) : k) * (matrix g b b' * matrix f a a')
  by_cases h₁ : matrix f a a' = 0
  · simp [h₁]
  by_cases h₂ : matrix g b b' = 0
  · simp [h₂]
  rw [degree_eq_of_matrix_ne_zero f h₁, degree_eq_of_matrix_ne_zero g h₂]
  ring

theorem hexagon_forward (X Y Z : GradedVect k A) :
    (VecG.associator 1 X Y Z).hom ≫ (braiding β X (VecG.tensorObj Y Z)).hom ≫
        (VecG.associator 1 Y Z X).hom =
      VecG.tensorHom (braiding β X Y).hom (𝟙 Z) ≫ (VecG.associator 1 Y X Z).hom ≫
        VecG.tensorHom (𝟙 Y) (braiding β X Z).hom := by
  simp only [VecG.associator, braiding, id_eq_monomial]
  erw [tensorHom_monomial, tensorHom_monomial, monomial_comp_monomial, monomial_comp_monomial,
    monomial_comp_monomial, monomial_comp_monomial]
  refine monomial_congr _ _ (fun p => rfl) fun p => ?_
  simp [mul_comm]
  all_goals intro s; simp [mul_comm, mul_left_comm, mul_assoc]

theorem hexagon_reverse (X Y Z : GradedVect k A) :
    (VecG.associator 1 X Y Z).inv ≫ (braiding β (VecG.tensorObj X Y) Z).hom ≫
        (VecG.associator 1 Z X Y).inv =
      VecG.tensorHom (𝟙 X) (braiding β Y Z).hom ≫ (VecG.associator 1 X Z Y).inv ≫
        VecG.tensorHom (braiding β X Z).hom (𝟙 Y) := by
  simp only [VecG.associator, braiding, monomialIso, id_eq_monomial]
  erw [tensorHom_monomial, tensorHom_monomial, monomial_comp_monomial, monomial_comp_monomial,
    monomial_comp_monomial, monomial_comp_monomial]
  refine monomial_congr _ _ (fun p => rfl) fun p => ?_
  simp [mul_comm]

theorem twist_naturality (f : X ⟶ Y) : f ≫ (twist β Y).hom = (twist β X).hom ≫ f := by
  ext a a'
  refine (comp_monomialIso_apply _ _ _).trans (Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm)
  show matrix f a a' * (β (Y.degree a') (Y.degree a') : k) =
    (β (X.degree a) (X.degree a) : k) * matrix f a a'
  by_cases h : matrix f a a' = 0
  · simp [h]
  rw [degree_eq_of_matrix_ne_zero f h, mul_comm]

theorem twist_tensor (X Y : GradedVect k A) :
    (twist β (VecG.tensorObj X Y)).hom = (braiding β X Y).hom ≫ (braiding β Y X).hom ≫
      VecG.tensorHom (twist β X).hom (twist β Y).hom := by
  simp only [twist, braiding, monomialIso]
  erw [tensorHom_monomial, monomial_comp_monomial, monomial_comp_monomial]
  refine monomial_congr _ _ (fun p => rfl) fun p => ?_
  simp [mul_comm, mul_left_comm]

/-- The braiding given by the bicharacter. -/
noncomputable instance instBraidedCategory : BraidedCategory (PointedBraided β) where
  braiding X Y := braiding β X Y
  braiding_naturality_right X _ _ f := tensorHom_comp_braiding β (𝟙 (X : GradedVect k A)) f
  braiding_naturality_left f Z := tensorHom_comp_braiding β f (𝟙 (Z : GradedVect k A))
  hexagon_forward := hexagon_forward β
  hexagon_reverse := hexagon_reverse β

theorem twist_ev (X : GradedVect k A) :
    VecG.tensorHom (twist β ⟨X.Index, fun s => (X.degree s)⁻¹⟩).hom (𝟙 X) ≫
        VecG.ev (X := X) (Y := ⟨X.Index, fun s => (X.degree s)⁻¹⟩) 1 (Equiv.refl X.Index)
          (fun _ => rfl) =
      VecG.tensorHom (𝟙 (⟨X.Index, fun s => (X.degree s)⁻¹⟩ : GradedVect k A)) (twist β X).hom ≫
        VecG.ev (X := X) (Y := ⟨X.Index, fun s => (X.degree s)⁻¹⟩) 1 (Equiv.refl X.Index)
          (fun _ => rfl) := by
  classical
  simp only [twist, monomialIso, id_eq_monomial]
  erw [tensorHom_monomial, tensorHom_monomial]
  ext ⟨a, b⟩ ⟨⟩
  rw [monomial_comp_apply, monomial_comp_apply]
  simp only [VecG.ev, GradedVect.matrix_homMk, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id_eq]
  by_cases h : b = a
  · simp [h, map_inv]
  · simp [h]

/-- The twist `β g g` makes the category ribbon. -/
noncomputable instance instRibbonCategory : RibbonCategory (PointedBraided β) where
  twist X := twist β X
  twist_naturality f := twist_naturality β f
  twist_tensor X Y := twist_tensor β X Y
  twist_rightDual X := by
    have key : ∀ g h : Xᘁ ⟶ Xᘁ,
        g ▷ X ≫ ExactPairing.evaluation X Xᘁ = h ▷ X ≫ ExactPairing.evaluation X Xᘁ → g = h :=
      fun g h e => by
        have := congrArg (tensorRightHomEquiv _ X Xᘁ _) e
        rwa [tensorRightHomEquiv_whiskerRight_comp_evaluation,
          tensorRightHomEquiv_whiskerRight_comp_evaluation, cancel_mono] at this
    refine key _ _ ?_
    rw [rightAdjointMate_comp_evaluation]
    exact twist_ev β X

/-- The one-dimensional object of degree `g`. -/
def single (g : A) : PointedBraided β :=
  GradedVect.single g

theorem braiding_hom (X Y : PointedBraided β) : (β_ X Y).hom = (braiding β X Y).hom :=
  rfl

end PointedBraided

namespace PointedBraided

section Field

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] (β : A →* A →* kˣ)

noncomputable instance instAbelian : Abelian (PointedBraided β) :=
  inferInstanceAs (Abelian (VecG (1 : ThreeCocycle A kˣ)))

instance instIsFusionCategory [Finite A] : IsFusionCategory k (PointedBraided β) :=
  inferInstanceAs (IsFusionCategory k (VecG (1 : ThreeCocycle A kˣ)))

end Field

end PointedBraided

end Canon
