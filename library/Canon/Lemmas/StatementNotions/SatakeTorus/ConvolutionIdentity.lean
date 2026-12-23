import Canon.Lemmas.CategoryTheory.MonoidalOfTensorator
import Canon.Lemmas.StatementNotions.SatakeTorus.ConvolutionUnique

/-!
# Convolution on the Satake category of a torus is one monoidal structure

The convolution products of two monoidal structures given by convolution are canonically isomorphic,
compatibly with the associativity constraints, so the identity is a monoidal functor between them.

## Main results

* `StatementNotions.SatakeTorus.Convolved.nonempty_monoidal_identity`: the identity is monoidal.
* `StatementNotions.SatakeTorus.IsConvolution.nonempty_monoidal`: an equivalence that respects one
  convolution respects all.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory LanglandsStatement

namespace CategoryTheory

variable {A : Type*} [Category* A] [MonoidalCategory A] {B : Type*} [Category* B]
  [MonoidalCategory B] (F : A ⥤ B) (μ : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
  (natL : ∀ {x x' : A} (f : x ⟶ x') (y : A),
    F.map f ▷ F.obj y ≫ (μ x' y).hom = (μ x y).hom ≫ F.map (f ▷ y))
  (natR : ∀ (x : A) {y y' : A} (f : y ⟶ y'),
    F.obj x ◁ F.map f ≫ (μ x y').hom = (μ x y).hom ≫ F.map (x ◁ f))
  (assoc : ∀ x y z, (μ x y).hom ▷ F.obj z ≫ (μ (x ⊗ y) z).hom ≫ F.map (α_ x y z).hom =
    (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫ F.obj x ◁ (μ y z).hom ≫ (μ x (y ⊗ z)).hom)

include natL natR assoc in
/-- **A functor with a coherent tensorator that preserves the unit up to isomorphism is
monoidal.** -/
theorem Functor.nonempty_monoidal_of_tensorator (i : 𝟙_ B ≅ F.obj (𝟙_ A)) :
    Nonempty F.Monoidal :=
  let ⟨h, _⟩ := F.exists_coreMonoidal_of_tensorator μ natL natR assoc i
  ⟨h.toMonoidal⟩

end CategoryTheory

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The Satake category with a given convolution. -/
def Convolved (_ : ConvolutionStructure k M) := TorusDModule k M

namespace Convolved

variable (c c' : ConvolutionStructure k M)

instance : Category (Convolved c) := inferInstanceAs (Category (TorusDModule k M))

instance : MonoidalCategory (Convolved c) := c.toMonoidalCategory

/-- The identity as a functor between the two monoidal categories. -/
def identity : Convolved c ⥤ Convolved c' := 𝟭 (TorusDModule k M)

section Maps

variable {c} {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
  {x y z : DRPoint k M R} {p : TwistedDRPoint k M R}

/-- A map of the first factor acts on the first element of a convolution. -/
theorem whiskerRight_mul {A A' : Convolved c} (φ : A ⟶ A') (B : Convolved c)
    (h : IsTwistedClass g x y z p) (a : (TorusDModule.crystal A).value R x)
    (b : (TorusDModule.crystal B).value R y) :
    Crystal.valueMap (φ ▷ B).1 R z ((c.product A B).mul h a b) =
      (c.product A' B).mul h (Crystal.valueMap φ.1 R x a) b := by
  rw [← tensorHom_id]
  exact c.natural φ (𝟙 B) h a b

/-- A map of the second factor acts on the second element of a convolution. -/
theorem whiskerLeft_mul (A : Convolved c) {B B' : Convolved c} (φ : B ⟶ B')
    (h : IsTwistedClass g x y z p) (a : (TorusDModule.crystal A).value R x)
    (b : (TorusDModule.crystal B).value R y) :
    Crystal.valueMap (A ◁ φ).1 R z ((c.product A B).mul h a b) =
      (c.product A B').mul h a (Crystal.valueMap φ.1 R y b) := by
  rw [← id_tensorHom]
  exact c.natural (𝟙 A) φ h a b

end Maps

/-- The comparison of the tensor products. -/
def tensorator (A B : Convolved c) :
    (identity c c').obj A ⊗ (identity c c').obj B ≅ (identity c c').obj (A ⊗ B) :=
  (c'.product A B).comparison (c.product A B)

/-- It carries the convolution of two elements to their convolution. -/
theorem tensorator_mul {A B : Convolved c} {R : CommAlgCat.{u} k}
    {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
    (a : (TorusDModule.crystal A).value R x) (b : (TorusDModule.crystal B).value R y) :
    Crystal.valueMap (tensorator c c' A B).hom.1 R z ((c'.product A B).mul h a b) =
      (c.product A B).mul h a b :=
  (c'.product A B).compare_mul (c.product A B) h a b

theorem tensorator_whiskerRight {A A' : Convolved c} (φ : A ⟶ A') (B : Convolved c) :
    (identity c c').map φ ▷ (identity c c').obj B ≫ (tensorator c c' A' B).hom =
      (tensorator c c' A B).hom ≫ (identity c c').map (φ ▷ B) := by
  refine (c'.product A B).hom_ext fun {R g x y z p} h a b => ?_
  refine (congrArg (Crystal.valueMap (tensorator c c' A' B).hom.1 R z)
    (whiskerRight_mul (c := c') φ B h a b)).trans ?_
  refine (tensorator_mul c c' h _ b).trans ?_
  refine (whiskerRight_mul (c := c) φ B h a b).symm.trans ?_
  exact (congrArg (Crystal.valueMap (φ ▷ B).1 R z) (tensorator_mul c c' h a b)).symm

theorem tensorator_whiskerLeft (A : Convolved c) {B B' : Convolved c} (φ : B ⟶ B') :
    (identity c c').obj A ◁ (identity c c').map φ ≫ (tensorator c c' A B').hom =
      (tensorator c c' A B).hom ≫ (identity c c').map (A ◁ φ) := by
  refine (c'.product A B).hom_ext fun {R g x y z p} h a b => ?_
  refine (congrArg (Crystal.valueMap (tensorator c c' A B').hom.1 R z)
    (whiskerLeft_mul (c := c') A φ h a b)).trans ?_
  refine (tensorator_mul c c' h a _).trans ?_
  refine (whiskerLeft_mul (c := c) A φ h a b).symm.trans ?_
  exact (congrArg (Crystal.valueMap (A ◁ φ).1 R z) (tensorator_mul c c' h a b)).symm

theorem tensorator_associativity (A B C : Convolved c) :
    (tensorator c c' A B).hom ▷ (identity c c').obj C ≫ (tensorator c c' (A ⊗ B) C).hom ≫
        (identity c c').map (α_ A B C).hom =
      (α_ ((identity c c').obj A) ((identity c c').obj B) ((identity c c').obj C)).hom ≫
        (identity c c').obj A ◁ (tensorator c c' B C).hom ≫ (tensorator c c' A (B ⊗ C)).hom := by
  refine ConvolutionProduct.hom_ext₃ (c'.product A B)
    (c'.product ((identity c c').obj A ⊗ (identity c c').obj B : Convolved c') C)
    fun {R g g' x y w xy yw xyw p p' q q'} h h' j j' a b t => ?_
  refine Eq.trans (b := (c.product A (B ⊗ C : Convolved c)).mul j' a ((c.product B C).mul j b t))
    ?_ (Eq.symm ?_)
  · refine Eq.trans ?_ (c.mul_assoc A B C h h' j j' a b t)
    refine congrArg (Crystal.valueMap (α_ A B C).hom.1 R xyw) ?_
    refine Eq.trans ?_ (congrArg (fun v => (c.product (A ⊗ B : Convolved c) C).mul h' v t)
      (tensorator_mul c c' h a b))
    refine Eq.trans ?_ (tensorator_mul c c' h' _ t)
    exact congrArg (Crystal.valueMap (tensorator c c' (A ⊗ B) C).hom.1 R xyw)
      (whiskerRight_mul (c := c') (tensorator c c' A B).hom _ h' _ t)
  · refine Eq.trans (congrArg (fun v => Crystal.valueMap (tensorator c c' A (B ⊗ C)).hom.1 R xyw
      (Crystal.valueMap ((identity c c').obj A ◁ (tensorator c c' B C).hom).1 R xyw v))
      (c'.mul_assoc A B C h h' j j' a b t)) ?_
    refine Eq.trans (congrArg (Crystal.valueMap (tensorator c c' A (B ⊗ C)).hom.1 R xyw)
      (whiskerLeft_mul (c := c') A (tensorator c c' B C).hom j' a _)) ?_
    refine (tensorator_mul c c' j' a _).trans ?_
    exact congrArg ((c.product A (B ⊗ C : Convolved c)).mul j' a) (tensorator_mul c c' j b t)

/-- The units of two convolutions are isomorphic. -/
def unitIso : 𝟙_ (Convolved c') ≅ (identity c c').obj (𝟙_ (Convolved c)) :=
  (identity c c').mapIso (ρ_ (show Convolved c from 𝟙_ (Convolved c'))).symm ≪≫
    (tensorator c c' (show Convolved c from 𝟙_ (Convolved c')) (𝟙_ (Convolved c))).symm ≪≫
      λ_ ((identity c c').obj (𝟙_ (Convolved c)))

/-- **Two convolutions on the Satake category are the same monoidal structure**: the identity is a
monoidal functor between them. -/
theorem nonempty_monoidal_identity : Nonempty (identity c c').Monoidal :=
  (identity c c').nonempty_monoidal_of_tensorator (tensorator c c') (tensorator_whiskerRight c c')
    (tensorator_whiskerLeft c c') (tensorator_associativity c c') (unitIso c c')

end Convolved

/-- **An equivalence that respects convolution does so for every choice of the convolution
products.** -/
theorem IsConvolution.nonempty_monoidal {e : TorusDModule k M ≌ TorusSatakeCat k M}
    (he : IsConvolution e) (c : ConvolutionStructure k M) :
    Nonempty (@Functor.Monoidal _ _ c.toMonoidalCategory _ _
      (LanglandsSatake.Torus.convolutionMonoidal k M) e.functor) := by
  let _ := LanglandsSatake.Torus.convolutionMonoidal k M
  obtain ⟨c', ⟨h⟩⟩ := he
  obtain ⟨i⟩ := Convolved.nonempty_monoidal_identity c c'
  let F : Convolved c' ⥤ TorusSatakeCat k M := e.functor
  have : F.Monoidal := h
  exact ⟨(inferInstance : (Convolved.identity c c' ⋙ F).Monoidal)⟩

end StatementNotions.SatakeTorus

end
