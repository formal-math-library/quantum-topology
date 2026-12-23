/-
The matrix model of `ℤ/2`-graded vector spaces with the Koszul sign braiding and the category
of super vector spaces.
-/
import Canon.Lemmas.TensorCat.VecG.Fibre
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.Functor
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Projection

/-!
# Super vector spaces as `ℤ/2`-graded vector spaces in the matrix model

The category `TensorCat.SVec` of super vector spaces (representations of `ℤ/2` with the sign
twisted braiding) and the matrix model `TensorCat.VecG ℂ ω` of `ℤ/2`-graded vector spaces
describe the same braided category when `ω` is trivial and the braiding of the matrix model is
given by the Koszul sign.  This file constructs the comparison functor and proves that it is
a braided equivalence.

## Main definitions

* `TensorCat.VecG.koszulSign`: the Koszul sign of two elements of `ℤ/2`.
* `TensorCat.VecG.toSVec ω`: the functor `VecG ℂ ω ⥤ SVec`.  An object goes to the space of
  functions on its basis vectors, on which the generator of `ℤ/2` multiplies the coordinate
  of a basis vector of odd degree by `-1`; a morphism goes to the linear map of its matrix.
  It is additive, linear, fully faithful and essentially surjective, for every `ω`.
* `TensorCat.VecG.toSVecMonoidal hω`: the monoidal structure of the functor, when `ω` is
  constant equal to `1`.
* `TensorCat.VecG.toSVecBraided ζ hω hc`: the braided structure of the functor, for an abelian
  3-cocycle `ζ = (ω, c)` with `ω` constant equal to `1` and `c` the Koszul sign.

## Main results

* `TensorCat.SVec.braiding_hom_tmul`: the braiding of super vector spaces on a pure tensor.
* `TensorCat.VecG.exists_basis_of_involution`: an involution of a finite dimensional complex
  vector space has a basis of eigenvectors.
* `TensorCat.VecG.nonempty_toSVec_single_iso_fermion`: the one-dimensional object of odd
  degree goes to the fermion.
* `TensorCat.VecG.isBraidedEquivalent_sVec_of_koszulSign`: the braided category of
  `ℤ/2`-graded vector spaces of an abelian 3-cocycle with trivial associator and the Koszul
  sign as braiding is braided equivalent to `SVec`.
* `TensorCat.VecG.isBraidedEquivalent_sVec`: the model `TensorCat.VecG.sVecCocycle ℂ` of
  super vector spaces is braided equivalent to `SVec`; the functor `toSVec` is braided for it
  (`TensorCat.VecG.toSVecBraidedSVecCocycle`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace TensorCat

namespace SVec

/-! ### Components of morphisms of super vector spaces -/

theorem comp_hom {A B C : SVec.1} (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

theorem id_hom (A : SVec.1) : (𝟙 A : A ⟶ A).hom = 𝟙 A.V := rfl

theorem add_hom {A B : SVec.1} (f g : A ⟶ B) : (f + g).hom = f.hom + g.hom := rfl

theorem sub_hom {A B : SVec.1} (f g : A ⟶ B) : (f - g).hom = f.hom - g.hom := rfl

theorem smul_hom {A B : SVec.1} (c : ℂ) (f : A ⟶ B) : (c • f).hom = c • f.hom := rfl

theorem associator_hom_hom (A B C : SVec.1) : (α_ A B C).hom.hom = (α_ A.V B.V C.V).hom :=
  Action.associator_hom_hom A B C

theorem leftUnitor_hom_hom (A : SVec.1) : (λ_ A).hom.hom = (λ_ A.V).hom :=
  Action.leftUnitor_hom_hom A

theorem rightUnitor_hom_hom (A : SVec.1) : (ρ_ A).hom.hom = (ρ_ A.V).hom :=
  Action.rightUnitor_hom_hom A

theorem whiskerRight_hom {A B : SVec.1} (f : A ⟶ B) (C : SVec.1) : (f ▷ C).hom = f.hom ▷ C.V :=
  rfl

theorem whiskerLeft_hom (A : SVec.1) {B C : SVec.1} (f : B ⟶ C) : (A ◁ f).hom = A.V ◁ f.hom :=
  rfl

theorem swap_hom_hom (A B : SVec.1) : (swap A B).hom.hom = (β_ A.V B.V).hom := rfl

theorem parity_hom (A : SVec.1) : (parity A).hom = A.ρ (Multiplicative.ofAdd 1) := rfl

/-- The braiding of two super vector spaces, as a morphism of vector spaces: the exchange of
the factors after the sign operator of the two parity involutions. -/
theorem braiding_hom_hom (A B : SVec.1) :
    (β_ A B).hom.hom =
      ((2⁻¹ : ℂ) • (𝟙 (A.V ⊗ B.V) + (parity A).hom ▷ B.V + A.V ◁ (parity B).hom -
        (parity A).hom ▷ B.V ≫ A.V ◁ (parity B).hom)) ≫ (β_ A.V B.V).hom := rfl

/-- The braiding of two super vector spaces on a pure tensor `x ⊗ y`, in terms of the parity
involutions `P`: it is `(y ⊗ x + y ⊗ P x + P y ⊗ x - P y ⊗ P x) / 2`. -/
theorem braiding_hom_tmul (A B : SVec.1) (x : A.V) (y : B.V) :
    (β_ A B).hom.hom.hom.hom (x ⊗ₜ[ℂ] y) =
      (2⁻¹ : ℂ) • (y ⊗ₜ[ℂ] x + y ⊗ₜ[ℂ] (parity A).hom.hom.hom x +
        (parity B).hom.hom.hom y ⊗ₜ[ℂ] x -
        (parity B).hom.hom.hom y ⊗ₜ[ℂ] (parity A).hom.hom.hom x) := by
  rw [braiding_hom_hom]
  change (β_ A.V.obj B.V.obj).hom.hom ((2⁻¹ : ℂ) • (x ⊗ₜ[ℂ] y +
    (parity A).hom.hom.hom x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] (parity B).hom.hom.hom y -
      (parity A).hom.hom.hom x ⊗ₜ[ℂ] (parity B).hom.hom.hom y)) = _
  rw [map_smul, map_sub, map_add, map_add]
  rfl

end SVec

namespace VecG

open groupCohomology

/-! ### The Koszul sign and the action of `ℤ/2` on graded vector spaces -/

/-- The Koszul sign of two elements of `ℤ/2`: `-1` when both are the generator, and `1`
otherwise. -/
def koszulSign (a b : Multiplicative (ZMod 2)) : ℂ :=
  if a = 1 ∨ b = 1 then 1 else -1

theorem koszulSign_one_left (b : Multiplicative (ZMod 2)) : koszulSign 1 b = 1 := by
  simp [koszulSign]

theorem koszulSign_one_right (a : Multiplicative (ZMod 2)) : koszulSign a 1 = 1 := by
  simp [koszulSign]

theorem koszulSign_ofAdd_one_ofAdd_one :
    koszulSign (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = -1 := by
  have h : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [koszulSign, h]

theorem koszulSign_mul_left (a b c : Multiplicative (ZMod 2)) :
    koszulSign (a * b) c = koszulSign a c * koszulSign b c := by
  have h : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  rcases SVec.eq_one_or_eq_ofAdd_one a with rfl | rfl <;>
    rcases SVec.eq_one_or_eq_ofAdd_one b with rfl | rfl <;>
    rcases SVec.eq_one_or_eq_ofAdd_one c with rfl | rfl <;>
    simp [koszulSign, h, h2]

theorem koszulSign_mul_right (a b c : Multiplicative (ZMod 2)) :
    koszulSign a (b * c) = koszulSign a b * koszulSign a c := by
  have h : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  rcases SVec.eq_one_or_eq_ofAdd_one a with rfl | rfl <;>
    rcases SVec.eq_one_or_eq_ofAdd_one b with rfl | rfl <;>
    rcases SVec.eq_one_or_eq_ofAdd_one c with rfl | rfl <;>
    simp [koszulSign, h, h2]

theorem koszulSign_ofAdd_one_injective {a b : Multiplicative (ZMod 2)}
    (h : koszulSign (Multiplicative.ofAdd 1) a = koszulSign (Multiplicative.ofAdd 1) b) :
    a = b := by
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rcases SVec.eq_one_or_eq_ofAdd_one a with rfl | rfl <;>
    rcases SVec.eq_one_or_eq_ofAdd_one b with rfl | rfl <;>
    simp [koszulSign, h1] at h ⊢
  · norm_num at h
  · norm_num at h

variable {ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ}

/-- The action of an element `g` of `ℤ/2` on an object of `Vec_{ℤ/2}^ω`: the basis vector `i`
is multiplied by the Koszul sign of `g` and the degree of `i`. -/
def parityHom (g : Multiplicative (ZMod 2)) (X : VecG ℂ ω) : X ⟶ X :=
  mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun i => koszulSign g (X.deg i))

theorem parityHom_one (X : VecG ℂ ω) : parityHom 1 X = 𝟙 X :=
  (mono_refl_eq_id_iff X _).2 fun _ => koszulSign_one_left _

theorem parityHom_mul (g h : Multiplicative (ZMod 2)) (X : VecG ℂ ω) :
    parityHom (g * h) X = parityHom h X ≫ parityHom g X := by
  rw [parityHom, parityHom, parityHom, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun i => by rw [koszulSign_mul_left, mul_comm]; rfl)

theorem parityHom_naturality (g : Multiplicative (ZMod 2)) {X Y : VecG ℂ ω} (f : X ⟶ Y) :
    parityHom g X ≫ f = f ≫ parityHom g Y := by
  apply hom_ext
  intro i l
  rw [parityHom, parityHom, mat_comp_mono, mat_mono_comp]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : X.deg i = Y.deg l
  · rw [h, mul_comm]
  · rw [mat_eq_zero f h, zero_mul, mul_zero]

theorem parityHom_tensor (g : Multiplicative (ZMod 2)) (X Y : VecG ℂ ω) :
    parityHom g X ⊗ₘ parityHom g Y = parityHom g (X ⊗ Y) := by
  rw [parityHom, parityHom, parityHom, tensorHom_mono]
  exact mono_congr (fun _ => rfl) (fun p => (koszulSign_mul_right _ _ _).symm)

theorem parityHom_unit (g : Multiplicative (ZMod 2)) :
    parityHom g (𝟙_ (VecG ℂ ω)) = 𝟙 (𝟙_ (VecG ℂ ω)) :=
  (mono_refl_eq_id_iff _ _).2 fun _ => koszulSign_one_right _

/-! ### The functor -/

variable (ω) in
/-- The coordinate functor of `Vec_{ℤ/2}^ω` with values in finite dimensional vector spaces:
an object goes to the space of functions on its basis vectors. -/
def toFGModuleCat : VecG ℂ ω ⥤ FGModuleCat.{0} ℂ :=
  (ModuleCat.isFG ℂ).lift (toModuleCat ω) fun X => (inferInstance : Module.Finite ℂ (X.ι → ℂ))

theorem toFGModuleCat_map_hom_hom {X Y : VecG ℂ ω} (f : X ⟶ Y) :
    ((toFGModuleCat ω).map f).hom.hom = Matrix.toLinearMapRight' (mat f) := rfl

/-- The action of `ℤ/2` on the coordinate space of an object of `Vec_{ℤ/2}^ω`: the generator
multiplies the coordinate of a basis vector of odd degree by `-1`. -/
def parityRep (X : VecG ℂ ω) : Multiplicative (ZMod 2) →* End ((toFGModuleCat ω).obj X) where
  toFun g := (toFGModuleCat ω).map (parityHom g X)
  map_one' := by rw [parityHom_one, CategoryTheory.Functor.map_id]; rfl
  map_mul' g h := by rw [parityHom_mul, CategoryTheory.Functor.map_comp]; rfl

variable (ω) in
/-- The functor from `ℤ/2`-graded vector spaces, in the matrix model, to super vector spaces:
an object goes to the space of functions on its basis vectors, on which the generator of
`ℤ/2` multiplies the coordinate of a basis vector of odd degree by `-1`; a morphism goes to
the linear map of its matrix. -/
def toSVec : VecG ℂ ω ⥤ SVec.1 where
  obj X := Action.mk ((toFGModuleCat ω).obj X) (parityRep X)
  map {X Y} f :=
    { hom := (toFGModuleCat ω).map f
      comm := fun g => by
        change (toFGModuleCat ω).map (parityHom g X) ≫ (toFGModuleCat ω).map f =
          (toFGModuleCat ω).map f ≫ (toFGModuleCat ω).map (parityHom g Y)
        rw [← Functor.map_comp, ← Functor.map_comp, parityHom_naturality] }
  map_id X := Action.Hom.ext ((toFGModuleCat ω).map_id X)
  map_comp f g := Action.Hom.ext ((toFGModuleCat ω).map_comp f g)

theorem toSVec_obj_V (X : VecG ℂ ω) : ((toSVec ω).obj X).V = (toFGModuleCat ω).obj X := rfl

theorem toSVec_obj_ρ (X : VecG ℂ ω) (g : Multiplicative (ZMod 2)) :
    ((toSVec ω).obj X).ρ g = (toFGModuleCat ω).map (parityHom g X) := rfl

theorem toSVec_map_hom {X Y : VecG ℂ ω} (f : X ⟶ Y) :
    ((toSVec ω).map f).hom = (toFGModuleCat ω).map f := rfl

instance toSVec_additive : (toSVec ω).Additive where
  map_add {X Y} f g := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    exact map_add Matrix.toLinearMapRight' (mat f) (mat g)

instance toSVec_linear : (toSVec ω).Linear ℂ where
  map_smul {X Y} f a := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    exact congrArg ModuleCat.Hom.hom (Functor.Linear.map_smul (F := toModuleCat ω) f a)

instance toSVec_faithful : (toSVec ω).Faithful where
  map_injective {X Y} f g h := by
    apply mat_injective
    apply Matrix.toLinearMapRight'.injective
    exact congrArg (fun φ : (toSVec ω).obj X ⟶ (toSVec ω).obj Y => φ.hom.hom.hom) h

theorem mat_parityHom (g : Multiplicative (ZMod 2)) (X : VecG ℂ ω) :
    mat (parityHom g X) = Matrix.diagonal fun i => koszulSign g (X.deg i) := rfl

instance toSVec_full : (toSVec ω).Full where
  map_surjective {X Y} φ := by
    obtain ⟨L, hL⟩ : ∃ L : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ), L = φ.hom.hom.hom := ⟨_, rfl⟩
    have hcomm : L ∘ₗ Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) X)) =
        Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) Y)) ∘ₗ L := by
      rw [hL]
      exact congrArg (fun ψ : (toFGModuleCat ω).obj X ⟶ (toFGModuleCat ω).obj Y => ψ.hom.hom)
        (φ.comm (Multiplicative.ofAdd 1))
    have hM : PreservesDeg X.deg Y.deg (LinearMap.toMatrixRight' L) := by
      intro i j hij
      have h1 := congrArg LinearMap.toMatrixRight' hcomm
      rw [LinearMap.toMatrixRight'_comp, LinearMap.toMatrixRight'_comp] at h1
      have h2 := congrFun (congrFun h1 i) j
      simp only [LinearEquiv.apply_symm_apply, mat_parityHom,
        Matrix.diagonal_mul, Matrix.mul_diagonal] at h2
      by_contra h0
      exact hij (koszulSign_ofAdd_one_injective (mul_right_cancel₀ h0
        (h2.trans (mul_comm _ _))))
    refine ⟨ofMat _ hM, ?_⟩
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    exact (Matrix.toLinearMapRight'.apply_symm_apply L).trans hL

/-! ### The monoidal structure -/

/-- When the cocycle is constant equal to `1`, the coordinate functor with values in finite
dimensional vector spaces is monoidal. -/
@[instance_reducible]
def toFGModuleCatMonoidal (hω : ∀ a b c, ω.1 a b c = 1) : (toFGModuleCat ω).Monoidal :=
  letI := (toModuleCatCoreMonoidal hω).toMonoidal
  SubcategoryLift.monoidal (ModuleCat.isFG ℂ) (toModuleCat ω) _


/-- The comparison of the unit objects. -/
def toSVecε (hω : ∀ a b c, ω.1 a b c = 1) : 𝟙_ SVec.1 ≅ (toSVec ω).obj (𝟙_ (VecG ℂ ω)) :=
  letI := toFGModuleCatMonoidal hω
  Action.mkIso (M := 𝟙_ SVec.1) (N := (toSVec ω).obj (𝟙_ (VecG ℂ ω)))
    (Functor.Monoidal.εIso (toFGModuleCat ω)) (fun g => by
      have h1 : (toFGModuleCat ω).map (parityHom g (𝟙_ (VecG ℂ ω))) = 𝟙 _ := by
        rw [parityHom_unit, CategoryTheory.Functor.map_id]
      change 𝟙 _ ≫ (Functor.Monoidal.εIso (toFGModuleCat ω)).hom =
        (Functor.Monoidal.εIso (toFGModuleCat ω)).hom ≫
          (toFGModuleCat ω).map (parityHom g (𝟙_ (VecG ℂ ω)))
      rw [h1, Category.id_comp, Category.comp_id])

/-- The comparison of the tensor products. -/
def toSVecμ (hω : ∀ a b c, ω.1 a b c = 1) (X Y : VecG ℂ ω) :
    (toSVec ω).obj X ⊗ (toSVec ω).obj Y ≅ (toSVec ω).obj (X ⊗ Y) :=
  letI := toFGModuleCatMonoidal hω
  Action.mkIso (M := (toSVec ω).obj X ⊗ (toSVec ω).obj Y) (N := (toSVec ω).obj (X ⊗ Y))
    (Functor.Monoidal.μIso (toFGModuleCat ω) X Y) (fun g => by
      change ((toFGModuleCat ω).map (parityHom g X) ⊗ₘ (toFGModuleCat ω).map (parityHom g Y)) ≫
          Functor.LaxMonoidal.μ (toFGModuleCat ω) X Y =
        Functor.LaxMonoidal.μ (toFGModuleCat ω) X Y ≫
          (toFGModuleCat ω).map (parityHom g (X ⊗ Y))
      rw [← parityHom_tensor]
      exact Functor.LaxMonoidal.μ_natural (toFGModuleCat ω) (parityHom g X) (parityHom g Y))

theorem toSVecε_hom_hom (hω : ∀ a b c, ω.1 a b c = 1) :
    letI := toFGModuleCatMonoidal hω
    (toSVecε hω).hom.hom = Functor.LaxMonoidal.ε (toFGModuleCat ω) := rfl

theorem toSVecμ_hom_hom (hω : ∀ a b c, ω.1 a b c = 1) (X Y : VecG ℂ ω) :
    letI := toFGModuleCatMonoidal hω
    (toSVecμ hω X Y).hom.hom = Functor.LaxMonoidal.μ (toFGModuleCat ω) X Y := rfl

/-- When the cocycle is constant equal to `1`, the functor to super vector spaces is
monoidal: the comparison isomorphisms are those of the coordinate functor, which commute with
the actions of `ℤ/2`. -/
def toSVecCoreMonoidal (hω : ∀ a b c, ω.1 a b c = 1) : (toSVec ω).CoreMonoidal :=
  letI := toFGModuleCatMonoidal hω
  { εIso := toSVecε hω
    μIso := toSVecμ hω
    μIso_hom_natural_left := fun f X' =>
      Action.Hom.ext (Functor.LaxMonoidal.μ_natural_left (toFGModuleCat ω) f X')
    μIso_hom_natural_right := fun X' f =>
      Action.Hom.ext (Functor.LaxMonoidal.μ_natural_right (toFGModuleCat ω) X' f)
    associativity := fun X Y Z => by
      apply Action.Hom.ext
      rw [SVec.comp_hom, SVec.comp_hom, SVec.comp_hom, SVec.comp_hom, SVec.associator_hom_hom,
        SVec.whiskerRight_hom, SVec.whiskerLeft_hom]
      exact Functor.LaxMonoidal.associativity (toFGModuleCat ω) X Y Z
    left_unitality := fun X => by
      apply Action.Hom.ext
      rw [SVec.comp_hom, SVec.comp_hom, SVec.leftUnitor_hom_hom, SVec.whiskerRight_hom]
      exact Functor.LaxMonoidal.left_unitality (toFGModuleCat ω) X
    right_unitality := fun X => by
      apply Action.Hom.ext
      rw [SVec.comp_hom, SVec.comp_hom, SVec.rightUnitor_hom_hom, SVec.whiskerLeft_hom]
      exact Functor.LaxMonoidal.right_unitality (toFGModuleCat ω) X }

/-- When the cocycle is constant equal to `1`, the functor to super vector spaces is
monoidal. -/
@[instance_reducible]
def toSVecMonoidal (hω : ∀ a b c, ω.1 a b c = 1) : (toSVec ω).Monoidal :=
  (toSVecCoreMonoidal hω).toMonoidal

/-! ### The braiding -/

/-- The action of an element of `ℤ/2` multiplies the coordinate of a basis vector by the
Koszul sign of its degree. -/
theorem toLinearMapRight'_parityHom_apply (g : Multiplicative (ZMod 2)) (X : VecG ℂ ω)
    (x : X.ι → ℂ) (i : X.ι) :
    Matrix.toLinearMapRight' (mat (parityHom g X)) x i = x i * koszulSign g (X.deg i) :=
  toLinearMapRight'_monomial_apply (Equiv.refl X.ι) _ x i

/-- For an abelian 3-cocycle `(ω, c)` on `ℤ/2` with `ω` constant equal to `1` and `c` the
Koszul sign, the functor to super vector spaces is braided. -/
@[instance_reducible]
def toSVecBraided (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
    (hω : ∀ a b c, ζ.1.1 a b c = 1) (hc : ∀ a b, (ζ.1.2 a b : ℂ) = koszulSign a b) :
    (toSVec (mulAbelianCocycles₃.toCocycle ζ)).Braided :=
  letI := toSVecMonoidal (ω := mulAbelianCocycles₃.toCocycle ζ) hω
  { braided := fun X Y => by
      apply Action.Hom.ext
      apply FGModuleCat.hom_ext
      apply TensorProduct.ext'
      intro (x : X.ι → ℂ) (y : Y.ι → ℂ)
      funext (q : Y.ι × X.ι)
      change Matrix.toLinearMapRight' (mat (β_ X Y).hom) (piTensorEquiv X.ι Y.ι (x ⊗ₜ[ℂ] y)) q =
        piTensorEquiv Y.ι X.ι
          ((β_ ((toSVec (mulAbelianCocycles₃.toCocycle ζ)).obj X)
            ((toSVec (mulAbelianCocycles₃.toCocycle ζ)).obj Y)).hom.hom.hom.hom (x ⊗ₜ[ℂ] y)) q
      refine (toLinearMapRight'_monomial_apply (Equiv.prodComm X.ι Y.ι)
        (fun p => (ζ.1.2 (X.deg p.1) (Y.deg p.2) : ℂ)) _ q).trans ?_
      obtain ⟨j, i⟩ := q
      refine Eq.trans ?_ (congrArg (fun t => piTensorEquiv Y.ι X.ι t (j, i))
        (SVec.braiding_hom_tmul ((toSVec (mulAbelianCocycles₃.toCocycle ζ)).obj X)
          ((toSVec (mulAbelianCocycles₃.toCocycle ζ)).obj Y) x y).symm)
      change _ = piTensorEquiv Y.ι X.ι ((2⁻¹ : ℂ) • (y ⊗ₜ[ℂ] x +
        y ⊗ₜ[ℂ] Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) X)) x +
        Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) Y)) y ⊗ₜ[ℂ] x -
        Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) Y)) y ⊗ₜ[ℂ]
          Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) X)) x)) (j, i)
      rw [map_smul, map_sub, map_add, map_add]
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, piTensorEquiv_tmul,
        toLinearMapRight'_parityHom_apply, hc, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk, smul_eq_mul]
      have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
      rcases SVec.eq_one_or_eq_ofAdd_one (X.deg i) with hi | hi <;>
        rcases SVec.eq_one_or_eq_ofAdd_one (Y.deg j) with hj | hj <;>
        simp only [hi, hj, koszulSign, h1, or_true, true_or, or_self, if_true, if_false] <;>
        ring }

/-! ### Essential surjectivity -/

/-- An involution of a finite dimensional complex vector space has a basis of eigenvectors,
for the eigenvalue `1` and for the eigenvalue `-1`. -/
theorem exists_basis_of_involution {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (P : W →ₗ[ℂ] W) (hP : ∀ w, P (P w) = w) :
    ∃ (n m : ℕ) (B : Module.Basis (Fin n ⊕ Fin m) ℂ W),
      (∀ i, P (B (Sum.inl i)) = B (Sum.inl i)) ∧ ∀ j, P (B (Sum.inr j)) = -B (Sum.inr j) := by
  set Q : W →ₗ[ℂ] W := (2⁻¹ : ℂ) • (LinearMap.id + P) with hQ
  have hQQ : IsIdempotentElem Q := by
    apply LinearMap.ext
    intro w
    simp only [hQ, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, hP]
    module
  have hc : IsCompl (LinearMap.range Q) (LinearMap.ker Q) :=
    LinearMap.IsIdempotentElem.isCompl hQQ
  have h1 : ∀ w ∈ LinearMap.range Q, P w = w := by
    rintro w ⟨u, rfl⟩
    simp only [hQ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
      map_add, hP]
    module
  have h2 : ∀ w ∈ LinearMap.ker Q, P w = -w := by
    intro w hw
    have h0 : (2⁻¹ : ℂ) • (w + P w) = 0 := hw
    have h3 : w + P w = 0 := (smul_eq_zero.1 h0).resolve_left (by norm_num)
    exact eq_neg_of_add_eq_zero_right h3
  let b₁ := Module.finBasis ℂ (LinearMap.range Q)
  let b₂ := Module.finBasis ℂ (LinearMap.ker Q)
  refine ⟨_, _, (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl _ _ hc), fun i => ?_, fun j => ?_⟩
  · rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
    exact h1 _ (b₁ i).2
  · rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
    exact h2 _ (b₂ j).2

instance toSVec_essSurj : (toSVec ω).EssSurj where
  mem_essImage V := by
    obtain ⟨n, m, B, hB₁, hB₂⟩ := exists_basis_of_involution (W := V.V)
      (SVec.parity V).hom.hom.hom (fun w =>
        congrArg (fun f : V ⟶ V => f.hom.hom.hom w) (SVec.parity_comp_parity V))
    let X : VecG ℂ ω := Obj.of ℂ ω (Fin n ⊕ Fin m)
      (Sum.elim (fun _ => 1) (fun _ => Multiplicative.ofAdd 1))
    refine ⟨X, ⟨Action.mkIso (M := (toSVec ω).obj X) (N := V)
      ((ModuleCat.isFG ℂ).isoMk B.equivFun.symm.toModuleIso) (fun g => ?_)⟩⟩
    rcases SVec.eq_one_or_eq_ofAdd_one g with rfl | rfl
    · rw [map_one, map_one]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro (c : Fin n ⊕ Fin m → ℂ)
      change B.equivFun.symm
          (Matrix.toLinearMapRight' (mat (parityHom (Multiplicative.ofAdd 1) X)) c) =
        (SVec.parity V).hom.hom.hom (B.equivFun.symm c)
      rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, toLinearMapRight'_parityHom_apply]
      rcases i with i | j
      · rw [hB₁]
        change (c (Sum.inl i) * koszulSign (Multiplicative.ofAdd 1) 1) • _ = _
        rw [koszulSign_one_right, mul_one]
      · rw [hB₂]
        change (c (Sum.inr j) * koszulSign (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) • _
          = _
        rw [koszulSign_ofAdd_one_ofAdd_one, mul_neg, mul_one, neg_smul, smul_neg]

/-- The functor to super vector spaces is an equivalence of categories. -/
instance toSVec_isEquivalence : (toSVec ω).IsEquivalence where

/-- The functor to super vector spaces sends the one-dimensional object of odd degree to an
object isomorphic to the fermion. -/
theorem nonempty_toSVec_single_iso_fermion :
    Nonempty ((toSVec ω).obj (single ℂ ω (Multiplicative.ofAdd 1)) ≅ SVec.fermion) := by
  refine ⟨Action.mkIso (M := (toSVec ω).obj (single ℂ ω (Multiplicative.ofAdd 1)))
    (N := SVec.fermion) ((ModuleCat.isFG ℂ).isoMk (LinearEquiv.funUnique PUnit ℂ ℂ).toModuleIso)
    (fun g => ?_)⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro (c : PUnit → ℂ)
  change Matrix.toLinearMapRight' (mat (parityHom g (single ℂ ω (Multiplicative.ofAdd 1)))) c
      PUnit.unit = (SVec.fermion.ρ g).hom.hom (c PUnit.unit)
  rw [toLinearMapRight'_parityHom_apply, SVec.fermion_ρ]
  change c PUnit.unit * koszulSign g (Multiplicative.ofAdd 1) =
    (-1 : ℂ) ^ (Multiplicative.toAdd g).val * c PUnit.unit
  rcases SVec.eq_one_or_eq_ofAdd_one g with rfl | rfl
  · rw [koszulSign_one_left, toAdd_one, ZMod.val_zero, pow_zero, mul_one, one_mul]
  · rw [koszulSign_ofAdd_one_ofAdd_one, toAdd_ofAdd, ZMod.val_one, pow_one, mul_comm]

/-- For an abelian 3-cocycle `(ω, c)` on `ℤ/2` with `ω` constant equal to `1` and `c` the
Koszul sign (`c(a, b) = -1` when `a` and `b` are both the generator, and `1` otherwise), the
braided category `Vec_{ℤ/2}^{(ω, c)}` of graded vector spaces in the matrix model is braided
equivalent to the category of super vector spaces. -/
theorem isBraidedEquivalent_sVec_of_koszulSign
    (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
    (hω : ∀ a b c, ζ.1.1 a b c = 1) (hc : ∀ a b, (ζ.1.2 a b : ℂ) = koszulSign a b) :
    IsBraidedEquivalent ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) SVec.1 :=
  letI := toSVecBraided ζ hω hc
  ⟨toSVec (mulAbelianCocycles₃.toCocycle ζ), inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-! ### The model of super vector spaces -/

/-- The braiding scalars of the model of super vector spaces are the Koszul signs. -/
theorem sVecCocycle_braid_eq_koszulSign (a b : Multiplicative (ZMod 2)) :
    ((sVecCocycle ℂ).1.2 a b : ℂ) = koszulSign a b := by
  rw [sVecCocycle_braid]
  rcases SVec.eq_one_or_eq_ofAdd_one a with rfl | rfl
  · rw [toAdd_one, zero_mul, zsign_zero, Units.val_one, koszulSign_one_left]
  · rcases SVec.eq_one_or_eq_ofAdd_one b with rfl | rfl
    · rw [toAdd_one, mul_zero, zsign_zero, Units.val_one, koszulSign_one_right]
    · rw [toAdd_ofAdd, mul_one, zsign_one, Units.val_neg, Units.val_one,
        koszulSign_ofAdd_one_ofAdd_one]

/-- The functor from the model `Vec_{ℤ/2}^{(1, c)}`, `c(a, b) = (-1)^(a b)`, of super vector
spaces to the category of super vector spaces is braided. -/
instance toSVecBraidedSVecCocycle :
    (toSVec (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).Braided :=
  toSVecBraided (sVecCocycle ℂ) (fun _ _ _ => rfl) sVecCocycle_braid_eq_koszulSign

/-- **The two models of super vector spaces are braided equivalent.** The braided category
`Vec_{ℤ/2}^{(1, c)}` of `ℤ/2`-graded vector spaces in the matrix model, with trivial associator
and braiding `c(a, b) = (-1)^(a b)`, is braided equivalent to the category `SVec` of super
vector spaces, by the functor `TensorCat.VecG.toSVec`. -/
theorem isBraidedEquivalent_sVec :
    IsBraidedEquivalent ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) SVec.1 :=
  isBraidedEquivalent_sVec_of_koszulSign (sVecCocycle ℂ) (fun _ _ _ => rfl)
    sVecCocycle_braid_eq_koszulSign

end VecG

end TensorCat

end
