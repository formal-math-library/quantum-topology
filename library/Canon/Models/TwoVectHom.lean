import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.Constructions

open CategoryTheory MonoidalCategory Module

noncomputable section

namespace Canon.Models.TwoVectHom

/-- The linear map `ℚ → X` sending `1` to `x`, as a morphism of `Vec_ℚ`. -/
def linePt (X : FGModuleCat.{0} ℚ) (x : X) : FGModuleCat.of ℚ ℚ ⟶ X :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)

/-- `linePt` is additive in the vector. -/
theorem linePt_add (X : FGModuleCat.{0} ℚ) (x y : X) :
    linePt X (x + y) = linePt X x + linePt X y := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (1 : ℚ) • (x + y) = (1 : ℚ) • x + (1 : ℚ) • y
  rw [one_smul, one_smul, one_smul]

/-- `linePt` commutes with scalars. -/
theorem linePt_smul (X : FGModuleCat.{0} ℚ) (c : ℚ) (x : X) :
    linePt X (c • x) = c • linePt X x := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (1 : ℚ) • (c • x) = c • ((1 : ℚ) • x)
  rw [one_smul, one_smul]

/-- Composing `linePt X x` with a linear map `f` gives `linePt Y (f x)`. -/
theorem linePt_comp {X Y : FGModuleCat.{0} ℚ} (x : X) (f : X ⟶ Y) :
    linePt X x ≫ f = linePt Y (f.hom.hom x) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change f.hom.hom ((1 : ℚ) • x) = (1 : ℚ) • f.hom.hom x
  rw [one_smul, one_smul]

/-- The coordinate functionals of the chosen basis of `X`, as morphisms of `Vec_ℚ`. -/
def basisCoord (X : FGModuleCat.{0} ℚ) (i : Fin (finrank ℚ X)) : X ⟶ FGModuleCat.of ℚ ℚ :=
  FGModuleCat.ofHom ((Module.finBasis ℚ X).coord i)

/-- Evaluation of morphisms of `Vec_ℚ` at a vector, an additive map. -/
def evalAt {X Y : FGModuleCat.{0} ℚ} (y : X) : (X ⟶ Y) →+ Y where
  toFun f := f.hom.hom y
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coordinate functionals followed by the basis vectors sum to the identity. -/
theorem sum_basisCoord_linePt (X : FGModuleCat.{0} ℚ) :
    ∑ i, basisCoord X i ≫ linePt X ((Module.finBasis ℚ X) i) = 𝟙 X := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (map_sum (evalAt (Y := X) x)
    (fun i => basisCoord X i ≫ linePt X ((Module.finBasis ℚ X) i)) Finset.univ).trans ?_
  change ∑ i, ((Module.finBasis ℚ X).coord i x) • (Module.finBasis ℚ X) i = x
  exact (Module.finBasis ℚ X).sum_repr x

/-- `linePt X x` followed by the `i`-th coordinate is multiplication by the `i`-th coordinate
of `x`. -/
theorem linePt_basisCoord (X : FGModuleCat.{0} ℚ) (x : X) (i : Fin (finrank ℚ X)) :
    linePt X x ≫ basisCoord X i =
      ((Module.finBasis ℚ X).coord i x) • 𝟙 (FGModuleCat.of ℚ ℚ) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (Module.finBasis ℚ X).coord i ((1 : ℚ) • x) = ((Module.finBasis ℚ X).coord i x) • 1
  rw [one_smul, smul_eq_mul, mul_one]

variable (F : FGModuleCat.{0} ℚ ⥤ FGModuleCat.{0} ℚ) [F.Additive] [F.Linear ℚ]

/-- The bilinear map `F(ℚ) × X → F(X)`, `(m, x) ↦ F(x̂) m`. -/
def evalBilin (X : FGModuleCat.{0} ℚ) : F.obj (FGModuleCat.of ℚ ℚ) →ₗ[ℚ] X →ₗ[ℚ] F.obj X :=
  LinearMap.mk₂ ℚ (fun m x => (F.map (linePt X x)).hom.hom m)
    (fun m m' x => map_add _ m m')
    (fun c m x => map_smul _ c m)
    (fun m x y => by rw [linePt_add, F.map_add]; rfl)
    (fun c m x => by rw [linePt_smul, F.map_smul]; rfl)

/-- The component `F(ℚ) ⊗ X → F(X)`, `m ⊗ x ↦ F(x̂) m`. -/
def tensorToFunctor (X : FGModuleCat.{0} ℚ) :
    (tensorLeft (F.obj (FGModuleCat.of ℚ ℚ))).obj X ⟶ F.obj X :=
  FGModuleCat.ofHom (TensorProduct.lift (evalBilin F X))

/-- The inverse component `F(X) → F(ℚ) ⊗ X`, `y ↦ ∑ᵢ F(πᵢ) y ⊗ bᵢ`. -/
def functorToTensor (X : FGModuleCat.{0} ℚ) :
    F.obj X ⟶ (tensorLeft (F.obj (FGModuleCat.of ℚ ℚ))).obj X :=
  FGModuleCat.ofHom (∑ i, (TensorProduct.mk ℚ (F.obj (FGModuleCat.of ℚ ℚ)) X).flip
    ((Module.finBasis ℚ X) i) ∘ₗ (F.map (basisCoord X i)).hom.hom)

/-- `functorToTensor` is a left inverse of `tensorToFunctor`. -/
theorem tensorToFunctor_functorToTensor (X : FGModuleCat.{0} ℚ) :
    tensorToFunctor F X ≫ functorToTensor F X = 𝟙 _ := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun m x => ?_)
  change (∑ i, (TensorProduct.mk ℚ (F.obj (FGModuleCat.of ℚ ℚ)) X).flip
    ((Module.finBasis ℚ X) i) ∘ₗ (F.map (basisCoord X i)).hom.hom)
      ((F.map (linePt X x)).hom.hom m) = m ⊗ₜ x
  rw [LinearMap.sum_apply]
  have h : ∀ i, (F.map (basisCoord X i)).hom.hom ((F.map (linePt X x)).hom.hom m) =
      ((Module.finBasis ℚ X).coord i x) • m := fun i => by
    change (F.map (linePt X x) ≫ F.map (basisCoord X i)).hom.hom m = _
    rw [← F.map_comp, linePt_basisCoord, F.map_smul, F.map_id]
    rfl
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, h,
    TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
  congr 1
  exact (Module.finBasis ℚ X).sum_repr x

/-- `functorToTensor` is a right inverse of `tensorToFunctor`. -/
theorem functorToTensor_tensorToFunctor (X : FGModuleCat.{0} ℚ) :
    functorToTensor F X ≫ tensorToFunctor F X = 𝟙 _ := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  change TensorProduct.lift (evalBilin F X)
    ((∑ i, (TensorProduct.mk ℚ (F.obj (FGModuleCat.of ℚ ℚ)) X).flip
      ((Module.finBasis ℚ X) i) ∘ₗ (F.map (basisCoord X i)).hom.hom) y) = y
  rw [LinearMap.sum_apply, map_sum]
  have h := congrArg (fun g => (evalAt (Y := F.obj X) y) g)
    (congrArg F.map (sum_basisCoord_linePt X))
  simp only [F.map_sum, F.map_id, map_sum] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  change (F.map (linePt X _)).hom.hom ((F.map (basisCoord X i)).hom.hom y) =
    (F.map (basisCoord X i ≫ linePt X _)).hom.hom y
  rw [F.map_comp]
  rfl

/-- The components `tensorToFunctor` are natural in `X`. -/
theorem tensorToFunctor_naturality {X Y : FGModuleCat.{0} ℚ} (f : X ⟶ Y) :
    (tensorLeft (F.obj (FGModuleCat.of ℚ ℚ))).map f ≫ tensorToFunctor F Y =
      tensorToFunctor F X ≫ F.map f := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun m x => ?_)
  change (F.map (linePt Y (f.hom.hom x))).hom.hom m =
    (F.map f).hom.hom ((F.map (linePt X x)).hom.hom m)
  rw [← linePt_comp, F.map_comp]
  rfl

/-- Every additive `ℚ`-linear endofunctor `F` of `Vec_ℚ` is tensoring with its value at the line:
`F ≅ F(ℚ) ⊗ -`. -/
theorem nonempty_iso_tensorLeft :
    Nonempty (F ≅ tensorLeft (F.obj (FGModuleCat.of ℚ ℚ))) :=
  ⟨(NatIso.ofComponents (fun X => ⟨tensorToFunctor F X, functorToTensor F X,
      tensorToFunctor_functorToTensor F X, functorToTensor_tensorToFunctor F X⟩)
    (fun f => tensorToFunctor_naturality F f)).symm⟩

/-- Tensoring with the plane `ℚ²` multiplies the dimension of a rational vector space by two. -/
theorem finrank_tensorLeft_plane (X : FGModuleCat.{0} ℚ) :
    finrank ℚ ((tensorLeft (FGModuleCat.of ℚ (Fin 2 → ℚ))).obj X) = 2 * finrank ℚ X := by
  have h : finrank ℚ ↑(FGModuleCat.of ℚ (Fin 2 → ℚ) ⊗ X) =
      finrank ℚ (Fin 2 → ℚ) * finrank ℚ X :=
    Module.finrank_tensorProduct (R := ℚ) (S := ℚ) (M := Fin 2 → ℚ) (M' := X)
  rw [Module.finrank_fin_fun] at h
  exact h

/-- The value of `ℚ² ⊗ -` at the line `ℚ` is two-dimensional. -/
theorem finrank_tensorLeft_plane_line :
    finrank ℚ ((tensorLeft (FGModuleCat.of ℚ (Fin 2 → ℚ))).obj (FGModuleCat.of ℚ ℚ)) = 2 := by
  rw [finrank_tensorLeft_plane]
  change 2 * finrank ℚ ℚ = 2
  rw [Module.finrank_self]

/-- Isomorphic finite-dimensional rational vector spaces have the same dimension. -/
theorem finrank_eq_of_iso {X Y : FGModuleCat.{0} ℚ} (e : X ≅ Y) : finrank ℚ X = finrank ℚ Y :=
  (FGModuleCat.isoToLinearEquiv e).finrank_eq

/-- `ℚ² ⊗ -` is tensoring with its own value at the line: `ℚ² ⊗ - ≅ (ℚ² ⊗ ℚ) ⊗ -`, by the
right unitor of `ℚ²`. -/
def tensorLeftPlaneIsoValue :
    tensorLeft (FGModuleCat.of ℚ (Fin 2 → ℚ)) ≅
      tensorLeft ((tensorLeft (FGModuleCat.of ℚ (Fin 2 → ℚ))).obj (FGModuleCat.of ℚ ℚ)) :=
  (tensoringLeft (FGModuleCat.{0} ℚ)).mapIso (ρ_ (FGModuleCat.of ℚ (Fin 2 → ℚ))).symm

/-- `ℚ² ⊗ -` is not isomorphic to the identity functor: at the line the dimensions are 2 and 1. -/
theorem not_nonempty_tensorLeft_plane_iso_id :
    ¬Nonempty (tensorLeft (FGModuleCat.of ℚ (Fin 2 → ℚ)) ≅ 𝟭 (FGModuleCat.{0} ℚ)) :=
  fun ⟨e⟩ => by
    have h := finrank_eq_of_iso (e.app (FGModuleCat.of ℚ ℚ))
    rw [finrank_tensorLeft_plane_line] at h
    change 2 = finrank ℚ ℚ at h
    rw [Module.finrank_self] at h
    exact absurd h (by decide)

/-- The line `ℚ` is not isomorphic to any value of `ℚ² ⊗ -` (all values have even dimension), so
`ℚ² ⊗ -` is not essentially surjective and not an equivalence. -/
theorem not_nonempty_tensorLeft_plane_iso_line (X : FGModuleCat.{0} ℚ) :
    ¬Nonempty ((tensorLeft (FGModuleCat.of ℚ (Fin 2 → ℚ))).obj X ≅ FGModuleCat.of ℚ ℚ) :=
  fun ⟨e⟩ => by
    have h := finrank_eq_of_iso e
    rw [finrank_tensorLeft_plane] at h
    change 2 * finrank ℚ X = finrank ℚ ℚ at h
    rw [Module.finrank_self] at h
    omega

/-- The identity of the value of `ℚ² ⊗ -` at the line is not the zero map (the value is a
nonzero space). -/
theorem id_tensorLeft_plane_line_ne_zero :
    𝟙 ((tensorLeft (FGModuleCat.of ℚ (Fin 2 → ℚ))).obj (FGModuleCat.of ℚ ℚ)) ≠ 0 := fun h => by
  have hs : Subsingleton
      ((tensorLeft (FGModuleCat.of ℚ (Fin 2 → ℚ))).obj (FGModuleCat.of ℚ ℚ)) :=
    ⟨fun x y => by
      have hx := congrArg (fun g => g.hom.hom x) h
      have hy := congrArg (fun g => g.hom.hom y) h
      change x = 0 at hx
      change y = 0 at hy
      rw [hx, hy]⟩
  have h2 := finrank_tensorLeft_plane_line
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact absurd h2 (by decide)

end Canon.Models.TwoVectHom
