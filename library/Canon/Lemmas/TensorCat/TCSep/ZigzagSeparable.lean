/-
A finite tensor category with a dual whose evaluation and coevaluation have adjoints with
projective units is separable: the morphisms of its Drinfeld centre are von Neumann regular.
-/
import Canon.Lemmas.DrinfeldCenter.RegularSeparable
import Canon.Lemmas.TensorCat.Dual.ModuleRetractAdjunction
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple
import Canon.Lemmas.TensorCat.TCSep.ActCenterComposite
import Canon.Lemmas.TensorCat.TCSep.ActCenterFullyFaithful
import Canon.Lemmas.TensorCat.TCSep.ExternalActCenter
import Canon.Lemmas.TensorCat.TCSep.ModuleRetractRegular

/-!
# Separability from the zigzag equation

Let `C` and `D` be finite tensor categories over a perfect field with products `E = C ⊠ D`
and `E' = D ⊠ C`, and let `ev`, from `E` to `Vect`, and `coev`, from `Vect` to `E'`, satisfy
the first zigzag equation: the composite `Z` of `I = C ⊠ coev` and `J = ev ⊠ C` is equivalent
to the identity bimodule category of `C`. Suppose that `ev` is semisimple and a retract of
`E` as a left module category (`TensorCat.LeftModuleRetract`), as it is when `ev` has a left
adjoint whose unit takes the unit object of `Vect` to a projective object. Then every
morphism `φ : x ⟶ y` of the Drinfeld centre of `C` is von Neumann regular
(`TensorCat.FinTensorCat.exists_comp_comp_eq_of_zigzag`). A central object acts on a
bimodule category by a 2-morphism, and a morphism of the centre by a 3-morphism
(`TensorCat.FinBimodCat.actCenter`); the regularity travels along the zigzag:

* on `ev`, the 3-morphism of `φ ⊠ 𝟙` is regular, as every 3-morphism between endomorphisms
  of a semisimple retract of the acting category is
  (`TensorCat.FinBimodCat.exists_comp_comp_eq_of_leftModuleRetract`);
* on `J = ev ⊠ C`, so is the 3-morphism of `(φ ⊠ 𝟙) ⊠ 𝟙`
  (`TensorCat.FinBimodCat.ExternalProduct.exists_comp_comp_eq_actCenter`), which is the
  3-morphism of `φ ⊠ (𝟙 ⊠ 𝟙)` in the other presentation of `C ⊠ D ⊠ C`
  (`TensorCat.FinTensorCat.Product.IsAssociative.nonempty_centerLift_iso`);
* on `I = C ⊠ coev`, the left action of `φ ⊠ 𝟙` is the right action of `φ ⊠ (𝟙 ⊠ 𝟙)`
  (`TensorCat.FinBimodCat.ExternalProduct.nonempty_actCenter_iso_actCenterRight`), so on the
  composite `Z` the 3-morphism of `φ ⊠ 𝟙` is regular
  (`TensorCat.FinBimodCat.Composite.exists_comp_comp_eq_actCenter`), and `φ ⊠ 𝟙` is `φ` in the
  centre of `C ⊠ Vect = C`
  (`TensorCat.FinTensorCat.Product.IsRightUnit.nonempty_centerLift_iso`);
* on `Z`, equivalent to the identity bimodule category of `C`, the 3-morphisms between the
  2-morphisms of central objects are the morphisms of the centre
  (`TensorCat.FinBimodCat.full_actCenter_of_equivalence`,
  `TensorCat.FinBimodCat.faithful_actCenter_of_equivalence`).

A semisimple finite tensor category whose centre has regular morphisms is separable
(`TensorCat.IsMultifusion.isSeparable_of_regular_center`); this gives
`TensorCat.FinTensorCat.isSeparable_of_zigzag_of_projective`, on the hypotheses of
`TensorCat.FinTensorCat.isSemisimple_of_zigzag_of_projective`.
-/

namespace CategoryTheory

/-- A morphism isomorphic, as an arrow, to a von Neumann regular morphism is von Neumann
regular. -/
theorem exists_comp_comp_eq_of_arrow_iso {C : Type*} [Category C] {a b a' b' : C}
    {f : a ⟶ b} {f' : a' ⟶ b'} (ea : a ≅ a') (eb : b ≅ b')
    (w : f ≫ eb.hom = ea.hom ≫ f') (h : ∃ g : b ⟶ a, f ≫ g ≫ f = f) :
    ∃ g' : b' ⟶ a', f' ≫ g' ≫ f' = f' := by
  obtain ⟨g, hg⟩ := h
  have hf' : f' = ea.inv ≫ f ≫ eb.hom := by rw [w, Iso.inv_hom_id_assoc]
  refine ⟨eb.inv ≫ g ≫ ea.hom, ?_⟩
  rw [hf']
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hg]

end CategoryTheory

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k]

namespace FinTensorCat

open FinBimodCat

/-- Let `C` and `D` be finite tensor categories with products `E = C ⊠ D` and `E' = D ⊠ C`,
and let `ev`, from `E` to `Vect`, and `coev`, from `Vect` to `E'`, satisfy the first zigzag
equation: the composite of `C ⊠ coev` and `ev ⊠ C` is equivalent to the identity bimodule
category of `C`. If `ev` is semisimple and a retract of `E` as a left module category, then
every morphism `φ` of the Drinfeld centre of `C` is von Neumann regular: `φ ≫ ψ ≫ φ = φ` for
some morphism `ψ` of the centre. -/
theorem exists_comp_comp_eq_of_zigzag {C D E E' : FinTensorCat.{w, w, w + 1} k}
    {P : Product C D E} {P' : Product D C E'} {ev : FinBimodCat k E (vect k)}
    {coev : FinBimodCat k (vect k) E'} [IsSemisimple ev.carrier]
    (R : LeftModuleRetract E.carrier ev.carrier)
    (hz : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct (regular C) coev U T I) ∧
          Nonempty (ExternalProduct ev (regular C) T' U' J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular C)))
    {x y : DrinfeldCenter C.carrier} (φ : x ⟶ y) : ∃ ψ : y ⟶ x, φ ≫ ψ ≫ φ = φ := by
  obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨cZ⟩, ⟨Φ⟩⟩ := hz
  -- the action of `φ ⊠ 𝟙` on `ev` is regular
  have h₁ := exists_comp_comp_eq_of_leftModuleRetract R (ev.actCenter.map (P.centerLift.map φ))
  -- so is the action of `(φ ⊠ 𝟙) ⊠ 𝟙` on `J = ev ⊠ C`
  have h₂ := eJ.exists_comp_comp_eq_actCenter (P.centerLift.map φ) h₁
  -- and that of `φ ⊠ (𝟙 ⊠ 𝟙)`, the same morphism in the other presentation of `W`
  obtain ⟨θ⟩ := hT.nonempty_centerLift_iso
  have h₃ : ∃ ξ : J.actCenter.obj (T.centerLift.obj y) ⟶ J.actCenter.obj (T.centerLift.obj x),
      J.actCenter.map (T.centerLift.map φ) ≫ ξ ≫ J.actCenter.map (T.centerLift.map φ) =
        J.actCenter.map (T.centerLift.map φ) :=
    exists_comp_comp_eq_of_arrow_iso (J.actCenter.mapIso (θ.app x).symm)
      (J.actCenter.mapIso (θ.app y).symm) (by
        simp only [Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, ← Functor.map_comp]
        exact congrArg J.actCenter.map (θ.inv.naturality φ)) h₂
  -- on `I = C ⊠ coev` the left action of `φ ⊠ 𝟙` is the right action of `φ ⊠ (𝟙 ⊠ 𝟙)`
  obtain ⟨κ⟩ := eI.nonempty_actCenter_iso_actCenterRight
  have h₄ := cZ.exists_comp_comp_eq_actCenter (κ.app x) (κ.app y) (κ.hom.naturality φ) h₃
  -- `φ ⊠ 𝟙` is `φ` in the centre of `C ⊠ Vect = C`
  obtain ⟨u⟩ := hU.nonempty_centerLift_iso
  have h₅ : ∃ ξ : Z.actCenter.obj y ⟶ Z.actCenter.obj x,
      Z.actCenter.map φ ≫ ξ ≫ Z.actCenter.map φ = Z.actCenter.map φ :=
    exists_comp_comp_eq_of_arrow_iso (Z.actCenter.mapIso (u.app x))
      (Z.actCenter.mapIso (u.app y)) (by
        simp only [Functor.mapIso_hom, Iso.app_hom, ← Functor.map_comp]
        exact congrArg Z.actCenter.map (u.hom.naturality φ)) h₄
  -- the action on `Z`, equivalent to the identity bimodule category, is fully faithful
  have := full_actCenter_of_equivalence Φ
  have := faithful_actCenter_of_equivalence Φ
  obtain ⟨ξ, hξ⟩ := h₅
  exact ⟨Z.actCenter.preimage ξ, Z.actCenter.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, hξ])⟩

/-- Let `C` and `D` be finite tensor categories over a perfect field with products
`E = C ⊠ D` and `E' = D ⊠ C`, and let `ev`, from `E` to `Vect`, and `coev`, from `Vect` to
`E'`, satisfy the first zigzag equation. If `ev` has a left adjoint and `coev` a right
adjoint, and the units of the two adjunctions take the unit object of `Vect` to projective
objects, then `C` is separable. -/
theorem isSeparable_of_zigzag_of_projective [PerfectField k]
    {C D E E' : FinTensorCat.{w, w, w + 1} k}
    {P : Product C D E} {P' : Product D C E'} {ev : FinBimodCat k E (vect k)}
    {coev : FinBimodCat k (vect k) E'} {L : FinBimodCat k (vect k) E} (adj : Adjunction L ev)
    (hω : Projective (adj.unit.toFunctor.obj (𝟙_ (vect k).carrier)))
    {Rc : FinBimodCat k E' (vect k)} (adjc : Adjunction coev Rc)
    (hωc : Projective (adjc.unit.toFunctor.obj (𝟙_ (vect k).carrier)))
    (hz : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct (regular C) coev U T I) ∧
          Nonempty (ExternalProduct ev (regular C) T' U' J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular C))) :
    IsSeparable k C.carrier := by
  have hC : IsSemisimple C.carrier := isSemisimple_of_zigzag_of_projective adj hω adjc hωc hz
  have hev : IsSemisimple ev.carrier :=
    IsFiniteAbelian.isSemisimple_of_forall_projective k _ (adj.projective_right hω)
  obtain ⟨R, -⟩ := adj.exists_leftModuleRetract hω
  have hm : IsMultifusion k C.carrier :=
    { C.isFiniteAbelian, hC with
      rigid := C.rigid
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }
  exact hm.isSeparable_of_regular_center fun φ => exists_comp_comp_eq_of_zigzag R hz φ

end FinTensorCat

end TensorCat
