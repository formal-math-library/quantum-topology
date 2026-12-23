/-
The global dimension of the category of modules over a condensable algebra with trivial twist.
-/
import Canon.Lemmas.StringNet.LoopAlgebra
import Canon.Lemmas.TensorCat.FreeMod.Spherical
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.ModularCat
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# The global dimension of the modules over a condensable algebra

Let `C` be a braided fusion category over an algebraically closed field with a ribbon
structure `θ`, and let `A` be a condensable algebra of `C` with `θ_A = 𝟙`.  The
category `ProjMod A` of retracts of free `A`-modules is a spherical fusion category for
`TensorCat.ProjMod.pivotal`.  Write `d` for dimensions in `C` and `d_A` for dimensions there.

* `TensorCat.ProjMod.scalarDim_free`: `d_A (X ⊗ A) = d X`.
* `TensorCat.ProjMod.homFreeLinearEquiv`: morphisms from the free module on `X` to a module
  with underlying object `M` are the morphisms `X ⟶ M` of `C`.
* `TensorCat.ProjMod.globalDim_mul_ribbonScalarDim`: the global dimension of `ProjMod A` times
  `d A` is the global dimension of `C`.

For the formula, count `∑ d_A P · d_A P · d A = ∑ d_A P · d M_P` over the simple modules `P`,
expand `d M_P` over the simple objects of `C`, and use that the free module functor is left
adjoint to the forgetful functor and preserves dimensions.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj
  Pivotal

universe w v u

namespace TensorCat

namespace ProjMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C]
variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
variable {A : C} [MonObj A]

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A morphism `g` from the free module on `X` to a retract `P` is fixed by the idempotent of
the underlying object of `P`. -/
theorem hom_comp_undMap_p {P : ProjMod A} {X : C}
    (g : (toKaroubi (FreeMod A)).obj (FreeMod.of X) ⟶ P) :
    g.f.hom ≫ FreeMod.undMap P.p = g.f.hom := by
  have h : g.f ≫ P.p = g.f := Karoubi.comp_p g
  simpa only [FreeMod.undMap, FreeMod.comp_hom] using congrArg FreeMod.Hom.hom h

omit [BraidedCategory C] in
/-- **Free modules are left adjoint to underlying objects.**  If the idempotent of `C` given
by a retract `P` of a free module splits through `M`, the morphisms from the free module on `X`
to `P` are the morphisms `X ⟶ M`, linearly. -/
def homFreeLinearEquiv {P : ProjMod A} {M : C} (i : M ⟶ P.X.obj ⊗ A) (p : P.X.obj ⊗ A ⟶ M)
    (hip : i ≫ p = 𝟙 M) (hpi : p ≫ i = FreeMod.undMap P.p) (X : C) :
    ((toKaroubi (FreeMod A)).obj (FreeMod.of X) ⟶ P) ≃ₗ[k] (X ⟶ M) where
  toFun g := g.f.hom ≫ p
  map_add' g g' := Preadditive.add_comp _ _ _ g.f.hom g'.f.hom p
  map_smul' c g := Linear.smul_comp _ _ _ c g.f.hom p
  invFun h := ⟨⟨h ≫ i⟩, by
    change 𝟙 (FreeMod.of X : FreeMod A) ≫ (⟨h ≫ i⟩ : (FreeMod.of X : FreeMod A) ⟶ P.X) ≫ P.p =
      ⟨h ≫ i⟩
    rw [Category.id_comp]
    apply FreeMod.hom_ext
    have h2 : (h ≫ i) ≫ FreeMod.undMap P.p = h ≫ i := by
      rw [← hpi, Category.assoc, reassoc_of% hip]
    simpa only [FreeMod.undMap, FreeMod.comp_hom] using h2⟩
  left_inv g := Karoubi.Hom.ext (FreeMod.hom_ext (by
    change (g.f.hom ≫ p) ≫ i = g.f.hom
    rw [Category.assoc, hpi, hom_comp_undMap_p g]))
  right_inv h := by
    change (h ≫ i) ≫ p = h
    rw [Category.assoc, hip, Category.comp_id]

variable [IsCommMonObj A] [RightRigidCategory C] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The dimension of a free module.**  For a ribbon structure `θ` with `θ_A = 𝟙`, the free
module on `X` has the dimension of `X`. -/
theorem scalarDim_free (hθ : IsRibbon θ) (hA : θ.hom.app A = 𝟙 A)
    (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1) (X : C) :
    @PivotalCategoryB.scalarDim (ProjMod A) _ _ _ k _ _ _ (pivotal hθ.1 hA)
      ((toKaroubi (FreeMod A)).obj (FreeMod.of X)) = ribbonScalarDim k θ X := by
  let _ := pivotal hθ.1 hA
  have hS : IsSpherical (ProjMod A) := isSpherical_of_isFusion k hθ hA
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hU' : Function.Bijective (algebraMap k (End (𝟙_ (ProjMod A)))) :=
    bijective_algebraMap_end_unit k hconn
  -- the trace of the identity of a free module is given by the trace in `C`
  have h1 : PivotalCategoryB.rightTrace (𝟙 ((toKaroubi (FreeMod A)).obj (FreeMod.of X))) =
      ribbonScalarDim k θ X • 𝟙 (𝟙_ (ProjMod A)) := by
    apply Karoubi.Hom.ext
    rw [rightTrace_pivotal_f hθ.1 hA]
    have hd : @Pivotal.rightTrace C _ _ X (Xᘁ : C) _ (TensorCat.twistedPairing θ X) (𝟙 X) =
        ribbonScalarDim k θ X • 𝟙 (𝟙_ C) := by
      rw [← ribbonTrace_eq_rightTrace]
      exact (endScalar_smul_id_eq hU _).symm
    have h2 : @Pivotal.rightTrace (FreeMod A) _ _ (FreeMod.of X) ((FreeMod.of X)ᘁ : FreeMod A) _
        (FreeMod.twistedPairing θ (FreeMod.of X)) (𝟙 (FreeMod.of X)) =
        FreeMod.inc (@Pivotal.rightTrace C _ _ X (Xᘁ : C) _ (TensorCat.twistedPairing θ X)
          (𝟙 X)) := by
      have hη : η_ (FreeMod.of X : FreeMod A) ((FreeMod.of X)ᘁ : FreeMod A) =
          FreeMod.inc (η_ X (Xᘁ : C)) := rfl
      have hε : @ExactPairing.evaluation (FreeMod A) _ _ ((FreeMod.of X)ᘁ : FreeMod A)
          (FreeMod.of X) (FreeMod.twistedPairing θ (FreeMod.of X)) =
          FreeMod.inc (@ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (TensorCat.twistedPairing θ X)) := rfl
      dsimp only [Pivotal.rightTrace]
      rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.id_comp, hη, hε,
        ← FreeMod.inc_comp]
    exact h2.trans ((congrArg FreeMod.inc hd).trans
      ((FreeMod.inc_smul k _ (𝟙 (𝟙_ C))).trans (by rw [FreeMod.inc_id]; rfl)))
  rw [← hS.leftTrace_eq_rightTrace] at h1
  exact (congrArg (endScalar k) h1).trans
    (endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hU') _)

variable [IsAlgClosed k]

/-- **The global dimension of the modules over a condensable algebra.**  For a ribbon structure
`θ` with `θ_A = 𝟙`, the global dimension of the category of retracts of free `A`-modules, for
any choice of its duals, times the dimension of `A` is the global dimension of `C`. -/
theorem globalDim_mul_ribbonScalarDim (hθ : IsRibbon θ) (hA : IsCondensable k A)
    (hA' : θ.hom.app A = 𝟙 A) :
    globalDim k (ProjMod A) * ribbonScalarDim k θ A = globalDim k C := by
  classical
  have hFA : IsFusion k (ProjMod A) := isFusion k hA
  obtain ⟨hrig⟩ := IsMultitensor.rigid (k := k) (C := C)
  let _ : LeftRigidCategory C := hrig.toLeftRigidCategory
  let _ := pivotal hθ.1 hA'
  have hS : IsSpherical (ProjMod A) := isSpherical_of_isFusion k hθ hA'
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfin : Finite (SimpleClass (ProjMod A)) :=
    SimpleClass.finite_of_isFiniteAbelian k (ProjMod A)
  let _ : Fintype (SimpleClass (ProjMod A)) := Fintype.ofFinite _
  rw [globalDim_eq_categoryDim, hθ.globalDim_eq_sum k]
  unfold PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype]
  have hdim : ∀ P : ProjMod A, PivotalCategoryB.scalarDim k P =
      ∑ a : SimpleClass (ProjMod A),
        PivotalCategoryB.scalarDim k a.out * (Module.finrank k (P ⟶ a.out) : k) :=
    @StringNet.scalarDim_eq_sum_mul_finrank k _ _ (ProjMod A) _ _ _ _ _ _
      { ProjMod.rightRigidCategory, ProjMod.leftRigidCategory with } _ hFA _
  -- the underlying objects of the simple modules
  have hic : IsIdempotentComplete C := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  choose M i p hip hpi using fun a : SimpleClass (ProjMod A) =>
    hic.idempotents_split _ (FreeMod.undMap a.out.p) (by rw [← FreeMod.undMap_comp, a.out.idem])
  -- the multiplicity of a simple module in a free module, by adjunction
  have hn : ∀ (x : SimpleClass C) (a : SimpleClass (ProjMod A)),
      Module.finrank k ((toKaroubi (FreeMod A)).obj (FreeMod.of x.out) ⟶ a.out) =
        Module.finrank k (x.out ⟶ M a) := fun x a =>
    (homFreeLinearEquiv (i a) (p a) (hip a) (hpi a) x.out).finrank_eq
  calc (∑ a : SimpleClass (ProjMod A), PivotalCategoryB.scalarDim k a.out ^ 2) *
        ribbonScalarDim k θ A
      = ∑ a : SimpleClass (ProjMod A),
          PivotalCategoryB.scalarDim k a.out * ribbonScalarDim k θ (M a) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← scalarDim_mul_ribbonScalarDim hθ hA' hA.2.2 a.out (i a) (p a) (hip a) (hpi a), sq,
          _root_.mul_assoc]
    _ = ∑ a : SimpleClass (ProjMod A), ∑ x : SimpleClass C, ribbonScalarDim k θ x.out *
          (PivotalCategoryB.scalarDim k a.out *
            (Module.finrank k ((toKaroubi (FreeMod A)).obj (FreeMod.of x.out) ⟶ a.out) : k)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ribbonScalarDim_eq_sum k θ (M a), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hn x a]
        ring
    _ = ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, ← hdim,
          scalarDim_free hθ hA' hA.2.2, sq]

end ProjMod

end TensorCat
