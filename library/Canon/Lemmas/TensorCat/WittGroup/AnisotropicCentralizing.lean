/-
Completely anisotropic categories that centralize each other in a Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.CentralAlgebra.Central
import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.Lemmas.TensorCat.WittGroup.Products
import Canon.TensorCat.BraidedEquivalence

/-!
# Completely anisotropic categories that centralize each other in a Drinfeld centre

Let `C` and `D` be braided fusion categories in which every connected étale algebra is
isomorphic to the unit object, and let `i : C ⥤ Z(A)` and `j : D ⥤ Z(A)` be braided functors
with centralizing images and `FPdim C * FPdim D = FPdim(A)²`.

* `TensorCat.full_central_of_anisotropic`: the composite of `i` with the forgetful functor is
  full, because the algebra of this central functor is trivial.
* `TensorCat.isBraidedEquivalent_of_centralizing_of_anisotropic`: both composites are
  equivalences and the composite of one with the inverse of the other is a braided equivalence
  from `D` with the reversed braiding to `C` (Davydov–Müger–Nikshych–Ostrik,
  Theorem 5.13).
-/

universe w v v' u u₁ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

section Braided

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  {A : Type u} [Category.{v'} A] [MonoidalCategory A]

/-- The half-braidings of two objects of the centre that centralize each other are inverse to
each other at the underlying objects. -/
theorem DrinfeldCenter.halfBraiding_hom_eq_inv_of_centralize (X Y : DrinfeldCenter A)
    (h : Centralize X Y) :
    (DrinfeldCenter.halfBraiding X ((DrinfeldCenter.forget A).obj Y)).hom =
      (DrinfeldCenter.halfBraiding Y ((DrinfeldCenter.forget A).obj X)).inv := by
  have h' : (DrinfeldCenter.halfBraiding X ((DrinfeldCenter.forget A).obj Y)).hom ≫
      (DrinfeldCenter.halfBraiding Y ((DrinfeldCenter.forget A).obj X)).hom = 𝟙 _ := by
    have h0 := congrArg (DrinfeldCenter.forget A).map h
    rw [Functor.map_comp, DrinfeldCenter.forget_map_braiding_hom,
      DrinfeldCenter.forget_map_braiding_hom, CategoryTheory.Functor.map_id] at h0
    exact h0
  exact (Iso.comp_hom_eq_id _).1 h'

/-- The half-braiding of an object, followed by morphisms into objects `P` and `W`, is the
inverse half-braiding of `W` at `P` when the two objects of the centre centralize each other. -/
theorem DrinfeldCenter.halfBraiding_comp_tensorHom_of_centralize (Z W : DrinfeldCenter A)
    (h : Centralize Z W) {P b : A} (x : (DrinfeldCenter.forget A).obj Z ⟶ P)
    (y : b ⟶ (DrinfeldCenter.forget A).obj W) :
    (DrinfeldCenter.halfBraiding Z b).hom ≫ (y ⊗ₘ x) =
      (x ⊗ₘ y) ≫ (DrinfeldCenter.halfBraiding W P).inv := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def' x,
    ← reassoc_of% (DrinfeldCenter.halfBraiding_naturality Z y),
    DrinfeldCenter.halfBraiding_hom_eq_inv_of_centralize Z W h, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact DrinfeldCenter.halfBraiding_naturality W x

/-- A braided functor to the centre carries the braiding to the half-braiding. -/
theorem DrinfeldCenter.forget_map_braiding (F : C ⥤ DrinfeldCenter A) [F.Braided] (X Y : C) :
    μ (F ⋙ DrinfeldCenter.forget A) X Y ≫ (F ⋙ DrinfeldCenter.forget A).map (β_ X Y).hom =
      (DrinfeldCenter.halfBraiding (F.obj X) ((F ⋙ DrinfeldCenter.forget A).obj Y)).hom ≫
        μ (F ⋙ DrinfeldCenter.forget A) Y X := by
  have h := congrArg (DrinfeldCenter.forget A).map (Functor.LaxBraided.braided (F := F) X Y)
  rw [Functor.map_comp, Functor.map_comp, DrinfeldCenter.forget_map_braiding_hom] at h
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc]
  exact ((congrArg (_ ≫ ·) h).trans (Category.id_comp _)).trans
    (congrArg (_ ≫ ·) (Category.id_comp _).symm)

/-- A monoidal functor `E` that is inverse to the first of two central functors with
centralizing images carries the reverse braiding along the second one to the braiding. -/
theorem braided_comp_inverse (i : C ⥤ DrinfeldCenter A) [i.Braided] (j : D ⥤ DrinfeldCenter A)
    [j.Braided] [(i ⋙ DrinfeldCenter.forget A).Faithful] (E : A ⥤ C) [E.Monoidal]
    (c : E ⋙ i ⋙ DrinfeldCenter.forget A ≅ 𝟭 A)
    (hc : ∀ P Q : A, μ (i ⋙ DrinfeldCenter.forget A) (E.obj P) (E.obj Q) ≫
      (i ⋙ DrinfeldCenter.forget A).map (μ E P Q) ≫ c.hom.app (P ⊗ Q) =
        c.hom.app P ⊗ₘ c.hom.app Q)
    (hcomm : ∀ (X : C) (Y : D), Centralize (i.obj X) (j.obj Y)) (Y Y' : D) :
    μ ((j ⋙ DrinfeldCenter.forget A) ⋙ E) Y Y' ≫
        ((j ⋙ DrinfeldCenter.forget A) ⋙ E).map (β_ Y' Y).inv =
      (β_ (((j ⋙ DrinfeldCenter.forget A) ⋙ E).obj Y)
          (((j ⋙ DrinfeldCenter.forget A) ⋙ E).obj Y')).hom ≫
        μ ((j ⋙ DrinfeldCenter.forget A) ⋙ E) Y' Y := by
  let F := i ⋙ DrinfeldCenter.forget A
  let J := j ⋙ DrinfeldCenter.forget A
  let s : J.obj Y ⊗ J.obj Y' ⟶ J.obj Y' ⊗ J.obj Y :=
    (DrinfeldCenter.halfBraiding (j.obj Y') (J.obj Y)).inv
  have hs : μ J Y Y' ≫ J.map (β_ Y' Y).inv = s ≫ μ J Y' Y := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← cancel_mono (J.map (β_ Y' Y).hom), Category.assoc,
      ← J.map_comp, Iso.inv_hom_id, J.map_id, Category.comp_id]
    exact (DrinfeldCenter.forget_map_braiding j Y' Y).symm
  suffices hE : μ E (J.obj Y) (J.obj Y') ≫ E.map s =
      (β_ (E.obj (J.obj Y)) (E.obj (J.obj Y'))).hom ≫ μ E (J.obj Y') (J.obj Y) by
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc]
    rw [← E.map_comp]
    refine (congrArg (fun f => μ E _ _ ≫ E.map f) hs).trans ?_
    rw [E.map_comp, reassoc_of% hE]
    rfl
  have key : (DrinfeldCenter.halfBraiding (i.obj (E.obj (J.obj Y)))
        (F.obj (E.obj (J.obj Y')))).hom ≫ (c.hom.app (J.obj Y') ⊗ₘ c.hom.app (J.obj Y)) =
      (c.hom.app (J.obj Y) ⊗ₘ c.hom.app (J.obj Y')) ≫ s :=
    DrinfeldCenter.halfBraiding_comp_tensorHom_of_centralize _ _ (hcomm _ _) _ _
  have hn : F.map (E.map s) ≫ c.hom.app (J.obj Y' ⊗ J.obj Y) =
      c.hom.app (J.obj Y ⊗ J.obj Y') ≫ s := c.hom.naturality s
  apply F.map_injective
  rw [← cancel_epi (μ F (E.obj (J.obj Y)) (E.obj (J.obj Y'))),
    ← cancel_mono (c.hom.app (J.obj Y' ⊗ J.obj Y)), F.map_comp, F.map_comp]
  simp only [Category.assoc]
  have hcP : μ F (E.obj (J.obj Y)) (E.obj (J.obj Y')) ≫ F.map (μ E (J.obj Y) (J.obj Y')) ≫
      c.hom.app (J.obj Y ⊗ J.obj Y') = c.hom.app (J.obj Y) ⊗ₘ c.hom.app (J.obj Y') := hc _ _
  have hb : μ F (E.obj (J.obj Y)) (E.obj (J.obj Y')) ≫
      F.map (β_ (E.obj (J.obj Y)) (E.obj (J.obj Y'))).hom =
      (DrinfeldCenter.halfBraiding (i.obj (E.obj (J.obj Y))) (F.obj (E.obj (J.obj Y')))).hom ≫
        μ F (E.obj (J.obj Y')) (E.obj (J.obj Y)) := DrinfeldCenter.forget_map_braiding i _ _
  rw [hn, reassoc_of% hcP, reassoc_of% hb]
  exact key.symm.trans (congrArg (_ ≫ ·) (hc (J.obj Y') (J.obj Y)).symm)

end Braided

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]

include k in
/-- A central functor out of a category in which every connected étale algebra is the unit is
full. -/
theorem full_central_of_anisotropic (i : C ⥤ DrinfeldCenter A) [i.Braided] [i.Additive]
    [i.Linear k]
    (hC : ∀ (E : C) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ C)) :
    (i ⋙ DrinfeldCenter.forget A).Full := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨E, _, hE, hdim⟩ := exists_condensable_of_central k i
  obtain ⟨u⟩ := hC E hE
  refine full_of_forall_hom_unit_eq_zero k _ fun X hX f hf => ?_
  have := fun X Y : A => IsLocallyFinite.finite_hom (k := k) X Y
  have h : 0 < Module.finrank k (X ⟶ 𝟙_ C) := by
    rw [← (Linear.homCongr k (Iso.refl X) u).finrank_eq, hdim]
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨f, hf⟩
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h
  have := IsLocallyFinite.hasKernels k C
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have : IsIso g := isIso_of_hom_simple hg
  exact ⟨asIso g⟩

omit [IsAlgClosed k] [CharZero k] [BraidedCategory C] [IsFusion k C] [MonoidalPreadditive A]
  [MonoidalLinear k A] [IsFusion k A] in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse of a linear monoidal equivalence is linear and monoidal, and the counit is
monoidal. -/
theorem exists_monoidal_inverse (F : C ⥤ A) [F.Monoidal] [F.IsEquivalence] [F.Additive]
    [F.Linear k] :
    ∃ (E : A ⥤ C) (_ : E.Monoidal) (c : E ⋙ F ≅ 𝟭 A), E.IsEquivalence ∧ E.Additive ∧
      E.Linear k ∧ ∀ P Q : A, μ F (E.obj P) (E.obj Q) ≫ F.map (μ E P Q) ≫ c.hom.app (P ⊗ Q) =
        c.hom.app P ⊗ₘ c.hom.app Q := by
  let e := F.asEquivalence
  let _ : e.functor.Monoidal := (inferInstance : F.Monoidal)
  let _ := e.inverseMonoidal
  have : e.functor.Additive := (inferInstance : F.Additive)
  have : e.functor.Linear k := (inferInstance : F.Linear k)
  refine ⟨e.inverse, inferInstance, e.counitIso, inferInstance, inferInstance, inferInstance,
    fun P Q => (congrArg (μ F _ _ ≫ ·)
      (e.functor_map_μ_inverse_comp_counit_app_tensor P Q)).trans
        (Functor.Monoidal.μ_δ_assoc _ _ _ _)⟩

variable {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]

include k in
/-- Two completely anisotropic braided fusion categories with centralizing braided functors to a
centre `Z(A)` and `FPdim C * FPdim D = FPdim(A)²` are braided equivalent after reversing the
braiding of one of them. -/
theorem isBraidedEquivalent_of_centralizing_of_anisotropic
    (i : C ⥤ DrinfeldCenter A) [i.Braided] [i.Additive] [i.Linear k]
    (j : D ⥤ DrinfeldCenter A) [j.Braided] [j.Additive] [j.Linear k]
    (hC : ∀ (E : C) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ C))
    (hD : ∀ (E : D) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ D))
    (hcomm : ∀ (X : C) (Y : D), Centralize (i.obj X) (j.obj Y))
    (hdim : FPdimCat k C * FPdimCat k D = FPdimCat k A ^ 2) :
    IsBraidedEquivalent k (RevBraided D) C := by
  let Fi := i ⋙ DrinfeldCenter.forget A
  let Fj := j ⋙ DrinfeldCenter.forget A
  have hne : 𝟙 (𝟙_ A) ≠ 0 := by
    have := IsFusion.simple_unit k A
    exact id_nonzero _
  have : Fi.Full := full_central_of_anisotropic k i hC
  have : Fj.Full := full_central_of_anisotropic k j hD
  have : Fi.Faithful := faithful_of_monoidal k Fi hne
  have : Fj.Faithful := faithful_of_monoidal k Fj hne
  have h1 := FPdimCat_le_of_fullyFaithful k Fi
  have h2 := FPdimCat_le_of_fullyFaithful k Fj
  have hpC := one_le_FPdimCat_of_isFusion k C
  have hpD := one_le_FPdimCat_of_isFusion k D
  have := essSurj_of_FPdimCat_le k Fi (by nlinarith)
  have := essSurj_of_FPdimCat_le k Fj (by nlinarith)
  have : Fi.IsEquivalence := { }
  have : Fj.IsEquivalence := { }
  obtain ⟨E, _, c, _, hE₁, hE₂, hc⟩ := exists_monoidal_inverse k Fi
  let _ : (Fj ⋙ E).Monoidal := inferInstance
  let Φ : RevBraided D ⥤ C := Fj ⋙ E
  let _ : Φ.Monoidal := (inferInstance : (Fj ⋙ E).Monoidal)
  let _ : Φ.Braided :=
    { braided := fun Y Y' => braided_comp_inverse i j E c hc hcomm Y Y' }
  have : Φ.IsEquivalence := (inferInstance : (Fj ⋙ E).IsEquivalence)
  have : Φ.Additive := (inferInstance : (Fj ⋙ E).Additive)
  have : Φ.Linear k := (inferInstance : Functor.Linear k (Fj ⋙ E))
  exact ⟨Φ, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end TensorCat
