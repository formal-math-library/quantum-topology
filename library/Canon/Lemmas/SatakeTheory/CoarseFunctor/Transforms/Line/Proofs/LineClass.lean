import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.Proofs.SchemeClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.PointCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafMultiples
import Canon.Lemmas.SatakeTheory.CohomologyNotions.TopClass

/-!
# The class of the projective line

On a smooth scheme the maps from the shifts of the unit to the unit are the extensions of the
structure module by itself.  On the projective line there is one in degree two, up to multiples.

## Main results

* `SatakeTheory.Transforms.finrank_shift_unit`: the comparison with extensions.
* `SatakeTheory.Transforms.exists_class_projectiveLine`: the second cohomology is one-dimensional.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (projectiveLine Spec Smooth IsSeparated QuasiCompact)
open CategoryTheory.Abelian ClassicalLanglands LanglandsSpectral SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (point toPoint isStableCategory_qcoh isIso_proj_deRham_point
  isShiftedField_shift isShiftedField_structureSheaf)

namespace SatakeTheory.Transforms

attribute [local instance] hasExt_differentialOperatorSheaf

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Semilinear bijections preserve dimensions. -/
theorem finrank_eq_of_semilinear {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] {β : V →+ V'} (hβ : Function.Bijective β) {τ : k ≃+* k}
    (h : ∀ (c : k) v, β (c • v) = τ c • β v) : Module.finrank k V = Module.finrank k V' := by
  have h' := congrArg Cardinal.toNat
    (lift_rank_eq_of_equiv_equiv τ (AddEquiv.ofBijective β hβ) τ.bijective h)
  rwa [Cardinal.toNat_lift, Cardinal.toNat_lift] at h'

/-- Multiples of maps to the pullback of a sheaf. -/
theorem comp_hoPull_sectionScalar {X Y : Prestack k} (t : X ⟶ Y)
    (u : StableHomotopy (isStableCategory_qcoh Y)) {M : StableHomotopy (isStableCategory_qcoh X)}
    (f : M ⟶ (hoPull t).obj u) (c : k) :
    f ≫ (hoPull t).map (sectionScalar u c : u ⟶ u) = c • f := by
  rw [sectionScalar_eq_smul_id, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul,
    Category.comp_id]

/-- Classes on a smooth scheme are extensions. -/
theorem finrank_unitObject_shift (W : Over (Spec (.of k))) [Smooth W.hom] [IsSeparated W.hom]
    [QuasiCompact W.hom] (n : ℕ) :
    Module.finrank k (unitObject (schemePoints W).deRham ⟶
      (unitObject (schemePoints W).deRham)⟦(n : ℤ)⟧) =
    Module.finrank k (Ext (structureModule W) (structureModule W) n) := by
  let Y := (schemePoints W).deRham
  have := isIso_proj_deRham_point k
  let p := point k
  let b : p ⟶ Prestack.deRham p :=
    ObjectProperty.homMk (Over.homMk (p.proj ≫ inv (Prestack.deRham p).proj)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
        (Category.comp_id _))))
  let t : Y ⟶ Prestack.deRham p := toPoint Y ≫ b
  obtain ⟨u, hu, β, hβ, τ, hτ⟩ := exists_classes_equiv W t n
  have h1 (c : k) (f : unitObject Y ⟶ (hoPull t).obj u) : β (c • f) = τ c • β f :=
    (congrArg β (comp_hoPull_sectionScalar t u f c).symm).trans
      (hτ c (sectionScalar u c) (hoEvaluation_sectionScalar u c) f)
  obtain ⟨i⟩ := RK1.nonempty_iso_hoPullback_shift t n
  obtain ⟨j⟩ := nonempty_iso_of_isShiftedField hu
    (isShiftedField_shift isShiftedField_structureSheaf n)
  let e : (hoPull t).obj u ≅ (unitObject Y)⟦(n : ℤ)⟧ := (hoPull t).mapIso j ≪≫ i
  refine (Linear.homCongr k (Iso.refl (unitObject Y)) e).finrank_eq.symm.trans ?_
  exact finrank_eq_of_semilinear (V := unitObject Y ⟶ (hoPull t).obj u) hβ h1

/-- Pullback preserves shifts of the unit. -/
theorem Crystals.nonempty_pull_shift_iso {X Y : ClassicalPrestack k}
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (n : ℤ) :
    Nonempty ((pull f).obj ((𝟙_ (Crystals Y))⟦n⟧) ≅ (𝟙_ (Crystals X))⟦n⟧) :=
  ⟨((pull f).commShiftIso n).app (𝟙_ (Crystals Y)) ≪≫
    (shiftFunctor (Crystals X) n).mapIso (Functor.Monoidal.εIso (pull f)).symm⟩

omit [CharZero k] in
/-- Linear equivalences preserve dimensions of spaces of maps. -/
theorem finrank_map_hom {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (x y : C) : Module.finrank k (F.obj x ⟶ F.obj y) = Module.finrank k (x ⟶ y) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

/-- Maps from a negative shift of the unit are extensions. -/
theorem finrank_shift_unit (W : Over (Spec (.of k))) [Smooth W.hom] [IsSeparated W.hom]
    [QuasiCompact W.hom] (n : ℕ) :
    Module.finrank k ((𝟙_ (Crystals (schemePoints W)))⟦-(n : ℤ)⟧ ⟶ 𝟙_ _) =
      Module.finrank k (Ext (structureModule W) (structureModule W) n) := by
  let X := schemePoints W
  have := quasicategory_dgAlgebra k
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso (isCoCartesianFamily_moduleFamilyProj k) X.deRham
  let e' : (Crystals.ofStable X).obj (unitObject X.deRham) ≅ 𝟙_ (Crystals X) := e
  let i : (Crystals.ofStable X).obj ((unitObject X.deRham)⟦(n : ℤ)⟧) ≅ (𝟙_ (Crystals X))⟦(n : ℤ)⟧ :=
    ((Crystals.ofStable X).commShiftIso (n : ℤ)).app _ ≪≫ (shiftFunctor _ (n : ℤ)).mapIso e'
  rw [← finrank_unitObject_shift, ← finrank_map_hom (Crystals.ofStable X),
    (Linear.homCongr k e' i).finrank_eq]
  exact (Linear.homCongr k (λ_ _)
    (Crystals.tensorShiftCancel (𝟙_ (Crystals X)) (n : ℤ))).finrank_eq.symm.trans
      (finrank_map_hom (tensorRight ((𝟙_ (Crystals X))⟦-(n : ℤ)⟧)) _ _)

variable (k)

/-- **The second cohomology of the projective line** is one-dimensional. -/
theorem exists_class_projectiveLine :
    ∃ h : (Crystals.pull (schemePoints (projectiveLine k)).toFinal).obj
        ((𝟙_ (Crystals (base k)))⟦(-2 : ℤ)⟧) ⟶ 𝟙_ (Crystals (schemePoints (projectiveLine k))),
      h ≠ 0 ∧ ∀ h', ∃ c : k, h' = c • h := by
  obtain ⟨e⟩ := Crystals.nonempty_pull_shift_iso (schemePoints (projectiveLine k)).toFinal (-2)
  have h1 := (Linear.homCongr k e
    (Iso.refl (𝟙_ (Crystals (schemePoints (projectiveLine k)))))).finrank_eq.trans
      ((finrank_shift_unit (projectiveLine k) 2).trans (finrank_ext_projectiveLine k))
  obtain ⟨h, h0, h2⟩ := finrank_eq_one_iff'.1 h1
  exact ⟨h, h0, fun h' => (h2 h').imp fun _ => Eq.symm⟩

end SatakeTheory.Transforms

end
