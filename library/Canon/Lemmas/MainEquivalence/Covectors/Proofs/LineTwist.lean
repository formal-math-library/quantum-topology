import Canon.Lemmas.MainEquivalence.Covectors.TwistedModules
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InvertibleCrystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SheafTwist
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.UniversalValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalParts

/-!
# Tensoring with an invertible crystal keeps covectors

An invertible crystal is trivial near each point of a smooth chart, up to a shift. There the module
over the operators of a crystal and that of its tensor product with the invertible one differ by an
endomorphism of the operators which keeps functions. So both have the same covectors.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_restrictScalars_iso_chartModule`: modules on charts.
* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_iff_of_isUnit`: covectors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat Opposite TensorProduct Limits
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack SatakeTheory.Tori
open LanglandsSpectral (toSheafColours)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Affine

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]

variable (k R) in
/-- The module over the operators of a crystal on an affine scheme. -/
abbrev affineModule :
    StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (CommAlgCat.of k R)))) ⥤
      ModuleCat.{u} (differentialOperators k R) :=
  (moduleCrystal k R).inv ⋙ DerivedCategory.homologyFunctor _ 0

/-- It is additive. -/
instance additive_affineModule : (affineModule k R).Additive := by
  let E : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (CommAlgCat.of k R)))) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k R)) := (moduleCrystal k R).inv
  have : E.IsEquivalence := inferInstanceAs (moduleCrystal k R).inv.IsEquivalence
  have := hasBinaryBiproducts_of_finite_biproducts
    (StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (CommAlgCat.of k R)))))
  have := preservesBinaryBiproducts_of_preservesBinaryProducts E
  have : E.Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact inferInstanceAs (E ⋙ DerivedCategory.homologyFunctor _ 0).Additive

/-- **Modules of tensor products with a sheaf** whose value at the universal point is the
algebra. -/
theorem exists_restrictScalars_iso_affineModule {n : ℕ} (c : CoordinateSystem k R (Fin n))
    {q : (QCoh ((deRhamSpec k).obj (op (CommAlgCat.of k R))) : SSet.{u + 1}) _⦋0⦌}
    (hq : HasUnitValue (universalDGPoint_algebra k R) (hoObj q)) :
    ∃ σ : differentialOperators k R →+* differentialOperators k R,
      (∀ r, σ (mulOperator r) = mulOperator r) ∧ Nonempty (tensorClass (sheafClass q) ⋙
        affineModule k R ≅ affineModule k R ⋙ ModuleCat.restrictScalars σ) := by
  obtain ⟨U, u, hu, hr⟩ := exists_universal_valueFunctor c
  obtain ⟨τ⟩ := nonempty_valueFunctor_iso_tensorClass (universalDGPoint_algebra k R) hq
  obtain ⟨T, hT, e⟩ := exists_tensorClass_eq_map (sheafClass q)
  obtain ⟨θ, hθ, hf⟩ := exists_bijective_comp_map_of_iso
    (τ ≪≫ Functor.isoWhiskerRight (eqToIso e) _) hu
  obtain ⟨x, hx, hP, hs⟩ := DerivedCategory.exists_representing (moduleCrystal k R)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) hT
  obtain ⟨σ, hσ, ⟨i⟩⟩ := exists_restrictScalars_iso_of_universal (H := affineModule k R)
    (T := StableHomotopy.map _ _ T) hx hP hθ
  exact ⟨σ, fun r => (hr r).elim fun a ha => hσ _ _ (hs _) (hf _ a ha),
    ⟨Functor.isoWhiskerRight (eqToIso e) (affineModule k R) ≪≫ i⟩⟩

end Affine

/-- **Modules on a smooth chart of tensor products with a sheaf** whose value at the universal
point is the algebra. -/
theorem exists_restrictScalars_iso_chartModule {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) {q : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hq : HasUnitValue (chartDGPoint_algebra w) (hoObj q)) :
    ∃ σ : differentialOperators k (X.p.obj w) →+* differentialOperators k (X.p.obj w),
      (∀ r, σ (mulOperator r) = mulOperator r) ∧ Nonempty (tensorClass (sheafClass q) ⋙
        chartModule w ≅ chartModule w ⋙ ModuleCat.restrictScalars σ) := by
  let f := deRhamMap (pointFunctor X (𝟙 (pointSpec w)))
  unfold HasUnitValue at hq
  rw [← chartRestriction_comp_valueFunctor] at hq
  obtain ⟨σ, hσ, ⟨e⟩⟩ := exists_restrictScalars_iso_affineModule c
    (q := (underlyingPullback f).app _ q) hq
  obtain ⟨j⟩ := nonempty_tensorClass_comp_sheafPullback_iso f (sheafClass q)
  rw [pullbackClass_sheafClass] at j
  exact ⟨σ, hσ, ⟨Functor.isoWhiskerRight j (affineModule k (X.p.obj w)) ≪≫
    Functor.isoWhiskerLeft (chartRestriction w) e⟩⟩

variable {A : Type u} [CommRing A] [Algebra k A]
  {F G : StableHomotopy (isStableCategory_qcoh X.deRham)} {α : A →ₐ[k] End F} {β : A →ₐ[k] End G}
  {T : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    StableHomotopy (isStableCategory_qcoh X.deRham)}

/-- **A functor that changes modules on a chart by an endomorphism of the operators** which keeps
functions keeps covectors there. -/
theorem isCharacteristic_chartAction_iff {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
    {c : CoordinateSystem k (X.p.obj w) (Fin n)}
    {σ : differentialOperators k (X.p.obj w) →+* differentialOperators k (X.p.obj w)}
    (hσ : ∀ r, σ (mulOperator (k := k) r) = mulOperator r) {i j : ℤ}
    (τ : T ⋙ shiftFunctor _ i ⋙ chartModule w ≅
      (shiftFunctor _ j ⋙ chartModule w) ⋙ ModuleCat.restrictScalars σ)
    (e : G ≅ T.obj F) (he : ∀ a, β a ≫ e.hom = e.hom ≫ T.map (α a)) {K : Type*} [CommRing K]
    [IsDomain K] {q : A ⊗[k] X.p.obj w →+* K} {η : Fin n → K} :
    c.IsCharacteristic (chartAction β w i) q η ↔ c.IsCharacteristic (chartAction α w j) q η := by
  let H : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
      ModuleCat.{u} (differentialOperators k (X.p.obj w)) := shiftFunctor _ i ⋙ chartModule w
  let H' : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
      ModuleCat.{u} (differentialOperators k (X.p.obj w)) :=
    (shiftFunctor _ j ⋙ chartModule w) ⋙ ModuleCat.restrictScalars σ
  let f : H.obj G ≅ H'.obj F := H.mapIso e ≪≫ τ.app F
  have hf (a : A) : H.map (β a) ≫ f.hom = f.hom ≫ H'.map (α a) := by
    have h : H.map (T.map (α a)) ≫ τ.hom.app F = τ.hom.app F ≫ H'.map (α a) :=
      τ.hom.naturality (α a)
    rw [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc, ← h, ← H.map_comp_assoc,
      ← H.map_comp_assoc, he]
  exact CoordinateSystem.isCharacteristic_iff_of_semilinear hσ f.toLinearEquiv.toAddEquiv
    (fun P x => f.toLinearEquiv.map_smul P x) fun a x => ConcreteCategory.congr_hom (hf a) x

variable [IsNoetherianRing A] {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x}
  {ξ : Covector x} {N : LanglandsSpectral.sheafColours X.deRham}

/-- **Tensoring with an invertible crystal keeps the covectors of a crystal** on which an algebra
acts. -/
theorem isCharacteristic_iff_of_isUnit (hx : IsField (X.p.obj x)) (hN : IsUnit (toSkeleton N))
    (e : (toSheafColours X.deRham).obj G ≅ N ⊗ (toSheafColours X.deRham).obj F)
    (he : ∀ a, (toSheafColours X.deRham).map (β a) ≫ e.hom =
      e.hom ≫ N ◁ (toSheafColours X.deRham).map (α a)) :
    IsCharacteristic β χ ξ ↔ IsCharacteristic α χ ξ := by
  let T : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    StableHomotopy (isStableCategory_qcoh X.deRham) := tensorClass (toSkeleton N)
  let S : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    LanglandsSpectral.sheafColours X.deRham := toSheafColours X.deRham
  have : S.IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor X.deRham)
  have := quasicategory_dgAlgebra k
  obtain ⟨t⟩ := nonempty_tensorClass_comp_toColours_iso
    (hm := isCoCartesianFamily_moduleFamilyProj k) N rfl
  obtain ⟨ε, hε⟩ := Functor.exists_iso_of_square (S := S) (T := T) (L := tensorLeft N) t e
  refine exists_congr fun w => exists_congr fun _ => exists_congr fun n => exists_congr fun c =>
    exists_congr fun g => ?_
  obtain ⟨i, q, ⟨θ⟩, v, hv, m, g', n', c', rfl, hm, hq⟩ := exists_shift_hasUnitValue hx g hN
  obtain ⟨σ, hσ, ⟨τ⟩⟩ := exists_restrictScalars_iso_chartModule c' hq
  obtain ⟨L, hL, eL⟩ := exists_tensorClass_eq_map (sheafClass q)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) hL
  have key (j : ℤ) : c.IsCharacteristic (chartAction β w j)
      (Algebra.TensorProduct.productMap χ (X.p.map (m ≫ g')).hom).toRingHom
        (ξ.coordinates c (m ≫ g')) ↔ c.IsCharacteristic (chartAction α w (i + j))
      (Algebra.TensorProduct.productMap χ (X.p.map (m ≫ g')).hom).toRingHom
        (ξ.coordinates c (m ≫ g')) := by
    have hα := (isSmoothLocal_chartAction α χ (i + j)).coordinates_comp_iff c c' ξ m g' hm
    have hβ := (isSmoothLocal_chartAction β χ j).coordinates_comp_iff c c' ξ m g' hm
    rw [exists_prop_of_true hv, exists_prop_of_true ‹_›] at hα hβ
    exact hβ.symm.trans ((isCharacteristic_chartAction_iff hσ (Functor.shiftSquareIso
      (L := StableHomotopy.map _ _ L) (θ ≪≫ Functor.isoWhiskerLeft _ (eqToIso eL))
        (Functor.isoWhiskerRight (eqToIso eL.symm) (chartModule v) ≪≫ τ) j) ε
          fun a => hε _ _ (he a)).trans hα)
  exact ⟨fun ⟨j, h, h'⟩ => ⟨i + j, h, (key j).1 h'⟩, fun ⟨j, h, h'⟩ => ⟨j - i, h, (key (j - i)).2
    (by rwa [add_sub_cancel])⟩⟩

end SatakeTheory.CoarseFunctor.Joint

end
