import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ReducedHomotopy
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.MetCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting

/-!
# Inverse images of crystals on affine schemes

A map from the points of an affine scheme to a prestack is determined by its value at the universal
point, so the inverse image of a crystal is as well.

## Main definitions and results

* `SatakeTheory.Transforms.universalPoint`: the universal point.
* `SatakeTheory.Transforms.Crystals.nonempty_pull_iso`: inverse images.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral Opposite
open AlgebraicGeometry (Spec Scheme algSpec)
open InfinityCat.Operators (isEquivalence_underlyingToColours underlyingToColoursIso)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

/-- The points of an affine scheme. -/
abbrev affinePoints (A : CommAlgCat.{u} k) : ClassicalPrestack k :=
  ofFunctor ((Scheme.schemePoints (.of k)).obj ((algSpec (.of k)).obj (op A)))

/-- The universal point of an affine scheme. -/
def universalPoint (A : CommAlgCat.{u} k) : (affinePoints A).obj := ⟨A, 𝟙 _⟩

/-- The map from the universal point to a point. -/
def universalHom {A : CommAlgCat.{u} k} (z : (affinePoints A).obj) : universalPoint A ⟶ z :=
  ⟨((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage (X := op z.1) (Y := op A) z.2).unop,
    (Category.comp_id _).trans ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage _)⟩

theorem universalHom_comp {A : CommAlgCat.{u} k} {z w : (affinePoints A).obj} (f : z ⟶ w) :
    universalHom z ≫ f = universalHom w := by
  refine CategoryOfElements.ext _ _ _ (Quiver.Hom.op_inj
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ?_))
  have h (g : universalPoint A ⟶ w) : (algSpec (CommRingCat.of k)).map g.1.op = w.2 :=
    (Category.comp_id ((algSpec (CommRingCat.of k)).map g.1.op)).symm.trans g.2
  exact (h _).trans (h _).symm

theorem universalHom_universalPoint (A : CommAlgCat.{u} k) :
    (universalHom (universalPoint A)).1 = 𝟙 A := by
  refine Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ?_)
  exact (Category.comp_id _).symm.trans ((universalHom (universalPoint A)).2.trans
    ((algSpec (.of k)).map_id (op A)).symm)

variable {X : ClassicalPrestack k} {A : CommAlgCat.{u} k}
  {F G : (affinePoints A).toBasedCategory ⥤ᵇ X.toBasedCategory} {b : X.obj}
  (m : b ⟶ F.obj (universalPoint A)) (n : b ⟶ G.obj (universalPoint A))
  (h : X.p.map m ≫ eqToHom (F.w_obj _) = X.p.map n ≫ eqToHom (G.w_obj _))

include h in
/-- The values of two maps at a point, if their values at the universal point are images of one
point. -/
theorem exists_comparison (z : (affinePoints A).obj) :
    ∃ η : F.obj z ⟶ G.obj z, X.p.map η = eqToHom ((F.w_obj z).trans (G.w_obj z).symm) ∧
      (m ≫ F.map (universalHom z)) ≫ η = n ≫ G.map (universalHom z) := by
  refine X.exists_factor _ _ _ ?_
  rw [Functor.map_comp, Functor.map_comp, map_map_eq, map_map_eq, eqToIso.hom, eqToIso.hom,
    ← reassoc_of% h]
  simp

namespace Crystals

variable [CharZero k]

include h in
/-- **Inverse images on affine schemes** are determined by the value at the universal point. -/
theorem nonempty_pull_iso : Nonempty (pull F ≅ pull G) := by
  choose η hη hη' using exists_comparison m n h
  have key := areNaturallyEquivalent_dmodPullback_of_reduced (F := F) (G := G) (fun z _ => η z)
    (fun z _ => hη z) fun {z w} _ _ f => by
      refine X.hom_ext_of_factor (m ≫ F.map (universalHom z)) ?_ ?_
      · rw [Functor.map_comp, Functor.map_comp, map_map_eq, map_map_eq, hη, hη]
        simp
      · rw [← Category.assoc, Category.assoc m, ← F.map_comp, universalHom_comp, hη',
          ← Category.assoc, hη', Category.assoc, ← G.map_comp, universalHom_comp]
  have := fun W : Prestack k => (Prestack.isStableCategory_qcoh W).quasicategory
  obtain ⟨i⟩ := key.nonempty_iso_hoFunctor
  have (W : Prestack k) : (toSheafColours W).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor W)
  let ν (φ : (affinePoints A).toBasedCategory ⥤ᵇ X.toBasedCategory) :
      toSheafColours X.deRham ⋙ pull φ ≅ _ ⋙ toSheafColours (affinePoints A).deRham :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap φ))
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (toSheafColours X.deRham)).preimageIso
    (ν F ≪≫ Functor.isoWhiskerRight i _ ≪≫ (ν G).symm)⟩

end Crystals

/-- The map of affine schemes of a map of algebras. -/
abbrev affineMap {A A' : CommAlgCat.{u} k} (φ : A ⟶ A') :
    (affinePoints A').toBasedCategory ⥤ᵇ (affinePoints A).toBasedCategory :=
  ofFunctorMap ((Scheme.schemePoints (.of k)).map ((algSpec (.of k)).map φ.op))

/-- A point of a prestack as a map from the points of its affine scheme. -/
abbrev pointPrestack (b : X.obj) :
    (affinePoints (X.p.obj b)).toBasedCategory ⥤ᵇ X.toBasedCategory :=
  pointFunctor X (𝟙 (pointSpec b))

/-- The map of objects of a morphism of elements between identifications. -/
theorem val_eqToHom_comp {C : Type*} [Category* C] {F : C ⥤ Type*} {p q r s : F.Elements}
    (h : p = q) (f : q ⟶ r) (h' : r = s) :
    (eqToHom h ≫ f ≫ eqToHom h').val ≫ eqToHom (congrArg Sigma.fst h'.symm) =
      eqToHom (congrArg Sigma.fst h) ≫ f.val := by
  subst h h'
  simp

/-- The value at a point that lies over a map of algebras. -/
theorem exists_hom_pointPrestack (b : X.obj) (z : (affinePoints (X.p.obj b)).obj) :
    ∃ m : b ⟶ (pointPrestack b).obj z,
      X.p.map m ≫ eqToHom ((pointPrestack b).w_obj z) = (universalHom z).1 := by
  obtain ⟨_, -, -⟩ := full_faithful_surjective_sliceToScheme X (𝟙 (pointSpec b))
  let z₀ : (X.mapsFrom b).Elements := ⟨b, ULift.up (𝟙 b)⟩
  have h₀ : (sliceToScheme X (𝟙 (pointSpec b))).obj z₀ = universalPoint (X.p.obj b) :=
    Sigma.ext rfl (heq_of_eq ((Category.comp_id _).trans ((congrArg (fun f =>
      (algSpec (.of k)).map (Quiver.Hom.op f)) (X.p.map_id b)).trans ((algSpec (.of k)).map_id _))))
  have h₁ := Functor.congr_obj (sliceSection_comp X (𝟙 (pointSpec b))) z
  let φ : z₀ ⟶ (sliceSection X (𝟙 (pointSpec b))).obj z :=
    (sliceToScheme X (𝟙 (pointSpec b))).preimage (eqToHom h₀ ≫ universalHom z ≫ eqToHom h₁.symm)
  refine ⟨φ.1, ?_⟩
  have h₂ := congrArg Subtype.val ((sliceToScheme X (𝟙 (pointSpec b))).map_preimage
    (eqToHom h₀ ≫ universalHom z ≫ eqToHom h₁.symm))
  exact (congrArg (· ≫ _) h₂).trans ((val_eqToHom_comp h₀ (universalHom z) h₁.symm).trans
    (Category.id_comp _))

theorem universalHom_affineMap {A A' : CommAlgCat.{u} k} (φ : A ⟶ A') :
    (universalHom ((affineMap φ).obj (universalPoint A'))).1 = φ := by
  refine Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ?_)
  have h : ((affineMap φ).obj (universalPoint A')).2 = (algSpec (.of k)).map φ.op :=
    Category.id_comp ((algSpec (.of k)).map φ.op)
  exact (Category.comp_id _).symm.trans
    ((universalHom ((affineMap φ).obj (universalPoint A'))).2.trans h)

/-- **Inverse images on affine schemes** come from any point that maps to the value at the universal
point. -/
theorem Crystals.nonempty_pull_iso_pointPrestack [CharZero k] {A : CommAlgCat.{u} k}
    (F : (affinePoints A).toBasedCategory ⥤ᵇ X.toBasedCategory) {b : X.obj}
    (m : b ⟶ F.obj (universalPoint A)) {φ : X.p.obj b ⟶ A} (hφ : imageMap F m = φ) :
    Nonempty (pull F ≅ pull (pointPrestack b) ⋙ pull (affineMap φ)) := by
  obtain ⟨n, hn⟩ := exists_hom_pointPrestack b ((affineMap φ).obj (universalPoint A))
  exact (pull_comp (affineMap φ) (pointPrestack b)) ▸
    nonempty_pull_iso m n (hφ.trans (hn.trans (universalHom_affineMap _)).symm)

end SatakeTheory.Transforms

end
