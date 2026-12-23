import Canon.Lemmas.MainEquivalence.Covectors.ExteriorProducts
import Canon.Lemmas.MainEquivalence.Covectors.TwoVariables
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ExteriorFunctors
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SectionModule

/-!
# Covectors of exterior products of crystals

An algebra acts on the first factor of an exterior product of crystals on smooth affine schemes. The
covectors of the exterior product restrict to covectors of this factor: the second factor is built
from the free crystal, and for this one the modules of the exterior product are exterior products.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.affineExterior`: exterior products on affine schemes.
* `SatakeTheory.CoarseFunctor.Joint.sectionAction`: the action on the modules of a crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.localizing_freeCrystal`: the free crystal generates.
* `SatakeTheory.CoarseFunctor.Joint.exists_isCharacteristic_of_affineExterior`: covectors.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedCategory (singleFunctor homologyFunctor)
open DerivedGeometry.Prestack (isCocomplete_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {R S D : Type u} [CommRing R] [CommRing S] [CommRing D]
  [Algebra k R] [Algebra k S] [Algebra k D] (φ : R →ₐ[k] D) (ψ : S →ₐ[k] D)

section Exterior

/-- The map of de Rham prestacks of a homomorphism. -/
def deRhamSpecMap : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k D))))).deRham ⟶
    (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))))).deRham :=
  (deRhamSpec k).map (CommAlgCat.ofHom φ).op

/-- **Exterior products of crystals on affine schemes**, as a functor of two variables. -/
def affineExterior : AffineCrystals k R ⥤ AffineCrystals k S ⥤ AffineCrystals k D :=
  exteriorFunctor (deRhamSpecMap φ) (deRhamSpecMap ψ)

/-- Exterior products of crystals on affine schemes, as a functor of pairs. -/
def exteriorPairs : AffineCrystals k R × AffineCrystals k S ⥤ AffineCrystals k D :=
  exteriorCrystals φ ψ

theorem nonempty_affineExterior_iso :
    Nonempty (Functor.uncurry.obj (affineExterior φ ψ) ≅ exteriorPairs φ ψ) := by
  have h := nonempty_exteriorFunctor_iso_inv (deRhamSpecMap φ) (deRhamSpecMap ψ)
  obtain ⟨o, ho⟩ : ∃ o, o = @Functor.obj.{u + 1, u + 1, u + 1, u + 1} := ⟨_, rfl⟩
  rw [affineExterior, ← ho]
  rw [← ho] at h
  exact id h

instance (N : AffineCrystals k S) : ((affineExterior φ ψ).flip.obj N).Additive :=
  inferInstanceAs ((exteriorFunctor _ _).flip.obj N).Additive

instance (N : AffineCrystals k S) : ((affineExterior φ ψ).flip.obj N).Linear k := by
  have key {Y Z W : Prestack k} (f : W ⟶ Y) (g : W ⟶ Z)
    (N : StableHomotopy (Prestack.isStableCategory_qcoh Z)) :
    ((exteriorFunctor f g).flip.obj N).Linear k := inferInstance
  have h := key (deRhamSpecMap φ) (deRhamSpecMap ψ) N
  obtain ⟨o, ho⟩ : ∃ o, o = @Functor.obj.{u + 1, u + 1, u + 1, u + 1} := ⟨_, rfl⟩
  rw [affineExterior, ← ho]
  rw [← ho] at h
  exact id h

/-- Exterior products are triangulated in the first variable. -/
theorem exists_isTriangulated_affineExterior_flip (N : AffineCrystals k S) :
    ∃ _ : ((affineExterior φ ψ).flip.obj N).CommShift ℤ,
      ((affineExterior φ ψ).flip.obj N).IsTriangulated := by
  have h := exists_isTriangulated_exteriorFunctor_flip (deRhamSpecMap φ) (deRhamSpecMap ψ) N
  obtain ⟨o, ho⟩ : ∃ o, o = @Functor.obj.{u + 1, u + 1, u + 1, u + 1} := ⟨_, rfl⟩
  rw [affineExterior, ← ho]
  rw [← ho] at h
  exact id h

end Exterior

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The free crystal generates** all crystals on a smooth affine scheme. -/
theorem localizing_freeCrystal [Algebra.Smooth k S] (N : AffineCrystals k S) :
    Triangulated.localizing (fun _ : PUnit.{u + 1} => freeCrystal k S) N := by
  have : HasCoproducts.{u} (AffineCrystals k S) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  let I := (complexCrystal k S).inv
  have : LocallySmall.{u} (AffineCrystals k S) := locallySmall_of_faithful I
  have : I.Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryProducts I
    Functor.additive_of_preservesBinaryBiproducts _
  have : (⊤ : ObjectProperty (AffineCrystals k S)).IsTriangulatedClosed₂ :=
    .mk' fun _ _ _ _ => trivial
  have : (⊤ : ObjectProperty (AffineCrystals k S)).IsTriangulated := {}
  refine Triangulated.le_localizing _ (fun _ => ?_) ⊤ (fun _ => trivial)
    (fun Z _ hZ => (isFreeGenerator_crystalUnit k S).isZero fun n => ?_) N trivial
  · exact Triangulated.factorsFiniteSums_of_fullyFaithful (F := I)
      ((Triangulated.CompactThick.factorsFiniteSums.{u} _).prop_of_iso
        ((complexCrystal k S).asEquivalence.unitIso.app _) DerivedCategory.factorsFiniteSums_free)
  · refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨x, rfl, -⟩ := (isFreeGenerator_crystalUnit k S).existsUnique y
    have hx : x = 0 := (shiftFunctor (AffineCrystals k S) (-n)).map_injective
      ((cancel_mono (shiftShiftNeg Z n).hom).1 ((hZ ⟨⟩ (-n) _).trans (hZ ⟨⟩ (-n) _).symm))
    rw [hx, (sectionModule k S).map_zero]
    rfl

variable [Algebra.Smooth k R] [Algebra.Smooth k D] {φ ψ} {A : Type u} [CommRing A] [Algebra k A]

/-- The action of an algebra on the module of sections of a crystal in some degree. -/
def sectionAction {F : AffineCrystals k R} (α : A →ₐ[k] End F) (l : ℤ) :
    A →ₐ[k] End ((sectionModule k R).obj (F⟦l⟧)) :=
  ((shiftFunctor _ l ⋙ sectionModule k R).mapEndAlgHom F).comp α

section Sections

variable (φ ψ)

/-- The modules of sections of exterior products. -/
abbrev exteriorSections :
    AffineCrystals k R ⥤ AffineCrystals k S ⥤ ModuleCat.{u} (differentialOperators k D) :=
  affineExterior φ ψ ⋙ (Functor.whiskeringRight _ _ _).obj (sectionModule k D)

instance (N : AffineCrystals k S) : ((exteriorSections φ ψ).flip.obj N).Additive :=
  inferInstanceAs ((affineExterior φ ψ).flip.obj N ⋙ sectionModule k D).Additive

instance (N : AffineCrystals k S) : ((exteriorSections φ ψ).flip.obj N).Linear k :=
  inferInstanceAs (((affineExterior φ ψ).flip.obj N ⋙ sectionModule k D).Linear k)

variable (F : AffineCrystals k R)

instance : ((exteriorSections φ ψ).obj F).IsHomological := by
  obtain ⟨_, _⟩ : ∃ _ : ((affineExterior φ ψ).obj F).CommShift ℤ,
      ((affineExterior φ ψ).obj F).IsTriangulated := exists_isTriangulated_exteriorFunctor _ _ F
  exact inferInstanceAs ((affineExterior φ ψ).obj F ⋙ sectionModule k D).IsHomological

instance (J : Type u) : PreservesColimitsOfShape (Discrete J) ((exteriorSections φ ψ).obj F) :=
  have : PreservesColimitsOfShape (Discrete J) ((affineExterior φ ψ).obj F) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) ((exteriorFunctor _ _).obj F))
  inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    ((affineExterior φ ψ).obj F ⋙ (complexCrystal k D).inv ⋙ homologyFunctor _ 0))

end Sections

variable [Algebra.Smooth k S] {m n p : ℕ} (c : CoordinateSystem k R (Fin n))
  (e : CoordinateSystem k S (Fin m)) (h : Function.Bijective (Algebra.TensorProduct.productMap φ ψ))

include c e h in
/-- The modules of exterior products with the crystals of modules. -/
theorem isExteriorProduct_affineExterior :
    IsExteriorProduct φ ψ (sectionModule k R) (𝟭 _) ((𝟭 (AffineCrystals k R)).prod
      (singleFunctor _ 0 ⋙ complexCrystal k S) ⋙ Functor.uncurry.obj (affineExterior φ ψ) ⋙
        sectionModule k D) := by
  obtain ⟨i⟩ := nonempty_affineExterior_iso φ ψ
  have H : IsExteriorProduct φ ψ (sectionModule k R) (𝟭 _) ((𝟭 (AffineCrystals k R)).prod
      (singleFunctor _ 0 ⋙ complexCrystal k S) ⋙ exteriorPairs φ ψ ⋙ sectionModule k D) :=
    isExteriorProduct_crystals c e h 0
  exact H.of_iso (Iso.refl _) (Iso.refl _) (Functor.isoWhiskerLeft ((𝟭 (AffineCrystals k R)).prod
    (singleFunctor _ 0 ⋙ complexCrystal k S)) (Functor.isoWhiskerRight i.symm (sectionModule k D)))

variable [IsNoetherianRing (A ⊗[k] D)] {d : CoordinateSystem k D (Fin p)} {σ : Fin n → Fin p}
  (hd : ∀ l r, d.deriv (σ l) (φ r) = φ (c.deriv l r)) (hd' : ∀ l s, d.deriv (σ l) (ψ s) = 0)
  {F : AffineCrystals k R} {α : A →ₐ[k] End F} {K : Type*} [CommRing K] [IsDomain K]
  {q : A ⊗[k] D →+* K} {ζ : Fin p → K}

include e h hd hd'

/-- Covectors of exterior products with the free crystal. -/
theorem isCharacteristic_of_freeCrystal
    (hζ : d.IsCharacteristic (argumentAction (exteriorSections φ ψ) α (freeCrystal k S)) q ζ) :
    c.IsCharacteristic (((sectionModule k R).mapEndAlgHom F).comp α)
      (q.comp (Algebra.TensorProduct.map (AlgHom.id k A) φ).toRingHom) (ζ ∘ σ) := by
  let V := ModuleCat.of (differentialOperators k S) (differentialOperators k S)
  refine (isExteriorProduct_affineExterior c e h).isCharacteristic (X := F) (Y := V) hd hd'
    (f := fun a => α a) (fun _ => rfl) (fun a => ?_) hζ
  let E := affineExterior φ ψ
  exact congrArg (sectionModule k D).map ((congrArg ((E.map (α a)).app (freeCrystal k S) ≫ ·)
    ((singleFunctor _ 0 ⋙ complexCrystal k S ⋙ E.obj F).map_id V)).trans (Category.comp_id _))

/-- **Covectors of exterior products of crystals** restrict to covectors of the first factor. -/
theorem exists_isCharacteristic_of_affineExterior {N : AffineCrystals k S} {G : AffineCrystals k D}
    {δ : A →ₐ[k] End G} (i : G ≅ ((affineExterior φ ψ).obj F).obj N)
    (hi : ∀ a, δ a ≫ i.hom = i.hom ≫ ((affineExterior φ ψ).map (α a)).app N) {l : ℤ}
    (hζ : d.IsCharacteristic (sectionAction δ l) q ζ) : ∃ j, c.IsCharacteristic (sectionAction α j)
      (q.comp (Algebra.TensorProduct.map (AlgHom.id k A) φ).toRingHom) (ζ ∘ σ) := by
  have hs (N : AffineCrystals k S) (m : ℤ) : Nonempty ((affineExterior φ ψ).flip.obj (N⟦m⟧) ≅
      (affineExterior φ ψ).flip.obj N ⋙ shiftFunctor (AffineCrystals k D) m) :=
    nonempty_exteriorFunctor_shift_iso _ _ N m
  have h₁ : d.IsCharacteristic (argumentAction (exteriorSections φ ψ) α (N⟦l⟧)) q ζ := by
    obtain ⟨j⟩ := hs N l
    let H := shiftFunctor (AffineCrystals k D) l ⋙ sectionModule k D
    have h₂ := (CoordinateSystem.isCharacteristic_iff_of_iso
      (β' := (((affineExterior φ ψ).flip.obj N ⋙ H).mapEndAlgHom F).comp α) (H.mapIso i) fun a =>
        (H.map_comp _ _).symm.trans ((H.congr_map (hi a)).trans (H.map_comp _ _))).1 hζ
    exact (CoordinateSystem.isCharacteristic_iff_of_iso
      ((Functor.isoWhiskerRight j (sectionModule k D)).app F) fun a =>
        (Functor.isoWhiskerRight j (sectionModule k D)).hom.naturality (α a)).2 h₂
  obtain ⟨-, j, hj⟩ := h₁.exists_of_localizing (localizing_freeCrystal (N⟦l⟧))
  refine ⟨j, isCharacteristic_of_freeCrystal c e h hd hd' (F := F⟦j⟧)
    (α := ((shiftFunctor (AffineCrystals k R) j).mapEndAlgHom F).comp α) ?_⟩
  let E : AffineCrystals k R ⥤ AffineCrystals k D := (affineExterior φ ψ).flip.obj (freeCrystal k S)
  obtain ⟨_, -⟩ : ∃ _ : E.CommShift ℤ, E.IsTriangulated :=
    exists_isTriangulated_affineExterior_flip φ ψ (freeCrystal k S)
  obtain ⟨t⟩ := hs (freeCrystal k S) j
  let w := Functor.isoWhiskerRight (E.commShiftIso j ≪≫ t.symm) (sectionModule k D)
  refine (CoordinateSystem.isCharacteristic_iff_of_iso (w.app F) fun a => ?_).2 hj
  exact w.hom.naturality (α a)

end SatakeTheory.CoarseFunctor.Joint

end
