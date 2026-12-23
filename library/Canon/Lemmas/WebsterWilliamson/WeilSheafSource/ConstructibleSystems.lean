import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.SchemeSystems
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.InvertibleAlgebras
import Canon.StatementNotions.WebsterWilliamson.Charts.ConstructibleSheaf

/-!
# Constructible Weil sheaves as constructible `ℓ`-adic sheaves with a Frobenius isomorphism

The inverse image of a constructible `ℓ`-adic sheaf on a quotient stack under an automorphism of the
field is constructible. The constructible Weil sheaves are the constructible `ℓ`-adic sheaves over
the algebraic closure with an isomorphism with their inverse image under the Frobenius automorphism.

## Main definitions

* `WebsterWilliamson.toConstructibleSystem S F R ℓ`: the constructible `ℓ`-adic sheaf of a
  constructible Weil sheaf, with its Frobenius isomorphism.

## Main results

* `WebsterWilliamson.isConstructible_conj`
-/

open CategoryTheory Limits Opposite
open Endofunctor.Algebra (invertible)

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R] {ℓ : ℕ}

theorem isConstructible_iff_isAdic {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} :
    Weil.IsConstructible ℓ K ↔ IsAdic ℓ K ∧
      ∀ m, SchemeSite.IsConstructibleSheaf (toTop S F) (etale S F) (K.obj m) :=
  ⟨fun h ↦ ⟨fun m ↦ (h m).2.2, fun m ↦ ⟨(h m.unop).1, (h m.unop).2.1⟩⟩,
    fun h m ↦ ⟨(h.2 (op m)).1, (h.2 (op m)).2, h.1 m⟩⟩

instance : (Weil.IsConstructible (S := S) (F := F) (R := R) ℓ).IsClosedUnderIsomorphisms where
  of_iso e h := by
    have := (isSchemeSite S F).isClosedUnderIsomorphisms_isConstructibleSheaf (R := R)
    rw [isConstructible_iff_isAdic] at h ⊢
    exact ⟨(IsAdic ℓ).prop_of_iso e h.1, fun m ↦ ObjectProperty.prop_of_iso _ (e.app m) (h.2 m)⟩

variable (σ : F ≃ₐ[k] F)

/-- The étale morphisms to the conjugate of a scheme are the conjugates of the étale morphisms to
the scheme. -/
theorem isEtaleFibration_conj : IsEtaleFibration (conj σ) (etale S F) (etale S F) where
  map_mem hf := hf
  exists_lift {p r} b hb := by
    let e := eqToIso (conj_obj_conj_symm_obj σ r)
    obtain ⟨f, hf⟩ := (conj σ).map_surjective (e.hom ≫ b)
    refine ⟨_, f, e, ?_, hf⟩
    have h : etale S F ((conj σ).map f) := by
      rw [hf]
      exact (isSchemeSite S F).comp_mem ((isSchemeSite S F).of_isIso e.hom) hb
    exact h
  exists_map h b _ g w := by
    obtain ⟨f, rfl⟩ := (conj σ).map_surjective g
    exact ⟨f, (conj σ).map_injective (((conj σ).map_comp f b).trans w), rfl⟩

instance : (conj (S := S) σ).IsEquivalence where
  essSurj := ⟨fun p ↦ ⟨_, ⟨eqToIso (conj_obj_conj_symm_obj σ p)⟩⟩⟩

instance : (conj σ).IsDenseSubsite (lisseEtaleTopology S F) (lisseEtaleTopology S F) where
  functorPushforward_mem_iff {p R} := by
    refine ⟨fun h P ↦ ?_, fun h P ↦ ?_⟩
    · obtain ⟨q, _, ⟨r, g, i, hg, rfl⟩, hf, ⟨P, rfl⟩⟩ := h P
      obtain ⟨q', f, e, hf', h⟩ := (isEtaleFibration_conj σ).exists_lift _ hf
      obtain ⟨j, hj⟩ := (conj σ).map_surjective (e.hom ≫ i)
      obtain rfl : j ≫ g = f := (conj σ).map_injective (by
        rw [h, Functor.map_comp, hj, Category.assoc])
      refine ⟨q', _, R.downward_closed hg j, hf',
        PrimeSpectrum.comap e.inv.algHom.toRingHom P, ?_⟩
      rw [← (Iso.inv_comp_eq e).2 h]
      rfl
    · obtain ⟨q, f, hf, hf', hP⟩ := h P
      exact ⟨(conj σ).obj q, (conj σ).map f, Sieve.image_mem_functorPushforward _ _ hf, hf', hP⟩

instance (p : (LisseEtale S F)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow p (conj (S := S) σ).op) (ModuleCat.{0} R) :=
  hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _

/-- The inverse image of a constructible `ℓ`-adic sheaf under an automorphism of the field is
constructible. -/
theorem isConstructible_conj {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (h : Weil.IsConstructible ℓ K) :
    Weil.IsConstructible ℓ (K ⋙ (conj σ).sheafPushforwardContinuous _ _ _) := by
  have hσ := isEtaleFibration_conj (S := S) σ
  rw [isConstructible_iff_isAdic] at h ⊢
  refine ⟨h.1.comp _, fun m ↦ ⟨fun p Z hZ hZ' ↦ ?_, fun f ↦ hσ.isInverseImage (Sp := toTop S F)
    ((h.2 m).2 ((conj σ).map f))⟩⟩
  obtain ⟨U, hU, h₁, h₂⟩ := (h.2 m).1 ((conj σ).obj p) Z hZ hZ'
  exact ⟨U, hU, h₁, (hσ.isLocallyConstantOn_iff (isSchemeSite S F)).2 h₂⟩

end

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (ℓ : ℕ)

/-- The constructible `ℓ`-adic sheaf of a constructible Weil sheaf, with its isomorphism with its
inverse image under the Frobenius automorphism. -/
def toConstructibleSystem :
    (Charts.IsConstructible ℓ : ObjectProperty (Charts.WeilSheaf S F R)).FullSubcategory ⥤
      (invertible (frobeniusPullback S F R) (Weil.IsConstructible ℓ)).FullSubcategory where
  obj E := ⟨((toSystem S F R).obj E.obj).obj, ((toSystem S F R).obj E.obj).property, E.property⟩
  map φ := ObjectProperty.homMk ((toSystem S F R).map φ.hom).hom

instance : (toConstructibleSystem S F R ℓ).IsEquivalence where
  faithful := ⟨fun h ↦ ObjectProperty.hom_ext _ ((toSystem S F R).map_injective
    (ObjectProperty.hom_ext _ congr(($h).hom)))⟩
  full := ⟨fun {E E'} f ↦ by
    obtain ⟨φ, hφ⟩ := (toSystem S F R).map_surjective (X := E.obj) (Y := E'.obj)
      (ObjectProperty.homMk f.hom)
    exact ⟨ObjectProperty.homMk φ, ObjectProperty.hom_ext _ congr(($hφ).hom)⟩⟩
  essSurj := ⟨fun V ↦ by
    let W : WeilSystem S F R := ⟨V.obj, V.property.1⟩
    let i := (toSystem S F R).objObjPreimageIso W
    let i' := (ObjectProperty.ι _).mapIso i
    exact ⟨⟨(toSystem S F R).objPreimage W, (Weil.IsConstructible ℓ).prop_of_iso
      ((Endofunctor.Algebra.forget _).mapIso i').symm V.property.2⟩, ⟨ObjectProperty.isoMk _ i'⟩⟩⟩

end WebsterWilliamson
