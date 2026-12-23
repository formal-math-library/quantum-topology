/-
Morphisms from an object in degree zero to a shifted K-injective complex in the derived category.
-/
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Morphisms into a K-injective complex

For an object `X` and a K-injective complex `L` of an abelian category, morphisms from `X` to
`L⟦i⟧` in the derived category are the maps `X ⟶ L.X i` killed by the differential, modulo the
composites with the differential. The identification commutes with maps of `X`.

## Main results

* `DerivedCategory.homClass_surjective`, `DerivedCategory.homClass_eq_zero_iff`,
  `DerivedCategory.map_comp_homClass`, `DerivedCategory.homClass_comp_map`.
-/

universe w v u

open CategoryTheory CochainComplex.HomComplex

noncomputable section

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Morphisms of complexes exhaust those into a K-injective complex in the derived category. -/
theorem Q_map_surjective_of_isKInjective (K L : CochainComplex C ℤ) [L.IsKInjective] :
    Function.Surjective (fun h : K ⟶ L => Q.map h) := fun g => by
  obtain ⟨q, hq⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ L).surjective
    ((quotientCompQhIso C).hom.app K ≫ g ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨h, rfl⟩ := Functor.map_surjective _ q
  refine ⟨h, ?_⟩
  have hn := (quotientCompQhIso C).hom.naturality h
  simp only [Functor.comp_map] at hn
  rw [hq, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at hn
  exact ((cancel_epi _).1 hn).symm

/-- A morphism of complexes into a K-injective complex vanishes in the derived category exactly
when it vanishes in the homotopy category. -/
theorem Q_map_eq_zero_iff_of_isKInjective {K L : CochainComplex C ℤ} [L.IsKInjective] (h : K ⟶ L) :
    Q.map h = 0 ↔ (HomotopyCategory.quotient C _).map h = 0 := by
  have hn : Qh.map ((HomotopyCategory.quotient C _).map h) =
      (quotientCompQhIso C).hom.app K ≫ Q.map h ≫ (quotientCompQhIso C).inv.app L := by
    have := (quotientCompQhIso C).hom.naturality h
    simp only [Functor.comp_map] at this
    rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  refine ⟨fun e => (CochainComplex.IsKInjective.Qh_map_bijective _ L).injective ?_, fun e => ?_⟩
  · rw [hn, e, Functor.map_zero]
    simp
  · have e' := hn.symm
    rw [e, Functor.map_zero, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_right_eq_zero] at e'
    exact e'

variable {X X' : C} {L : CochainComplex C ℤ} {i : ℤ}

/-- The morphism in the derived category given by a map to degree `i` killed by the differential. -/
def homClass (f : X ⟶ L.X i) (hf : f ≫ L.d i (i + 1) = 0) :
    (singleFunctor C 0).obj X ⟶ (Q.obj L)⟦i⟧ :=
  Q.map (Cocycle.equivHomShift.symm
    (Cocycle.fromSingleMk f (zero_add i) (i + 1) rfl hf)) ≫ (Q.commShiftIso i).hom.app L

/-- The class of a map precomposed with a map of objects. -/
theorem map_comp_homClass (g : X' ⟶ X) (f : X ⟶ L.X i) (hf : f ≫ L.d i (i + 1) = 0) :
    (singleFunctor C 0).map g ≫ homClass f hf =
      homClass (g ≫ f) (by rw [Category.assoc, hf, Limits.comp_zero]) := by
  rw [homClass, homClass, Cocycle.fromSingleMk_precomp g f (zero_add i) (i + 1) rfl hf]
  refine Eq.trans ?_ (congrArg (fun t => Q.map t ≫ (Q.commShiftIso i).hom.app L)
    (Cocycle.equivHomShift_symm_precomp _ _)).symm
  exact ((congrArg (· ≫ (Q.commShiftIso i).hom.app L) (Q.map_comp _ _)).trans
    (Category.assoc _ _ _)).symm

/-- The class of a map composed with a map of complexes. -/
theorem homClass_comp_map {L' : CochainComplex C ℤ} (φ : L ⟶ L') (f : X ⟶ L.X i)
    (hf : f ≫ L.d i (i + 1) = 0) :
    homClass f hf ≫ (Q.map φ)⟦i⟧' = homClass (f ≫ φ.f i) (by
      rw [Category.assoc, φ.comm, ← Category.assoc, hf, Limits.zero_comp]) := by
  rw [homClass, homClass, Cocycle.fromSingleMk_postcomp f (zero_add i) (i + 1) rfl hf φ]
  refine Eq.trans ?_ (congrArg (fun t => Q.map t ≫ (Q.commShiftIso i).hom.app L')
    (Cocycle.equivHomShift_symm_postcomp _ φ)).symm
  refine Eq.trans ?_ (congrArg (· ≫ (Q.commShiftIso i).hom.app L') (Q.map_comp _ _)).symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((Q.commShiftIso i).hom.naturality φ).symm

/-- Every morphism to a shifted K-injective complex is a class. -/
theorem homClass_surjective [L.IsKInjective] (s : (singleFunctor C 0).obj X ⟶ (Q.obj L)⟦i⟧) :
    ∃ (f : X ⟶ L.X i) (hf : f ≫ L.d i (i + 1) = 0), homClass f hf = s := by
  obtain ⟨h, hh⟩ := Q_map_surjective_of_isKInjective ((CochainComplex.singleFunctor C 0).obj X)
    (L⟦i⟧) (s ≫ (Q.commShiftIso i).inv.app L)
  obtain ⟨f, hf, hfh⟩ := Cocycle.fromSingleMk_surjective (Cocycle.equivHomShift h) i (zero_add i)
    (i + 1) rfl
  refine ⟨f, hf, ?_⟩
  have e : Cocycle.equivHomShift.symm (Cocycle.fromSingleMk f (zero_add i) (i + 1) rfl hf) = h :=
    (congrArg Cocycle.equivHomShift.symm hfh).trans (Cocycle.equivHomShift.left_inv h)
  refine (congrArg (fun t => Q.map t ≫ (Q.commShiftIso i).hom.app L) e).trans ?_
  refine (congrArg (· ≫ (Q.commShiftIso i).hom.app L) hh).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (s ≫ ·) ((Q.commShiftIso i).inv_hom_id_app L)).trans (Category.comp_id s))

/-- A class vanishes exactly when its map factors through the differential. -/
theorem homClass_eq_zero_iff [L.IsKInjective] (f : X ⟶ L.X i) (hf : f ≫ L.d i (i + 1) = 0) :
    homClass f hf = 0 ↔ ∃ g : X ⟶ L.X (i - 1), g ≫ L.d (i - 1) i = f := by
  refine Iff.trans (Preadditive.IsIso.comp_right_eq_zero _ _)
    ((Q_map_eq_zero_iff_of_isKInjective _).trans ((CohomologyClass.toHom_mk_eq_zero_iff _).trans
      ((mem_coboundaries_iff _ (i - 1) (by omega)).trans ?_)))
  constructor
  · rintro ⟨β, hβ⟩
    obtain ⟨g, rfl⟩ := Cochain.fromSingleMk_surjective β (i - 1) (zero_add _)
    refine ⟨g, (Cochain.fromSingleEquiv (zero_add i)).symm.injective ?_⟩
    exact (Cochain.δ_fromSingleMk g (zero_add _) i i (zero_add i)).symm.trans hβ
  · rintro ⟨g, rfl⟩
    exact ⟨Cochain.fromSingleMk g (zero_add _),
      Cochain.δ_fromSingleMk g (zero_add _) i i (zero_add i)⟩

end DerivedCategory
