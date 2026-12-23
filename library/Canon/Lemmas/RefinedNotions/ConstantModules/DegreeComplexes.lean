import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineSheafification
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.FibreMaps

/-!
# Complexes of modules are dg modules over an algebra in degree zero

Sending a complex of modules over an algebra to the sum of its terms is an equivalence to the dg
modules over this algebra in degree zero.

## Main definitions and results

* `RefinedNotions.ConstantModules.ofComplexMap_comp`: it is a functor;
* `RefinedNotions.ConstantModules.bijective_ofComplexMap`: it is fully faithful;
* `RefinedNotions.ConstantModules.ofComplexIso`: a dg module is that of the complex of its pieces.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry DerivedGeometry.DGModule

noncomputable section

namespace RefinedNotions.ConstantModules

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

section Maps

variable {K L M : CochainComplex (ModuleCat.{u} A) ℤ}

/-- The dg module of the identity. -/
theorem ofComplexMap_id : ofComplexMap k (𝟙 K) = 𝟙 (ofComplex k K) := by
  refine degreeCochainMap_injective ?_
  rw [ofComplexMap, degreeCochainMap_toOfComplex, Category.comp_id, Iso.inv_hom_id,
    degreeCochainMap_id]

/-- The map of complexes that a map of complexes gives through the dg modules. -/
theorem degreeCochainMap_ofComplexMap (u : K ⟶ L) : degreeCochainMap (ofComplexMap k u) =
    (cochainOfComplexIso K).inv ≫ u ≫ (cochainOfComplexIso L).hom := by
  rw [ofComplexMap, degreeCochainMap_toOfComplex, Category.assoc]

/-- The maps of dg modules of composites are the composites. -/
theorem ofComplexMap_comp (u : K ⟶ L) (v : L ⟶ M) :
    ofComplexMap k (u ≫ v) = ofComplexMap k u ≫ ofComplexMap k v := by
  refine degreeCochainMap_injective ?_
  rw [degreeCochainMap_comp]
  simp only [degreeCochainMap_ofComplexMap, Category.assoc, Iso.hom_inv_id_assoc]

/-- **Maps of complexes are maps of their dg modules.** -/
theorem bijective_ofComplexMap :
    Function.Bijective (ofComplexMap k : (K ⟶ L) → (ofComplex k K ⟶ ofComplex k L)) := by
  refine ⟨fun u v h => ?_, fun h => ⟨(cochainOfComplexIso K).hom ≫ degreeCochainMap h ≫
    (cochainOfComplexIso L).inv, degreeCochainMap_injective ?_⟩⟩
  · have := congrArg degreeCochainMap h
    simpa only [degreeCochainMap_ofComplexMap, Iso.cancel_iso_inv_left,
      Iso.cancel_iso_hom_right] using this
  · simp [degreeCochainMap_ofComplexMap]

variable (k) in
/-- A map of complexes is invertible if that of their dg modules is. -/
theorem isIso_of_isIso_ofComplexMap (u : K ⟶ L) [IsIso (ofComplexMap k u)] : IsIso u := by
  obtain ⟨v, hv⟩ := bijective_ofComplexMap.2 (inv (ofComplexMap k u))
  refine ⟨v, (bijective_ofComplexMap (k := k)).1 ?_, (bijective_ofComplexMap (k := k)).1 ?_⟩
  · rw [ofComplexMap_comp, hv, IsIso.hom_inv_id, ofComplexMap_id]
  · rw [ofComplexMap_comp, hv, IsIso.inv_hom_id, ofComplexMap_id]

end Maps

variable (M : DGModule (CommDGAlgCat.ofAlgebra k A).obj)

attribute [local instance] degreeZeroModule

/-- The sum of the pieces of a dg module, as a map to it. -/
def sumPieces : (⨁ n : ℤ, (degreeCochain M).X (-n)) →ₗ[A] M.carrier :=
  DirectSum.toModule A ℤ M.carrier fun n =>
    { toFun := cochainVal M (m := -n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Its value at an element of a piece. -/
theorem sumPieces_of (n : ℤ) (y : (degreeCochain M).X (-n)) :
    sumPieces M (DirectSum.of (fun n : ℤ => (degreeCochain M).X (-n)) n y) = cochainVal M y := by
  rw [sumPieces, ← DirectSum.lof_eq_of A, DirectSum.toModule_lof]
  rfl

/-- Its value at an element in a given degree. -/
theorem sumPieces_inclAt (n m : ℤ) (h : -n = m) (y : (degreeCochain M).X m) :
    sumPieces M (inclAt (degreeCochain M) n m h y) = cochainVal M y := by
  subst h
  exact sumPieces_of M n y

/-- The map to a dg module from that of the complex of its pieces. -/
def fromOfComplex : ofComplex k (degreeCochain M) ⟶ M where
  toLinearMap :=
    { toFun := sumPieces M
      map_add' := map_add _
      map_smul' := (sumPieces M).map_smul }
  map_mem := by
    rintro n _ ⟨y, rfl⟩
    have h := cochainVal_mem M y
    rw [neg_neg] at h
    exact (sumPieces_of M n y).symm ▸ h
  map_d x := by
    change sumPieces M (sumDifferential _ x) = M.d (sumPieces M x)
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | of n y =>
      rw [sumDifferential_of, sumPieces_of, sumPieces_of, cochainVal_d M _ _ (by ring)]

/-- **A dg module is that of the complex of its pieces.** -/
def ofComplexIso : ofComplex k (degreeCochain M) ≅ M :=
  have h : toOfComplex (𝟙 _) ≫ fromOfComplex M = 𝟙 M := by
    refine degreeCochainMap_injective ?_
    ext m x
    refine cochainVal_injective M m ?_
    change sumPieces M (toOfComplexAddHom (𝟙 _) (cochainVal M x)) = cochainVal M x
    rw [toOfComplexAddHom_apply (𝟙 _) (neg_neg m) (cochainVal_mem M x)]
    exact sumPieces_inclAt M _ _ _ _
  { hom := fromOfComplex M
    inv := toOfComplex (𝟙 _)
    hom_inv_id := degreeCochainMap_injective (by
      have h' := congrArg degreeCochainMap h
      rw [degreeCochainMap_comp, degreeCochainMap_toOfComplex, Category.id_comp,
        degreeCochainMap_id] at h'
      rw [degreeCochainMap_comp, degreeCochainMap_toOfComplex, Category.id_comp,
        degreeCochainMap_id, ← Iso.eq_comp_inv, Category.id_comp, ← cancel_epi
          (cochainOfComplexIso (k := k) _).hom, h', Iso.hom_inv_id])
    inv_hom_id := h }

end RefinedNotions.ConstantModules

end
