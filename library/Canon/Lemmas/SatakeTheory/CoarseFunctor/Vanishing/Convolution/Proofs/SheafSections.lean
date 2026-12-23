import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Functions and sections of sheaves

The functions on a prestack are the endomorphisms of its structure sheaf, and the sections of a
sheaf are the maps from the structure sheaf.  Functions commute, those on the point are the elements
of the ground field, and sections have pullbacks.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.comp_comm_unitObject`: functions commute.
* `SatakeTheory.CoarseFunctor.exists_eq_smul_unitObject`: functions on the point.
* `SatakeTheory.CoarseFunctor.pullSection`: pullbacks of sections.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k}

/-- **Functions commute.** -/
theorem comp_comm_unitObject (a b : End (unitObject Y)) : a ≫ b = b ≫ a := by
  have := quasicategory_dgAlgebra k
  let E := toColours (isCoCartesianFamily_moduleFamilyProj k) Y
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso (isCoCartesianFamily_moduleFamilyProj k) Y
  have h : E.map a = unitScalar (e.inv ≫ E.map a ≫ e.hom) (E.obj (unitObject Y)) := by
    rw [unitScalar_of_iso e]
    simp
  exact E.map_injective (by rw [E.map_comp, E.map_comp, h, comp_unitScalar])

/-- **Functions on the point** are elements of the ground field. -/
theorem exists_eq_smul_unitObject (f : End (unitObject (point k))) :
    ∃ c : k, f = c • 𝟙 (unitObject (point k)) := by
  let q := toPoint (deRham (point k))
  have := (isStableCategory_qcoh (point k)).quasicategory
  have := (isStableCategory_qcoh (deRham (point k))).quasicategory
  have := isIso_proj_deRham_point k
  have : (hoPull q).IsEquivalence := isEquivalence_hoFunctor_map
    (LanglandsSpectral.RK1.isEquivalence_underlyingPullback_toPoint_of_isIso k _)
  have : (hoEvaluation k).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_groundDeRhamPoint k)
  obtain ⟨σ, hσ⟩ : ∃ σ : k ≃+* End (unitObject (deRham (point k))), ∀ c,
      (hoEvaluation k).map (σ c) = hoScalar c _ :=
    exists_ringEquiv_end isShiftedField_structureSheaf
  have h (f : End (unitObject (deRham (point k)))) :
      ∃ c : k, f = c • 𝟙 (unitObject (deRham (point k))) := by
    obtain ⟨c, rfl⟩ := σ.surjective f
    exact ⟨c, (hoEvaluation k).map_injective ((hσ c).trans (hoEvaluation_smul c).symm)⟩
  rw [← hoPull_obj_unitObject q] at h
  obtain ⟨c, hc⟩ := h ((hoPull q).map f)
  exact ⟨c, (hoPull q).map_injective (by
    rw [hc, Functor.map_smul, CategoryTheory.Functor.map_id])⟩

variable (f : Y' ⟶ Y) {K L : StableHomotopy (isStableCategory_qcoh Y)}

/-- The pullback of a section. -/
def pullSection (s : unitObject Y ⟶ K) : unitObject Y' ⟶ (hoPull f).obj K :=
  eqToHom (hoPull_obj_unitObject f).symm ≫ (hoPull f).map s

theorem pullSection_comp (s : unitObject Y ⟶ K) (g : K ⟶ L) :
    pullSection f (s ≫ g) = pullSection f s ≫ (hoPull f).map g := by
  rw [pullSection, pullSection, Functor.map_comp, Category.assoc]

theorem pullSection_add (s s' : unitObject Y ⟶ K) :
    pullSection f (s + s') = pullSection f s + pullSection f s' := by
  rw [pullSection, Functor.map_add, Preadditive.comp_add, pullSection, pullSection]

theorem pullSection_smul (c : k) (s : unitObject Y ⟶ K) :
    pullSection f (c • s) = c • pullSection f s := by
  rw [pullSection, Functor.map_smul, Linear.comp_smul, pullSection]

end SatakeTheory.CoarseFunctor
