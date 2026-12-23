import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.Lemmas.MainEquivalence.Zeros.LineFunctions

/-!
# Functions where another function is invertible

## Main results

* `MainEquivalence.exists_lift_basicOpen`: points at which a function is invertible.
* `MainEquivalence.exists_openInclusion_comp_eq_mul`: a function on the basic open set of a function
  `σ` extends after multiplication with a power of `σ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k] {Z W : Over (Spec (CommRingCat.of k))} {σ : Z ⟶ lineMonoid k}
  {z : W ⟶ Z} {u : W ⟶ lineUnits k}

/-- Points at which a function is invertible lie on its basic open set. -/
theorem exists_lift_basicOpen (h : z ≫ σ = u ≫ lineUnitsInclusion k) :
    ∃ y, y ≫ openInclusion (Z.left.basicOpen (coordinateOfMap σ)) = z := by
  have hu : IsUnit (z.left.appTop (coordinateOfMap σ)) := by
    rw [← coordinateOfMap_comp, h, coordinateOfMap_lineUnitsInclusion]
    exact MultiplicativePoint.isUnit_coordinate u
  have hr : Set.range z.left ⊆ Set.range (Z.left.basicOpen (coordinateOfMap σ)).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact ((Scheme.preimage_basicOpen ..).trans (Scheme.basicOpen_of_isUnit _ hu)).ge
      (show x ∈ ⊤ from trivial)
  exact ⟨Over.homMk (IsOpenImmersion.lift _ _ hr)
    ((IsOpenImmersion.lift_fac_assoc _ _ hr _).trans (Over.w z)),
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)⟩

/-- Powers of an invertible function are invertible. -/
theorem exists_units_of_coordinateOfMap_eq_pow {b : Z ⟶ lineMonoid k} {n : ℕ}
    (hb : coordinateOfMap b = coordinateOfMap σ ^ n) (h : z ≫ σ = u ≫ lineUnitsInclusion k) :
    ∃ u, z ≫ b = u ≫ lineUnitsInclusion k := by
  have hn : IsUnit (coordinateOfMap (z ≫ b)) := by
    rw [coordinateOfMap_comp, hb, map_pow, ← coordinateOfMap_comp, h,
      coordinateOfMap_lineUnitsInclusion]
    exact (MultiplicativePoint.isUnit_coordinate u).pow n
  obtain ⟨u', hu'⟩ := MultiplicativePoint.exists_coordinate_eq hn.unit
  exact ⟨u', coordinateOfMap_injective ((coordinateOfMap_lineUnitsInclusion u').trans hu').symm⟩

variable (σ) in
/-- **Functions where another function is invertible** extend after multiplication with a power of
it. -/
theorem exists_openInclusion_comp_eq_mul [CompactSpace Z.left] [QuasiSeparatedSpace Z.left]
    (a : Over.mk ((Z.left.basicOpen (coordinateOfMap σ)).ι ≫ Z.hom) ⟶ lineMonoid k) :
    ∃ (n : ℕ) (b w : Z ⟶ lineMonoid k), coordinateOfMap b = coordinateOfMap σ ^ n ∧
      openInclusion (Z.left.basicOpen (coordinateOfMap σ)) ≫ w =
        (openInclusion (Z.left.basicOpen (coordinateOfMap σ)) ≫ b) * a := by
  let U := Z.left.basicOpen (coordinateOfMap σ)
  obtain ⟨n, w, hw⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated Z.left ⊤ isCompact_univ
    isQuasiSeparated_univ (coordinateOfMap σ) (U.topIso.hom (coordinateOfMap a))
  obtain ⟨w, rfl⟩ := exists_coordinateOfMap_eq w
  obtain ⟨b, hb⟩ := exists_coordinateOfMap_eq (coordinateOfMap σ ^ n)
  refine ⟨n, b, w, hb, coordinateOfMap_injective ?_⟩
  rw [coordinateOfMap_mul, coordinateOfMap_comp, coordinateOfMap_comp, hb]
  have hc (c : Γ(Z.left, ⊤)) : (openInclusion U).left.appTop c =
      U.topIso.inv (Z.left.presheaf.map (homOfLE le_top).op c) :=
    (congr($(Scheme.Opens.ι_appTop U) c)).trans
      (congr($(Z.left.presheaf.map_comp (homOfLE le_top).op (eqToHom U.ι_image_top).op) c))
  refine (hc _).trans ((congrArg U.topIso.inv hw).trans ((map_mul U.topIso.inv.hom _ _).trans ?_))
  rw [map_pow, map_pow]
  exact congrArg₂ (· ^ n * ·) (hc _).symm congr($(U.topIso.hom_inv_id) (coordinateOfMap a))

end MainEquivalence

end
