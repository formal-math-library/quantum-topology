import Canon.Lemmas.StableMappingClass.RationalLoop.FiniteSupport
import Canon.Lemmas.StableMappingClass.RationalLoop.Lift

/-!
# Rational equivalences are injective in homology in a range

An additive map from a connected Kan homotopy monoid to a simplicial rational vector space that
is, up to multiples, bijective on spheres is injective on rational homology.

## Main results

* `StableMappingClass.RationalLoop.IsRationalEquiv.mapH_injective`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace StableMappingClass.RationalLoop

variable {X : SSet.{0}} [SSet.KanComplex X] {V : SMod} {A : HMonoid X} {φ : X ⟶ underlying V}

/-- A rational equivalence to a simplicial vector space is injective on rational homology in a
range. -/
theorem IsRationalEquiv.mapH_injective {D : ℕ} (H : IsRationalEquiv D A φ) (hA : A.IsConnected)
    {d : ℕ} (hd : d + 2 ≤ D) : Function.Injective (mapH φ d) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨L, hL, hLd, c, rfl⟩ := exists_finite_mapH_eq d x
  rw [← LinearMap.comp_apply, ← mapH_comp] at hx
  obtain ⟨M, hM, hMd, j, hj, hc⟩ := exists_finite_mapH_lift_eq_zero d (L.ι ≫ φ) c hx
  have := (M : SSet.{0}).hasDimensionLT_of_le (d + 2) D hd
  obtain ⟨k, hk, g, -, hg⟩ := H.exists_lift (⊥ : (M : SSet.{0}).Subcomplex).ι
    (A.unit _) M.ι (Homotopic.of_eq (SSet.Subcomplex.isInitialBot.hom_ext _ _))
  have h₁ : Homotopic ((j ≫ g) ≫ φ) (A.multiple L.ι k ≫ φ) := by
    have h := hg.comp_left j
    rw [comp_smul, hj, ← Category.assoc] at h
    exact h.trans (H.multiple_comp L.ι k).symm
  obtain ⟨k', hk', h₂⟩ := H.exists_multiple_homotopic (l := d + 1) hd (j ≫ g) (A.multiple L.ι k) h₁
  refine A.eq_zero_of_power hA (Nat.mul_pos hk' hk) _ ?_
  rw [← LinearMap.comp_apply, ← mapH_comp, A.comp_power,
    (A.multiple_mul L.ι k k').mapH_eq d, ← h₂.mapH_eq d, ← A.comp_multiple, mapH_comp,
    LinearMap.comp_apply, hc, map_zero]

end StableMappingClass.RationalLoop
