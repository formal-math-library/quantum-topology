import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Maps from compact objects to sums of shifts

Let the values of a functor be sums of shifts, naturally.  A map from a compact object `y` to such
a value is a finite sum of maps that come from values at shifts of `y`.  So a natural transformation
that vanishes on the shifts of `y` kills it.

## Main results

* `CategoryTheory.Triangulated.CompactThick.comp_app_eq_zero_of_shifts`
-/

open CategoryTheory Limits

universe w

namespace CategoryTheory.Triangulated.CompactThick

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] {Φ Ψ : C ⥤ C} {τ : Φ ⟶ Ψ}
  {y F : C}

/-- A natural transformation that vanishes on the shifts of `y` kills the maps from `y` to a shift
that is naturally a part of the value. -/
theorem comp_app_eq_zero_of_shift (hτ : ∀ m : ℤ, τ.app (y⟦m⟧) = 0) {n : ℤ} {G : C ⥤ C}
    (a : G ≅ shiftFunctor C n) (ι : G ⟶ Φ) (g : y ⟶ G.obj F) : g ≫ ι.app F ≫ τ.app F = 0 := by
  let e := a.app (y⟦-n⟧) ≪≫ (shiftFunctorCompIsoId C (-n) n (neg_add_cancel n)).app y
  have : G.Full := .of_iso a.symm
  obtain ⟨h, hh⟩ := G.map_surjective (e.hom ≫ g)
  rw [← cancel_epi e.hom, comp_zero, ← Category.assoc, ← hh, ι.naturality_assoc, τ.naturality,
    reassoc_of% hτ, zero_comp, comp_zero]

/-- **Natural sums of shifts.** Let the value of a functor at `F` be a sum of shifts of `F`,
naturally.  A natural transformation that vanishes on the shifts of a compact object `y` kills the
maps from `y` to this value. -/
theorem comp_app_eq_zero_of_shifts (hy : factorsFiniteSums.{w} C y)
    (hτ : ∀ m : ℤ, τ.app (y⟦m⟧) = 0) {J : Type w} {n : J → ℤ} {G : J → C ⥤ C}
    (a : ∀ j, G j ≅ shiftFunctor C (n j)) (ι : ∀ j, G j ⟶ Φ)
    (hF : IsColimit (Cofan.mk (Φ.obj F) fun j => (ι j).app F)) (f : y ⟶ Φ.obj F) :
    f ≫ τ.app F = 0 := by
  have : HasCoproduct fun j => (G j).obj F := ⟨⟨_, hF⟩⟩
  let e := hF.coconePointUniqueUpToIso (colimit.isColimit _)
  have he (j : J) : Sigma.ι (fun j => (G j).obj F) j ≫ e.inv = (ι j).app F :=
    hF.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) ⟨j⟩
  obtain ⟨s, hs⟩ := hy _ (f ≫ e.hom)
  have hf : f = ∑ j ∈ s, ((f ≫ e.hom) ≫ sigmaProj _ j) ≫ (ι j).app F := by
    refine (Iso.eq_comp_inv e).2 hs.symm |>.trans ?_
    rw [sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by simp only [← he, Category.assoc]
  rw [hf, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun j _ =>
    (Category.assoc _ _ _).trans (comp_app_eq_zero_of_shift hτ (a j) (ι j) _)

end CategoryTheory.Triangulated.CompactThick
