import Canon.Lemmas.MainEquivalence.CompactValues.Telescope

/-!
# Maps that factor through compact objects

Let `Q` be a triangulated subcategory of a triangulated subcategory `S`.  The objects `T` such that
every map from `S` to `T` factors through `Q` form a triangulated subcategory that is closed under
retracts, and under the coproducts and telescopes to which objects of `S` map by finitely many
terms.  So an object of `S` that is built from `Q` in this way is a retract of an object of `Q`.

## Main results

* `isTriangulated_factorsThrough`: the objects `T` form a triangulated subcategory.
* `factorsThrough_sigma`, `factorsThrough_telescope`: coproducts and telescopes.
* `exists_retract_of_factorsThrough`: the conclusion about objects of `S`.
-/

universe w v u

open CategoryTheory Limits Pretriangulated SatakeTheory.MainEquivalence

namespace CategoryTheory.Triangulated.CompactThick

variable {C : Type u} [Category.{v} C]

/-- If a retract of `T` lies in `S`, and maps from `S` to `T` factor through `Q`, then it is a
retract of an object of `Q`. -/
theorem exists_retract_of_factorsThrough {S Q : ObjectProperty C} {M T : C} (hM : S M)
    (hT : factorsThrough S Q T) (r : Retract M T) : ∃ E, Q E ∧ Nonempty (Retract M E) := by
  obtain ⟨E, e, p, hE, h⟩ := hT hM r.i
  exact ⟨E, hE, ⟨⟨e, p ≫ r.r, by rw [reassoc_of% h, r.retract]⟩⟩⟩

instance (S Q : ObjectProperty C) : (factorsThrough S Q).IsStableUnderRetracts where
  of_retract r h K hK f := by
    obtain ⟨E, e, p, hE, h⟩ := h hK (f ≫ r.i)
    exact ⟨E, e, p ≫ r.r, hE, by rw [reassoc_of% h, r.retract, Category.comp_id]⟩

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {S Q : ObjectProperty C} [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]

/-- The objects to which maps from `S` factor through `Q` form a triangulated subcategory. -/
theorem isTriangulated_factorsThrough [S.IsTriangulated] [S.IsClosedUnderIsomorphisms]
    (hQ : Q ≤ S) : (factorsThrough S Q).IsTriangulated where
  toIsTriangulatedClosed₂ := .mk' (mapsFactorThrough_ext₂ Q hQ)
  exists_zero := by
    obtain ⟨Z, hZ, hZQ⟩ := Q.exists_prop_of_containsZero
    exact ⟨Z, hZ, le_mapsFactorThrough Q Z hZQ⟩

/-- Factorisation through `Q` passes to coproducts to which objects of `S` map by finitely many
summands. -/
theorem factorsThrough_sigma {J : Type*} (Y : J → C) [HasCoproduct Y]
    (hY : ∀ j, factorsThrough S Q (Y j))
    (hS : ∀ ⦃K⦄, S K → ∀ f : K ⟶ ∐ Y, ∃ s, f ≫ sigmaRestrict Y s = f) :
    factorsThrough S Q (∐ Y) := by
  intro K hK f
  obtain ⟨s, hs⟩ := hS hK f
  rw [← hs, sigmaRestrict, Preadditive.comp_sum]
  refine exists_factor_sum Q s _ fun j _ => ?_
  obtain ⟨E, e, p, hE, h⟩ := hY j hK (f ≫ sigmaProj Y j)
  exact ⟨E, e, p ≫ Sigma.ι Y j, hE, by rw [reassoc_of% h]⟩

omit [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms] in
/-- Factorisation through `Q` passes to telescopes of sequences to whose coproduct objects of `S`
map by finitely many summands. -/
theorem factorsThrough_telescope [S.IsStableUnderShift ℤ] [HasCoproducts.{w} C] {W : ℕ → C}
    {s : ∀ n, W n ⟶ W (n + 1)} {Z : C} {a : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ Z}
    {b : Z ⟶ (∐ fun n : ULift.{w} ℕ => W n.down)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang C) (hW : ∀ n, factorsThrough S Q (W n))
    (hS : ∀ ⦃K⦄, S K → ∀ f : K ⟶ ∐ fun n : ULift.{w} ℕ => W n.down,
      ∃ t, f ≫ sigmaRestrict _ t = f) :
    factorsThrough S Q Z := by
  intro K hK f
  obtain ⟨n, g, rfl⟩ := exists_comp_telescope_eq hT (hS hK) (hS (S.le_shift (-1 : ℤ) _ hK)) f
  obtain ⟨E, e, p, hE, rfl⟩ := hW n hK g
  exact ⟨E, e, p ≫ _, hE, (Category.assoc _ _ _).symm⟩

end CategoryTheory.Triangulated.CompactThick
