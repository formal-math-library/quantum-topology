import Canon.Lemmas.StatementNotions.AmpleGenerator.Represented

/-!
# Open subschemes and open parts of a stack

The points of a scheme `X` that lie in a subscheme `U` form an open part of the stack of all points
exactly if `U` is an open subscheme.

## Main results

* `StatementNotions.exists_opens_pointsIn_iff`: the points in a subscheme.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace StatementNotions

variable {k : Type u} [Field k] {U X : Over (Spec (CommRingCat.of k))} (j : U ⟶ X)

/-- Some point in `U` has a non-empty base exactly if `U` is not empty. -/
theorem exists_pointsIn_iff :
    (∃ y, pointsIn j y ∧ Nonempty ((Over.forget X).obj y).left) ↔ Nonempty U.left :=
  ⟨fun ⟨_, ⟨f⟩, ⟨x⟩⟩ => ⟨f.left.left x⟩, fun h => ⟨Over.mk j, ⟨𝟙 _⟩, h⟩⟩

/-- A point lies in an open subscheme exactly if its image does. -/
theorem pointsIn_iff_of_isOpenImmersion [IsOpenImmersion j.left] (z : Over X) :
    pointsIn j z ↔ z.hom.left ⁻¹ᵁ j.left.opensRange = ⊤ := by
  refine ⟨fun ⟨g⟩ => top_unique fun x _ => ⟨g.left.left x, ?_⟩, fun h => ?_⟩
  · exact congr($(congrArg CommaMorphism.left (Over.w g)) x)
  · have h' : Set.range z.hom.left ⊆ Set.range j.left := by
      rintro _ ⟨x, rfl⟩
      exact h.ge (Set.mem_univ x)
    have hl := IsOpenImmersion.lift_fac j.left z.hom.left h'
    exact ⟨Over.homMk (Over.homMk (IsOpenImmersion.lift j.left z.hom.left h')
      ((congrArg (_ ≫ ·) (Over.w j).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (Over.w z.hom)))))
          (Over.OverMorphism.ext hl)⟩

/-- **The points in a subscheme form an open part of the stack exactly if it is open.** -/
theorem exists_opens_pointsIn_iff [Mono j] :
    (∀ y, ∃ V : ((Over.forget X).obj y).left.Opens, ∀ {z} (f : z ⟶ y),
      pointsIn j z ↔ ((Over.forget X).map f).left ⁻¹ᵁ V = ⊤) ↔ IsOpenImmersion j.left := by
  refine ⟨fun h => ?_, fun h y => ⟨y.hom.left ⁻¹ᵁ j.left.opensRange, fun {z} f => ?_⟩⟩
  · obtain ⟨V, hV⟩ : ∃ V : X.left.Opens, ∀ z, pointsIn j z ↔ z.hom.left ⁻¹ᵁ V = ⊤ := by
      obtain ⟨V, hV⟩ := h (Over.mk (𝟙 X))
      exact ⟨V, fun z => hV (Over.homMk z.hom (Category.comp_id _) : z ⟶ Over.mk (𝟙 X))⟩
    let v : Over.mk (V.ι ≫ X.hom) ⟶ X := Over.homMk V.ι
    obtain ⟨g⟩ := (hV (Over.mk v)).2 V.ι_preimage_self
    have hg : g.left.left ≫ j.left = V.ι := congrArg CommaMorphism.left (Over.w g)
    have hj := (hV (Over.mk j)).1 ⟨𝟙 _⟩
    have hr : Set.range j.left ⊆ Set.range V.ι := by
      rw [V.range_ι]
      rintro _ ⟨x, rfl⟩
      exact hj.ge (Set.mem_univ x)
    have hl := IsOpenImmersion.lift_fac V.ι j.left hr
    set l := IsOpenImmersion.lift V.ι j.left hr
    have := Over.mono_left_of_mono j
    have : IsIso l := ⟨g.left.left, (cancel_mono j.left).1 (by
      rw [Category.assoc, hg, hl, Category.id_comp]), (cancel_mono V.ι).1 (by
      rw [Category.assoc, hl, hg, Category.id_comp])⟩
    rw [← hl]
    infer_instance
  · have hz : f.left.left ≫ y.hom.left = z.hom.left := congrArg CommaMorphism.left (Over.w f)
    rw [pointsIn_iff_of_isOpenImmersion, ← hz]
    rfl

end StatementNotions
