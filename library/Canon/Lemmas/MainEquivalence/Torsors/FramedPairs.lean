import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor
import Canon.Lemmas.MainEquivalence.Torsors.TorsorPairs

/-!
# Products with a torsor that has sections

Let `F` be the product of a torsor `E` and the inverse image of a torsor `P` along a map with a
lift to `P`.  Then `F` is the product of `E` and the second group.  So the products of `E` with the
inverse images of `P` along two maps with lifts are isomorphic, compatibly with restriction.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.PairMaps.coordinate`: the component in the second group.
* `AlgebraicGeometry.SchemeTorsor.PairMaps.framedMap`: the map of products that keeps it.

## Main results

* `AlgebraicGeometry.SchemeTorsor.PairMaps.framedMap_natural`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor.PairMaps

variable {B : Scheme.{u}} {G G₁ G₂ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂] {π₁ : G ⟶ G₁}
  {π₂ : G ⟶ G₂} {Y Y' Z : Over B} {F : SchemeTorsor G Y} {E : SchemeTorsor G₁ Y}
  {P : SchemeTorsor G₂ Z} {y : Y ⟶ Z}

section Coordinate

variable (T : PairMaps π₁ π₂ F E P y) {σ : Y ⟶ P.tot} (hσ : σ ≫ P.proj = y)

include hσ in
private theorem proj_section : (F.proj ≫ σ) ≫ P.proj = T.right ≫ P.proj := by
  rw [Category.assoc, hσ, T.right_proj]

/-- The component in the second group of a product with a torsor that has a section. -/
def coordinate : F.tot ⟶ G₂ :=
  (P.existsUnique_translation _ _ (T.proj_section hσ)).choose

theorem lift_coordinate : lift (F.proj ≫ σ) (T.coordinate hσ) ≫ P.act = T.right :=
  (P.existsUnique_translation _ _ (T.proj_section hσ)).choose_spec.1

/-- Points of the product have one component. -/
theorem comp_coordinate {W : Over B} {x : W ⟶ F.tot} {g : W ⟶ G₂}
    (h : lift (x ≫ F.proj ≫ σ) g ≫ P.act = x ≫ T.right) : x ≫ T.coordinate hσ = g :=
  (P.existsUnique_translation (x ≫ F.proj ≫ σ) (x ≫ T.right)
    (by simpa using x ≫= T.proj_section hσ)).unique
      (by rw [← comp_lift_assoc, T.lift_coordinate hσ]) h

/-- The component is equivariant. -/
theorem act_coordinate : F.act ≫ T.coordinate hσ =
    (fst _ _ ≫ T.coordinate hσ) * (snd _ _ ≫ π₂) := by
  refine T.comp_coordinate hσ ?_
  rw [T.act_right, reassoc_of% F.act_proj]
  refine (P.action.act_mul _ _ _).trans (congrArg (fun x => lift x (snd _ _ ≫ π₂) ≫ P.act) ?_)
  exact (comp_lift_assoc _ _ _ _).symm.trans (fst F.tot G ≫= T.lift_coordinate hσ)

/-- Points of the product with the same components agree. -/
theorem hom_ext_coordinate [IsMonHom π₁] [IsMonHom π₂] [IsIso (lift π₁ π₂)] {W : Over B}
    {a b : W ⟶ F.tot} (h : a ≫ T.left = b ≫ T.left)
    (h' : a ≫ T.coordinate hσ = b ≫ T.coordinate hσ) : a = b := by
  refine T.hom_ext h ?_
  rw [← T.lift_coordinate hσ, comp_lift_assoc, comp_lift_assoc, h', ← T.left_proj]
  simp only [Category.assoc, reassoc_of% h]

/-- Restriction keeps the component. -/
theorem restrict_coordinate {F' : SchemeTorsor G Y'} {E' : SchemeTorsor G₁ Y'} {y' : Y' ⟶ Z}
    (T' : PairMaps π₁ π₂ F' E' P y') {f : Y' ⟶ Y} {n : MapOver f F' F}
    (hn : n.hom ≫ T.right = T'.right) (hσ' : (f ≫ σ) ≫ P.proj = y') :
    n.hom ≫ T.coordinate hσ = T'.coordinate hσ' := by
  refine T.comp_coordinate hσ ?_
  rw [hn, ← T'.lift_coordinate hσ', reassoc_of% n.isPullback.w]

end Coordinate

section Framed

variable [IsMonHom π₁] [IsMonHom π₂] [IsIso (lift π₁ π₂)] {F' : SchemeTorsor G Y'}
  {E' : SchemeTorsor G₁ Y'} {y' : Y' ⟶ Z} (T : PairMaps π₁ π₂ F E P y)
  (T' : PairMaps π₁ π₂ F' E' P y') {σ : Y ⟶ P.tot} (hσ : σ ≫ P.proj = y) {σ' : Y' ⟶ P.tot}
  (hσ' : σ' ≫ P.proj = y') {f : Y' ⟶ Y} (m : MapOver f E' E)

/-- **The map of products that keeps the component in the second group**, over a map of torsors. -/
def framedMap : MapOver f F' F :=
  T.ofComponents (l := T'.left ≫ m.hom) (r := lift (F'.proj ≫ f ≫ σ) (T'.coordinate hσ') ≫ P.act)
    (by rw [Category.assoc, m.isPullback.w, T'.left_proj_assoc])
    (by rw [Category.assoc, P.act_proj, lift_fst_assoc, Category.assoc, Category.assoc, hσ])
    (by rw [T'.act_left_assoc, m.act_hom]; simp [comp_lift_assoc])
    (by
      rw [comp_lift_assoc, reassoc_of% F'.act_proj, T'.act_coordinate hσ']
      exact (P.action.act_mul _ _ _).trans
        (congrArg (fun x => lift x (snd _ _ ≫ π₂) ≫ P.act) (comp_lift_assoc _ _ _ _).symm))

theorem framedMap_left : (framedMap T T' hσ hσ' m).hom ≫ T.left = T'.left ≫ m.hom :=
  T.ofComponents_left _ _ _ _

theorem framedMap_coordinate :
    (framedMap T T' hσ hσ' m).hom ≫ T.coordinate hσ = T'.coordinate hσ' := by
  refine T.comp_coordinate hσ ?_
  rw [reassoc_of% (framedMap T T' hσ hσ' m).isPullback.w]
  exact (T.ofComponents_right _ _ _ _).symm

/-- **Maps that keep the component are compatible with restriction.** -/
theorem framedMap_natural {Y₁ Y₁' : Over B} {F₁ : SchemeTorsor G Y₁} {E₁ : SchemeTorsor G₁ Y₁}
    {y₁ : Y₁ ⟶ Z} {T₁ : PairMaps π₁ π₂ F₁ E₁ P y₁} {F₁' : SchemeTorsor G Y₁'}
    {E₁' : SchemeTorsor G₁ Y₁'} {y₁' : Y₁' ⟶ Z} {T₁' : PairMaps π₁ π₂ F₁' E₁' P y₁'}
    {f₁ : Y₁' ⟶ Y₁} {m₁ : MapOver f₁ E₁' E₁} {r : Y₁ ⟶ Y} {e : MapOver r E₁ E}
    {n : MapOver r F₁ F} (hl : n.hom ≫ T.left = T₁.left ≫ e.hom) (hr : n.hom ≫ T.right = T₁.right)
    {r' : Y₁' ⟶ Y'} {e' : MapOver r' E₁' E'} {n' : MapOver r' F₁' F'}
    (hl' : n'.hom ≫ T'.left = T₁'.left ≫ e'.hom) (hr' : n'.hom ≫ T'.right = T₁'.right)
    (h : e'.hom ≫ m.hom = m₁.hom ≫ e.hom) {σ₁ : Y₁ ⟶ P.tot} (hσ₁ : σ₁ ≫ P.proj = y₁)
    (e₁ : r ≫ σ = σ₁) {σ₁' : Y₁' ⟶ P.tot} (hσ₁' : σ₁' ≫ P.proj = y₁') (e₁' : r' ≫ σ' = σ₁') :
    n'.hom ≫ (framedMap T T' hσ hσ' m).hom = (framedMap T₁ T₁' hσ₁ hσ₁' m₁).hom ≫ n.hom := by
  subst e₁ e₁'
  refine T.hom_ext_coordinate hσ ?_ ?_
  · rw [Category.assoc, Category.assoc, framedMap_left, hl, reassoc_of% hl', h,
      reassoc_of% framedMap_left T₁ T₁' hσ₁ hσ₁' m₁]
  · rw [Category.assoc, Category.assoc, framedMap_coordinate, T.restrict_coordinate hσ T₁ hr hσ₁,
      framedMap_coordinate, T'.restrict_coordinate hσ' T₁' hr' hσ₁']

end Framed

end AlgebraicGeometry.SchemeTorsor.PairMaps

end
