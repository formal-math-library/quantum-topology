import Canon.Lemmas.CategoryTheory.Monoidal.UnitSplitting
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# The fibre of the unit

Let `F` be pullback along a map and `G` its right adjoint. The fibre of `𝟙 ⟶ G (F 𝟙)` is the ideal
of the map. It goes along base change, and does not see equivalences of the source.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsUnitFibre F Q`: `Q` is the fibre of the unit of `F` at `𝟙`.
* `SatakeTheory.MainEquivalence.IsUnitFibre.exchange`: base change.
* `SatakeTheory.MainEquivalence.IsUnitFibre.nonempty_retract`: maps with a retraction.
-/

universe v u v' u' v₁ u₁ v₂ u₂

open CategoryTheory Limits Pretriangulated MonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D]

omit [MonoidalCategory C] in
/-- Isomorphisms of the objects of a triangle that carry its first map to another one. -/
theorem exists_triangle_of_iso {A A' B B' Z Z' : C} {f : A ⟶ B} {g : B ⟶ Z}
    {h : Z ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (a : A ≅ A') (i : B ≅ B')
    (j : Z ≅ Z') {f' : A' ⟶ B'} (hf : f ≫ i.hom = a.hom ≫ f') :
    ∃ g' h', Triangle.mk (Z := Z') f' g' h' ∈ distTriang C := by
  refine ⟨i.inv ≫ g ≫ j.hom, j.inv ≫ h ≫ a.hom⟦(1 : ℤ)⟧' , isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ a.symm i.symm j.symm ?_ ?_ ?_)⟩
  · change f' ≫ i.inv = a.inv ≫ f
    rw [i.comp_inv_eq, Category.assoc, hf, a.inv_hom_id_assoc]
  · change (i.inv ≫ g ≫ j.hom) ≫ j.inv = i.inv ≫ g
    simp
  · change (j.inv ≫ h ≫ a.hom⟦(1 : ℤ)⟧' ) ≫ a.inv⟦(1 : ℤ)⟧' = j.inv ≫ h
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, a.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- `Q` is the fibre of the unit `𝟙 ⟶ G (F 𝟙)` of an adjunction `F ⊣ G`. -/
def IsUnitFibre (F : C ⥤ D) (Q : C) : Prop :=
  ∃ (G : D ⥤ C) (adj : F ⊣ G) (q : G.obj (F.obj (𝟙_ C)) ⟶ Q⟦(1 : ℤ)⟧)
    (δ : Q⟦(1 : ℤ)⟧ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧),
      Triangle.mk (adj.unit.app (𝟙_ C)) q δ ∈ distTriang C

variable {F : C ⥤ D} {Q : C}

/-- Every unit has a fibre. -/
theorem exists_isUnitFibre {G : D ⥤ C} (adj : F ⊣ G) : ∃ Q, IsUnitFibre F Q := by
  obtain ⟨Z, q, δ, h⟩ := distinguished_cocone_triangle (adj.unit.app (𝟙_ C))
  exact ⟨Z⟦(-1 : ℤ)⟧, G, adj, exists_triangle_of_iso h (Iso.refl _) (Iso.refl _)
    ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by norm_num)).app Z).symm (by simp)⟩

namespace IsUnitFibre

/-- The fibre does not depend on the right adjoint. -/
theorem exists_triangle (h : IsUnitFibre F Q) {G : D ⥤ C} (adj : F ⊣ G) :
    ∃ (q : G.obj (F.obj (𝟙_ C)) ⟶ Q⟦(1 : ℤ)⟧) (δ : Q⟦(1 : ℤ)⟧ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧),
      Triangle.mk (adj.unit.app (𝟙_ C)) q δ ∈ distTriang C := by
  obtain ⟨G', adj', q, δ, h⟩ := h
  exact exists_triangle_of_iso h (Iso.refl _)
    ((adj'.rightAdjointUniq adj).app (F.obj (𝟙_ C))) (Iso.refl _) (by simp)

/-- The fibre does not see equivalences of the source. -/
theorem of_equivalence {D' : Type u₁} [Category.{v₁} D'] (h : IsUnitFibre F Q) (E : D ≌ D')
    {F' : C ⥤ D'} (e : F ⋙ E.functor ≅ F') : IsUnitFibre F' Q := by
  obtain ⟨G, adj, q, δ, h⟩ := h
  refine ⟨_, (adj.comp E.toAdjunction).ofNatIsoLeft e, exists_triangle_of_iso h (Iso.refl _)
    (G.mapIso (E.unitIso.app (F.obj (𝟙_ C)) ≪≫ E.inverse.mapIso (e.app (𝟙_ C)))) (Iso.refl _) ?_⟩
  simp

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C'] [Preadditive C'] [HasZeroObject C']
  [HasShift C' ℤ] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']

/-- **Base change of the fibre of the unit.** -/
theorem exchange {D' : Type u₂} [Category.{v₂} D'] (h : IsUnitFibre F Q) {W : C ⥤ C'} [W.Monoidal]
    [W.CommShift ℤ] [W.IsTriangulated] {W' : D ⥤ D'} {F' : C' ⥤ D'} (e : W ⋙ F' ≅ F ⋙ W')
    {G : D ⥤ C} (adj : F ⊣ G) {G' : D' ⥤ C'} (adj' : F' ⊣ G')
    (he : IsIso (adj.exchangeMap adj' e.hom (F.obj (𝟙_ C)))) : IsUnitFibre F' (W.obj Q) := by
  obtain ⟨q, δ, h⟩ := h.exists_triangle adj
  let i : W.obj (𝟙_ C) ≅ 𝟙_ C' := (Functor.Monoidal.εIso W).symm
  let j : W'.obj (F.obj (𝟙_ C)) ≅ F'.obj (𝟙_ C') := (e.app (𝟙_ C)).symm ≪≫ F'.mapIso i
  refine ⟨G', adj', exists_triangle_of_iso (W.map_distinguished _ h) i
    (@asIso _ _ _ _ _ he ≪≫ G'.mapIso j) ((W.commShiftIso (1 : ℤ)).app Q) ?_⟩
  have h₁ := adj.map_unit_exchangeMap adj' e (𝟙_ C)
  have h₂ := adj'.unit.naturality i.hom
  simp only [Functor.id_map, Functor.comp_map] at h₂
  change W.map (adj.unit.app (𝟙_ C)) ≫ adj.exchangeMap adj' e.hom (F.obj (𝟙_ C)) ≫
    G'.map j.hom = i.hom ≫ adj'.unit.app (𝟙_ C')
  rw [reassoc_of% h₁, ← G'.map_comp, h₂]
  simp [j]

/-- **The fibre of the unit of a map with a retraction** pushes forward along the retraction to a
direct summand of the pushforward of the unit object. -/
theorem nonempty_retract (h : IsUnitFibre F Q) {K : C' ⥤ C} [K.Monoidal] [K.CommShift ℤ]
    [K.IsTriangulated] {R : C ⥤ C'} (adj : K ⊣ R) [(K ⋙ F).Full] [(K ⋙ F).Faithful] :
    Nonempty (Retract (R.obj Q) (R.obj (𝟙_ C))) := by
  let _ : R.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : R.IsTriangulated := adj.isTriangulated_rightAdjoint
  obtain ⟨G, adjF, q, δ, h⟩ := h
  have h' := R.map_distinguished _ h
  -- the pushed forward unit is a split epimorphism
  have hu : IsIso ((adj.comp adjF).unit.app (𝟙_ C')) := inferInstance
  rw [Adjunction.comp_unit_app] at hu
  have : Epi (R.map (adjF.unit.app (K.obj (𝟙_ C')))) := epi_of_epi (adj.unit.app (𝟙_ C')) _
  let i := Functor.Monoidal.εIso K
  have hi : R.map i.hom ≫ R.map (adjF.unit.app (K.obj (𝟙_ C'))) =
      R.map (adjF.unit.app (𝟙_ C)) ≫ R.map (G.map (F.map i.hom)) := by
    rw [← R.map_comp, ← R.map_comp]
    exact congrArg R.map (adjF.unit.naturality i.hom)
  have he : Epi (R.map (adjF.unit.app (𝟙_ C))) := by
    rw [(IsIso.eq_comp_inv _).2 hi.symm]
    infer_instance
  have h₀ : R.map q = 0 := by
    rw [← cancel_epi (R.map (adjF.unit.app (𝟙_ C)))]
    exact (comp_distTriang_mor_zero₁₂ _ h').trans comp_zero.symm
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₃ _ h' (𝟙 (R.obj (Q⟦(1 : ℤ)⟧)))
    ((Category.comp_id _).trans h₀)
  let ρ : Retract (R.obj (Q⟦(1 : ℤ)⟧)) ((R.obj (𝟙_ C))⟦(1 : ℤ)⟧) := ⟨_, r, hr.symm⟩
  let e : ∀ X : C', X ≅ X⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧ := fun X =>
    ((shiftFunctorCompIsoId C' (1 : ℤ) (-1) (by norm_num)).app X).symm
  exact ⟨((Retract.ofIso (e (R.obj Q) ≪≫ (shiftFunctor C' (-1 : ℤ)).mapIso
    ((R.commShiftIso (1 : ℤ)).app Q).symm)).trans (ρ.map (shiftFunctor C' (-1 : ℤ)))).trans
      (.ofIso (e _).symm)⟩

end IsUnitFibre

end SatakeTheory.MainEquivalence
