import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionValues

/-!
# Restrictions of sections of pullbacks

Sections of the pullback of a complex of quasi-coherent sheaves to a prestack `Y` over `Z`,
restricted to a prestack over `Y`.

## Main definitions

* `SatakeTheory.CoarseFunctor.restrictSection`: the restrictions.

## Main results

* `SatakeTheory.CoarseFunctor.restrictSection_comp`,
  `SatakeTheory.CoarseFunctor.restrictSection_function_comp`: they are compatible with maps of
  complexes and with multiplication by functions.
* `SatakeTheory.CoarseFunctor.restrictSection_restrictSection`: they compose.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack InfinityCat

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Identifications of objects are compatible with composites of functors. -/
theorem comp_map_of_eqToHom {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {P : A ⥤ B} {G : B ⥤ C} {P' : A ⥤ C} {G' : C ⥤ D} {P'' : A ⥤ D} {F : B ⥤ D}
    (i : P ⋙ G ≅ P') (j : P' ⋙ G' ≅ P'') (l : G ⋙ G' ≅ F) (m : P ⋙ F ≅ P'') {K : A}
    (hi : ∃ e, i.hom.app K = eqToHom e) (hj : ∃ e, j.hom.app K = eqToHom e)
    (hl : ∀ L, ∃ e, l.hom.app L = eqToHom e) (hm : ∃ e, m.hom.app K = eqToHom e) {u : B} {u' : C}
    {u'' : D} (e : u' = G.obj u) (e' : u'' = G'.obj u') (e'' : u'' = F.obj u) (a : u ⟶ P.obj K) :
    (eqToHom e' ≫ G'.map ((eqToHom e ≫ G.map a) ≫ i.hom.app K)) ≫ j.hom.app K =
      (eqToHom e'' ≫ F.map a) ≫ m.hom.app K := by
  have h := l.hom.naturality a
  obtain ⟨e₁, h₁⟩ := hl u
  obtain ⟨e₂, h₂⟩ := hl (P.obj K)
  obtain ⟨e₃, h₃⟩ := hi
  obtain ⟨e₄, h₄⟩ := hj
  obtain ⟨e₅, h₅⟩ := hm
  rw [h₁, h₂, comp_eqToHom_iff, Functor.comp_map] at h
  rw [h₃, h₄, h₅, G'.map_comp, G'.map_comp, h, eqToHom_map, eqToHom_map]
  simp

variable {k : Type u} [Field k] [CharZero k] {Y Y' Y'' Z : Prestack k} {g : Y' ⟶ Y} {c : Y ⟶ Z}
  {c' : Y' ⟶ Z} (h : g ≫ c = c') {K L : StableHomotopy (isStableCategory_qcoh Z)}

/-- The restriction of a section along a map over the same space. -/
def restrictSection (a : unitObject Y ⟶ (hoPull c).obj K) : unitObject Y' ⟶ (hoPull c').obj K :=
  pullSection g a ≫ (hoPullComp h).hom.app K

theorem restrictSection_comp (a : unitObject Y ⟶ (hoPull c).obj K) (f : K ⟶ L) :
    restrictSection h (a ≫ (hoPull c).map f) = restrictSection h a ≫ (hoPull c').map f := by
  rw [restrictSection, pullSection_comp, Category.assoc, restrictSection, Category.assoc]
  exact congrArg (_ ≫ ·) ((hoPullComp h).hom.naturality f)

theorem restrictSection_function_comp (κ : End (unitObject Y))
    (a : unitObject Y ⟶ (hoPull c).obj K) :
    restrictSection h (κ ≫ a) = pullFunction g κ ≫ restrictSection h a := by
  rw [restrictSection, pullSection_comp, pullFunction, restrictSection, pullSection.eq_1 g a]
  simp

theorem restrictSection_pullSection (a : unitObject Z ⟶ K) :
    restrictSection h (pullSection c a) = pullSection c' a := by
  subst h
  have h1 := (hoPullComp (rfl : g ≫ c = g ≫ c)).hom.naturality a
  rw [restrictSection, pullSection, pullSection, pullSection, (hoPull g).map_comp, Category.assoc,
    Category.assoc]
  refine (congrArg (fun x => _ ≫ _ ≫ x) h1).trans ?_
  obtain ⟨e, he⟩ := exists_hoPullComp_app (rfl : g ≫ c = g ≫ c) (unitObject Z)
  rw [he, eqToHom_map]
  simp

/-- Restrictions of sections compose. -/
theorem restrictSection_restrictSection {g' : Y'' ⟶ Y'} {c'' : Y'' ⟶ Z} (h' : g' ≫ c' = c'')
    {f : Y'' ⟶ Y} (hf : g' ≫ g = f) (h'' : f ≫ c = c'') (a : unitObject Y ⟶ (hoPull c).obj K) :
    restrictSection h' (restrictSection h a) = restrictSection h'' a :=
  comp_map_of_eqToHom (hoPullComp h) (hoPullComp h') (hoPullComp hf) (hoPullComp h'')
    (exists_hoPullComp_app h K) (exists_hoPullComp_app h' K) (exists_hoPullComp_app hf)
    (exists_hoPullComp_app h'' K) (hoPull_obj_unitObject g).symm (hoPull_obj_unitObject g').symm
    (hoPull_obj_unitObject f).symm a

theorem restrictSection_add (a b : unitObject Y ⟶ (hoPull c).obj K) :
    restrictSection h (a + b) = restrictSection h a + restrictSection h b := by
  rw [restrictSection, pullSection_add, Preadditive.add_comp, restrictSection, restrictSection]

theorem restrictSection_smul (r : k) (a : unitObject Y ⟶ (hoPull c).obj K) :
    restrictSection h (r • a) = r • restrictSection h a := by
  rw [restrictSection, pullSection_smul, Linear.smul_comp, restrictSection]

theorem restrictSection_sum {ι : Type*} (s : Finset ι) (a : ι → (unitObject Y ⟶ (hoPull c).obj K)) :
    restrictSection h (∑ i ∈ s, a i) = ∑ i ∈ s, restrictSection h (a i) :=
  map_sum (AddMonoidHom.mk' (restrictSection h) (restrictSection_add h)) a s

end SatakeTheory.CoarseFunctor

end
