import Canon.CobordismLurie.ComponentInclusion
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.Supplements.HigherCat.EquivalenceCategory

/-!
# The component of a discrete diagram

A map to a discrete simplicial set extends uniquely along a weak equivalence.  So the diagrams with
a levelwise weak equivalence to a diagram `S` of discrete simplicial sets form a component of the
category of equivalences of diagrams, and `S` is its terminal object if it has no automorphisms.

## Main results

* `Supplements.isPathComponentInclusion_nerveMap_ι`: the nerve of a class of objects closed under
  arrows in both directions is a union of path components.
* `HigherCat.bijective_comp_discrete`: maps to discrete diagrams extend uniquely along levelwise
  weak equivalences.
* `Supplements.EquivalenceCategory.isPathComponentInclusion_discrete`,
  `Supplements.EquivalenceCategory.isWeakEquivalence_discrete`: the component of a discrete
  diagram, and when it is contractible.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite HigherCat CobordismLurie

namespace HigherCat

variable {D : Type*} [Category* D] {F G : D ⥤ SSet.{u}}

/-- Maps to a discrete simplicial set extend uniquely along weak equivalences. -/
theorem bijective_comp_discrete_space {K L : SSet.{u}} {f : K ⟶ L} (hf : IsWeakEquivalence f)
    (S : Type u) : Function.Bijective fun g : L ⟶ discrete.obj S => f ≫ g := by
  have h := hf (discrete.obj S)
  refine ⟨fun g g' e => ?_, fun g => ?_⟩
  · exact eq_of_homotopyClass_mk_eq_discrete (h.1 (congrArg HomotopyClass.mk e))
  · obtain ⟨c, hc⟩ := h.2 (HomotopyClass.mk g)
    obtain ⟨g', rfl⟩ := HomotopyClass.mk_surjective c
    exact ⟨g', eq_of_homotopyClass_mk_eq_discrete hc⟩

/-- Maps to a diagram of discrete simplicial sets extend uniquely along levelwise weak
equivalences. -/
theorem bijective_comp_discrete {f : F ⟶ G} (hf : ∀ d, IsWeakEquivalence (f.app d))
    (S : D ⥤ Type u) : Function.Bijective fun g : G ⟶ S ⋙ discrete => f ≫ g := by
  have h d := bijective_comp_discrete_space (hf d) (S.obj d)
  refine ⟨fun g g' e => ?_, fun g => ?_⟩
  · ext1
    funext d
    exact (h d).1 (congrArg (fun t => t.app d) e)
  · choose g' hg' using fun d => (h d).2 (g.app d)
    refine ⟨{ app := g', naturality := fun d d' u => ?_ }, ?_⟩
    · refine (bijective_comp_discrete_space (hf d) (S.obj d')).1 ?_
      have h₁ : f.app d' ≫ g' d' = g.app d' := hg' d'
      have h₂ : f.app d ≫ g' d = g.app d := hg' d
      change f.app d ≫ G.map u ≫ g' d' = f.app d ≫ g' d ≫ (S ⋙ discrete).map u
      rw [← Category.assoc, ← f.naturality, Category.assoc, h₁, ← Category.assoc, h₂, g.naturality]
    · ext1
      funext d
      exact hg' d

/-- A map from the nerve of a category with a terminal object to a point is a weak equivalence. -/
theorem isWeakEquivalence_of_isTerminal {C : Type u} [Category.{v} C] {T : C} (hT : IsTerminal T)
    {Z : SSet.{max u v}} (hZ : IsTerminal Z) (p : nerve C ⟶ Z) : IsWeakEquivalence p := by
  have e : p ≫ SSet.const (Y := nerve C) (ComposableArrows.mk₀ T) =
      nerveMap ((Functor.const C).obj T) := rfl
  refine isWeakEquivalence_of_homotopyInverse p (SSet.const (Y := nerve C) (.mk₀ T)) ?_
    (congrArg HomotopyClass.mk (hZ.hom_ext _ _))
  rw [e, ← nerveMap_id]
  exact (homotopyClass_nerveMap_eq
    ({ app := fun c => hT.from c, naturality := fun _ _ _ => hT.hom_ext _ _ } :
      𝟭 C ⟶ (Functor.const C).obj T)).symm

end HigherCat

namespace Supplements

/-- The nerve of a class of objects that is closed under arrows in both directions is a union of
path components. -/
theorem isPathComponentInclusion_nerveMap_ι {C : Type u} [Category.{v} C] {P : ObjectProperty C}
    (hP : ∀ {X Y : C}, (X ⟶ Y) → (P X ↔ P Y)) : IsPathComponentInclusion (nerveMap P.ι) := by
  refine ⟨fun l s t h => ?_, fun {m} s v => ?_⟩
  · have ho : ∀ a, s.obj a = t.obj a := fun a => ObjectProperty.FullSubcategory.ext
      (Functor.congr_obj h a)
    refine CategoryTheory.Functor.ext ho fun a b f => ?_
    refine P.ι.map_injective ?_
    refine (Functor.congr_hom h f).trans ?_
    simp only [Functor.map_comp, eqToHom_map]
    rfl
  · rintro ⟨t, ht⟩
    have h0 : P (s.obj (v.toOrderHom 0)) := (Functor.congr_obj ht 0) ▸ (t.obj 0).property
    have h : ∀ a, P (s.obj a) := fun a => by
      rcases le_total a (v.toOrderHom 0) with h | h
      · exact (hP (s.map (homOfLE h))).2 h0
      · exact (hP (s.map (homOfLE h))).1 h0
    exact ⟨P.lift s h, rfl⟩

namespace EquivalenceCategory

variable {D : Type} [SmallCategory D] {P : ObjectProperty (D ⥤ SSet.{0})} {S : D ⥤ Type}

/-- An equivalence to a discrete diagram extends along every equivalence. -/
theorem exists_comp_eq_discrete {hS : P (S ⋙ discrete)} {X Y : EquivalenceCategory P} (f : X ⟶ Y)
    (g : X ⟶ ⟨S ⋙ discrete, hS⟩) : ∃ g' : Y ⟶ ⟨S ⋙ discrete, hS⟩, f ≫ g' = g := by
  obtain ⟨g', h⟩ := (bijective_comp_discrete f.2 S).2 g.1
  have h' d : f.1.app d ≫ g'.app d = g.1.app d := congrArg (fun t => t.app d) h
  exact ⟨⟨g', fun d => (f.2 d).of_comp_left (h' d ▸ g.2 d)⟩, Subtype.ext h⟩

/-- The diagrams with an equivalence to a discrete diagram are a component. -/
theorem isPathComponentInclusion_discrete (hS : P (S ⋙ discrete)) :
    IsPathComponentInclusion (nerveMap (ObjectProperty.ι fun X : EquivalenceCategory P =>
      Nonempty (X ⟶ ⟨S ⋙ discrete, hS⟩))) :=
  isPathComponentInclusion_nerveMap_ι fun f =>
    ⟨fun ⟨g⟩ => ⟨(exists_comp_eq_discrete f g).choose⟩, fun ⟨g⟩ => ⟨f ≫ g⟩⟩

/-- A discrete diagram without automorphisms is the terminal object of its component. -/
theorem eq_of_discrete (hS : P (S ⋙ discrete)) (h : ∀ f : S ⟶ S, IsIso f → f = 𝟙 S)
    {X : EquivalenceCategory P} (g g' : X ⟶ ⟨S ⋙ discrete, hS⟩) : g = g' := by
  obtain ⟨e, rfl⟩ := exists_comp_eq_discrete g g'
  let s : S ⟶ S :=
    { app d := (e.1.app d).app (op ⦋0⦌)
      naturality d d' u := congrArg (fun t => t.app (op ⦋0⦌)) (e.1.naturality u) }
  have hs d : e.1.app d = discrete.map (s.app d) := discrete_source_hom_ext fun _ => rfl
  have : IsIso s := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ s fun d => (isIso_iff_bijective _).2 ?_
    refine (bijective_precomp_discrete_map_iff _).1 fun W _ => ?_
    exact (hs d ▸ e.2 d) W
  have h₁ := h s this
  have h₂ : e = 𝟙 _ := by
    refine Subtype.ext ?_
    ext1
    funext d
    exact (hs d).trans ((congrArg (fun t => discrete.map (t.app d)) h₁).trans (discrete.map_id _))
  rw [h₂, Category.comp_id]

/-- The component of a discrete diagram without automorphisms is contractible. -/
theorem isWeakEquivalence_discrete (hS : P (S ⋙ discrete)) (h : ∀ f : S ⟶ S, IsIso f → f = 𝟙 S)
    {Z : SSet.{1}} (hZ : IsTerminal Z) (p : nerve (ObjectProperty.FullSubcategory
      fun X : EquivalenceCategory P => Nonempty (X ⟶ ⟨S ⋙ discrete, hS⟩)) ⟶ Z) :
    IsWeakEquivalence p :=
  isWeakEquivalence_of_isTerminal (T := ⟨⟨S ⋙ discrete, hS⟩, ⟨𝟙 _⟩⟩)
    (IsTerminal.ofUniqueHom (fun X => ObjectProperty.homMk X.property.some) fun _ _ =>
      ObjectProperty.hom_ext _ (eq_of_discrete hS h _ _)) hZ p

end EquivalenceCategory

end Supplements
