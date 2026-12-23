/-
The arrows out of one point.
-/
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.FurtherNotions.SetEndomorphisms.UnderSlice
import Canon.Models.FurtherNotions.SetEndomorphisms.MonoidAction

/-!
# The arrows out of one point

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.arrowsIso`: the arrows out of one point, as the nerve of a category.
* `FurtherNotions.SetEndomorphisms.isPointed_arrows`: they are determined by inert arrows.
* `FurtherNotions.SetEndomorphisms.chosen`: the point to which an arrow goes.
-/

open CategoryTheory CategoryTheory.Prod SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

/-- The pointed set with one point besides the base point. -/
abbrev one : FinPtd.{1} := FinPtd.of 1

/-- The arrows out of one point. -/
def arrowsIso : nerve (Under one) ≅ altSlice (SSet.const (nerveEquiv.symm one) :
    (Δ[0] : SSet.{1}) ⟶ nerve FinPtd.{1}) :=
  have := isIso_underToSlice one
  asIso (underToSlice one)

/-- The isomorphism keeps the targets of the arrows. -/
theorem arrowsIso_forget : arrowsIso.hom ≫ altSlice.forget _ ≫ 𝟙 NFin.{1} =
    nerveMap (Under.forget one) :=
  (congrArg (arrowsIso.hom ≫ ·) (Category.comp_id (altSlice.forget _))).trans
    (underToSlice_comp_forget one)

/-- The inert arrows. -/
abbrev inertArrows : Set ((nerve (Under one)) _⦋1⦌) :=
  {l | IsInertEdgeOver (𝟙 NFin.{1})
    ((altSlice.forget _).app (op ⦋1⦌) (arrowsIso.hom.app (op ⦋1⦌) l))}

/-- A morphism under one point is inert when its pointed map is. -/
theorem mk₁_mem_inertArrows {k l : Under one} (f : k ⟶ l) :
    ComposableArrows.mk₁ f ∈ inertArrows ↔ FinPtd.IsInert f.right := by
  have h : (altSlice.forget _).app (op ⦋1⦌) (arrowsIso.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ f.right :=
    (congrArg (fun φ : nerve (Under one) ⟶ nerve FinPtd.{1} =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (underToSlice_comp_forget one)).trans
        (nerveMap_app_mk₁ (F := Under.forget one) f)
  exact (congrArg (fun e : (nerve FinPtd.{1}) _⦋1⦌ => IsInertEdgeOver (𝟙 NFin.{1}) e)
    h).to_iff.trans ⟨fun h => h.1, fun h => ⟨h, isCoCartesianEdge_id _⟩⟩

/-- The arrows out of one point are determined by inert arrows. -/
theorem isPointed_arrows : IsPointed (Under.forget one) inertArrows (Under.mk (𝟙 one)) where
  card := rfl
  exists_keep k b := by
    let ρ : k.right ⟶ one := keepIndex b
    refine ⟨Under.mk (k.hom ≫ ρ), Under.homMk ρ rfl, (mk₁_mem_inertArrows _).2 fun j => ⟨b, ?_,
      fun i hi => (keepIndex_ne_none_iff b i).1 (hi.trans_ne (Option.some_ne_none j))⟩, rfl,
        keepIndex_ne_none_iff b⟩
    exact (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  isIso {k} f hk := fun ⟨b, hb⟩ => by
    have := Fin.subsingleton_iff_le_one.2 hk.le
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hb
    let g : k.right ⟶ one := fun _ => some (0 : Fin 1)
    have h₁ : f.right ≫ g = 𝟙 _ := funext fun (i : Fin 1) => by
      obtain rfl : i = b := Subsingleton.elim (α := Fin 1) _ _
      exact (congrArg (fun o => Option.bind o g) hj).trans
        (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    have h₂ : g ≫ f.right = 𝟙 _ := funext fun i => by
      have h : f.right (0 : Fin 1) = some j :=
        (congrArg f.right (Subsingleton.elim (α := Fin 1) _ _)).trans hj
      exact h.trans (congrArg some (Subsingleton.elim _ _))
    have : IsIso ((Under.forget one).map f) := ⟨g, h₁, h₂⟩
    exact isIso_of_reflects_iso f (Under.forget one)
  id_mem k := (mk₁_mem_inertArrows (𝟙 k)).2 fun j =>
    ⟨j, rfl, fun _ h => Option.some.inj h⟩

/-- The point to which an arrow out of one point goes. -/
def chosen (k : Under one) : Set (Fin ((Under.forget one).obj k).card) :=
  {b | ∃ a, k.hom a = some b}

/-- Morphisms keep the point. -/
theorem chosen_map {k l : Under one} (f : k ⟶ l) (b b') (h : (Under.forget one).map f b = some b')
    (hb : b ∈ chosen k) : b' ∈ chosen l := by
  obtain ⟨a, ha⟩ := hb
  exact ⟨a, (congrFun (Under.w f) a).symm.trans
    ((congrArg (fun o => Option.bind o f.right) ha).trans h)⟩

/-- The point comes from the point. -/
theorem exists_chosen {k l : Under one} (f : k ⟶ l) (b') (hb' : b' ∈ chosen l) :
    ∃ b ∈ chosen k, (Under.forget one).map f b = some b' := by
  obtain ⟨a, ha⟩ := hb'
  obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 ((congrFun (Under.w f) a).trans ha)
  exact ⟨b, ⟨a, hb⟩, hb'⟩

/-- There is at most one such point. -/
theorem subsingleton_chosen (k : Under one) : (chosen k).Subsingleton := fun b hb b' hb' => by
  obtain ⟨a, ha⟩ := hb
  obtain ⟨a', ha'⟩ := hb'
  obtain rfl : a = a' := Subsingleton.elim (α := Fin 1) _ _
  exact Option.some.inj (ha.symm.trans ha')

end FurtherNotions.SetEndomorphisms

end
