import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DiagramBridge
import Canon.TemperleyLieb.Category
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The two Temperley–Lieb categories are isomorphic

`TemperleyLiebB.TLCat k δ` has the combinations of diagrams as morphisms, `Canon.TLCat δ` those of
planar matchings. A diagram is a planar matching, with the same stacking and the same number of
closed loops, so the categories are isomorphic over the natural numbers.

## Main definitions

* `SharedLemmasB.tlFunctor`: the linear functor that reads diagrams as planar matchings, bijective on
  objects and on morphisms.
-/

open CategoryTheory TemperleyLiebB

universe u

noncomputable section

namespace SharedLemmasB

variable (k : Type u) [CommRing k] (δ : k)

/-- Combinations of diagrams, read as combinations of planar matchings. -/
def toMatchings (m n : ℕ) :
    (Diagram m n →₀ k) ≃ₗ[k] (Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ n) :=
  Finsupp.domLCongr Diagram.toMatching

variable {k δ}

/-- A diagram is read as a planar matching. -/
theorem toMatchings_single {m n : ℕ} (D : Diagram m n) (r : k) :
    toMatchings k δ m n (Finsupp.single D r) = Finsupp.single (Diagram.toMatching D) r :=
  Finsupp.domLCongr_single ..

/-- The reading respects stacking with the loop value `δ`. -/
theorem toMatchings_compose {l m n : ℕ} (f : Diagram l m →₀ k) (g : Diagram m n →₀ k) :
    toMatchings k δ l n (compose δ f g) = toMatchings k δ l m f ≫ toMatchings k δ m n g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' =>
    rw [map_add, LinearMap.add_apply, map_add, hf, hf', map_add, Preadditive.add_comp]
  | single D r =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => rw [map_add, map_add, hg, hg', map_add, Preadditive.comp_add]
    | single E s =>
      rw [compose_single_single, toMatchings_single, toMatchings_single, toMatchings_single,
        Diagram.toMatching_comp, ← Diagram.loopCount_toMatching]
      exact (Canon.TLCat.single_comp_single _ _ r s).symm

variable (k δ)

/-- The functor from the category of diagrams to that of planar matchings. -/
def tlFunctor : TLCat k δ ⥤ Canon.TLCat δ where
  obj n := Canon.TLCat.of δ n
  map {m n} := toMatchings k δ m n
  map_id n := (toMatchings_single (Diagram.id n) 1).trans
    (congrArg (Finsupp.single · 1) Diagram.toMatching_id)
  map_comp f g := toMatchings_compose f g

/-- The functor is bijective on objects. -/
theorem tlFunctor_obj_bijective : Function.Bijective (tlFunctor k δ).obj :=
  ⟨fun _ _ h => congrArg Canon.TLCat.n h, fun X => ⟨X.n, Canon.TLCat.ext rfl⟩⟩

/-- The functor is bijective on morphisms. -/
theorem tlFunctor_map_bijective (m n : TLCat k δ) :
    Function.Bijective ((tlFunctor k δ).map : (m ⟶ n) → _) :=
  (toMatchings k δ m n).bijective

instance : (tlFunctor k δ).Additive where
  map_add {m n _ _} := map_add (toMatchings k δ m n) _ _

instance : (tlFunctor k δ).Linear k where
  map_smul {m n} f r := map_smul (toMatchings k δ m n) r f

end SharedLemmasB
