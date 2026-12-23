import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionAdjuncts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SectionValues

/-!
# Families of sections over the fibre category of an object

Let `π : D ⥤ O` be a fibred category and `p` a family over `N(D)`.  A family of sections of `p`
over the fibre category of an object `o` of `O` is a map to the fibre over `o` of the family of
sections of `p` along `π`.

## Main definitions and results

* `SatakeTheory.SectionFamily.overFiber`: the map.
* `SatakeTheory.SectionFamily.overFiber_map`: its composites with maps over the base.
* `SatakeTheory.SectionFamily.overFiber_value`: its values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Functor
  InfinityCat

noncomputable section

namespace SatakeTheory.SectionFamily

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {E E' K K' : SSet.{u}} {p : E ⟶ nerve D}
  {p' : E' ⟶ nerve D} {π : D ⥤ O} {o : O}

/-- An object of the fibre category as a vertex of the fibre. -/
def fiberVertex (d : π.Fiber o) : (fibre (nerveMap π) (nerveEquiv.symm o) : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm (Fiber.fiberInclusion.obj d), (vertex_mem_fibre_iff _ _ _).2
    (ComposableArrows.ext₀ d.2)⟩

/-- Every vertex of the fibre is one of these. -/
theorem exists_fiberVertex_eq (x : (fibre (nerveMap π) (nerveEquiv.symm o) : SSet.{u}) _⦋0⦌) :
    ∃ d : π.Fiber o, fiberVertex d = x := by
  obtain ⟨d, hd⟩ := nerveEquiv.symm.surjective x.1
  have h : π.obj d = o := congrArg (fun z => nerveEquiv z)
    ((congrArg ((nerveMap π).app _) hd).trans ((vertex_mem_fibre_iff _ _ _).1 x.2))
  exact ⟨⟨d, h⟩, Subtype.ext hd⟩

section Map

variable (H : nerve (π.Fiber o) ⊗ K ⟶ E) (hH : H ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion)

/-- **A family of sections over the fibre category** as a map to the sections over the object. -/
def overFiber : K ⟶ fibre (proj (nerveMap π) p) (nerveEquiv.symm o) :=
  Subcomplex.lift (ofFiber H hH) (range_le_fibre _ _ _ rfl)

/-- Its values. -/
theorem eval_overFiber {n : SimplexCategoryᵒᵖ} (z : K.obj n) (y : (nerve D).obj n) (h) :
    eval ((overFiber H hH).app n z).1 y h = (ofFiberPairs H).app n ⟨(z, y), h.symm⟩ :=
  eval_lift (ofFiberPairs H) (ofFiberPairs_comp H hH) z y h h.symm

/-- It is natural in the family. -/
theorem comp_overFiber (a : K' ⟶ K) {H' : nerve (π.Fiber o) ⊗ K' ⟶ E} (h : _ ◁ a ≫ H = H')
    (hH' : H' ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion) :
    a ≫ overFiber H hH = overFiber H' hH' := by
  subst h
  have hc {K : SSet.{u}} (b : K ⟶ fibre (proj (nerveMap π) p) (nerveEquiv.symm o)) :
      (b ≫ (fibre _ _).ι) ≫ proj _ p = SSet.const (nerveEquiv.symm o) :=
    (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (fibre_ι_comp _ _)).trans (comp_const b _))
  refine (cancel_mono (fibre _ _).ι).1 (hom_ext ((hc _).trans (hc _).symm) fun z y h₁ h₂ => ?_)
  exact (eval_overFiber H hH (a.app _ z) y h₁).trans (eval_overFiber _ hH' z y h₂).symm

/-- **Composition with a map over the base.** -/
theorem overFiber_map {f : E ⟶ E'} (hf : f ≫ p' = p) {H' : nerve (π.Fiber o) ⊗ K ⟶ E'}
    (h : H ≫ f = H') (hH' : H' ≫ p' = fst _ _ ≫ nerveMap Fiber.fiberInclusion) :
    overFiber H hH ≫ fibreMap (map f hf) (map_proj f hf) _ = overFiber H' hH' := by
  subst h
  refine (cancel_mono (fibre _ _).ι).1 (hom_ext rfl fun z y h₁ h₂ => ?_)
  exact (eval_map_app f hf ((overFiber H hH).app _ z).1 y h₁ h₁).trans
    ((congrArg (f.app _) (eval_overFiber H hH z y h₁)).trans
      (eval_overFiber _ hH' z y h₂).symm)

/-- **The value at an object** of the fibre category. -/
theorem overFiber_value (d : π.Fiber o) :
    overFiber H hH ≫ fibreValue (fiberVertex d) ≫ (fibre p _).ι =
      CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm d)) (𝟙 K) ≫ H := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact eval_ofFiber H hH z ((SSet.const (nerveEquiv.symm d)).app n z)
    (app_fibre_eq ((overFiber H hH).app n z) ((SSet.const (fiberVertex d)).app n z))

end Map

end SatakeTheory.SectionFamily
