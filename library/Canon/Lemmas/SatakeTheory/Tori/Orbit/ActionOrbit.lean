import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Objects on which an operation has acted

In a family over the nerve of a category an operation acts on objects whose value along a second
operation is the transport of an object over a third.  The objects that arise in this way from
colours acting on a module without labels are compared for a family and its pullbacks.

See more: Lurie, *Higher topos theory*, Section 2.4.2.

## Main definitions and results

* `SatakeTheory.actionOrbit`: the objects on which the operation has acted.
* `SatakeTheory.mem_actionOrbit_of_isPullback`: those of a pullback.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace SatakeTheory

/-- An equivalence lifts along an isomorphism. -/
theorem exists_isEquivalence_comp_eq {A B K : SSet.{u}} {f : A ⟶ B} (hf : IsIso f) {g : K ⟶ B}
    (hg : InfinityCat.IsEquivalence g) : ∃ e, InfinityCat.IsEquivalence e ∧ e ≫ f = g := by
  have := hg.2.1
  have := quasicategory_of_iso (asIso f).symm
  exact ⟨g ≫ inv f, hg.comp (isEquivalence_of_isIso (inv f)), by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- Natural equivalences lift along an isomorphism. -/
theorem areNaturallyEquivalent_of_comp_isIso {A B K : SSet.{u}} {f : A ⟶ B} (hf : IsIso f)
    {g h : K ⟶ A} (e : AreNaturallyEquivalent (g ≫ f) (h ≫ f)) : AreNaturallyEquivalent g h := by
  simpa using e.comp_right (inv f)

/-- Equivalent constant families come from an invertible edge. -/
theorem exists_edge_of_const {A : SSet.{u}} {x y : A _⦋0⦌}
    (h : AreNaturallyEquivalent (SSet.const x : Δ[0] ⟶ A) (SSet.const y)) :
    ∃ e : SSet.Edge x y, IsInvertibleEdge e := by
  obtain ⟨e, he⟩ := h.exists_edge (stdSimplex.obj₀Equiv.symm 0)
  exact ⟨e.ofEq (SSet.const_app_vertex _ _) (SSet.const_app_vertex _ _),
    isInvertibleEdge_of_edge_eq (f := e) rfl he⟩

variable {C D : Type u} [Category.{0} C] [Category.{0} D]

/-- The objects over `o'` that `α` makes from those that `φ` takes to the transports of objects over
`o` along `l`. -/
def actionOrbit {A : SSet.{u}} (p : A ⟶ nerve C) {o o' w : C} (l : o ⟶ o') (φ α : w ⟶ o') :
    Set ((fibre p (nerveEquiv.symm o') : SSet.{u}) _⦋0⦌) :=
  {x | ∃ (m : Δ[0] ⟶ (fibre p (nerveEquiv.symm o) : SSet.{u}))
    (y : Δ[0] ⟶ (fibre p (nerveEquiv.symm o') : SSet.{u}))
    (z : Δ[0] ⟶ (fibre p (nerveEquiv.symm w) : SSet.{u})),
    Carries p l m y ∧ Carries p φ z y ∧ Carries p α z (SSet.const x)}

variable {F : C ⥤ D} {A B : SSet.{u}} {a : A ⟶ B} {p : A ⟶ nerve C} {q : B ⟶ nerve D}
  (sq : IsPullback a p q (nerveMap F)) (hq : IsCoCartesianFibration q)

include sq hq

/-- What is carried in a family is carried in its pullback. -/
theorem Carries.of_isPullback {x y : C} {f : x ⟶ y}
    {θ : (fibre p (nerveEquiv.symm x) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm (F.obj x))}
    (hθ : θ ≫ (fibre q _).ι = (fibre p _).ι ≫ a)
    {η : (fibre p (nerveEquiv.symm y) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm (F.obj y))}
    (hη : η ≫ (fibre q _).ι = (fibre p _).ι ≫ a) (hi : IsIso η) {K : SSet.{u}}
    {v : K ⟶ (fibre p (nerveEquiv.symm x) : SSet.{u})}
    {w : K ⟶ (fibre p (nerveEquiv.symm y) : SSet.{u})}
    (h : Carries q (F.map f) (v ≫ θ) (w ≫ η)) : Carries p f v w := by
  have hp := hq.of_isPullback sq
  have := hp.1
  obtain ⟨w', hw⟩ := exists_carries hp f v
  exact hw.of_target (areNaturallyEquivalent_of_comp_isIso hi ((hw.comp_nerveMap sq.w
    (fun _ => hq.isCoCartesianEdge_app_of_isPullback sq) hθ hη).unique hq h))

/-- **Objects of a pullback on which an operation has acted** are those for which this holds in the
family. -/
theorem mem_actionOrbit_of_isPullback {o o' w : C} {l : o ⟶ o'} {φ α : w ⟶ o'}
    {η : (fibre p (nerveEquiv.symm o') : SSet.{u}) ⟶ fibre q (nerveEquiv.symm (F.obj o'))}
    (hη : η ≫ (fibre q _).ι = (fibre p _).ι ≫ a) (hi : IsIso η) {x}
    (hx : η.app _ x ∈ actionOrbit q (F.map l) (F.map φ) (F.map α)) : x ∈ actionOrbit p l φ α := by
  have hs (X : C) : ∃ e : (fibre p (nerveEquiv.symm X) : SSet.{u}) ≅
      fibre q (nerveEquiv.symm (F.obj X)), e.hom ≫ (fibre q _).ι = (fibre p _).ι ≫ a :=
    exists_fibre_iso_of_isPullback sq (ComposableArrows.ext₀ rfl)
  obtain ⟨θ, hθ⟩ := hs o
  obtain ⟨ζ, hζ⟩ := hs w
  obtain ⟨m, y, z, hm, hz, hx⟩ := hx
  have hm' : (m ≫ θ.inv) ≫ θ.hom = m := by rw [Category.assoc, θ.inv_hom_id, Category.comp_id]
  have hz' : (z ≫ ζ.inv) ≫ ζ.hom = z := by rw [Category.assoc, ζ.inv_hom_id, Category.comp_id]
  have hy' : (y ≫ inv η) ≫ η = y := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨m ≫ θ.inv, y ≫ inv η, z ≫ ζ.inv, .of_isPullback sq hq hθ hη hi ?_,
    .of_isPullback sq hq hζ hη hi ?_, .of_isPullback sq hq hζ hη hi ?_⟩
  · rwa [hm', hy']
  · rwa [hz', hy']
  · rwa [hz', const_comp]

end SatakeTheory
