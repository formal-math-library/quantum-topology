import Canon.Lemmas.MainEquivalence.StepActions.ReadActions

/-!
# Values of operations

An operation whose positions are those of two further operations is a map from the tensor product
of their targets.

## Main definitions and results

* `SatakeTheory.MainEquivalence.OpTo.IsValue`: the operation that a map from a tensor product gives.
* `SatakeTheory.MainEquivalence.OpTo.existsUnique_isValue`: the maps from the tensor product.
* `SatakeTheory.MainEquivalence.OpTo.IsValue.trans`: two operations in turn.
-/

universe w u u' v v'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators
open Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence.OpTo

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {E : Type u'} [Category.{v'} E]
  {P : E ⥤ FinPtd.{w}} {hP : IsOperatorCategory P} {G : A ⥤ Colours hP} [G.Monoidal] {a b : E}
  {x x' y y' z z' : A}

/-- The map `s` takes the tensor product of the operations `f` and `g` to `h`. -/
def IsValue (f : OpTo G a x) (g : OpTo G a y) (h : OpTo G a z) (s : x ⊗ y ⟶ z) : Prop :=
  ∃ H : Disjoint f.positions g.positions, (f.tensor g H).map s = h

variable {f : OpTo G a x} {g : OpTo G a y} {h : OpTo G a z} {s : x ⊗ y ⟶ z}

omit [MonoidalCategory A] [G.Monoidal] in
/-- Operations with the positions of a universal one are maps from its target. -/
theorem existsUnique_map [G.Full] [G.Faithful] (hf : IsUniversalArrow P f)
    (hh : h.positions = f.positions) : ∃! s, f.map s = h := by
  have key : f.map (G.preimage (desc hf h hh.symm)) = h :=
    (congrArg (fun u : G.obj x ⟶ G.obj z => f ≫ u.1)
      (G.map_preimage (desc hf h hh.symm))).trans fac_desc
  exact ⟨_, key, fun s hs => hom_ext hf (hs.trans key.symm)⟩

/-- **Operations with the positions of two further operations** are maps from the tensor product. -/
theorem existsUnique_isValue [G.Full] [G.Faithful] (H : Disjoint f.positions g.positions)
    (hf : IsUniversalArrow P f) (hg : IsUniversalArrow P g)
    (hh : h.positions = union f.positions g.positions) : ∃! s, IsValue f g h s := by
  obtain ⟨s, hs, hu⟩ := existsUnique_map (isUniversalArrow_tensor H hf hg)
    (hh.trans (positions_tensor H).symm)
  exact ⟨s, ⟨H, hs⟩, fun t ⟨_, ht⟩ => hu t ht⟩

namespace IsValue

theorem disjoint (hs : IsValue f g h s) : Disjoint f.positions g.positions :=
  hs.1

theorem positions (hs : IsValue f g h s) : h.positions = union f.positions g.positions := by
  obtain ⟨H, rfl⟩ := hs
  rw [positions_map, positions_tensor]

/-- The map is determined by the operations. -/
theorem eq [G.Faithful] (hs : IsValue f g h s) {s' : x ⊗ y ⟶ z} (hs' : IsValue f g h s')
    (hf : IsUniversalArrow P f) (hg : IsUniversalArrow P g) : s = s' :=
  hom_ext (isUniversalArrow_tensor hs.1 hf hg) (hs.2.trans hs'.2.symm)

/-- It is an isomorphism if all operations are universal. -/
theorem isIso [G.Full] [G.Faithful] (hs : IsValue f g h s) (hf : IsUniversalArrow P f)
    (hg : IsUniversalArrow P g) (hh : IsUniversalArrow P h) : IsIso s := by
  have hu := isUniversalArrow_tensor hs.1 hf hg
  obtain ⟨i, hi⟩ := exists_iso hu hh ((positions_tensor hs.1).trans hs.positions.symm)
  rw [hom_ext hu (hs.2.trans hi.symm)]
  infer_instance

/-- The value followed by a map. -/
theorem comp_map (hs : IsValue f g h s) (t : z ⟶ z') : IsValue f g (h.map t) (s ≫ t) :=
  ⟨hs.1, (map_comp _ _ _).trans (congrArg (map · t) hs.2)⟩

/-- Maps of both operations. -/
theorem map {t : x' ⟶ x} {t' : y' ⟶ y} {f : OpTo G a x'} {g : OpTo G a y'}
    (hs : IsValue (f.map t) (g.map t') h s) : IsValue f g h ((t ⊗ₘ t') ≫ s) := by
  obtain ⟨H, rfl⟩ := hs
  have H' : Disjoint f.positions g.positions := by simpa using H
  exact ⟨H', (map_comp _ _ _).trans (congrArg (OpTo.map · s) (tensor_map H' t t'))⟩

/-- The value after a morphism. -/
theorem comp (hs : IsValue f g h s) (p : b ⟶ a) : IsValue (f.comp p) (g.comp p) (h.comp p) s := by
  obtain ⟨H, rfl⟩ := hs
  refine ⟨disjoint_comp p H, ?_⟩
  rw [← comp_tensor, OpTo.comp_map]

/-- A square of operations is a square of values. -/
theorem square [G.Faithful] {f' : OpTo G b x'} {g' : OpTo G b y'} {h' : OpTo G b z'}
    {s' : x' ⊗ y' ⟶ z'} (hs : IsValue f g h s) (hs' : IsValue f' g' h' s')
    (hf : IsUniversalArrow P f) (hg : IsUniversalArrow P g) (p : a ⟶ b) {α : x ⟶ x'} {β : y ⟶ y'}
    {γ : z ⟶ z'} (hα : f'.comp p = f.map α) (hβ : g'.comp p = g.map β)
    (hγ : h'.comp p = h.map γ) : s ≫ γ = (α ⊗ₘ β) ≫ s' := by
  have h₁ := hs'.comp p
  rw [hα, hβ, hγ] at h₁
  exact (hs.comp_map γ).eq h₁.map hf hg

/-- **Two operations in turn** are one operation. -/
theorem trans {x₀ z₀ : A} {f₀ : OpTo G a x₀} {h₀ : OpTo G a z₀} {s₀ : x₀ ⊗ z ⟶ z₀}
    (hs : IsValue f g h s) (hs₀ : IsValue f₀ h h₀ s₀) (H : Disjoint f₀.positions f.positions) :
    IsValue (f₀.tensor f H) g h₀ ((α_ x₀ x y).hom ≫ x₀ ◁ s ≫ s₀) := by
  obtain ⟨H₁, rfl⟩ := hs
  obtain ⟨H₂, rfl⟩ := hs₀
  have H₃ : Disjoint f₀.positions g.positions := by
    rw [positions_map, positions_tensor] at H₂
    exact (disjoint_union_right.1 H₂).2
  have H₄ := disjoint_tensor_left H H₃ H₁
  refine ⟨H₄, ?_⟩
  rw [← Category.assoc, map_comp, tensor_map_left H H₄ H₁ s H₂]

section Push

variable {A' : Type*} [Category* A'] [MonoidalCategory A'] {E' : Type*} [Category* E']
  {P' : E' ⥤ FinPtd.{w}} {hP' : IsOperatorCategory P'} (Q : OperatorMap P P')
  {G' : A' ⥤ Colours hP'} [G'.Monoidal] {F : A ⥤ A'} [F.Monoidal]
  (e : G ⋙ colourFunctor hP hP' Q ⟶ F ⋙ G') [NatTrans.IsMonoidal e]

/-- Maps of categories of operators keep values. -/
theorem push (hs : IsValue f g h s) :
    IsValue (f.push Q e) (g.push Q e) (h.push Q e) (μ F x y ≫ F.map s) := by
  obtain ⟨H, rfl⟩ := hs
  refine ⟨disjoint_push Q e H, ?_⟩
  rw [push_map, push_tensor, map_comp]

end Push

end IsValue

end SatakeTheory.MainEquivalence.OpTo

end
