import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.CouniversalValues

/-!
# Arrows of sections that are universal on their values

Let `F` be left adjoint to `G` over `N(D)`.  An arrow `F V ⟶ W` of sections is couniversal if its
values are.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.5.

## Main results

* `CategoryTheory.Adjunction.isIso_map_iff_bijective`: arrows that a right adjoint inverts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

/-- **A right adjoint inverts the arrows** that are seen as isomorphisms by the values of the left
adjoint. -/
theorem CategoryTheory.Adjunction.isIso_map_iff_bijective {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {W W' : D} (u : W ⟶ W') :
    IsIso (R.map u) ↔ ∀ z, Function.Bijective fun k : L.obj z ⟶ W => k ≫ u := by
  have h (z : C) : (fun k : z ⟶ R.obj W => k ≫ R.map u) =
      adj.homEquiv z W' ∘ (fun k : L.obj z ⟶ W => k ≫ u) ∘ (adj.homEquiv z W).symm :=
    funext fun k => by simp [adj.homEquiv_naturality_right]
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun z => ?_
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

namespace SatakeTheory.SectionFamily

open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} [π.IsFibered]
  {M N : SSet.QCat.{u}} {m : M.obj ⟶ nerve D} {n : N.obj ⟶ nerve D} {F : M ⟶ N} {G : N ⟶ M}
  {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver m n) {s : (nerve O) _⦋0⦌}

end SatakeTheory.SectionFamily
