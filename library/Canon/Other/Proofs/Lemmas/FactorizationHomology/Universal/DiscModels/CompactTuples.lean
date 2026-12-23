import Canon.Other.Proofs.FactorizationHomology.Balanced
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Functors of several variables on a finitely accessible category

A functor of several variables which preserves colimits in each of them is determined by the tuples
of finitely presentable objects: maps out of its values agree if they do on these, and a family of
maps on these which is natural extends to all tuples.

## Main definitions

* `Canon.DiscTuple.IsMulticocontinuous`: colimits are preserved in each variable.

## Main results

* `Canon.DiscTuple.IsMulticocontinuous.hom_ext`: maps out of a value are tested on compact tuples;
* `Canon.DiscTuple.IsMulticocontinuous.existsUnique_extension`: natural families on compact tuples
  extend.
-/

open CategoryTheory Limits

noncomputable section

namespace Canon.DiscTuple

universe v u vE uE

variable {A : Type u} [Category.{v} A] {E : Type uE} [Category.{vE} E] {r : ℕ}

/-- A functor of `r` variables preserves colimits in each of them. -/
def IsMulticocontinuous (Φ : (Fin r → A) ⥤ E) : Prop :=
  ∀ (X : Fin r → A) (i : Fin r), PreservesColimitsOfSize.{v, v} (DiscTuple.update X i ⋙ Φ)

/-- All entries are finitely presentable. -/
def IsCompact (X : Fin r → A) : Prop :=
  ∀ i, IsFinitelyPresentable.{v} (X i)

open scoped Classical in
/-- A map into one entry, as a map of tuples from the tuple with that entry replaced. -/
def updateHom (X : Fin r → A) (i : Fin r) {a : A} (f : a ⟶ X i) : (update X i).obj a ⟶ X :=
  fun j => if h : j = i then eqToHom (by subst h; simp [update]) ≫ f ≫ eqToHom (by rw [h])
    else eqToHom (by simp [update, h])

theorem map_updateHom (X : Fin r → A) (i : Fin r) {a b : A} (g : a ⟶ b) (f : b ⟶ X i) :
    (update X i).map g ≫ updateHom X i f = updateHom X i (g ≫ f) := by
  funext j
  show (update X i).map g j ≫ updateHom X i f j = _
  rcases eq_or_ne j i with rfl | h
  · simp only [updateHom, update, dite_true, Category.assoc]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · simp only [updateHom, update, h, dite_false]
    exact eqToHom_trans _ _

/-- An entry replaced by itself. -/
def updateSelf (X : Fin r → A) (i : Fin r) : (update X i).obj (X i) ≅ X :=
  Pi.isoMk fun j => eqToIso (by rcases eq_or_ne j i with rfl | h <;> simp [update, *])

theorem updateHom_id (X : Fin r → A) (i : Fin r) :
    updateHom X i (𝟙 (X i)) = (updateSelf X i).hom := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [updateHom, updateSelf]
  · simp [updateHom, updateSelf, h]

open scoped Classical in
/-- Any map of tuples factors through the replacement of one entry by the source. -/
theorem exists_updateHom_factor {X Y : Fin r → A} (g : Y ⟶ X) (i : Fin r) {a : A} (f : a ⟶ X i)
    (h : Y i ⟶ a) (w : h ≫ f = g i) :
    ∃ g' : Y ⟶ (update X i).obj a, g' ≫ updateHom X i f = g := by
  refine ⟨fun j => if hj : j = i then eqToHom (by rw [hj]) ≫ h ≫
      eqToHom (by subst hj; simp [update])
    else g j ≫ eqToHom (by simp [update, hj]), ?_⟩
  funext j
  show _ ≫ updateHom X i f j = g j
  rcases eq_or_ne j i with rfl | hj
  · simp [updateHom, w]
  · simp [updateHom, hj]

variable [IsFinitelyAccessibleCategory.{v} A]

omit [Category.{vE} E] in
theorem exists_presentation (a : A) : ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J),
    Nonempty ((ObjectProperty.isFinitelyPresentable.{v} A).ColimitOfShape J a) := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator A Cardinal.aleph0.{v}
  obtain ⟨J, hJ, hf, ⟨p⟩⟩ := hP.exists_colimitsOfShape a
  exact ⟨J, hJ, isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{v},
    ⟨p.ofLE hP.le_isCardinalPresentable⟩⟩

namespace IsMulticocontinuous

variable {Φ : (Fin r → A) ⥤ E} (hΦ : IsMulticocontinuous Φ)
include hΦ

omit [IsFinitelyAccessibleCategory.{v} A] in
/-- The values at a presentation of one entry form a colimit. -/
theorem hom_ext_updateHom {X : Fin r → A} {i : Fin r} {J : Type v} [SmallCategory J]
    (p : ColimitPresentation J (X i)) {Z : E} {u u' : Φ.obj X ⟶ Z}
    (h : ∀ j, Φ.map (updateHom X i (p.ι.app j)) ≫ u = Φ.map (updateHom X i (p.ι.app j)) ≫ u') :
    u = u' := by
  have := hΦ X i
  rw [← cancel_epi (Φ.map (updateSelf X i).hom)]
  refine (isColimitOfPreserves (update X i ⋙ Φ) p.isColimit).hom_ext fun j => ?_
  show Φ.map ((update X i).map (p.ι.app j)) ≫ _ = Φ.map ((update X i).map (p.ι.app j)) ≫ _
  rw [← updateHom_id, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, map_updateHom]
  exact (congrArg (fun f => Φ.map (updateHom X i f) ≫ u) (Category.comp_id (p.ι.app j))).trans
    ((h j).trans
      (congrArg (fun f => Φ.map (updateHom X i f) ≫ u') (Category.comp_id (p.ι.app j))).symm)

/-- Maps out of a value agree if they agree on tuples of finitely presentable objects. -/
theorem hom_ext {X : Fin r → A} {Z : E} {u u' : Φ.obj X ⟶ Z}
    (h : ∀ Y (g : Y ⟶ X), IsCompact Y → Φ.map g ≫ u = Φ.map g ≫ u') : u = u' := by
  classical
  suffices H : ∀ s : Finset (Fin r), ∀ X : Fin r → A, (∀ i ∉ s, IsFinitelyPresentable.{v} (X i)) →
      ∀ u u' : Φ.obj X ⟶ Z,
        (∀ Y (g : Y ⟶ X), IsCompact Y → Φ.map g ≫ u = Φ.map g ≫ u') → u = u' from
    H Finset.univ X (by simp) u u' h
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun X hX u u' h => by simpa using h X (𝟙 X) fun i => hX i (by simp)
  | insert i s hi ih =>
    intro X hX u u' h
    obtain ⟨J, _, _, ⟨p⟩⟩ := exists_presentation (X i)
    refine hΦ.hom_ext_updateHom p.toColimitPresentation fun j => ?_
    refine ih _ (fun l hl => ?_) _ _ fun Y g hY => by
      simpa using h Y (g ≫ updateHom X i (p.ι.app j)) hY
    rcases eq_or_ne l i with rfl | hl'
    · simpa [update, ObjectProperty.isFinitelyPresentable] using p.prop_diag_obj j
    · simpa [update, hl'] using hX l (by simp [hl', hl])

variable {Ψ : (Fin r → A) ⥤ E}

/-- A natural family of maps on tuples of finitely presentable objects extends uniquely. -/
theorem existsUnique_extension (η : ∀ Y, IsCompact Y → (Φ.obj Y ⟶ Ψ.obj Y))
    (hη : ∀ {Y Y'} (hY : IsCompact Y) (hY' : IsCompact Y') (g : Y ⟶ Y'),
      Φ.map g ≫ η Y' hY' = η Y hY ≫ Ψ.map g) :
    ∃! θ : Φ ⟶ Ψ, ∀ Y hY, θ.app Y = η Y hY := by
  classical
  have key : ∀ s : Finset (Fin r), ∀ X : Fin r → A, (∀ i ∉ s, IsFinitelyPresentable.{v} (X i)) →
      ∃ θ : Φ.obj X ⟶ Ψ.obj X, ∀ Y (g : Y ⟶ X) (hY : IsCompact Y),
        Φ.map g ≫ θ = η Y hY ≫ Ψ.map g := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun X hX => ⟨η X fun i => hX i (by simp), fun Y g hY => hη hY _ g⟩
    | insert i s hi ih =>
      intro X hX
      obtain ⟨J, _, _, ⟨p⟩⟩ := exists_presentation (X i)
      have := hΦ X i
      have hs : ∀ j, ∀ l ∉ s, IsFinitelyPresentable.{v} ((update X i).obj (p.diag.obj j) l) :=
        fun j l hl => by
          rcases eq_or_ne l i with rfl | hl'
          · simpa [update, ObjectProperty.isFinitelyPresentable] using p.prop_diag_obj j
          · simpa [update, hl'] using hX l (by simp [hl', hl])
      choose θ hθ using fun j => ih _ (hs j)
      let c : Cocone (p.diag ⋙ update X i ⋙ Φ) :=
        { pt := Ψ.obj X
          ι := { app := fun j => θ j ≫ Ψ.map (updateHom X i (p.ι.app j))
                 naturality := fun j j' f => by
                   refine hΦ.hom_ext fun Y g hY => ?_
                   dsimp
                   rw [Category.comp_id, ← Φ.map_comp_assoc, reassoc_of% (hθ j' Y _ hY),
                     reassoc_of% (hθ j Y g hY), ← Ψ.map_comp, ← Ψ.map_comp, Category.assoc,
                     map_updateHom, p.w] } }
      let θX : Φ.obj X ⟶ Ψ.obj X := Φ.map (updateSelf X i).inv ≫
        (isColimitOfPreserves (update X i ⋙ Φ) p.isColimit).desc c
      refine ⟨θX, fun Y g hY => ?_⟩
      have := hY i
      obtain ⟨j, h, hh⟩ := IsFinitelyPresentable.exists_hom_of_isColimit p.isColimit (g i)
      obtain ⟨g', hg'⟩ := exists_updateHom_factor g i (p.ι.app j) h hh
      have hj : Φ.map (updateHom X i (p.ι.app j)) ≫ θX =
          θ j ≫ Ψ.map (updateHom X i (p.ι.app j)) := by
        refine Eq.trans ?_ ((isColimitOfPreserves (update X i ⋙ Φ) p.isColimit).fac c j)
        rw [← Category.comp_id (p.ι.app j), ← map_updateHom]
        erw [updateHom_id]
        simp [θX]
      rw [← hg', Φ.map_comp, Category.assoc, hj, reassoc_of% (hθ j Y g' hY), ← Ψ.map_comp]
  choose θ hθ using fun X : Fin r → A => key Finset.univ X (by simp)
  have h0 : ∀ Y hY, θ Y = η Y hY := fun Y hY => by simpa using hθ Y Y (𝟙 Y) hY
  refine ⟨{ app := θ, naturality := fun X X' f => hΦ.hom_ext fun Y g hY => ?_ }, h0,
    fun θ' h' => NatTrans.ext (funext fun X => hΦ.hom_ext fun Y g hY => ?_)⟩
  · rw [← Φ.map_comp_assoc, hθ X' Y _ hY, reassoc_of% (hθ X Y g hY), Ψ.map_comp]
  · rw [θ'.naturality, h' Y hY]
    exact (hθ X Y g hY).symm

end IsMulticocontinuous

end Canon.DiscTuple

end
