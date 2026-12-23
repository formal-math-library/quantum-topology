import Canon.Lemmas.MainEquivalence.LinearFunctions.Coordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.LinearFunctors

/-!
# Changes of coordinates

Equivalences have coordinates with no members, coordinates may be given other names, and coordinates
stay coordinates after base change.

## Main results

* `MainEquivalence.hasCoordinates_of_isEquivalence`
* `MainEquivalence.HasCoordinates.reindex`
* `MainEquivalence.HasCoordinates.square`
-/

open CategoryTheory MonoidalCategory Limits SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {J : Type w} {J' : Type w'}
  {x : J → End (𝟙_ D)}

omit [MonoidalCategory C] in
/-- Coproducts of isomorphic objects. -/
theorem nonempty_isColimit_cofan_of_iso {A A' : C} (a : A' ≅ A) {K : Type*} {b : C}
    {t : K → (A ⟶ b)} (h : Nonempty (IsColimit (Cofan.mk b t))) :
    Nonempty (IsColimit (Cofan.mk b fun m => a.hom ≫ t m)) := by
  obtain ⟨h⟩ := h
  refine ⟨Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc h fun m => a.inv ≫ s.inj m)
    (fun s m => ?_) fun s f hf => Cofan.IsColimit.hom_ext h _ _ fun m => ?_⟩
  · have := Cofan.IsColimit.fac h (fun m => a.inv ≫ s.inj m) m
    simpa [cofan_mk_inj, ← cancel_epi a.inv] using this
  · rw [Cofan.IsColimit.fac, ← hf m]
    simp

/-- **Equivalences** have coordinates with no members. -/
theorem hasCoordinates_of_isEquivalence [F.IsEquivalence] [IsEmpty J] (x : J → End (𝟙_ D)) :
    HasCoordinates F x := by
  let : Unique (Multiset J) := ⟨⟨0⟩, fun m => Quotient.inductionOn m fun l =>
    congrArg _ (Subsingleton.elim l [])⟩
  refine ⟨𝟙_ C, η F, fun _ => 𝟙 _, fun N => ?_, ⟨Cofan.isColimitMkOfUnique (Iso.refl _) _⟩,
    fun l => ?_⟩
  · exact ((Functor.Monoidal.εIso F).symm.homToEquiv).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _)
  · obtain rfl : l = [] := Subsingleton.elim _ _
    simp [End.one_def]

/-- **Other names** of the coordinates. -/
theorem HasCoordinates.reindex (h : HasCoordinates F x) (e : J' ≃ J) :
    HasCoordinates F (x ∘ e) := by
  obtain ⟨b, β, t, hβ, ⟨ht⟩, hl⟩ := h
  let e' : Multiset J' ≃ Multiset J := ⟨Multiset.map e, Multiset.map e.symm, fun _ => by simp,
    fun _ => by simp⟩
  exact ⟨b, β, fun m => t (m.map e), hβ, ⟨Cofan.isColimitEquivOfEquiv e' _ ht⟩,
    fun l => (hl (l.map e)).trans (by rw [List.map_map])⟩

variable {C' : Type*} [Category* C'] [MonoidalCategory C'] {D' : Type*} [Category* D']
  [MonoidalCategory D'] {F' : C' ⥤ D'} [F'.Monoidal] {s : C ⥤ C'} [s.Monoidal] [Preadditive D]
  [Preadditive D'] {t : D ⥤ D'} [t.Monoidal] [t.Additive]

/-- **Coordinates after base change.** -/
theorem HasCoordinates.square (h : HasCoordinates F x) (e : F ⋙ t ≅ s ⋙ F')
    [NatTrans.IsMonoidal e.hom] [PreservesColimitsOfShape (Discrete (Multiset J)) s]
    (he : ∀ {b : C} {β : F.obj b ⟶ 𝟙_ D}, (∀ N, Function.Bijective fun φ : N ⟶ b => F.map φ ≫ β) →
      ∀ N, Function.Bijective fun φ : N ⟶ s.obj b => F'.map φ ≫ e.inv.app b ≫ t.map β) :
    HasCoordinates F' fun j => mapUnit t (x j) := by
  obtain ⟨b, β, m, hβ, ⟨hm⟩, hl⟩ := h
  refine ⟨s.obj b, e.inv.app b ≫ t.map β ≫ η t, fun l => ε s ≫ s.map (m l), fun N => ?_,
    nonempty_isColimit_cofan_of_iso (Functor.Monoidal.εIso s)
      ⟨isColimitCofanMkObjOfIsColimit s _ _ hm⟩, fun l => ?_⟩
  · simpa [Function.comp_def] using
      ((Functor.Monoidal.εIso t).symm.homToEquiv (Z := F'.obj N)).bijective.comp (he hβ N)
  · have h₀ : F'.map (ε s) ≫ e.inv.app (𝟙_ C) = η F' ≫ ε t ≫ t.map (ε F) := by
      have h : ε (F ⋙ t) ≫ e.hom.app (𝟙_ C) = ε (s ⋙ F') := NatTrans.IsMonoidal.unit
      rw [← cancel_mono (e.hom.app _), ← cancel_epi (ε F')]
      simpa using h.symm
    have h₁ : F'.map (s.map (m l)) ≫ e.inv.app b = e.inv.app (𝟙_ C) ≫ t.map (F.map (m l)) :=
      e.inv.naturality (m l)
    have h₂ : ε F ≫ F.map (m l) ≫ β = (l.map x).prod := by simp [hl]
    have h₃ : mapUnit t (l.map x).prod = (l.map fun j => mapUnit t (x j)).prod := by
      rw [map_list_prod, List.map_map]
      rfl
    rw [F'.map_comp, Category.assoc, reassoc_of% h₁, reassoc_of% h₀, ← h₃, ← h₂, mapUnit_apply]
    simp

end MainEquivalence
