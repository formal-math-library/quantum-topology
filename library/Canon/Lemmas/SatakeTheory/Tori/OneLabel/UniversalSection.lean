import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Universal arrows seen on a section

Let `u : F ⟶ T N` be a universal arrow to a functor `T` and let `S` be a functor for which `T ⋙ S`
is an equivalence.  If `S` is surjective on the arrows from `F` to the values of `T`, it sends `u`
to a split monomorphism, and if it is bijective on them, to an isomorphism.

## Main results

* `SatakeTheory.Tori.isSplitMono_map_of_surjective`
* `SatakeTheory.Tori.isIso_map_of_bijective`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory

namespace SatakeTheory.Tori

variable {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C] {Y : Type u₃}
  [Category.{v₃} Y]

/-- **A universal arrow becomes a split monomorphism** under a functor that inverts `T` and is
surjective on the arrows from its source to the values of `T`. -/
theorem isSplitMono_map_of_surjective (T : B ⥤ C) (S : C ⥤ Y) [(T ⋙ S).EssSurj] {F : C} {N : B}
    (u : F ⟶ T.obj N) (hu : T.IsUniversalArrowTo u)
    (hS : ∀ N', Function.Surjective (S.map : (F ⟶ T.obj N') → _)) : IsSplitMono (S.map u) := by
  let e := (T ⋙ S).objObjPreimageIso (S.obj F)
  obtain ⟨g, hg⟩ := hS _ e.inv
  obtain ⟨φ, hφ : u ≫ T.map φ = g⟩ := (hu _).2 g
  refine ⟨⟨S.map (T.map φ) ≫ e.hom, ?_⟩⟩
  rw [← Category.assoc, ← S.map_comp, hφ, hg, Iso.inv_hom_id]

/-- **A universal arrow becomes an isomorphism** under a functor that inverts `T` and is bijective
on the arrows from its source to the values of `T`. -/
theorem isIso_map_of_bijective (T : B ⥤ C) (S : C ⥤ Y) [(T ⋙ S).IsEquivalence] {F : C} {N : B}
    (u : F ⟶ T.obj N) (hu : T.IsUniversalArrowTo u)
    (hS : ∀ N', Function.Bijective (S.map : (F ⟶ T.obj N') → _)) : IsIso (S.map u) := by
  have key : ∀ N', Function.Bijective
      fun ψ : (T ⋙ S).obj N ⟶ (T ⋙ S).obj N' => S.map u ≫ ψ := fun N' => by
    have h := (hS N').comp (hu N')
    have e : (fun ψ : (T ⋙ S).obj N ⟶ (T ⋙ S).obj N' => S.map u ≫ ψ) ∘
        ((T ⋙ S).map : (N ⟶ N') → _) = S.map ∘ fun φ : N ⟶ N' => u ≫ T.map φ :=
      funext fun φ => (S.map_comp _ _).symm
    rw [← e] at h
    exact (Function.Bijective.of_comp_iff _
      ⟨(T ⋙ S).map_injective, (T ⋙ S).map_surjective⟩).1 h
  refine isIso_of_coyoneda_map_bijective (S.map u) fun Z => ?_
  let i := (T ⋙ S).objObjPreimageIso Z
  have h := (key ((T ⋙ S).objPreimage Z))
  constructor
  · intro a b hab
    refine (cancel_mono i.inv).1 (h.1 ?_)
    simpa using congrArg (· ≫ i.inv) hab
  · intro a
    obtain ⟨b, hb⟩ := h.2 (a ≫ i.inv)
    refine ⟨b ≫ i.hom, ?_⟩
    have hb' : S.map u ≫ b = a ≫ i.inv := hb
    change S.map u ≫ b ≫ i.hom = a
    rw [reassoc_of% hb', Iso.inv_hom_id, Category.comp_id]

end SatakeTheory.Tori
