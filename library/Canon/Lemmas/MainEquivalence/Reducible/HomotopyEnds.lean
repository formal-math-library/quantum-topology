import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.SatakeTheory.CrystalMaps.ArrowHomotopies
import Canon.Lemmas.SatakeTheory.Existence.Gluing.LocalObjects

/-!
# Restriction along a contraction

Let a homotopy `H` contract objects of `T` to objects of `B`: at one end it is the identity, at the
other one restriction `F : T ⥤ B` followed by a section. If restriction to the second end is
bijective on the morphisms between two objects that are moved along the homotopy, then `F` is
bijective on the morphisms between the two objects. The functors commute strictly, as pullbacks of
sheaves do.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_of_ends`: morphisms along a contraction.
* `SatakeTheory.MainEquivalence.bijective_map_of_equivalences`: its transport along equivalences.
-/

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

section Ends

variable {T B L L' : Type*} [Category* T] [Category* B] [Category* L] [Category* L']
  {F : T ⥤ B} {P : B ⥤ T} {H : T ⥤ L} {e₀ e₁ : L ⥤ T} {F' : L ⥤ L'} {c : B ⥤ L'}
  {e₀' e₁' : L' ⥤ B} [c.Full]

/-- **Restriction along a contraction** is bijective on morphisms as soon as the contracted end is
for the objects moved along it. -/
theorem bijective_map_of_ends (h₁ : H ⋙ e₁ = 𝟭 T) (h₀ : H ⋙ e₀ = F ⋙ P) (hP : P ⋙ F = 𝟭 B)
    (hF₀ : e₀ ⋙ F = F' ⋙ e₀') (hF₁ : e₁ ⋙ F = F' ⋙ e₁') (hH : H ⋙ F' = F ⋙ c)
    (hc₀ : c ⋙ e₀' = 𝟭 B) (hc₁ : c ⋙ e₁' = 𝟭 B) {K N : T}
    (hK : Function.Bijective (e₀.map : (H.obj K ⟶ H.obj N) → _)) :
    Function.Bijective (F.map : (K ⟶ N) → _) := by
  refine ⟨fun f f' hf => ?_, fun g => ?_⟩
  · have h := hK.1 (a₁ := H.map f) (a₂ := H.map f') (Arrow.mk_injective _ _
      ((arrowMk_map_of_eq h₀ f).trans ((congrArg (fun a => Arrow.mk (P.map a)) hf).trans
        (arrowMk_map_of_eq h₀ f').symm)))
    exact Arrow.mk_injective _ _ ((arrowMk_map_of_eq h₁ f).symm.trans
      ((congrArg (fun a => Arrow.mk (e₁.map a)) h).trans (arrowMk_map_of_eq h₁ f')))
  · obtain ⟨φ, hφ⟩ := exists_arrowMk_map_eq e₀ hK.2 (congrArg (·.obj K) h₀.symm)
      (congrArg (·.obj N) h₀.symm) (P.map g)
    obtain ⟨f, hf⟩ := exists_arrowMk_map_eq (𝟭 T) (X := K) (Y := N) (𝟭 T).map_surjective
      (congrArg (·.obj K) h₁) (congrArg (·.obj N) h₁) (e₁.map φ)
    obtain ⟨ψ, hψ⟩ := exists_arrowMk_map_eq c c.map_surjective (congrArg (·.obj K) hH)
      (congrArg (·.obj N) hH) (F'.map φ)
    have h₀' : Arrow.mk ψ = Arrow.mk g := (arrowMk_map_of_eq hc₀ ψ).symm.trans
      ((arrowMk_map_congr e₀' hψ).trans ((arrowMk_map_of_eq hF₀ φ).symm.trans
        ((arrowMk_map_congr F hφ).trans (arrowMk_map_of_eq hP g))))
    have h₁' : Arrow.mk ψ = Arrow.mk (F.map f) := (arrowMk_map_of_eq hc₁ ψ).symm.trans
      ((arrowMk_map_congr e₁' hψ).trans ((arrowMk_map_of_eq hF₁ φ).symm.trans
        (arrowMk_map_congr F hf).symm))
    exact ⟨f, Arrow.mk_injective _ _ (h₁'.symm.trans h₀')⟩

end Ends

section Equivalences

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D'] {E : C ⥤ C'}
  {G : D ⥤ D'}

/-- Bijectivity on the morphisms into a value of a second functor passes along equivalences. -/
theorem bijective_map_of_equivalences {F : C ⥤ D} {P : D ⥤ C} {F' : C' ⥤ D'} {P' : D' ⥤ C'}
    [E.IsEquivalence] [G.IsEquivalence] (e : F ⋙ G ≅ E ⋙ F') (e' : P ⋙ E ≅ G ⋙ P') {K : C} {N : D}
    (h : Function.Bijective (F'.map : (E.obj K ⟶ P'.obj (G.obj N)) → _)) :
    Function.Bijective (F.map : (K ⟶ P.obj N) → _) :=
  bijective_map_of_functors e (Functor.FullyFaithful.map_bijective (.ofFullyFaithful E) _ _)
    (Functor.FullyFaithful.map_bijective (.ofFullyFaithful G) _ _)
    (F'.map_bijective_of_iso (Iso.refl _) (e'.app N).symm h)

/-- Values that are isomorphic are so after functors. -/
theorem nonempty_iso_of_squares {F₁ F₂ : C ⥤ D} {H₁ H₂ : C' ⥤ D'} (e₁ : F₁ ⋙ G ≅ E ⋙ H₁)
    (e₂ : F₂ ⋙ G ≅ E ⋙ H₂) {K : C} (h : Nonempty (F₁.obj K ≅ F₂.obj K)) :
    Nonempty (H₁.obj (E.obj K) ≅ H₂.obj (E.obj K)) :=
  ⟨e₁.symm.app K ≪≫ G.mapIso h.some ≪≫ e₂.app K⟩

end Equivalences

/-- An exact functor that kills the first object of a triangle inverts the second map. -/
theorem isIso_map_of_isZero {C D : Type*} [Category* C] [Category* D] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] {N X Y : C} {f : N ⟶ X}
    {g : X ⟶ Y} {d : Y ⟶ N⟦(1 : ℤ)⟧} (hd : Triangle.mk f g d ∈ distTriang C)
    (h : IsZero (F.obj N)) : IsIso (F.map g) :=
  (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hd)).1 h

end SatakeTheory.MainEquivalence
