import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.CoconeSpaceNerve

/-!
# Cocones pushed along a map of simplicial sets

A map `F : X ⟶ Y` of simplicial sets sends the cocones under a diagram `p : K ⟶ X` to cocones
under `p ≫ F`, composing the legs with `F` and applying `F` to the apex.  This is a map of cocone
spaces, an isomorphism when `F` is one; so an isomorphism carries colimit cocones to colimit
cocones, in the sense of `SSet.MapsToColimit`.  Maps that carry colimit cocones to colimit cocones
compose.

## Main results

* `SSet.coconeSpaceMap`: the map `coconeSpace p ⟶ coconeSpace (p ≫ F)`, with its apex
  (`SSet.coconeApex_coconeSpaceMap`) and its legs (`SSet.coconeLegs_coconeSpaceMap`).
* `SSet.mapsToColimit_of_isIso`: an isomorphism carries colimit cocones to colimit cocones.
* `SSet.MapsToColimit.comp`: if `F` carries a colimit cocone to a colimit cocone, and `G` carries
  the colimit cocones of the image diagram to colimit cocones, then so does `F ≫ G`.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet

variable {K X Y Z : SSet.{u}}

/-- The map of cocone spaces induced by `F : X ⟶ Y`: a cocone under `p : K ⟶ X` goes to the
cocone under `p ≫ F` whose legs are those of the given cocone composed with `F`, and whose apex
is the image of the apex. -/
noncomputable def coconeSpaceMap (F : X ⟶ Y) (p : K ⟶ X) :
    coconeSpace p ⟶ coconeSpace (p ≫ F) :=
  pullback.map _ _ _ _ ((ihom K).map (eHomWhiskerLeft SSet Δ[1] F)) F
    ((ihom K).map (eHomWhiskerLeft SSet Δ[0] F) ⊗ₘ (ihom K).map (eHomWhiskerLeft SSet Δ[0] F))
    (by
      have h (i : Fin 2) : eHomWhiskerLeft SSet Δ[1] F ≫ Y.evVertex i =
          X.evVertex i ≫ eHomWhiskerLeft SSet Δ[0] F := eHom_whisker_exchange SSet _ F
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc,
          lift_fst, lift_snd] <;>
        rw [← Functor.map_comp, ← Functor.map_comp, h])
    (by
      have h : X.toEHomStdSimplexZero ≫ eHomWhiskerLeft SSet Δ[0] F =
          F ≫ Y.toEHomStdSimplexZero := by
        rw [toEHomStdSimplexZero_eq_curry_snd, toEHomStdSimplexZero_eq_curry_snd]
        change curry (snd _ _) ≫ (ihom Δ[0]).map F = F ≫ curry (snd _ _)
        rw [← curry_natural_left, whiskerLeft_snd, ← curry_natural_right]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, comp_const]
        rw [const_comp, diagramVertex, diagramVertex, ← yonedaEquiv_comp, ← curry_natural_right,
          Category.assoc, Category.assoc, h]
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]
        rw [← curry_natural_right, Category.assoc, h, ← curry_natural_left,
          whiskerLeft_snd_assoc])

/-- The apex of the image of a cocone is the image of its apex. -/
theorem coconeApex_coconeSpaceMap (F : X ⟶ Y) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌) :
    coconeApex ((coconeSpaceMap F p).app _ c) = F.app _ (coconeApex c) :=
  congrArg (fun φ : coconeSpace p ⟶ Y => φ.app _ c) (pullback.lift_snd _ _ _)

/-- The legs of the image of a cocone are its legs composed with the map. -/
theorem coconeLegs_coconeSpaceMap (F : X ⟶ Y) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌) :
    coconeLegs ((coconeSpaceMap F p).app _ c) =
      ((ihom K).map ((ihom Δ[1]).map F)).app _ (coconeLegs c) :=
  congrArg (fun φ : coconeSpace p ⟶ (ihom K).obj ((ihom Δ[1]).obj Y) => φ.app _ c)
    (pullback.lift_fst _ _ _)

/-- An isomorphism of simplicial sets induces isomorphisms of cocone spaces. -/
instance isIso_coconeSpaceMap (F : X ⟶ Y) [IsIso F] (p : K ⟶ X) : IsIso (coconeSpaceMap F p) := by
  unfold coconeSpaceMap
  have h₁ : IsIso (eHomWhiskerLeft SSet Δ[1] F) := (inferInstance : IsIso ((ihom Δ[1]).map F))
  have h₀ : IsIso (eHomWhiskerLeft SSet Δ[0] F) := (inferInstance : IsIso ((ihom Δ[0]).map F))
  have : IsIso ((ihom K).map (eHomWhiskerLeft SSet Δ[0] F) ⊗ₘ
      (ihom K).map (eHomWhiskerLeft SSet Δ[0] F)) := inferInstance
  apply pullback.map_isIso

/-- An isomorphism of simplicial sets carries colimit cocones to colimit cocones. -/
theorem mapsToColimit_of_isIso (F : X ⟶ Y) [IsIso F] {p : K ⟶ X} {c : (coconeSpace p) _⦋0⦌}
    (hc : IsColimitCocone c) : MapsToColimit F c :=
  ⟨(coconeSpaceMap F p).app _ c, coconeApex_coconeSpaceMap F p c,
    coconeLegs_coconeSpaceMap F p c,
    (isHomInitial_iff_of_iso (asIso (coconeSpaceMap F p)) c).2 hc⟩

/-- If `F` carries a cocone to a colimit cocone and `G` carries the colimit cocones under the
image diagram to colimit cocones, then `F ≫ G` carries the cocone to a colimit cocone. -/
theorem MapsToColimit.comp {F : X ⟶ Y} {G : Y ⟶ Z} {p : K ⟶ X} {c : (coconeSpace p) _⦋0⦌}
    (hF : MapsToColimit F c)
    (hG : ∀ c' : (coconeSpace (p ≫ F)) _⦋0⦌, IsColimitCocone c' → MapsToColimit G c') :
    MapsToColimit (F ≫ G) c := by
  obtain ⟨c₁, a₁, l₁, h₁⟩ := hF
  obtain ⟨c₂, a₂, l₂, h₂⟩ := hG c₁ h₁
  rw [MapsToColimit, ← Category.assoc]
  refine ⟨c₂, a₂.trans (congrArg (fun v => G.app _ v) a₁), l₂.trans ?_, h₂⟩
  rw [l₁, Functor.map_comp, Functor.map_comp]
  rfl

end SSet
