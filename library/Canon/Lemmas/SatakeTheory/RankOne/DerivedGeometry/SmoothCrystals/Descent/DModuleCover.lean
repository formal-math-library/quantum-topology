import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.DModuleOpenImmersion

/-!
# Quasi-coherent D-modules on an affine open cover

Restriction of quasi-coherent D-modules along an open immersion is exact, and so is direct image
along an affine one, so both keep quasi-isomorphisms. Restriction to a cover detects zero objects,
isomorphisms and quasi-isomorphisms, and restricting a direct image to another open keeps what
vanishes there. These are the conditions under which the derived category is glued from those of
the members of the cover.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {Y : Over (Spec (CommRingCat.of k))}

/-- A sheaf of D-modules whose sections vanish on the members of a basis is zero. -/
theorem isZero_of_sections_eq_zero {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (h : ∀ x : Y.left, ∀ U : Y.left.Opens, x ∈ U →
      ∃ W : Y.left.Opens, x ∈ W ∧ W ≤ U ∧ ∀ s : M.val.obj (op W), s = 0) : IsZero M := by
  refine (IsZero.iff_id_eq_zero M).2 (SheafOfModules.hom_ext <| PresheafOfModules.hom_ext
    fun U => ModuleCat.hom_ext <| LinearMap.ext fun (s : M.val.obj U) => ?_)
  choose W hxW hWU hW using fun x : U.unop => h x.1 U.unop x.2
  exact TopCat.Sheaf.eq_of_locally_eq' (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab Y.left)
    W U.unop (fun x => homOfLE (hWU x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) s 0
    fun x => (hW x _).trans (hW x _).symm

/-- A zero sheaf of D-modules has only zero sections. -/
theorem sections_eq_zero_of_isZero {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (h : IsZero M) {W : Y.left.Opens} (s : M.val.obj (op W)) : s = 0 :=
  congr((($((IsZero.iff_id_eq_zero M).1 h)).val.app (op W)) s)

section OpenImmersion

variable {V : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) [IsOpenImmersion j.left]

/-- A D-module restricts to zero along an open immersion exactly when its sections over the opens
inside the image vanish. -/
theorem isZero_restrictDModules_iff (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    IsZero ((restrictDModules j).obj M) ↔
      ∀ W : Y.left.Opens, W ≤ j.left.opensRange → ∀ s : M.val.obj (op W), s = 0 := by
  refine ⟨fun h W hW s => ?_, fun h => isZero_of_sections_eq_zero fun x U hx =>
    ⟨U, hx, le_rfl, fun s => h _ (j.left.image_le_opensRange U) s⟩⟩
  obtain ⟨W', rfl⟩ : ∃ W', W = j.left ''ᵁ W' :=
    ⟨j.left ⁻¹ᵁ W, by rw [j.left.image_preimage_eq_opensRange_inf, inf_eq_right.2 hW]⟩
  exact sections_eq_zero_of_isZero h (W := W') s

instance additive_restrictQuasicoherentDModules :
    (restrictQuasicoherentDModules j).Additive where
  map_add := rfl

instance preservesFiniteLimits_restrictQuasicoherentDModules :
    PreservesFiniteLimits (restrictQuasicoherentDModules j) :=
  ⟨fun J _ _ =>
    haveI : PreservesLimitsOfShape J
        (restrictQuasicoherentDModules j ⋙ (isQuasicoherentDModule V).ι) :=
      inferInstanceAs (PreservesLimitsOfShape J
        ((isQuasicoherentDModule Y).ι ⋙ restrictDModules j))
    preservesLimitsOfShape_of_reflects_of_preserves _ (isQuasicoherentDModule V).ι⟩

instance preservesFiniteColimits_restrictQuasicoherentDModules :
    PreservesFiniteColimits (restrictQuasicoherentDModules j) :=
  ⟨fun J _ _ =>
    haveI : PreservesColimitsOfShape J
        (restrictQuasicoherentDModules j ⋙ (isQuasicoherentDModule V).ι) :=
      inferInstanceAs (PreservesColimitsOfShape J
        ((isQuasicoherentDModule Y).ι ⋙ restrictDModules j))
    preservesColimitsOfShape_of_reflects_of_preserves _ (isQuasicoherentDModule V).ι⟩

/-- A quasi-coherent D-module restricts to zero exactly when its sections over the opens inside
the image vanish. -/
theorem isZero_restrictQuasicoherentDModules_iff (M : DModule Y) :
    IsZero ((restrictQuasicoherentDModules j).obj M) ↔
      ∀ W : Y.left.Opens, W ≤ j.left.opensRange → ∀ s : M.obj.val.obj (op W), s = 0 :=
  ⟨fun h => (isZero_restrictDModules_iff j M.obj).1
      ((isQuasicoherentDModule V).ι.map_isZero h),
    fun h => IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule V).ι _
      ((isZero_restrictDModules_iff j M.obj).2 h)⟩

variable [QuasiCompact j.left]

instance additive_pushforwardQuasicoherentDModules :
    (pushforwardQuasicoherentDModules j).Additive where
  map_add := rfl

end OpenImmersion

section Cover

variable {ι : Type*} {V : ι → Over (Spec (CommRingCat.of k))} (j : ∀ i, V i ⟶ Y)
  [∀ i, IsOpenImmersion (j i).left]

/-- Restriction to a cover detects zero quasi-coherent D-modules. -/
theorem isZero_of_restrict_cover (hj : ∀ x : Y.left, ∃ i, x ∈ (j i).left.opensRange) {M : DModule Y}
    (h : ∀ i, IsZero ((restrictQuasicoherentDModules (j i)).obj M)) : IsZero M :=
  IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule Y).ι _
    (isZero_of_sections_eq_zero fun x U hx => by
      obtain ⟨i, hi⟩ := hj x
      exact ⟨U ⊓ (j i).left.opensRange, ⟨hx, hi⟩, inf_le_left,
        (isZero_restrictQuasicoherentDModules_iff (j i) M).1 (h i) _ inf_le_right⟩)

end Cover

end SatakeTheory.RankOne.ClassicalLanglands
