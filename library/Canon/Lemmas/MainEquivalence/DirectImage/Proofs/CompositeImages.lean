import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FunctionMaps

/-!
# Direct images of functions along composites

Let `h : W' ⟶ W` be a map over `V`, and `j : V ⟶ V'`.  Functions pulled back along `h` give a map of
direct images on `V`, and one of direct images on `V'`.  The second one is the direct image along
`j` of the first one.

## Main results

* `CategoryTheory.Adjunction.map_unitImageMap`: images under right adjoints of composites.
* `SatakeTheory.MainEquivalence.map_directImageMap`: direct images of functions.
-/

universe v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne

noncomputable section

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {B' : Type u₃}
  [Category.{v₃} B'] {A' : Type u₄} [Category.{v₄} A'] {F : A ⥤ B} {F' : A ⥤ B'} {S : B ⥤ A}
  {S' : B' ⥤ A} (adj : F ⊣ S) (adj' : F' ⊣ S') {H : B ⥤ B'} (α : F' ⟶ F ⋙ H) {L : A' ⥤ A}
  {K : A ⥤ A'} (a : L ⊣ K) {P : A' ⥤ B} {P' : A' ⥤ B'} (ψ : L ⋙ F ≅ P) (ψ' : L ⋙ F' ≅ P')
  (β : P' ⟶ P ⋙ H)

/-- A right adjoint carries maps of images to maps of images under the right adjoints of the
composites. -/
theorem map_imageMap {X : B} {X' : B'} (x : H.obj X ⟶ X')
    (h : ψ'.inv.app (K.obj (S.obj X)) ≫ α.app _ = β.app _ ≫ H.map (ψ.inv.app _)) :
    K.map (adj.imageMap adj' α x) =
      ((a.comp adj).ofNatIsoLeft ψ).imageMap ((a.comp adj').ofNatIsoLeft ψ') β x := by
  let b := (a.comp adj').ofNatIsoLeft ψ'
  let m := adj.imageMap adj' α x
  have hb : b.counit.app X' = ψ'.inv.app (K.obj (S'.obj X')) ≫
      F'.map (a.counit.app (S'.obj X')) ≫ adj'.counit.app X' := by simp [b, ofNatIsoLeft]
  have hc : ((a.comp adj).ofNatIsoLeft ψ).counit.app X = ψ.inv.app (K.obj (S.obj X)) ≫
      F.map (a.counit.app (S.obj X)) ≫ adj.counit.app X := by simp [ofNatIsoLeft]
  have hm : F'.map m ≫ adj'.counit.app X' = α.app _ ≫ H.map (adj.counit.app X) ≫ x :=
    (adj'.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have hn : a.counit.app (S.obj X) ≫ m = L.map (K.map m) ≫ a.counit.app (S'.obj X') :=
    (a.counit_naturality m).symm
  refine (b.homEquiv _ _).symm.injective (((b.homEquiv_counit _ _ _).trans ?_).trans
    (Equiv.symm_apply_apply (b.homEquiv _ _) _).symm)
  calc
    P'.map (K.map m) ≫ b.counit.app X' =
        ψ'.inv.app (K.obj (S.obj X)) ≫ F'.map (a.counit.app (S.obj X) ≫ m) ≫
          adj'.counit.app X' := by
      rw [hb, hn, F'.map_comp_assoc]
      exact ψ'.inv.naturality_assoc _ _
    _ = (ψ'.inv.app (K.obj (S.obj X)) ≫ α.app (L.obj (K.obj (S.obj X)))) ≫
          H.map (F.map (a.counit.app (S.obj X)) ≫ adj.counit.app X) ≫ x := by
      rw [F'.map_comp_assoc, hm, H.map_comp_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (α.naturality_assoc _ _)
    _ = _ := by
      rw [h, hc, Category.assoc, H.map_comp_assoc, H.map_comp_assoc, H.map_comp_assoc]
      rfl

variable [MonoidalCategory B] [MonoidalCategory B'] [H.Monoidal]

/-- A right adjoint carries maps of images of the unit object to such maps, for functors that agree
up to identifications of objects. -/
theorem map_unitImageMap (hα : ∃ p, α.app (L.obj (K.obj (S.obj (𝟙_ B)))) = eqToHom p)
    (hψ : ∃ p, ψ.hom.app (K.obj (S.obj (𝟙_ B))) = eqToHom p)
    (hψ' : ∃ p, ψ'.hom.app (K.obj (S.obj (𝟙_ B))) = eqToHom p)
    (hβ : ∃ p, β.app (K.obj (S.obj (𝟙_ B))) = eqToHom p) :
    K.map (adj.unitImageMap adj' α) =
      ((a.comp adj).ofNatIsoLeft ψ).unitImageMap ((a.comp adj').ofNatIsoLeft ψ') β := by
  obtain ⟨p, hp⟩ := hα
  obtain ⟨q, hq⟩ := hψ
  obtain ⟨q', hq'⟩ := hψ'
  obtain ⟨r, hr⟩ := hβ
  have h₁ : ψ.inv.app (K.obj (S.obj (𝟙_ B))) = eqToHom q.symm := by
    rw [← cancel_epi (ψ.hom.app _), Iso.hom_inv_id_app, hq, eqToHom_trans, eqToHom_refl]
  refine map_imageMap adj adj' α a ψ ψ' β _ ?_
  rw [← cancel_epi (ψ'.hom.app _), Iso.hom_inv_id_app_assoc, hp, hq', hr, h₁, eqToHom_map,
    eqToHom_trans, eqToHom_trans]

end CategoryTheory.Adjunction

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {V V' W W' : Prestack k} {π : W ⟶ V}
  {π' : W' ⟶ V} {G : ColoursQCoh hm W ⥤ ColoursQCoh hm V}
  (adj : pullbackColourMap hm π ⊣ G) {G' : ColoursQCoh hm W' ⥤ ColoursQCoh hm V}
  (adj' : pullbackColourMap hm π' ⊣ G') {j : V ⟶ V'} {K : ColoursQCoh hm V ⥤ ColoursQCoh hm V'}
  (a : pullbackColourMap hm j ⊣ K)

/-- **Direct images of functions along composites.** -/
theorem map_directImageMap (h : W' ⟶ W) (w : h ≫ π = π') (w' : h ≫ π ≫ j = π' ≫ j) :
    K.map (directImageMap adj adj' h w) =
      directImageMap ((a.comp adj).ofNatIsoLeft (pullbackColourMapComp hm π j))
        ((a.comp adj').ofNatIsoLeft (pullbackColourMapComp hm π' j)) h w' :=
  Adjunction.map_unitImageMap _ _ _ _ _ _ _ (exists_pullbackColourMapOfEq_app hm w _)
    (exists_pullbackColourMapComp_app hm π j _) (exists_pullbackColourMapComp_app hm π' j _)
    (exists_pullbackColourMapOfEq_app hm w' _)

end SatakeTheory.MainEquivalence

end
