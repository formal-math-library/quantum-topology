import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.PostTransform
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.ComponentEquivalence

/-!
# Maps into the component of a point over an initial vertex

Maps over the base from an object with a strongly initial vertex into the component of a point
over an initial vertex are equivalent over it.  A map into the component of the image of a point
lifts along a map that is an equivalence on the components.

See more: Lurie, *Higher topos theory*, 2.2.3.

## Main results

* `LanglandsSpectral.LineBundleMaps.areNaturallyEquivalentOver_of_mem_componentSet`
* `LanglandsSpectral.LineBundleMaps.exists_componentMap_comp`
* `LanglandsSpectral.LineBundleMaps.areNaturallyEquivalentOver_of_componentMap`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

variable {B : SSet.{u}} [Quasicategory B] {X T : Over B}

/-- **Maps into the component from a corepresenting object are equivalent over the base.** -/
theorem areNaturallyEquivalentOver_of_mem_componentSet (hX : SSet.leftFibrations X.hom)
    {v : X.left _⦋0⦌} (hv : IsStronglyInitial (X.hom.app _ v)) {t : T.left _⦋0⦌}
    (ht : IsStronglyInitial t) (ψ ψ' : T ⟶ X) (h : ψ.left.app _ t ∈ componentSet X v)
    (h' : ψ'.left.app _ t ∈ componentSet X v) :
    AreNaturallyEquivalentOver X.hom ψ.left ψ'.left := by
  have := hX.innerFibration
  have hr := rlp_toComponent_hom X v hX hv
  have hl : SSet.leftFibrations (toComponent X v ≫ (componentOver X v).hom) :=
    SSet.leftFibrations.of_rlp_monomorphisms hr
  have hc : toComponent X v ≫ (componentOver X v).hom = sliceEnd v ≫ X.hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) (toComponent_ι X v))
  have key : ∀ φ : T ⟶ X, φ.left.app _ t ∈ componentSet X v → ∃ l : T.left ⟶
    LeftLocalization.slice v,
      l ≫ sliceEnd v ≫ X.hom = T.hom ∧
        AreNaturallyEquivalentOver X.hom φ.left (l ≫ sliceEnd v) := fun φ ⟨g⟩ => by
    obtain ⟨a, ha, -⟩ := exists_sliceEdge_eq g
    obtain ⟨l, hlp, hlt⟩ := hl.exists_map_of_isStronglyInitial T.hom ht a (by
      rw [hc, NatTrans.comp_app_apply, ha, ← NatTrans.comp_app_apply, Over.w φ])
    rw [hc] at hlp
    refine ⟨l, hlp, ?_⟩
    obtain ⟨K, K₀, K₁, hK⟩ := hX.exists_homotopy_of_isStronglyInitial ht φ.left (l ≫ sliceEnd v)
      (by rw [Over.w φ, Category.assoc, hlp]) (by rw [NatTrans.comp_app_apply, hlt, ha])
    exact SSet.areNaturallyEquivalentOver_of_overHomotopy (T := T) (Q := X) hX K K₀ K₁
      (hK.trans (congrArg (fst _ _ ≫ ·) (Over.w φ)))
  obtain ⟨l, hlp, e⟩ := key ψ h
  obtain ⟨l', hlp', e'⟩ := key ψ' h'
  have hs : AreNaturallyEquivalentOver (sliceEnd v ≫ X.hom) l l' := by
    rw [hc] at hr hl
    obtain ⟨τ, -, hτ⟩ := exists_lift_of_rlp_mono hr (⊥ : B.Subcomplex).ι
      (Subcomplex.isInitialBot.to _) (𝟙 B) (Subcomplex.isInitialBot.hom_ext _ _)
    obtain ⟨K, hK, hK₀, hK₁, -⟩ := LeftStraighten.exists_contraction_of_section hr hτ
    have hτl := SSet.areNaturallyEquivalentOver_of_overHomotopy
      (T := Over.mk (sliceEnd v ≫ X.hom)) (Q := Over.mk (sliceEnd v ≫ X.hom)) hl K hK₀ hK₁ hK
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left l hτl
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left l' hτl
    rw [Category.comp_id, ← Category.assoc] at h₁ h₂
    rw [hlp] at h₁
    rw [hlp'] at h₂
    exact CatTransfer.areNaturallyEquivalentOver_trans (leftFibrations.isCoCartesianFibration hl) h₁
      (CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hl) h₂)
  have hq := leftFibrations.isCoCartesianFibration hX
  exact CatTransfer.areNaturallyEquivalentOver_trans hq e
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_comp_right (sliceEnd v) rfl hs)
      (CatTransfer.areNaturallyEquivalentOver_symm hq e'))

omit [Quasicategory B] in
/-- **A map into the component lifts along an equivalence on components.** -/
theorem exists_componentMap_comp (hX : SSet.leftFibrations X.hom) {Y : Over B}
    (hY : SSet.leftFibrations Y.hom) (f : X ⟶ Y) {v : X.left _⦋0⦌}
    (hf : IsEquivalenceOver (componentOver X v).hom (componentOver Y (f.left.app _ v)).hom
      (componentMap f v).left)
    (ψ : T ⟶ Y) (hψ : ∀ x, ψ.left.app _ x ∈ componentSet Y (f.left.app _ v)) :
    ∃ g : T ⟶ componentOver X v,
      AreNaturallyEquivalentOver Y.hom (g ≫ componentIncl X v ≫ f).left ψ.left := by
  have := hX.innerFibration
  have := hY.innerFibration
  obtain ⟨-, e', e'', -, h₂⟩ := hf
  let S := InfinityCat.fullSubcomplex Y.left (componentSet Y (f.left.app _ v))
  let φ : T.left ⟶ (componentOver Y (f.left.app _ v)).left :=
    Subcomplex.lift ψ.left (InfinityCat.range_le_fullSubcomplex _ hψ)
  have hφ : φ ≫ S.ι = ψ.left := Subcomplex.lift_ι _ _
  let g : T ⟶ componentOver X v := Over.homMk (φ ≫ e') (by
    rw [Category.assoc, e'', ← Over.w ψ, ← hφ, Category.assoc]
    rfl)
  refine ⟨g, ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := Y.hom) S.ι rfl
    (CatTransfer.areNaturallyEquivalentOver_comp_left φ h₂)
  rw [Category.comp_id, hφ, Category.assoc, Category.assoc, componentMap_left_ι] at h
  exact h

/-- **Maps into the component are determined by their images along an equivalence on
components.** -/
theorem areNaturallyEquivalentOver_of_componentMap (hX : SSet.leftFibrations X.hom) {Y : Over B}
    (hY : SSet.leftFibrations Y.hom) (f : X ⟶ Y) {v : X.left _⦋0⦌}
    (hf : IsEquivalenceOver (componentOver X v).hom (componentOver Y (f.left.app _ v)).hom
      (componentMap f v).left)
    {g g' : T ⟶ componentOver X v}
    (h : AreNaturallyEquivalentOver Y.hom (g ≫ componentIncl X v ≫ f).left
      (g' ≫ componentIncl X v ≫ f).left) :
    AreNaturallyEquivalentOver X.hom (g ≫ componentIncl X v).left
      (g' ≫ componentIncl X v).left := by
  have := hX.innerFibration
  have hcX := leftFibrations_componentOver X v hX
  have hcY := leftFibrations_componentOver Y (f.left.app _ v) hY
  have := hcX.innerFibration
  obtain ⟨-, e', e'', h₁, -⟩ := hf
  obtain ⟨-, K, K₀, K₁, hK, -⟩ := h
  let S := InfinityCat.fullSubcomplex Y.left (componentSet Y (f.left.app _ v))
  have hmem : ∀ (a : T ⟶ componentOver X v) y,
      (a ≫ componentIncl X v ≫ f).left.app _ y ∈ componentSet Y (f.left.app _ v) := fun a y =>
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (a.left.app _ y).2).map fun c => c.map f.left
  let K' : T.left ⊗ Δ[1] ⟶ (componentOver Y (f.left.app _ v)).left :=
    Subcomplex.lift K (InfinityCat.range_le_fullSubcomplex _ fun w => by
      rcases vertex_eq_ι₀_or_ι₁ w with hw | hw <;> rw [hw, ← NatTrans.comp_app_apply]
      · rw [K₀]
        exact hmem g _
      · rw [K₁]
        exact hmem g' _)
  have hK' : K' ≫ S.ι = K := Subcomplex.lift_ι _ _
  have hcm : ∀ a : T ⟶ componentOver X v, (a ≫ componentMap f v).left ≫ S.ι =
      (a ≫ componentIncl X v ≫ f).left := fun a =>
    (Category.assoc _ _ _).trans (congrArg (a.left ≫ ·) (componentMap_left_ι f v))
  have hc : AreNaturallyEquivalentOver (componentOver Y (f.left.app _ v)).hom
      (g ≫ componentMap f v).left (g' ≫ componentMap f v).left := by
    refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := T)
      (Q := componentOver Y (f.left.app _ v)) hcY K' ?_ ?_ ?_
    · rw [← cancel_mono S.ι, Category.assoc, hK', K₀, hcm]
    · rw [← cancel_mono S.ι, Category.assoc, hK', K₁, hcm]
    · change K' ≫ S.ι ≫ Y.hom = _
      rw [← Category.assoc, hK', hK]
      exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (Over.w _)
  have hq := SSet.leftFibrations.isCoCartesianFibration hcX
  have key : ∀ a : T ⟶ componentOver X v, AreNaturallyEquivalentOver (componentOver X v).hom
      a.left ((a ≫ componentMap f v).left ≫ e') := fun a => by
    have h' := CatTransfer.areNaturallyEquivalentOver_comp_left a.left h₁
    rw [Category.comp_id, ← Category.assoc] at h'
    exact h'
  exact CatTransfer.areNaturallyEquivalentOver_comp_right (r := X.hom) (componentIncl X v).left
    rfl (CatTransfer.areNaturallyEquivalentOver_trans hq (key g)
      (CatTransfer.areNaturallyEquivalentOver_trans hq
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := (componentOver X v).hom) e' e''
          hc)
        (CatTransfer.areNaturallyEquivalentOver_symm hq (key g'))))

end SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

end
