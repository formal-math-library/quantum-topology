import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreConvolution

/-!
# Fibre products of isomorphic maps

Let `F`, `G` and `c` be maps of prestacks in groupoids to `V`, and let `c` be isomorphic to a map
that factors through `G`.  Then the fibre product of `F` and `c` is a strict base change of that of
`F` and `G`.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_pointsMap_twistedProductMap`
-/

noncomputable section

universe u

open CategoryTheory SatakeTheory.HeckeKernel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X Y Y' V : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ V.toBasedCategory) {G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {H : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory} {c : Y'.toBasedCategory ⥤ᵇ V.toBasedCategory}
  (α : c ⟶ H.comp G)

/-- The map of fibre products given by a map that is isomorphic to one through `G`. -/
def twistedProductMap : (fiberProduct F c).toBasedCategory ⥤ᵇ (fiberProduct F G).toBasedCategory :=
  pairLift (fiberProductFst F c) ((fiberProductSnd F c).comp H)
    (LanglandsTheory.Hecke.pairTransformation F c ≫ BasedCategory.whiskerLeft (fiberProductSnd F c) α)

/-- **Fibre products of isomorphic maps** are strict base changes. -/
theorem isPullback_pointsMap_twistedProductMap :
    IsPullback (pointsMap (twistedProductMap F α)) (pointsMap (fiberProductSnd F c))
      (pointsMap (fiberProductSnd F G)) (pointsMap H) := by
  have hα (a) := CoarseFunctor.isIso_transformation_app α a
  refine isPullback_nerveMap_of_existsUnique rfl (fun e a h => ?_) fun {x y} f g h => ?_
  · obtain ⟨E, E₁, β, hβ⟩ := e
    obtain rfl : E₁ = H.obj a := h
    let i : c.obj a ≅ G.obj (H.obj a) := @asIso _ _ _ _ _ (hα a)
    have hi : V.p.IsHomLift (𝟙 (Y'.p.obj a)) i.hom := α.isHomLift' a
    refine ⟨⟨E, a, β ≪≫ i.symm, ?_⟩, ⟨?_, rfl⟩, ?_⟩
    · have := IsHomLift.lift_id_inv V.p (Y'.p.obj a) i
      exact IsHomLift.comp_lift_id_right' V.p _ β.hom (Y'.p.obj a) i.inv
    · refine fiberProductPoint_ext rfl rfl ((Category.comp_id _).trans (Eq.trans ?_
        (Category.id_comp _).symm))
      exact (Category.assoc _ _ _).trans ((congrArg (β.hom ≫ ·) i.inv_hom_id).trans
        (Category.comp_id _))
    · rintro ⟨E₂, a₁, l, hl⟩ ⟨h₁, h₂⟩
      obtain rfl : a₁ = a := h₂
      obtain rfl : E₂ = E := congrArg FiberProductPoint.fst h₁
      have key : ∀ P : FiberProductPoint F G, P = ⟨E₂, H.obj a₁, β, hβ⟩ → ∀ (h : P.fst = E₂)
          (h' : P.snd = H.obj a₁), eqToHom (congrArg F.obj h.symm) ≫ P.iso.hom ≫
            eqToHom (congrArg G.obj h') = β.hom := by
        rintro _ rfl _ _
        simp
      have h₃ : l.hom ≫ i.hom = β.hom :=
        ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (key _ h₁ rfl rfl)
      exact fiberProductPoint_ext rfl rfl ((Category.comp_id _).trans
        (((Iso.eq_comp_inv i).2 h₃).trans (Category.id_comp _).symm))
  · have hf : (f : FiberProductPoint.Hom _ _).snd = H.map g :=
      h.trans ((Category.id_comp _).trans (Category.comp_id _))
    have hw : F.map f.fst ≫ y.iso.hom = x.iso.hom ≫ c.map g := by
      have h₁ : F.map f.fst ≫ y.iso.hom ≫ α.toNatTrans.app y.snd =
        (x.iso.hom ≫ α.toNatTrans.app x.snd) ≫ G.map (H.map g) :=
      f.w.trans (congrArg (_ ≫ G.map ·) hf)
      have h₂ : c.map g ≫ α.toNatTrans.app y.snd = α.toNatTrans.app x.snd ≫ G.map (H.map g) :=
        α.toNatTrans.naturality g
      let i : c.obj y.snd ≅ G.obj (H.obj y.snd) := @asIso _ _ _ _ _ (hα y.snd)
      refine (cancel_mono i.hom).1 ?_
      exact (Category.assoc _ _ _).trans (h₁.trans ((Category.assoc _ _ _).trans
        ((congrArg (x.iso.hom ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm)))
    exact ⟨⟨f.fst, g, hw⟩, ⟨FiberProductPoint.Hom.ext rfl hf.symm, rfl⟩, fun t ⟨h₁, h₂⟩ =>
      FiberProductPoint.Hom.ext (congrArg FiberProductPoint.Hom.fst h₁ :) h₂⟩

end SatakeTheory.MainEquivalence

end
