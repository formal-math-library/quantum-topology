import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ActionIsomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointRestrictions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints

/-!
# Restrictions of crystals to points as inverse images on affine schemes

The restriction of a crystal to a point of a prestack is its inverse image under any map from the
affine scheme of the point with the image of the point as value at the universal point.

## Main results

* `SatakeTheory.Transforms.nonempty_iso_atPoint`: maps to prestacks.
* `SatakeTheory.Transforms.nonempty_schemeMap_iso_atPoint`: maps to schemes.
* `SatakeTheory.Transforms.ActionIso.of_hom`: values at a point are values at its images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement SatakeTheory.CoarseFunctor

namespace SatakeTheory.Transforms

/-- The values of a composite of functors. -/
theorem actionIso_of_comp_iso {k A : Type u} [Field k] [CommRing A] [Algebra k A] {C D E : Type*}
    [Category* C] [Category* D] [Category* E] [Preadditive C] [Preadditive D] [Preadditive E]
    [Linear k C] [Linear k D] [Linear k E] {F : C ⥤ D} {G : D ⥤ E} {K : C ⥤ E} [F.Additive]
    [F.Linear k] [G.Additive] [G.Linear k] [K.Additive] [K.Linear k] {M : C} (α : A →ₐ[k] End M)
    (i : F ⋙ G ≅ K) : ActionIso (mapAction G (mapAction F α)) (mapAction K α) :=
  ⟨i.app M, fun a => i.hom.naturality (α a)⟩

variable {k : Type u} [Field k] {W E : ClassicalPrestack k}

/-- The image of a point as a value at the universal point of its affine scheme. -/
theorem exists_hom_atPoint (r : W.toBasedCategory ⥤ᵇ E.toBasedCategory) (w : W.obj) :
    ∃ m : r.obj w ⟶ ((pointPrestack w).comp r).obj (universalPoint (W.p.obj w)),
      imageMap ((pointPrestack w).comp r) m = eqToHom (r.w_obj w) := by
  obtain ⟨n, hn⟩ := exists_hom_pointPrestack w (universalPoint (W.p.obj w))
  rw [universalHom_universalPoint] at hn
  refine ⟨r.map n, ?_⟩
  have h := imageMap_comp (pointPrestack w) r (𝟙 (r.obj w)) n
  rw [Category.id_comp] at h
  refine h.trans ?_
  rw [imageMap, imageMap, hn, E.p.map_id, Category.id_comp]
  exact Category.comp_id _

/-- **Inverse images on the affine scheme of a point** are restrictions to the point if the value at
the universal point is its image. -/
theorem nonempty_iso_atPoint [CharZero k] {w : W.obj}
    (F : (affinePoints (W.p.obj w)).toBasedCategory ⥤ᵇ E.toBasedCategory)
    (r : W.toBasedCategory ⥤ᵇ E.toBasedCategory)
    (m : r.obj w ⟶ F.obj (universalPoint (W.p.obj w))) (hm : imageMap F m = eqToHom (r.w_obj w)) :
    Nonempty (Crystals.pull F ≅ atPoint r w) := by
  obtain ⟨n, hn⟩ := exists_hom_atPoint r w
  exact Crystals.nonempty_pull_iso m n (hm.trans hn.symm)

/-- The restriction to a point of crystals on a scheme is the inverse image under the point of the
scheme. -/
theorem nonempty_schemeMap_iso_atPoint [CharZero k] {Γ : Over (Spec (.of k))}
    (r : W.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory) {w : W.obj}
    {t : testScheme (W.p.obj w) ⟶ Γ} (h : testHom (eqToHom (r.w_obj w)) ≫ (r.obj w).2 = t) :
    Nonempty (Crystals.pull (schemeMap t) ≅ atPoint r w) := by
  refine nonempty_iso_atPoint (schemeMap t) r
    (CategoryOfElements.homMk _ _ (eqToHom (r.w_obj w)) (h.trans (Category.id_comp t).symm)) ?_
  exact Category.comp_id _

/-- The values of a crystal with action at a point as inverse images. -/
theorem actionIso_atPoint [CharZero k] {A : Type u} [CommRing A] [Algebra k A] {w : W.obj}
    (F : (affinePoints (W.p.obj w)).toBasedCategory ⥤ᵇ E.toBasedCategory)
    (r : W.toBasedCategory ⥤ᵇ E.toBasedCategory)
    (m : r.obj w ⟶ F.obj (universalPoint (W.p.obj w))) (hm : imageMap F m = eqToHom (r.w_obj w))
    {N : Crystals E} (ν : A →ₐ[k] End N) :
    ActionIso (mapAction (Crystals.pull F) ν) (mapAction (atPoint r w) ν) :=
  let ⟨i⟩ := nonempty_iso_atPoint F r m hm
  actionIso_of_iso ν i

/-- **Values of a crystal at a point** are values at the points that the point maps to. -/
theorem ActionIso.of_hom [CharZero k] {A : Type u} [CommRing A] [Algebra k A] {w₀ w : W.obj}
    (n : w₀ ⟶ w) {Γ : Over (Spec (.of k))} {t₀ : pointSpec w₀ ⟶ Γ} {t : pointSpec w ⟶ Γ}
    (ht : testHom (W.p.map n) ≫ t₀ = t) {P : Crystals (schemePoints Γ)} {π : A →ₐ[k] End P}
    {N : Crystals W} {ν : A →ₐ[k] End N}
    (h : ActionIso (mapAction (Crystals.pull (schemeMap t₀)) π)
      (mapAction (atPoint (BasedFunctor.id _) w₀) ν)) :
    ActionIso (mapAction (Crystals.pull (schemeMap t)) π)
      (mapAction (atPoint (BasedFunctor.id _) w) ν) := by
  obtain ⟨i⟩ := nonempty_atPoint_iso (BasedFunctor.id _) n
  have e : Crystals.pull (schemeMap t₀) ⋙ Crystals.pull (affineMap (W.p.map n)) =
      Crystals.pull (schemeMap t) := by
    rw [← Crystals.pull_comp, ← ht]
    exact congrArg Crystals.pull (schemeMap_comp (testHom (W.p.map n)) t₀)
  exact (actionIso_of_comp_iso π (eqToIso e)).symm.trans
    ((h.map (Crystals.pull (affineMap _))).trans (actionIso_of_comp_iso ν i.symm))

end SatakeTheory.Transforms

end
