import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointImages

/-!
# Restrictions of crystals to points

The restriction of a crystal to a point of a prestack determines its restrictions to all points that
the point maps to.

## Main results

* `SatakeTheory.Transforms.nonempty_atPoint_iso`: the restrictions.
* `SatakeTheory.Transforms.nonempty_pull_iso_atPoint`: inverse images on affine schemes.
* `SatakeTheory.Transforms.exists_iso_tensor_of_hom`: restrictions that are tensor products.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms

/-- Images of isomorphisms to a tensor product under a monoidal functor. -/
theorem exists_iso_tensor {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] (R : C ⥤ D) [R.Monoidal] {P K N : C} {P' K' N' : D} (p : P' ≅ R.obj P)
    (κ : K' ≅ R.obj K) (n : N' ≅ R.obj N) (i : P ≅ K ⊗ N) : ∃ i' : P' ≅ K' ⊗ N',
      ∀ {f : P ⟶ P} {g : N ⟶ N} {f' : P' ⟶ P'} {g' : N' ⟶ N'}, f' ≫ p.hom = p.hom ≫ R.map f →
        g' ≫ n.hom = n.hom ≫ R.map g → f ≫ i.hom = i.hom ≫ K ◁ g →
          f' ≫ i'.hom = i'.hom ≫ K' ◁ g' := by
  refine ⟨p ≪≫ R.mapIso i ≪≫ (Functor.Monoidal.μIso R K N).symm ≪≫ (κ.symm ⊗ᵢ n.symm),
    fun {f g f' g'} hf hg h => ?_⟩
  have hg' : R.map g ≫ n.inv = n.inv ≫ g' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h1 : R.map (K ◁ g) ≫ Functor.OplaxMonoidal.δ R K N =
      Functor.OplaxMonoidal.δ R K N ≫ R.obj K ◁ R.map g :=
    (Functor.OplaxMonoidal.δ_natural_right R K g).symm
  have h2 : R.obj K ◁ R.map g ≫ (κ.inv ⊗ₘ n.inv) = (κ.inv ⊗ₘ n.inv) ≫ K' ◁ g' := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hg',
      Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, Category.assoc]
  rw [reassoc_of% hf, ← R.map_comp_assoc f, h, R.map_comp_assoc, reassoc_of% h1, h2]

variable {k : Type u} [Field k] [CharZero k] {W E B Y : ClassicalPrestack k}

/-- Restrictions to a point come from any point that maps to it. -/
theorem nonempty_atPoint_iso (F : W.toBasedCategory ⥤ᵇ E.toBasedCategory) {w w' : W.obj}
    (φ : w ⟶ w') :
    Nonempty (atPoint F w' ≅ atPoint F w ⋙ Crystals.pull (affineMap (W.p.map φ))) := by
  obtain ⟨m, hm⟩ := exists_hom_pointPrestack w' (universalPoint (W.p.obj w'))
  obtain ⟨i⟩ := Crystals.nonempty_pull_iso_pointPrestack (pointPrestack w') (φ ≫ m)
    (φ := W.p.map φ) (by
      refine (congrArg (· ≫ eqToHom _) (W.p.map_comp φ m)).trans ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (W.p.map φ ≫ ·) (hm.trans (universalHom_universalPoint _))).trans
        (Category.comp_id _))
  exact ⟨eqToIso (Crystals.pull_comp (pointPrestack w') F) ≪≫
    Functor.isoWhiskerLeft (Crystals.pull F) i ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (Crystals.pull_comp (pointPrestack w) F).symm) _⟩

/-- Inverse images on an affine scheme come from any point whose image maps to the value at the
universal point. -/
theorem nonempty_pull_iso_atPoint {C : CommAlgCat.{u} k}
    (F : (affinePoints C).toBasedCategory ⥤ᵇ E.toBasedCategory)
    (r : W.toBasedCategory ⥤ᵇ E.toBasedCategory) {w : W.obj}
    (m : r.obj w ⟶ F.obj (universalPoint C)) {φ : W.p.obj w ⟶ C}
    (hφ : imageMap F m = eqToHom (r.w_obj w) ≫ φ) :
    Nonempty (Crystals.pull F ≅ atPoint r w ⋙ Crystals.pull (affineMap φ)) := by
  obtain ⟨n, hn⟩ := exists_hom_pointPrestack w ((affineMap φ).obj (universalPoint C))
  rw [universalHom_affineMap] at hn
  rw [← Crystals.pull_comp]
  refine Crystals.nonempty_pull_iso m (r.map n) (hφ.trans ?_)
  have h : E.p.map (r.map n) ≫ eqToHom (r.w_obj _) = eqToHom (r.w_obj w) ≫ W.p.map n := by
    simp [map_map_eq]
  refine (congrArg (eqToHom (r.w_obj w) ≫ ·) hn.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqToHom _) h.symm).trans ((Category.assoc _ _ _).trans ?_)))
  exact congrArg (E.p.map (r.map n) ≫ ·) (eqToHom_trans _ _)

/-- **Descriptions by tensor products** pass along maps of points. -/
theorem exists_iso_tensor_of_hom {A : Type u} [CommRing A] [Algebra k A]
    (r : W.toBasedCategory ⥤ᵇ E.toBasedCategory) (t : W.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (q : W.toBasedCategory ⥤ᵇ B.toBasedCategory) {P : Crystals E} {K : Crystals Y} {N : Crystals B}
    {π : A →ₐ[k] End P} {ν : A →ₐ[k] End N} {w w' : W.obj} (φ : w ⟶ w')
    {i : (atPoint r w).obj P ≅ (atPoint t w).obj K ⊗ (atPoint q w).obj N}
    (hi : ∀ a, mapAction (atPoint r w) π a ≫ i.hom =
      i.hom ≫ tensorAction _ (mapAction (atPoint q w) ν) a) :
    ∃ i' : (atPoint r w').obj P ≅ (atPoint t w').obj K ⊗ (atPoint q w').obj N,
      ∀ a, mapAction (atPoint r w') π a ≫ i'.hom =
        i'.hom ≫ tensorAction _ (mapAction (atPoint q w') ν) a := by
  obtain ⟨θr⟩ := nonempty_atPoint_iso r φ
  obtain ⟨θt⟩ := nonempty_atPoint_iso t φ
  obtain ⟨θq⟩ := nonempty_atPoint_iso q φ
  obtain ⟨i', hi'⟩ := exists_iso_tensor (Crystals.pull (affineMap (W.p.map φ))) (θr.app P)
    (θt.app K) (θq.app N) i
  exact ⟨i', fun a => hi' (θr.hom.naturality (π a)) (θq.hom.naturality (ν a)) (hi a)⟩

end SatakeTheory.Transforms

end
