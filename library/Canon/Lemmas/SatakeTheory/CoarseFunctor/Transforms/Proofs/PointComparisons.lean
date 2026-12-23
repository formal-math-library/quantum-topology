import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointRestrictions

/-!
# Comparing restrictions of crystals to points

The restriction of a crystal to a point of a prestack is the inverse image under any map with the
image of the point at the universal point of its affine scheme.  So an isomorphism of inverse images
on one prestack gives one of restrictions to the points that are under the same ones.

## Main results

* `SatakeTheory.Transforms.nonempty_atPoint_iso_schemeMap`: crystals on schemes.
* `SatakeTheory.Transforms.nonempty_atPoint_obj_iso`: restrictions from another prestack.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Spec)
open LanglandsStatement (testHom testScheme)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {W E B Z : ClassicalPrestack k}

/-- The image of a point maps to that of the universal point of its affine scheme. -/
theorem exists_hom_comp_universalPoint (r : W.toBasedCategory ⥤ᵇ E.toBasedCategory) (w : W.obj) :
    ∃ m : r.obj w ⟶ ((pointPrestack w).comp r).obj (universalPoint (W.p.obj w)),
      imageMap ((pointPrestack w).comp r) m = eqToHom (r.w_obj w) := by
  obtain ⟨n, hn⟩ := exists_hom_pointPrestack w (universalPoint (W.p.obj w))
  rw [universalHom_universalPoint] at hn
  have h₀ : W.p.obj w = W.p.obj ((pointPrestack w).obj (universalPoint (W.p.obj w))) :=
    ((pointPrestack w).w_obj (universalPoint (W.p.obj w))).symm
  have h₁ : W.p.map n = eqToHom h₀ :=
    ((comp_eqToHom_iff _ _ _).1 hn).trans (Category.id_comp _)
  have h : E.p.map (r.map n) = eqToHom ((r.w_obj w).trans (h₀.trans (r.w_obj _).symm)) := by
    rw [map_map_eq, h₁]
    simp
  exact ⟨r.map n, (congrArg (· ≫ eqToHom _) h).trans (eqToHom_trans _ _)⟩

variable [CharZero k]

/-- Restrictions of crystals on a scheme to a point that goes to a point of the scheme. -/
theorem nonempty_atPoint_iso_schemeMap {Q : Over (Spec (.of k))}
    (r : W.toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory) {w : W.obj}
    {v : testScheme (W.p.obj w) ⟶ Q}
    (hv : testHom (eqToHom (r.w_obj w)) ≫ (r.obj w).2 = v) :
    Nonempty (atPoint r w ≅ Crystals.pull (schemeMap v)) := by
  obtain ⟨n, hn⟩ := exists_hom_comp_universalPoint r w
  refine Crystals.nonempty_pull_iso (G := schemeMap v) n
    ⟨eqToHom (r.w_obj w), hv.trans (Category.id_comp v).symm⟩ (hn.trans ?_)
  exact (Category.comp_id _).symm

/-- **Restrictions of a crystal to a point**, from its inverse image on another prestack. -/
theorem nonempty_atPoint_obj_iso {r : W.toBasedCategory ⥤ᵇ E.toBasedCategory}
    {q : W.toBasedCategory ⥤ᵇ B.toBasedCategory} {J : Crystals E} {K : Crystals B}
    (j : (Crystals.pull r).obj J ≅ (Crystals.pull q).obj K)
    {t : Z.toBasedCategory ⥤ᵇ E.toBasedCategory} {z : Z.obj} {w : W.obj}
    {φ : W.p.obj w ⟶ Z.p.obj z} {b : E.obj} (m : b ⟶ r.obj w) (m' : b ⟶ t.obj z)
    (hm : imageMap t m' = imageMap r m ≫ φ)
    {G : (affinePoints (Z.p.obj z)).toBasedCategory ⥤ᵇ B.toBasedCategory}
    (n : q.obj w ⟶ G.obj (universalPoint (Z.p.obj z)))
    (hn : imageMap G n = eqToHom (q.w_obj w) ≫ φ) :
    Nonempty ((atPoint t z).obj J ≅ (Crystals.pull G).obj K) := by
  obtain ⟨m₁, hm₁, -⟩ := E.exists_factor m m' (eqToHom (r.w_obj w) ≫ φ ≫ eqToHom (t.w_obj z).symm)
    (((comp_eqToHom_iff _ _ _).1 hm).trans (by simp))
  have hm₂ : E.p.map m₁ ≫ eqToHom (t.w_obj z) = eqToHom (r.w_obj w) ≫ φ := by
    rw [hm₁]
    simp
  obtain ⟨n₀, hn₀⟩ := exists_hom_comp_universalPoint t z
  obtain ⟨i₁⟩ := nonempty_pull_iso_atPoint ((pointPrestack z).comp t) r (m₁ ≫ n₀)
    ((congrArg (· ≫ eqToHom _) (E.p.map_comp m₁ n₀)).trans ((Category.assoc _ _ _).trans
      ((congrArg (E.p.map m₁ ≫ ·) hn₀).trans hm₂)))
  obtain ⟨i₂⟩ := nonempty_pull_iso_atPoint G q n hn
  exact ⟨i₁.app J ≪≫ (Crystals.pull (affineMap φ)).mapIso
    ((eqToIso (Crystals.pull_comp (pointPrestack w) r)).app J ≪≫
      (Crystals.pull (pointPrestack w)).mapIso j ≪≫
        ((eqToIso (Crystals.pull_comp (pointPrestack w) q)).app K).symm) ≪≫ (i₂.app K).symm⟩

end SatakeTheory.Transforms

end
