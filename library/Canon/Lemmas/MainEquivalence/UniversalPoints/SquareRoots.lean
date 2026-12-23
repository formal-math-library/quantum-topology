import Canon.Lemmas.MainEquivalence.UniversalPoints.Elements
import Canon.Lemmas.SatakeTheory.HeckeKernel.ImageRoots

/-!
# Universal points on gerbes of square roots

A morphism of prestacks pulls a line on its target back to the source. The universal points over a
point of the target are also those over the square roots of the line there.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_isInitial_squareRootGerbe`
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsStatement

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {P M : ClassicalPrestack k}
  {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory}

/-- **Universal points on gerbes of square roots.** -/
theorem exists_isInitial_squareRootGerbe {N : StackLine M} (x : (squareRootGerbe N).obj)
    {b : StructuredArrow (SquareRootPoint.point x) q.toFunctor} (hb : IsInitial b) :
    ∃ (c : StructuredArrow x (squareRootGerbeMap q (.refl (N.pullback q))).toFunctor)
      (_ : IsInitial c) (i : b.right ≅ SquareRootPoint.point c.right),
      b.hom ≫ q.map i.hom = SquareRootPoint.Hom.point c.hom := by
  obtain ⟨Q, h, m, hm⟩ := SatakeTheory.HeckeKernel.exists_hom_image q (.refl (N.pullback q)) x
    b.right b.hom
  have hm' : b.hom ≫ q.map (eqToHom h.symm) = m.point := by
    rw [← hm, Category.assoc, ← q.map_comp, eqToHom_trans, eqToHom_refl, q.map_id]
    exact Category.comp_id _
  have key (a : StructuredArrow x (squareRootGerbeMap q (.refl (N.pullback q))).toFunctor) :
      ∃! n : Q ⟶ a.right, m ≫ (squareRootGerbeMap q (.refl (N.pullback q))).map n = a.hom := by
    let g := SquareRootPoint.Hom.point a.hom
    let t := hb.to (StructuredArrow.mk g)
    have hχ : m.point ≫ q.map (eqToHom h ≫ t.right) = g := by
      rw [q.map_comp]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.map t.right) hm).trans
        (StructuredArrow.w t))
    obtain ⟨μ, ⟨h₁, h₂⟩, hu⟩ := existsUnique_lift_map (squareRootGerbeProj N) m a.hom _ hχ
    obtain ⟨n, hn, rfl⟩ := SatakeTheory.HeckeKernel.exists_imageMap q (.refl (N.pullback q)) _ μ h₂
    refine ⟨n, h₁, fun n' hn' => ?_⟩
    have hp : n'.point = eqToHom h ≫ t.right := by
      have hw : b.hom ≫ q.map (eqToHom h.symm ≫ n'.point) = g := by
        rw [q.map_comp]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.map n'.point) hm').trans
          (congrArg SquareRootPoint.Hom.point hn'))
      have := congrArg StructuredArrow.Hom.right (hb.hom_ext t (StructuredArrow.homMk _ hw))
      exact ((congrArg (eqToHom h ≫ ·) this).trans
        ((eqToHom_trans_assoc h h.symm n'.point).trans (Category.id_comp _))).symm
    have hr := congrArg SquareRootPoint.Hom.root (hu _ ⟨hn', congrArg q.map hp⟩)
    exact SquareRootPoint.Hom.ext (hp.trans hn.symm) hr
  exact ⟨.mk m, .ofUniqueHom (fun a => StructuredArrow.homMk _ (key a).choose_spec.1)
    fun a n => StructuredArrow.ext _ _ ((key a).choose_spec.2 _ (StructuredArrow.w n)),
    eqToIso h.symm, hm'⟩

end DerivedGeometry.ClassicalPrestack

end
