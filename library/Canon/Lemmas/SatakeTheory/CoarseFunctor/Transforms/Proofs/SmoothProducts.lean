import Canon.Lemmas.AlgebraicGeometry.SmoothLifting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CartesianPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting

/-!
# Base changes of smooth maps of schemes

A smooth separated map of schemes lifts points along thickenings, and so do its base changes.

## Main results

* `SatakeTheory.Transforms.IsCartesian.isFormallySmooth`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Spec Scheme Smooth IsSeparated algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {S T : Over (Spec (.of k))} (φ : S ⟶ T) [Smooth φ.left]
  [IsSeparated φ.left]

/-- Points of schemes lift along thickenings under smooth maps. -/
theorem exists_lift_schemeMap {v₀ : (schemePoints S).obj} {y : (schemePoints T).obj}
    (q : y ⟶ (schemeMap φ).obj v₀) (hq : IsThickening ((schemePoints T).p.map q)) :
    ∃ (v : (schemePoints S).obj) (g : v ⟶ v₀) (hv : (schemeMap φ).obj v = y),
      (schemeMap φ).map g = eqToHom hv ≫ q := by
  obtain ⟨R, y⟩ := y
  obtain ⟨R₀, v₀⟩ := v₀
  obtain ⟨l, hl, hl'⟩ : ∃ l : Spec (.of R) ⟶ S.left,
      Spec.map (CommRingCat.ofHom q.1.hom.toRingHom) ≫ l = v₀.left ∧ l ≫ φ.left = y.left :=
    Smooth.exists_lift_of_surjective φ.left (CommRingCat.ofHom q.1.hom.toRingHom) hq.1
      ⟨2, (pow_two _).trans (le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => hq.2 a b ha hb))⟩
      v₀.left y.left (congrArg CommaMorphism.left q.2).symm
  obtain ⟨v, rfl, rfl⟩ : ∃ v : ((algSpec (.of k)).rightOp.obj R).unop ⟶ S,
      v.left = l ∧ (v ≫ φ : _ ⟶ T) = y :=
    ⟨Over.homMk l ((congrArg (l ≫ ·) (Over.w φ)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T.hom) hl').trans (Over.w (y : _ ⟶ T))))), rfl, Over.OverMorphism.ext hl'⟩
  exact ⟨⟨R, v⟩, ⟨q.1, Over.OverMorphism.ext hl⟩, rfl,
    CategoryOfElements.ext _ _ _ (Category.id_comp q.1).symm⟩

variable {φ}

/-- **Base changes of smooth maps of schemes** lift points along thickenings. -/
theorem IsCartesian.isFormallySmooth {W X : ClassicalPrestack k}
    {t : W.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {a : W.toBasedCategory ⥤ᵇ (schemePoints S).toBasedCategory}
    {f : X.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory}
    (h : IsCartesian t a f (schemeMap φ)) : IsFormallySmooth t := by
  intro w₀ x p hp
  obtain ⟨v, g, hv, hg⟩ := exists_lift_schemeMap φ (f.map p ≫ eqToHom (h.obj_eq w₀).symm) (by
    rw [Functor.map_comp]
    exact (isThickening_comp_iso_iff _ ((schemePoints T).p.mapIso (eqToIso _))).2
      ((isThickening_map_iff f p).2 hp))
  obtain ⟨w, rfl, rfl⟩ := h.exists_obj hv.symm
  obtain ⟨ψ, rfl, -⟩ := h.exists_map p g hg
  exact ⟨w, ψ, Iso.refl _, Category.id_comp _⟩

end SatakeTheory.Transforms

end
