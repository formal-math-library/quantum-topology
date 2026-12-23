import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.UniversalClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.PointBundles

/-!
# Rigidified line bundles of degree zero are pullbacks from the group

If `J` represents `Pic⁰` of `(X, x)` with universal bundle `U` and an isomorphism `D ≅ J` matches
`U` with the pullback of a module `M` on `J × D` along a map `f : X ⟶ J`, then each line bundle on
`X × T` trivial along `x` and of degree zero on the fibres is the pullback of `M` at exactly one
point of `D`.

## Main results

* `ClassicalLanglands.existsUnique_point_of_rigidified`: the bijection.
-/

noncomputable section

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory MonoidalCategory
  CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.LineClass

namespace SatakeTheory.RankOne.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {X J D T : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {f : X ⟶ J}
  (r : (picardDegreeFunctor x 0).RepresentableBy J) {U : RigidifiedLineBundle x J}
  (hU : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U)

include r hU in
/-- A line bundle of degree zero trivial along the point is the pullback at exactly one point. -/
theorem existsUnique_point_of_rigidified {M : (J ⊗ D).left.Modules} (φ : D ≅ J)
    (hφ : ∀ (S : Over (Spec (CommRingCat.of k))) (a : S ⟶ D),
      Nonempty ((Scheme.Modules.pullback (X ◁ (a ≫ φ.hom)).left).obj U.bundle.1 ≅
        (Scheme.Modules.pullback (f ▷ S).left).obj
          ((Scheme.Modules.pullback (J ◁ a).left).obj M)))
    {N : (X ⊗ T).left.Modules} (hN : N.IsInvertible)
    (hx : Nonempty ((Scheme.Modules.pullback (sectionAlong x T).left).obj N ≅
      SheafOfModules.unit T.left.ringCatSheaf)) (hd : HasFibreDegree N 0) :
    ∃! y : T ⟶ D, Nonempty (curveBundle f M y ≅ N) := by
  obtain ⟨a, ha, huniq⟩ := UniversalClass.existsUnique_along_eq r hU (surjective_app_snd_left x)
    hN (mk_eq_one_iff.2 hx) hd
  have key : ∀ y : T ⟶ D, Nonempty ((Scheme.Modules.pullback (X ◁ (y ≫ φ.hom)).left).obj
      U.bundle.1 ≅ N) ↔ Nonempty (curveBundle f M y ≅ N) := fun y => by
    obtain ⟨e⟩ := hφ T y
    let e' : curveBundle f M y ≅ _ :=
      ((Scheme.Modules.pullbackPullbackIso rfl M).symm ≪≫ e.symm)
    exact ⟨fun ⟨h⟩ => ⟨e' ≪≫ h⟩, fun ⟨h⟩ => ⟨e'.symm ≪≫ h⟩⟩
  refine ⟨a ≫ φ.inv, (key _).1 ?_, fun y hy => ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact mk_eq_mk_iff.1 ha
  · rw [← huniq (y ≫ φ.hom) (mk_eq_mk_iff.2 ((key y).2 hy)), Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

end SatakeTheory.RankOne.ClassicalLanglands

end
