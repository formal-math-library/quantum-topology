import Canon.Lemmas.MainEquivalence.Covectors.BaseChange
import Canon.Lemmas.MainEquivalence.Covectors.LocalRoots
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwisted
import Canon.Lemmas.MainEquivalence.Covectors.SplitThickenings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootLift

/-!
# Covectors of the gerbe of square roots

The gerbe of square roots of a line is étale over the prestack: square roots over a local ring
extend in one way to thickenings of square zero. So its covectors are those of the prestack.

## Main results

* `SatakeTheory.MainEquivalence.bijective_rootCovector`: covectors of the gerbe.
* `SatakeTheory.MainEquivalence.isMap_rootCovector_iff`: their images.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.CoarseFunctor.Presentation (existsUnique_root_lift)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {L : StackLine X}
  {P S S' : SquareRootPoint L}

/-- The values of a covector of the gerbe of square roots on the tangent vectors of a thickening are
determined by the tangent vectors of the prestack. -/
theorem toFun_eq_of_isSplitThickening (h2 : IsUnit (2 : k))
    (Ξ : Covector (X := squareRootGerbe L) P) (π : S ⟶ P) (π' : S' ⟶ P) {u : S.point ⟶ S'.point}
    (hu : u ≫ π'.point = π.point) {i : X.p.obj P.point →ₐ[k] X.p.obj S'.point}
    (hi : IsSplitThickening (X.p.map π'.point).hom i) {E : tangentVectors (X.p.map π.point).hom}
    {E' : tangentVectors (X.p.map π'.point).hom} (h : ∀ a, E.1 a = E'.1 ((X.p.map u).hom a)) :
    Ξ.toFun π E = Ξ.toFun π' E' := by
  obtain ⟨g, ⟨rfl, hg⟩, -⟩ := existsUnique_root_lift h2 π'
    (fun a => ⟨i a, hi.section_apply a⟩) hi.mul_eq_zero u π hu
  exact Covector.toFun_eq (X := squareRootGerbe L) Ξ hg h

/-- The tangent vectors of square roots come from split thickenings. -/
theorem exists_expansion_root (g : S ⟶ P) (D : tangentVectors (X.p.map g.point).hom) :
    ∃ (N : SquareRootPoint L) (ρ : N ⟶ P) (i : X.p.obj P.point →ₐ[k] X.p.obj N.point)
      (E : tangentVectors (X.p.map ρ.point).hom), IsSplitThickening (X.p.map ρ.point).hom i ∧
        (∀ a, E.1 (i a) = 0) ∧
        ∀ Ξ : Covector (X := squareRootGerbe L) P, Ξ.toFun g D = Ξ.toFun ρ E := by
  obtain ⟨N, j, ρ, i, E, hj, hi, hE⟩ := exists_expansion (X := squareRootGerbe L) g
  exact ⟨N, ρ, i, E D, hi, (hE D).1, fun Ξ => Ξ.toFun_eq hj fun a => ((hE D).2 a).symm⟩

/-- **The covectors of the gerbe of square roots** at a point with values in a local ring are those
of the prestack. -/
theorem bijective_rootCovector (h2 : IsUnit (2 : k)) [IsLocalRing (X.p.obj P.point)] :
    Function.Bijective (rootCovector : Covector P.point → Covector (X := squareRootGerbe L) P) := by
  classical
  -- the root over a thickening
  choose e he m hm using fun (d : X.obj) (p : d ⟶ P.point) (i : X.p.obj P.point →ₐ[k] X.p.obj d)
    (h : IsSplitThickening (X.p.map p).hom i) =>
      P.exists_hom_of_isLocalRing p (fun a => ⟨i a, h.section_apply a⟩) h.mul_eq_zero
  refine ⟨fun ξ ξ' h => Covector.ext_apply fun w g D => ?_, fun Ξ => ?_⟩
  · obtain ⟨d, n, p, i, E, rfl, hi, hE⟩ := exists_expansion g
    have h1 (ζ : Covector P.point) : ζ.toFun (n ≫ p) D = (rootCovector ζ).toFun (m d p i hi)
        (tangentMap (𝟙 d) p (by rw [Category.id_comp, hm]) (E D)) :=
      (ζ.toFun_eq rfl fun a => ((hE D).2 a).symm).trans (ζ.toFun_tangentMap _ _ _ (E D)).symm
    rw [h1, h1, h]
  · let val ⦃d : X.obj⦄ (p : d ⟶ P.point) (i : X.p.obj P.point →ₐ[k] X.p.obj d) :
        tangentVectors (X.p.map p).hom →ₗ[X.p.obj P.point] X.p.obj P.point :=
      if h : IsSplitThickening (X.p.map p).hom i then
        Ξ.toFun (m d p i h) ∘ₗ tangentMap (𝟙 d) p (by rw [Category.id_comp, hm]) else 0
    have h2' {b : X.obj} (a : X.p.obj b) : (X.p.map (𝟙 b)).hom a = a := by simp
    have hval : IsNaturalForm val := fun d d' u p p' i i' D D' hup hi hi' hii hD hD' => by
      rw [show val p i = _ from dif_pos hi, show val p' i' = _ from dif_pos hi']
      refine toFun_eq_of_isSplitThickening h2 Ξ (m d p i hi) (m d' p' i' hi') (u := u)
        ((congrArg (u ≫ ·) (hm d' p' i' hi')).trans (hup.trans (hm d p i hi).symm)) (i := i')
        (by rw [hm]; exact hi') fun a =>
          (congrArg D.1 (h2' a)).trans ((hD a).trans (congrArg D'.1 (h2' _)).symm)
    obtain ⟨ξ, hξ, -⟩ := hval.existsUnique_covector
    refine ⟨ξ, Covector.ext_apply fun W g D => ?_⟩
    obtain ⟨N, ρ, i, E, hi, hE, h1⟩ := exists_expansion_root (S := W) g D
    refine (h1 (rootCovector ξ)).trans (Eq.trans ?_ (h1 Ξ).symm)
    refine (hξ ρ.point i E hi hE).trans ((LinearMap.congr_fun (dif_pos hi) E).trans ?_)
    exact (toFun_eq_of_isSplitThickening h2 Ξ ρ (m N.point ρ.point i hi) (u := 𝟙 N.point)
      ((Category.id_comp _).trans (hm _ _ _ _)) (i := i) (by rw [hm]; exact hi) fun a =>
        congrArg E.1 ((h2' _).trans (h2' _)).symm).symm

/-- **Images of covectors** are the same on the gerbe of square roots and on the prestack. -/
theorem isMap_rootCovector_iff [IsLocalRing (X.p.obj P.point)] {u : P ⟶ S} {ξ : Covector P.point}
    {ξ' : Covector S.point} : Covector.IsMap (X := squareRootGerbe L) (rootCovector ξ) u
      (rootCovector ξ') ↔ ξ.IsMap u.point ξ' := by
  refine ⟨fun h w g D => ?_, fun h W g D => h g.point D⟩
  obtain ⟨d, n, p, i, E, rfl, hi, hE⟩ := exists_expansion g
  obtain ⟨e, he, m, rfl⟩ := P.exists_hom_of_isLocalRing p (fun a => ⟨i a, hi.section_apply a⟩)
    hi.mul_eq_zero
  have h1 : ξ.toFun (n ≫ m.point) D = ξ.toFun m.point (E D) :=
    ξ.toFun_eq rfl fun a => ((hE D).2 a).symm
  have h2 : ξ'.toFun ((n ≫ m.point) ≫ u.point) (tangentPush u.point rfl D) =
      ξ'.toFun (m.point ≫ u.point) (tangentPush u.point rfl (E D)) :=
    ξ'.toFun_eq (Category.assoc _ _ _).symm fun a => congrArg _ ((hE D).2 a).symm
  rw [h1, h2]
  exact h m (E D)

end SatakeTheory.MainEquivalence
