/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.SemistableFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.StackFrames
import Canon.StatementNotions.ModuliSpace

/-!
# Degenerations of bundles over the affine line

Let a family of bundles over the affine line be constant away from `0`.  If its members are
semistable, then its member at `0` is a degeneration of the other ones.

## Main results

* `BundleQuotient.Setting.isDegeneration_of_hom`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model nonempty_model)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped Polynomial

namespace BundleQuotient.Setting

/-- The points of the affine line are the point `0` and the points of the complement. -/
private theorem exists_specMap_eq {k : Type u} [Field k] (t : (Spec (.of k[X]) : Scheme.{u})) :
    (∃ s, Spec.map (CommRingCat.ofHom (algebraMap k[X]
      (Localization.Away (Polynomial.X : k[X])))) s = t) ∨
        ∃ s, Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : k)).toRingHom) s = t := by
  by_cases h : Polynomial.X ∈ t.asIdeal
  · refine .inr ((range_comap_of_surjective _ (Polynomial.aeval (0 : k)).toRingHom
      fun a ↦ ⟨Polynomial.C a, Polynomial.aeval_C 0 a⟩).ge fun p hp ↦ ?_)
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.2 (p.coeff_zero_eq_aeval_zero.trans hp)
    exact Ideal.mul_mem_right q _ h
  · exact .inl ((PrimeSpectrum.localization_away_comap_range
      (Localization.Away (Polynomial.X : k[X])) Polynomial.X).ge h)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {D : Setting C.toTwoChartCurve H}
  {T T' : TwoChartTorsor H C.toTwoChartCurve k} {F : TwoChartTorsor H C.toTwoChartCurve k[X]}
  {U : TwoChartTorsor H C.toTwoChartCurve (Localization.Away (Polynomial.X : k[X]))}

/-- **Degenerations of bundles** over the affine line. -/
theorem isDegeneration_of_hom (hD : D.DetectsSemistable)
    (i : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k[X] _) F U)
    (p : TwoChartTorsor.Hom (Algebra.ofId k _) T U)
    (j : TwoChartTorsor.Hom (Polynomial.aeval (0 : k)) F T')
    {x y : CostructuredArrow (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
      Bun.toBase) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))}
    [IsIso x.hom] [IsIso y.hom] (N : Model T) (N' : Model T') (u : N.obj ⟶ x.left.obj)
    (u' : N'.obj ⟶ y.left.obj) (hu : u.base ≫ x.hom = 𝟙 _) (hu' : u'.base ≫ y.hom = 𝟙 _) :
    IsDegeneration x y := by
  obtain ⟨M⟩ := nonempty_model F
  obtain ⟨M'⟩ := nonempty_model U
  have hx := Bun.HasSemistableAdjoint.of_hom (N.map M' p ≫ u) x.left.property
  have hy := Bun.HasSemistableAdjoint.of_hom u' y.left.property
  have hM : Bun.HasSemistableAdjoint M.obj := by
    obtain ⟨V, hV⟩ := exists_opens hD M.obj
    refine (hV (𝟙 _)).2 (top_le_iff.1 fun t _ ↦ ?_)
    rcases exists_specMap_eq t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ((hV (M.map M' i)).1 hx).ge (Set.mem_univ s)
    · exact ((hV (M.map N' j)).1 hy).ge (Set.mem_univ s)
  have h := IsIso.hom_inv_id y.hom
  rw [IsIso.inv_eq_of_inv_hom_id (f := y.hom) (g := u'.base) hu'] at h
  obtain ⟨v, ⟨hv, -⟩, -⟩ := Functor.IsFiberedInGroupoids.existsUnique_lift (p := Bun.toBase) u'
    (𝟙 y.left.obj) y.hom h
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  let f : CostructuredArrow (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
      Bun.toBase) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) :=
    .mk (Y := ⟨M.obj, hM⟩) (algHomEquivSpec (Algebra.ofId k k[X]))
  let w : CostructuredArrow (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
      Bun.toBase) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) :=
    .mk (Y := ⟨M'.obj, hx⟩) (algHomEquivSpec (Algebra.ofId k (Localization.Away Polynomial.X)))
  have hf {R : Type u} [CommRing R] [Algebra k R] (φ : k[X] →ₐ[k] R) : algHomEquivSpec φ ≫
      algHomEquivSpec (Algebra.ofId k k[X]) = algHomEquivSpec (Algebra.ofId k R) :=
    (algHomEquivSpec_comp _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))
  let a : w ⟶ f := CostructuredArrow.homMk (ObjectProperty.homMk (M.map M' i)) (hf _)
  let b : w ⟶ x := CostructuredArrow.homMk (ObjectProperty.homMk (N.map M' p ≫ u))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hu).trans (Category.comp_id _)))
  let c : y ⟶ f := CostructuredArrow.homMk (ObjectProperty.homMk (v ≫ M.map N' j))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((hf _).trans algHomEquivSpec_id)).trans
      ((Category.comp_id _).trans hv)))
  refine ⟨inferInstance, inferInstance, f, w, a, b, c, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_⟩
  · exact (affine_isIntegral_iff (.of k[X])).2 inferInstance
  · exact inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap k[X] (Localization.Away (Polynomial.X : k[X]))))))
  · have h0 : Submonoid.powers (Polynomial.X : k[X]) ≤ nonZeroDivisors k[X] :=
      powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero
    have : Nontrivial (Localization.Away (Polynomial.X : k[X])) :=
      (IsLocalization.injective (Localization.Away (Polynomial.X : k[X])) h0).nontrivial
    exact inferInstanceAs (Nonempty (PrimeSpectrum (Localization.Away (Polynomial.X : k[X]))))

end BundleQuotient.Setting
