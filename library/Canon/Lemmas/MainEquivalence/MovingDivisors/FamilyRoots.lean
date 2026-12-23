import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProduct

/-!
# Square roots of a line on a family

A family of points over a smooth domain has a square root of a given line over an open part: the
line has a generator there, and the root is trivial.

## Main results

* `MainEquivalence.exists_root_of_isDomain`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.MainEquivalence (mapFirst)

namespace MainEquivalence

/-- **A family over a smooth domain has roots of a line over an open part.** -/
theorem exists_root_of_isDomain {k : Type u} [Field k] {Y B T : ClassicalPrestack k}
    (L : StackLine Y) (τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (τ' : T.toBasedCategory ⥤ᵇ B.toBasedCategory) (a : (fiberProduct τ τ').obj)
    [Algebra.Smooth k ((fiberProduct τ τ').p.obj a)] [IsDomain ((fiberProduct τ τ').p.obj a)] :
    ∃ (q : (fiberProduct ((squareRootGerbeProj L).comp τ) τ').obj)
      (m : a ⟶ (mapFirst (squareRootGerbeProj L) τ τ').obj q),
      Algebra.Smooth k ((fiberProduct _ _).p.obj q) ∧ IsDomain ((fiberProduct _ _).p.obj q) ∧
        Function.Injective ((fiberProduct τ τ').p.map m).hom := by
  have h₁ : Algebra.Smooth k (Y.p.obj a.fst) := ‹Algebra.Smooth k ((fiberProduct τ τ').p.obj a)›
  have h₂ : IsDomain (Y.p.obj a.fst) := ‹IsDomain ((fiberProduct τ τ').p.obj a)›
  obtain ⟨x, ψ, hψ⟩ := exists_dual_apply_notMem (M := L.module a.fst)
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Y.p.obj a.fst))
  let S := Localization.Away (ψ x)
  have hr : Submonoid.powers (ψ x) ≤ nonZeroDivisors (Y.p.obj a.fst) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hψ
  have hj : Function.Injective (algebraMap (Y.p.obj a.fst) S) := IsLocalization.injective S hr
  have hd : IsDomain S := IsLocalization.isDomain_localization hr
  have hs : Algebra.Smooth k S := .comp k (Y.p.obj a.fst) _
  obtain ⟨b, m, e, hm⟩ := (fiberProduct τ τ').exists_lift_iso a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Y.p.obj a.fst) S))
  let e' := CommAlgCat.algEquivOfIso e
  have hu : IsUnit ((Y.p.map m.fst).hom (ψ x)) := by
    change IsUnit (((fiberProduct τ τ').p.map m).hom (ψ x))
    rw [hm]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) (ψ x)).map e'
  have hi : Function.Injective ((fiberProduct τ τ').p.map m).hom := by
    rw [hm]
    exact e'.injective.comp hj
  exact ⟨⟨.ofGenerator b.fst (L.map m.fst x) (span_singleton_eq_top
    (σ := (Y.p.map m.fst).hom.toRingHom) _ (L.map_smul m.fst) (L.span_range_map m.fst) x ψ hu),
    b.snd, b.iso, b.isHomLift⟩, m, .of_equiv e', e'.symm.injective.isDomain _, hi⟩

end MainEquivalence
