import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.SmoothCovers
import Canon.Lemmas.Unicity.Density

/-!
# Complexes over differential operators near points over the ground field

Let the ground field be algebraically closed. A complex of modules over the differential operators
of a smooth point of a prestack is zero if it is zero on smooth neighbourhoods of the points over
the ground field.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_forall_point`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Smooth neighbourhoods of the points over the ground field detect zero.** -/
theorem isZero_of_forall_point [IsAlgClosed k] {X : ClassicalPrestack k} {a : X.obj}
    [Algebra.Smooth k (X.p.obj a)]
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj a)))}
    (h : ∀ (V : X.obj) (v : a ⟶ V), Function.Bijective (algebraMap k (X.p.obj V)) →
      ∃ (z : X.obj) (m : a ⟶ z) (s : z ⟶ V), (X.p.map m).hom.toRingHom.Smooth ∧ m ≫ s = v ∧
        IsZero ((Joint.derivedPullback (X.p.map m).hom).obj K)) : IsZero K := by
  refine isZero_of_forall_derivedPullback fun p => ?_
  obtain ⟨I, hI, hp⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  obtain ⟨f, rfl⟩ := Unicity.exists_algHom_ker_eq (k := k) I
  obtain ⟨V, v, e, hv⟩ := X.exists_lift_iso a (CommAlgCat.ofHom f : X.p.obj a ⟶ CommAlgCat.of k k)
  have hV : Function.Bijective (algebraMap k (X.p.obj V)) := by
    have h : ⇑(algebraMap k (X.p.obj V)) = e.hom := funext fun r => (e.hom.hom.commutes r).symm
    exact h ▸ ConcreteCategory.bijective_of_isIso e.hom
  obtain ⟨z, m, s, hm, rfl, h⟩ := h V v hV
  have hz : Algebra.Smooth k (X.p.obj z) := by
    rw [← RingHom.smooth_algebraMap, ← AlgHom.comp_algebraMap (X.p.map m).hom]
    exact (RingHom.smooth_algebraMap.2 inferInstance).comp hm
  refine ⟨X.p.obj z, hz, X.p.map m, hm, ?_, h⟩
  have : IsDomain (X.p.obj V) := (RingEquiv.ofBijective _ hV).symm.toMulEquiv.isDomain
  let q : PrimeSpectrum (X.p.obj z) := ⟨RingHom.ker (X.p.map s).hom, RingHom.ker_isPrime _⟩
  have hq : p ≤ PrimeSpectrum.comap (X.p.map m).hom.toRingHom q := fun x hx => by
    have h₁ : (X.p.map (m ≫ s)).hom x = 0 := by
      rw [hv]
      exact (congrArg e.hom.hom (hp hx)).trans (map_zero e.hom.hom)
    rw [X.p.map_comp] at h₁
    exact h₁
  obtain ⟨q', -, hq'⟩ := hm.flat.generalizingMap_comap ((PrimeSpectrum.le_iff_specializes _ _).1 hq)
  exact ⟨q', hq'⟩

end SatakeTheory.MainEquivalence

end
