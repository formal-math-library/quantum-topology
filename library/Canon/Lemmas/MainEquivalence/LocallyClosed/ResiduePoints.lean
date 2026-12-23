import Canon.DerivedGeometry.ClassicalStack
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Points over residue fields

A point of a prestack in groupoids over an algebra and a prime of the algebra have a point over the
residue field.

## Main result

* `DerivedGeometry.ClassicalPrestack.exists_residuePoint`
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

/-- **The point over the residue field** of a prime of the algebra of a point. -/
theorem exists_residuePoint {k : Type u} [CommRing k] {W : ClassicalPrestack k} (a : W.obj)
    (x : PrimeSpectrum (W.p.obj a)) : ∃ (b : W.obj) (m : a ⟶ b), Nontrivial (W.p.obj b) ∧
      ∀ y, PrimeSpectrum.comap (W.p.map m).hom.toRingHom y = x := by
  let K := x.asIdeal.ResidueField
  let f : W.p.obj a ⟶ .of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k (W.p.obj a) K)
  have key {B : CommAlgCat.{u} k} (e : .of k K = B) : Nontrivial B ∧
      ∀ y, PrimeSpectrum.comap (f ≫ eqToHom e).hom.toRingHom y = x := by
    subst e
    refine ⟨inferInstanceAs (Nontrivial K), fun y => PrimeSpectrum.ext ?_⟩
    have hy : y.asIdeal = (⊥ : Ideal K) :=
      (Ideal.eq_bot_or_top (K := K) y.asIdeal).resolve_right y.isPrime.ne_top
    rw [eqToHom_refl, Category.comp_id]
    refine (congrArg (Ideal.comap (algebraMap (W.p.obj a) K)) hy).trans ?_
    exact x.asIdeal.ker_algebraMap_residueField
  obtain ⟨b, m, hm⟩ := W.exists_lift a f
  have hb := IsHomLift.codomain_eq W.p f m
  have hf : W.p.map m = f ≫ eqToHom hb.symm := by
    have h := IsHomLift.fac' W.p f m
    rwa [eqToHom_refl, Category.id_comp] at h
  exact ⟨b, m, hf ▸ key hb.symm⟩

end DerivedGeometry.ClassicalPrestack
