import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.QuotientIso

/-!
# Lattices come from loops smooth locally

An admissible lattice is a bundle on the disc with a frame off the point.  The frames of the bundle
at the point are a smooth covering, over which the lattice is the one of a loop.

## Main results

* `SatakeTheory.OneLabel.exists_smooth_loop`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct PowerSeries

namespace SatakeTheory.OneLabel

/-- Base change of a smooth faithfully flat algebra along a map gives one with a point. -/
theorem exists_smooth_point {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra S T]
    [Module.FaithfullyFlat S T] [Algebra.Smooth S T] (ε : S →+* R) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (p : T →+* R'),
      Module.FaithfullyFlat R R' ∧ Algebra.Smooth R R' ∧
        ∀ s, p (algebraMap S T s) = algebraMap R R' (ε s) := by
  let := ε.toAlgebra
  let p : T →ₐ[S] R ⊗[S] T := Algebra.TensorProduct.includeRight
  exact ⟨R ⊗[S] T, inferInstance, inferInstance, p.toRingHom, inferInstance, inferInstance,
    fun s => (p.commutes s).trans (Algebra.TensorProduct.algebraMap_apply s)⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  (M : MatrixModel k H)

/-- **Lattices come from loops smooth locally.** -/
theorem exists_smooth_loop {R : CommAlgCat.{u} k} (Λ : M.latticeFunctor.obj R) :
    ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S) (g : LoopGroup k H S), φ.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap φ.hom.toRingHom) ∧
        M.cosetToLattice.app S (AffineGrassmannian.ofLoop k H S g) = M.latticeFunctor.map φ Λ := by
  obtain ⟨Λ, hfr, hadm⟩ := Λ
  obtain ⟨T, _, _, hflat, hsmooth, htriv⟩ := hadm.exists_smooth_trivialisation M.isIntegral
    M.isComatrix M.adjoin_eq_top (X : (R : Type u)⟦X⟧) hfr
  obtain ⟨S, _, _, p, hS, hS', hp⟩ :=
    exists_smooth_point (T := T) (constantCoeff : (R : Type u)⟦X⟧ →+* R)
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp p hp
  let : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun _ => rfl
  let φ : R ⟶ CommAlgCat.of k S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S)
  obtain ⟨g, hg⟩ := htriv S⟦X⟧ (LaurentSeries S) (LaurentSeries.mapCoeffAlgHom φ.hom) q fun s => by
    rw [hq]
    refine HahnSeries.ext (funext fun j => ?_)
    rw [LaurentSeries.coeff_mapCoeffAlgHom]
    refine (PowerSeries.coeff_coe _ j).trans ?_
    refine Eq.trans ?_ (congrArg _ (PowerSeries.coeff_coe s j)).symm
    split_ifs <;> simp [φ]
  obtain ⟨a, ha⟩ := exists_cosetLattice_eq M.isComatrix M.adjoin_eq_top g
  obtain ⟨g', rfl⟩ := Quotient.exists_rep a
  exact ⟨CommAlgCat.of k S, φ, g', RingHom.smooth_algebraMap.2 hS',
    PrimeSpectrum.comap_surjective_of_faithfullyFlat, Subtype.ext (ha.trans hg.symm)⟩

end SatakeTheory.OneLabel

end
