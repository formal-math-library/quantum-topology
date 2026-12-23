import Canon.Lemmas.MainEquivalence.Reducible.OrbitMap
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Functions on an open orbit

Let the orbit of a point under an affine group be the open part of an affine scheme where a
function `r` is not zero.  The functions on the orbit are the functions on the group that do not
change under right translations by the stabiliser.  So these are functions on the scheme, divided by
powers of `r`.

## Main results

* `MainEquivalence.IsOpenOrbit.exists_orbitMap_eq`: functions on an open orbit.
-/

noncomputable section

universe u

open DerivedGeometry HopfAlgebra SatakeTheory.DerivedFoundations
open scoped TensorProduct

namespace MainEquivalence

variable {k H R P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing P] [HopfAlgebra k P] {c : AffineCoaction k H R} {v : R →ₐ[k] k} {π : H →ₐc[k] P}

/-- Functions that do not change under right translations by the stabiliser are equal at points of
the group with the same image in the orbit. -/
theorem IsStabiliser.apply_eq_apply (hv : IsStabiliser c v π) {f : H} (hf : f ∈ rightInvariants π)
    {A : Type u} [CommRing A] [Algebra k A] {g h : H →ₐ[k] A}
    (hgh : g.comp (orbitMap c v) = h.comp (orbitMap c v)) : g f = h f := by
  obtain ⟨p, hp⟩ := (hv.comp_orbitMap_eq_iff (A := .of k A) (Points.ofAlgHom k H g)
    (Points.ofAlgHom k H h)).1 hgh
  have h := mem_rightInvariants_iff_pointHom.1 hf (Points.ofAlgHom k H g) p
  rw [eq_inv_mul_iff_mul_eq.1 hp] at h
  exact h.symm

/-- **Functions on an open orbit** are the functions on the group that do not change under right
translations by the stabiliser. -/
theorem IsOpenOrbit.exists_orbitMap_eq {r : R} (hv : IsOpenOrbit c v π (Ideal.span {r}))
    {f : H} (hf : f ∈ rightInvariants π) : ∃ n q, orbitMap c v q = orbitMap c v r ^ n * f := by
  have hr : IsUnit (orbitMap c v r) := by
    have h := map_orbitMap_eq_top hv.coact_mem hv.map_eq_top
    rwa [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at h
  -- the group is a flat covering of the orbit
  let L := Localization.Away r
  obtain ⟨o, ho⟩ := exists_liftAway (orbitMap c v) hr
  let _ : Algebra L H := o.toRingHom.toAlgebra
  let _ : Algebra R H := (orbitMap c v).toRingHom.toAlgebra
  have : IsScalarTower R L H := .of_algebraMap_eq fun x => (ho x).symm
  have : IsScalarTower k L H := .of_algebraMap_eq fun x => (o.commutes x).symm
  have : Module.Flat L H :=
    (Module.flat_iff_of_isLocalization L (.powers r) H).2 hv.flat_orbitMap
  have : Module.FaithfullyFlat L H := .of_comap_surjective fun q => by
    obtain ⟨Q, hQ⟩ := hv.mem_range (q := PrimeSpectrum.comap (algebraMap R L) q) fun h =>
      ((PrimeSpectrum.localization_away_comap_range L r).le ⟨q, rfl⟩)
        (h (Ideal.mem_span_singleton_self r))
    refine ⟨Q, PrimeSpectrum.localization_comap_injective L (.powers r) ?_⟩
    rw [← hQ, ← PrimeSpectrum.comap_comp_apply]
    exact congrArg (fun f => PrimeSpectrum.comap f Q) (RingHom.ext ho)
  -- so a function descends if its values on both factors of the group over the orbit are equal
  have h : f ⊗ₜ[L] (1 : H) = 1 ⊗ₜ f := hv.apply_eq_apply hf
    (g := (Algebra.TensorProduct.includeLeft : H →ₐ[L] H ⊗[L] H).restrictScalars k)
    (h := (Algebra.TensorProduct.includeRight : H →ₐ[L] H ⊗[L] H).restrictScalars k)
    (AlgHom.ext fun x => by
      change orbitMap c v x ⊗ₜ[L] (1 : H) = 1 ⊗ₜ orbitMap c v x
      rw [← ho x]
      exact Algebra.TensorProduct.tmul_one_eq_one_tmul (algebraMap R L x))
  obtain ⟨l, hl⟩ := (Algebra.IsEffective.of_faithfullyFlat L H f).1 (sub_eq_zero.2 h)
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers r) l
  refine ⟨n, a, ?_⟩
  have h₁ := congrArg o ha
  rw [map_mul, ho, ho, map_pow, mul_comm] at h₁
  exact h₁.symm.trans (congrArg _ hl)

end MainEquivalence

end
