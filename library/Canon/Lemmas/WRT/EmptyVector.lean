/-
The vector of the empty link in the space of a Heegaard splitting of the 3-sphere is free, and
the Clifford torus gives a Heegaard splitting of genus one.
-/
import Canon.Lemmas.WRT.SkeinOperator
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.WRT.HeegaardConstruction

/-!
# The vector of the empty link

Let `s` be a Heegaard splitting of the 3-sphere.  The empty link of the first handlebody pairs
with the empty link of the second to the empty link of the sphere, whose class corresponds to
`1` when the skein module of the sphere is identified with the ring of coefficients.  So the
vector of the empty link in the space `WRT.BHMVSpace s R A` is free: a multiple of it is zero
only when the coefficient is zero.  In particular the space is not zero over a nontrivial ring.

* `WRT.HeegaardSplitting.hopfPairing_mk_empty_mk_empty`: the pairing of the two empty links.
* `WRT.HeegaardSplitting.smul_mk_mk_empty_eq_zero_iff`: the vector of the empty link is free.
* `WRT.HeegaardSplitting.mk_mk_empty_ne_zero`: it is not zero over a nontrivial ring.
* `WRT.HeegaardSplitting.skeinOperator_zero`, `WRT.HeegaardSplitting.skeinOperator_one`,
  `WRT.HeegaardSplitting.skeinOperator_smul_one`: the operators of `0`, of `1` and of the
  scalars.
* `WRT.Clifford.nonempty_heegaardSplitting`: the two solid tori bounded by the Clifford torus,
  with their collar, form a Heegaard splitting of genus one of the 3-sphere along the torus.
-/

open scoped Manifold ContDiff
open Skein

namespace WRT

namespace HeegaardSplitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The Hopf pairing of the class of the empty link of the first handlebody with the class of
the empty link of the second is the class of the empty link of the sphere. -/
theorem hopfPairing_mk_empty_mk_empty :
    BHMVSpace.hopfPairing s R A (SkeinModule.mk s.lowerOrientation R A ∅)
      (SkeinModule.mk s.upperOrientation R A ∅) = SkeinModule.mk s.orientation R A ∅ :=
  s.isUnionPairing_hopfPairing R A ∅ ∅ ∅
    (by rw [FramedLink.coe_empty, FramedLink.coe_empty, FramedLink.coe_empty, Set.image_empty,
      Set.image_empty, Set.union_empty])

/-- **The vector of the empty link is free**: a multiple of the vector of the empty link in the
space of a Heegaard splitting is zero only when the coefficient is zero. -/
theorem smul_mk_mk_empty_eq_zero_iff (c : R) :
    c • BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅) = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  have h1 : BHMVSpace.mk s R A (c • SkeinModule.mk s.lowerOrientation R A ∅) = 0 :=
    (map_smul _ _ _).trans h
  have h2 : c • SkeinModule.mk s.lowerOrientation R A ∅ ∈ BHMVSpace.kernel s R A :=
    (Submodule.Quotient.mk_eq_zero _).1 h1
  have h3 := LinearMap.congr_fun (LinearMap.mem_ker.1 h2)
    (SkeinModule.mk s.upperOrientation R A ∅)
  rw [LinearMap.map_smul₂, s.hopfPairing_mk_empty_mk_empty R A, LinearMap.zero_apply] at h3
  have h4 := congrArg e h3
  rwa [map_smul, he, map_zero, smul_eq_mul, mul_one] at h4

/-- Over a nontrivial ring the vector of the empty link in the space of a Heegaard splitting is
not zero; so the space is not zero. -/
theorem mk_mk_empty_ne_zero [Nontrivial R] :
    BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅) ≠ 0 := fun h =>
  one_ne_zero ((s.smul_mk_mk_empty_eq_zero_iff R A 1).1 ((one_smul _ _).trans h))

variable [T2Space F]

/-- The operator of the zero skein is zero. -/
theorem skeinOperator_zero : skeinOperator s R A 0 = 0 := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  rw [← hρ, map_zero]

/-- The operator of the unit of the skein algebra, the class of the empty link, is the
identity. -/
theorem skeinOperator_one : skeinOperator s R A 1 = 1 := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  rw [← hρ, map_one]

/-- The operator of a scalar multiple of the unit of the skein algebra is the multiplication by
the scalar. -/
theorem skeinOperator_smul_one (c : R) : skeinOperator s R A (c • 1) = c • 1 := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  rw [← hρ, map_smul, map_one]

end HeegaardSplitting

namespace Clifford

/-- **The Clifford torus splits the 3-sphere**: the two open solid tori bounded by the Clifford
torus, with the two-sided collar of the torus, form a Heegaard splitting of genus one of the
3-sphere along the torus `Circle × Circle`, for the orientation of the sphere which the collar
preserves. -/
theorem nonempty_heegaardSplitting : Nonempty (HeegaardSplitting Surface.torusOrientation 1) := by
  obtain ⟨oN, hoN⟩ := exists_preserves_bicollar Surface.torusOrientation
  exact ⟨HeegaardSplitting.ofIsHeegaardSplitting oN lower upper bicollar isHeegaardSplitting
    isLocalDiffeomorph_bicollar injective_bicollar hoN image_bicollar_zero
    (fun p t ht => (bicollar_mem_lower_iff (p, t)).2 ht)
    (fun p t ht => (bicollar_mem_upper_iff (p, t)).2 ht)⟩

end Clifford

end WRT
