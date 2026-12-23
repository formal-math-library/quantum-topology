/-
The skein module with half-integer framings of an empty manifold.
-/
import Canon.Lemmas.Skein.HalfFramed.Lift
import Canon.Manifold.IBundle
import Canon.Manifold.Orientation.Sum

/-!
# The skein module with half-integer framings of an empty manifold

In an empty manifold every link is the empty link, there are no coordinate balls and so no
relations, and the class of the empty link is not a torsion class.

* `Skein.HalfSkeinModule.Link.eq_empty_of_isEmpty`: every link is empty.
* `Skein.HalfSkeinModule.smul_mk_empty_eq_zero_iff`: only the multiple zero of the class of the
  empty link vanishes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.HalfSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [IsEmpty M]

/-- In an empty manifold every link is the empty link. -/
theorem Link.eq_empty_of_isEmpty (L : Link I M) : L = ∅ :=
  Link.ext ((Set.eq_empty_of_isEmpty (L : Set M)).trans Link.coe_empty.symm)

/-- In an empty manifold only the multiple zero of the class of the empty link vanishes. -/
theorem smul_mk_empty_eq_zero_iff (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (Ab : Rˣ) (r : R) : r • mk o R Ab (∅ : Link I M) = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h' := congrArg (lift o R Ab (fun _ => (1 : R)) (fun _ _ _ => rfl)
    (fun _ _ _ ⟨φ, _⟩ => isEmptyElim (φ 0)) (fun _ _ ⟨φ, _⟩ => isEmptyElim (φ 0))
    (fun _ ⟨φ, _⟩ => isEmptyElim (φ 0))) h
  rwa [map_smul, lift_mk, map_zero, smul_eq_mul, mul_one] at h'

omit [T2Space M] [IsManifold I ∞ M] [IsEmpty M] in
/-- Over the empty surface any two maps form an `I`-bundle with a zero section. -/
theorem _root_.Manifold.isIBundleWithZeroSection_of_isEmpty {E' H' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsEmpty F]
    (p : M → F) (s : F → M) : Manifold.IsIBundleWithZeroSection I J p s :=
  fun b => isEmptyElim b

end Skein.HalfSkeinModule
