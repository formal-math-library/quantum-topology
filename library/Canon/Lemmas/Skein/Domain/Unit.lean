/-
The unit of the skein algebra of a surface of finite type is not a torsion element.
-/
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.MulticurveBasis

/-!
# The unit of the skein algebra of a surface

The classes of the multicurves form a basis of the skein algebra of an oriented surface, and the
class of the empty multicurve is the unit.  So the ring of coefficients embeds in the skein
algebra of every oriented surface of type `(g, 0, p)`.

## Main results

* `Skein.SkeinAlgebra.injective_algebraMap_of_isOfType`: the multiples of the unit.
-/

open scoped Manifold ContDiff

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] {g p : ℕ}

/-- **The ring of coefficients embeds in the skein algebra.**  Let `F` be an oriented smooth
surface of type `(g, 0, p)`, charted over any model.  Over every commutative ring `R` and at
every unit `A`, a multiple `r • 1` of the unit of the skein algebra of `F` vanishes only for
`r = 0`: the unit is the class of the empty multicurve, a vector of the multicurve basis. -/
theorem injective_algebraMap_of_isOfType [T2Space F] (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F g 0 p) (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Injective (algebraMap R (SkeinModule (thickenedOrientation o) R A)) := by
  classical
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hF
  have := hF₀.t2Space
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o₀ R A
  have e₀ := hb _ (∅ : Set F₀) ⟨Surface.isSmoothMulticurve_empty, rfl⟩
  have hone : curveClass o₀ R A (∅ : Set F₀) = 1 := by
    rw [curveClass_of_forall_isInteriorPoint o₀ R A (C := (∅ : Set F₀)) (fun _ h => h.elim),
      Set.empty_prod, FramedLink.ofSet_empty]
    rfl
  have h0 : Function.Injective (algebraMap R (SkeinModule (thickenedOrientation o₀) R A)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [Algebra.algebraMap_eq_smul_one, ← hone, ← e₀] at hr
    have h2 := congrArg (fun v => b.repr v
      (Surface.SmoothMulticurveClass.mk ∅ Surface.isSmoothMulticurve_empty)) hr
    simpa using h2
  intro r s hrs
  apply h0
  have h1 := congrArg (mapAlgEquiv (R := R) (A := A) Φ hΦ) hrs
  rwa [AlgEquiv.commutes, AlgEquiv.commutes] at h1

end SkeinAlgebra

end Skein
