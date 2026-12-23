/-
The specialisation of the quantum parameter as a change of coefficients, and the bracelets and
the unit basis of the skein algebra of the surface without points.
-/
import Canon.Skein.MullerBracelet
import Canon.Lemmas.Skein.MullerEmpty
import Canon.Lemmas.Skein.MullerBaseChangeMap
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The skein algebra of the surface without points: basis, bracelets, specialisation

The specialisation `Skein.MullerSkein.specialize` of the quantum parameter is the change of
coefficients along the evaluation of Laurent polynomials; so it is semilinear and keeps the
classes of tangles.

On a surface without points the skein algebra is the ground ring: the unit alone is a basis, the
multiples of the unit by different scalars are different, the empty lamination is the only
integer lamination, and the unit is the only bracelet.

## Main definitions and statements

* `Skein.MullerSkein.specialize_eq_baseChange`: the specialisation is a change of coefficients.
* `Skein.MullerSkein.NoPoints`: the surface without points, with `Skein.MullerSkein.noPoints`
  its orientation.
* `Skein.MullerSkein.unitBasis`: the basis of the skein algebra of a surface without points that
  consists of the unit.
* `Skein.MullerSkein.isBracelet_iff_of_isEmpty`: the bracelets of a surface without points.
-/

open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

section Specialize

variable {R : Type*} [CommRing R] (a : Rˣ)

/-- The specialisation of the quantum parameter to the unit `a` is the change of coefficients
along the evaluation of Laurent polynomials at `a`: it kills the multiples of `q - a`, so it
factors through the quotient by them. -/
theorem specialize_eq_baseChange
    (x : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) :
    specialize o P a x =
      baseChange o P (LaurentPolynomial.eval₂ (RingHom.id R) a) (eval₂_isUnit_T_unit a) x := by
  rfl

/-- The specialisation sends the multiple `r • 1` of the unit to the multiple of the unit by the
value of `r` at `q = a`. -/
theorem specialize_smul_one (r : R[T;T⁻¹]) :
    specialize o P a (r • (1 : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) =
      LaurentPolynomial.eval₂ (RingHom.id R) a r • (1 : MullerSkein o P R a) := by
  rw [specialize_eq_baseChange, map_smulₛₗ, one_def, baseChange_mk, ← one_def]

end Specialize

section NoPoints

/-- The surface without points: the empty space, as a manifold modelled on the plane. -/
def NoPoints : Type := Empty

/-- The surface without points has no point. -/
instance : IsEmpty NoPoints := inferInstanceAs (IsEmpty Empty)

/-- The topology of the surface without points. -/
instance : TopologicalSpace NoPoints := ⊥

/-- The surface without points is modelled on the plane, with an empty atlas. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) NoPoints := ChartedSpace.empty _ _

/-- The surface without points is a smooth manifold. -/
instance : IsManifold (𝓡 2) ∞ NoPoints where
  compatible he := (Set.notMem_empty _ he).elim

/-- The orientation of the surface without points. -/
def noPoints : Manifold.Orientation (𝓡 2) NoPoints :=
  ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

end NoPoints

section Empty

variable [IsEmpty S] (R : Type*) [CommRing R] (q : Rˣ)

/-- On a surface without points the multiples of the unit of the skein algebra by two different
scalars are different. -/
theorem smul_one_injective_of_isEmpty :
    Function.Injective fun r : R => r • (1 : MullerSkein o P R q) := by
  obtain ⟨φ, -⟩ := exists_algHom_bijective_of_isEmpty o P R q
  intro r s h
  have h' := congrArg φ h
  simpa using h'

/-- On a surface without points every element of the skein algebra is a multiple of the unit. -/
theorem exists_eq_smul_one_of_isEmpty (x : MullerSkein o P R q) :
    ∃ r : R, x = r • (1 : MullerSkein o P R q) := by
  obtain ⟨φ, hφ⟩ := exists_algHom_bijective_of_isEmpty o P R q
  refine ⟨φ x, hφ.1 ?_⟩
  simp

/-- The basis of the skein algebra of a surface without points that consists of the unit. -/
def unitBasis : Module.Basis Unit R (MullerSkein o P R q) :=
  Module.Basis.mk (v := fun _ : Unit => (1 : MullerSkein o P R q))
    (by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have hs : ∑ j ∈ s, g j • (1 : MullerSkein o P R q) = g i • (1 : MullerSkein o P R q) := by
        rw [Finset.sum_eq_single i (fun j _ hj => absurd (Subsingleton.elim j i) hj)
          (fun h => absurd hi h)]
      rw [hs] at hg
      exact smul_one_injective_of_isEmpty o P R q (hg.trans (zero_smul R _).symm))
    (by
      rintro x -
      obtain ⟨r, rfl⟩ := exists_eq_smul_one_of_isEmpty o P R q x
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩))

/-- The only member of the unit basis is the unit. -/
theorem unitBasis_apply (i : Unit) : unitBasis o P R q i = 1 := by
  rw [unitBasis, Module.Basis.mk_apply]

/-- On a surface without points the empty lamination is the only integer lamination, and its
only bracelet is the unit. -/
theorem isBracelet_iff_of_isEmpty (μ : Set S →₀ ℕ) (b : MullerSkein o P R q) :
    IsBracelet o P R q μ b ↔ μ = 0 ∧ b = 1 := by
  constructor
  · rintro ⟨hμ, l, K, hl, -, rfl⟩
    have h0 : μ = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨z, -⟩ := (hμ.1 C hC).2.nonempty
      exact isEmptyElim z
    subst h0
    rw [Finsupp.support_zero, Finset.toList_empty, List.perm_nil] at hl
    rw [hl, List.map_nil, List.prod_nil]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by simp, by simp⟩, [], fun _ => StatedTangle.empty I P Unit, by simp, by simp,
      by simp⟩

end Empty

end Skein.MullerSkein
