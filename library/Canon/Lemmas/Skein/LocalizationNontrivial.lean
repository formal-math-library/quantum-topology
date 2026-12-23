/-
The localization of the skein algebra at a triangulation is not zero, when the two ends of every
side have different labels.
-/
import Canon.Lemmas.Skein.MullerLabelWeight
import Canon.Skein.Muller.LocalizedSkein

/-!
# The localization at a triangulation is not zero

Over a ring with `3 = 0`, at `q = v² = -1`, a labelling of finitely many marked points in which
the two ends of every arc along a side differ by a unit gives a representation of the skein
algebra in which the class of every edge is a unit
(`Skein.MullerSkein.exists_algHom_isUnit_arc`).  It extends to the localization at the monomials
of the triangulation, which is therefore not zero and in which no class of an edge is zero.

## Main statements

* `Skein.MullerSkein.exists_algHom_triangulationLocalization`: the representation of the
  localization.
* `Skein.MullerSkein.nontrivial_triangulationLocalization`: the localization is not zero.
* `Skein.MullerSkein.toTriangulationLocalization_ne_zero`: the class of an edge stays nonzero.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*} (o : Manifold.Orientation (𝓡∂ 2) S)
  {R : Type*} [CommRing R] (v : Rˣ) {U : TopologicalSpace.Opens S}
  {T : Surface.IdealTriangulation U F E} (hT : IsTriangulation o T)

/-- **A representation of the localization at a triangulation**, in which the class of every edge
is a unit, from a labelling in which the two ends of every arc along a side differ by a unit. -/
theorem exists_algHom_triangulationLocalization (hfin : ((U : Set S)ᶜ).Finite) (h3 : (3 : R) = 0)
    (hv : (v : R) ^ 2 = -1) (x : S → R)
    (hx : ∀ f k a, IsEdgeClass.IsSideArc T f k a → IsUnit (x (a (0, 0)).1 - x (a (1, 0)).1)) :
    ∃ g : triangulationLocalization o R v hT →ₐ[R] Module.End R ((S → ZMod 2) → R),
      ∀ e y, IsEdgeClass o v T e y → IsUnit (g (toTriangulationLocalization o R v hT y)) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_algHom_isUnit_arc o hfin (q := v ^ 2) h3
    (by rw [Units.val_pow_eq_pow_val, hv]) x
  set s := {y : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) | ∃ e, IsEdgeClass o v T e y} with hs
  have hedge : ∀ y ∈ s, IsUnit (Φ y) := by
    rintro _ ⟨e, -, f, k, A, a, n, -, harc, hA, rfl, -⟩
    have hunit := hx f k a harc
    obtain ⟨c, hpar, -⟩ := harc
    rw [map_smul, Algebra.smul_def]
    exact ((v ^ n).isUnit.map (algebraMap R _)).mul (hΦ A 0 _ a hpar hA hunit)
  let G : FreeAlgebra R (_ ⊕ s) →ₐ[R] Module.End R ((S → ZMod 2) → R) :=
    FreeAlgebra.lift R (Sum.elim Φ fun y => ↑(hedge y.1 y.2).unit⁻¹)
  have hG : ∀ ⦃y z⦄, LocalizationRel s y z → G y = G z := by
    intro y z h
    rcases h with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ |
      ⟨a, rfl, rfl⟩ <;> simp [G]
  refine ⟨RingQuot.liftAlgHom R ⟨G, hG⟩, fun e y hy => ?_⟩
  have hval : RingQuot.liftAlgHom R ⟨G, hG⟩ (localizationHom s y) = Φ y :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R G hG _).trans
      ((FreeAlgebra.lift_ι_apply _ _).trans rfl)
  change IsUnit (RingQuot.liftAlgHom R ⟨G, hG⟩ (localizationHom s y))
  rw [hval]
  exact hedge y ⟨e, hy⟩

/-- **The localization at a triangulation is not zero**, when the two ends of every arc along a
side can be given labels which differ by a unit. -/
theorem nontrivial_triangulationLocalization [Nontrivial R] (hfin : ((U : Set S)ᶜ).Finite)
    (h3 : (3 : R) = 0) (hv : (v : R) ^ 2 = -1) (x : S → R)
    (hx : ∀ f k a, IsEdgeClass.IsSideArc T f k a → IsUnit (x (a (0, 0)).1 - x (a (1, 0)).1)) :
    Nontrivial (triangulationLocalization o R v hT) := by
  obtain ⟨g, -⟩ := exists_algHom_triangulationLocalization o v hT hfin h3 hv x hx
  exact g.toRingHom.domain_nontrivial

/-- The class of an edge is not zero in the localization at a triangulation, under the same
hypotheses. -/
theorem toTriangulationLocalization_ne_zero [Nontrivial R] (hfin : ((U : Set S)ᶜ).Finite)
    (h3 : (3 : R) = 0) (hv : (v : R) ^ 2 = -1) (x : S → R)
    (hx : ∀ f k a, IsEdgeClass.IsSideArc T f k a → IsUnit (x (a (0, 0)).1 - x (a (1, 0)).1))
    {e : E} {y : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)} (hy : IsEdgeClass o v T e y) :
    toTriangulationLocalization o R v hT y ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_algHom_triangulationLocalization o v hT hfin h3 hv x hx
  intro h0
  have h1 := hg e y hy
  rw [h0, map_zero] at h1
  exact not_isUnit_zero h1

end Skein.MullerSkein
