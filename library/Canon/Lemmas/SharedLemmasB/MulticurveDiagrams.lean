/-
Isotopy classes of multicurves on an oriented surface, as diagrams and as subsets.
-/
import Canon.Lemmas.SharedLemmasB.MulticurveClasses
import Canon.Lemmas.Checks.SurfaceCurves.Smoothing

/-!
# Multicurves as diagrams and as subsets

The isotopy classes of multicurves on a surface occur in two forms in the library.  The members of a
class of `Skein.MulticurveClass ∅` are link diagrams without crossings and without contractible
components, up to smooth isotopy of the surface.  Those of a class of `Surface.MulticurveClass` are
finite unions of disjoint embedded circles, up to isotopy through embeddings.  On an oriented
surface the two are the same.

## Main results

* `SharedLemmasB.existsUnique_equiv_surfaceMulticurveClass`: the bijection of the classes.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB

open Skein Skein.SurfaceDiagram
open Surface hiding IsotopicB

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Multicurves as diagrams and as subsets.**  On an oriented surface without marked points there
is exactly one bijection of the isotopy classes of multicurves in the two forms such that the
diagrams in a class are the multicurves whose underlying subsets are in the class that belongs to
it. -/
theorem existsUnique_equiv_surfaceMulticurveClass (o : Manifold.Orientation (𝓡∂ 2) F) :
    ∃! e : Skein.MulticurveClass (∅ : Set F) ≃ Surface.MulticurveClass F,
      ∀ (c : Skein.MulticurveClass (∅ : Set F)) (D : SurfaceDiagram (∅ : Set F)),
        D ∈ c ↔ D.IsMulticurve ∧ D.carrier ∈ e c := by
  have hsm {D : SurfaceDiagram (∅ : Set F)} (hD : D.IsMulticurve) : IsSmoothMulticurve D.carrier :=
    (isMulticurve_iff_isSmoothMulticurve.1 hD).2
  have hiso {D D' : SurfaceDiagram (∅ : Set F)} (hD : D.IsMulticurve) (hD' : D'.IsMulticurve) :
      D.IsotopicB D' ↔ Surface.IsotopicB D.carrier D'.carrier :=
    (isotopic_iff_smoothIsotopic hD.1 hD'.1).trans
      (Checks.smoothIsotopic_iff_isotopicB o (hsm hD) (hsm hD'))
  choose D₀ h₀ hc using fun c : Skein.MulticurveClass (∅ : Set F) => c.exists_eq
  let f : Skein.MulticurveClass (∅ : Set F) → Surface.MulticurveClass F := fun c =>
    .mk (D₀ c).carrier ((hsm (h₀ c)).isMulticurve o)
  have key (c : Skein.MulticurveClass (∅ : Set F)) (D : SurfaceDiagram (∅ : Set F)) :
      D ∈ c ↔ D.IsMulticurve ∧ D.carrier ∈ f c := by
    change D ∈ c.carrier ↔ _
    rw [hc]
    refine and_congr_right fun hD => (hiso (h₀ c) hD).trans ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
    · exact ⟨(hsm hD).isMulticurve o, (MulticurveClass.mk_eq_mk_iff _ _).2 h.symm⟩
    · exact ((MulticurveClass.mk_eq_mk_iff _ _).1 h').symm
  have hf : Function.Bijective f := by
    refine ⟨fun c c' h => ?_, fun c => ?_⟩
    · have hcc : c.carrier = c'.carrier := Set.ext fun D => by
        change D ∈ c ↔ D ∈ c'
        rw [key, key, h]
      cases c
      cases c'
      congr
    · obtain ⟨C, hC, rfl⟩ := c.exists_mk_eq
      obtain ⟨C', hC', h⟩ := Checks.exists_isSmoothMulticurve_isotopicB o hC
      obtain ⟨D, rfl, hD⟩ := exists_carrier_eq_of_isSmoothMulticurve hC'
      have hD' : D.IsMulticurve := isMulticurve_iff_isSmoothMulticurve.2 ⟨hD, hC'⟩
      let c : Skein.MulticurveClass (∅ : Set F) := ⟨_, D, hD', rfl⟩
      obtain ⟨-, hm, hc⟩ := (key c D).1 ⟨hD', .refl D⟩
      exact ⟨c, hc.symm.trans ((MulticurveClass.mk_eq_mk_iff _ _).2 h.symm)⟩
  refine ⟨.ofBijective f hf, key, fun e he => Equiv.ext fun c => ?_⟩
  obtain ⟨-, hm, h⟩ := (he c (D₀ c)).1 ((key c _).2 ⟨h₀ c, (hsm (h₀ c)).isMulticurve o, rfl⟩)
  exact h.symm

end SharedLemmasB
