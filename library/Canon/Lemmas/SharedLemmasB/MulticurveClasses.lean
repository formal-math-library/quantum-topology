/-
The set `B^d(F)` of link diagrams and the isotopy classes of smooth multicurves.
-/
import Canon.Lemmas.Checks.Skein.DiagramSkeinModule
import Canon.Skein.BasicDiagramClasses

/-!
# Diagrams without vertices and smooth multicurves

The links in a surface `F` without trivial components occur in two forms in the library.
`Surface.SmoothMulticurveClass F` takes them as subsets of the surface: smooth multicurves, up to
smooth isotopy.  `Skein.basicDiagramClasses F` takes them as link diagrams: diagrams on the
surface without marked points that have no vertex and no contractible component, up to isotopy
of diagrams.  The two agree: a link diagram is a member of the second set exactly when its
underlying subset is a smooth multicurve and it has no vertex, and this gives a bijection of the
two sets of classes.

## Main results

* `SharedLemmasB.isMulticurve_iff_isSmoothMulticurve`: the diagrams in question are the diagrams
  without vertices on smooth multicurves.
* `SharedLemmasB.existsUnique_equiv_basicDiagramClasses`: the bijection of the classes.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB

open Skein Skein.SurfaceDiagram
open Surface hiding IsotopicB

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A link diagram on a surface without marked points is a multicurve exactly when it has no
vertex and its underlying subset is a smooth multicurve. -/
theorem isMulticurve_iff_isSmoothMulticurve {D : SurfaceDiagram (∅ : Set F)} :
    D.IsMulticurve ↔ D.crossings = ∅ ∧ IsSmoothMulticurve D.carrier :=
  ⟨fun h => ⟨h.1, (Checks.isMulticurveOf_isContractibleCurve_iff h.1).1 h⟩,
    fun h => (Checks.isMulticurveOf_isContractibleCurve_iff h.1).2 h.2⟩

/-- **The two forms of the set of links without trivial components.**  There is exactly one
bijection from the isotopy classes of smooth multicurves of a surface to its set `B^d` such that
the link diagrams in the class that belongs to `c` are the diagrams without vertices whose
underlying subsets are the members of `c`. -/
theorem existsUnique_equiv_basicDiagramClasses :
    ∃! e : SmoothMulticurveClass F ≃ basicDiagramClasses F,
      ∀ (c : SmoothMulticurveClass F) (D : SurfaceDiagram (∅ : Set F)),
        Quot.mk IsotopicB D = (e c : DiagramClass (∅ : Set F)) ↔
          D.crossings = ∅ ∧ D.carrier ∈ c := by
  have hiso : ∀ D D' : SurfaceDiagram (∅ : Set F),
      (Quot.mk IsotopicB D : DiagramClass (∅ : Set F)) = Quot.mk IsotopicB D' ↔ D.IsotopicB D' :=
    fun D D' => Quot.eq.trans isotopic_equivalence.eqvGen_iff
  -- a diagram for every class of multicurves
  have hex : ∀ c : SmoothMulticurveClass F, ∃ D : SurfaceDiagram (∅ : Set F),
      D.crossings = ∅ ∧ D.carrier ∈ c := fun c => by
    obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
    obtain ⟨D, rfl, h0⟩ := exists_carrier_eq_of_isSmoothMulticurve hC
    exact ⟨D, h0, hC, rfl⟩
  choose D₀ h0 hmem using hex
  have hD₀ : ∀ c, (D₀ c).IsMulticurve := fun c =>
    isMulticurve_iff_isSmoothMulticurve.2 ⟨h0 c, (hmem c).1⟩
  have key : ∀ (c : SmoothMulticurveClass F) (D : SurfaceDiagram (∅ : Set F)),
      D.IsotopicB (D₀ c) ↔ D.crossings = ∅ ∧ D.carrier ∈ c := fun c D => by
    obtain ⟨hC, hc⟩ := hmem c
    constructor
    · intro h
      obtain ⟨hD, hDC⟩ := isMulticurve_iff_isSmoothMulticurve.1 ((hD₀ c).of_isotopic h.symm)
      exact ⟨hD, hDC, ((SmoothMulticurveClass.mk_eq_mk_iff _ _).2
        ((isotopic_iff_smoothIsotopic hD (h0 c)).1 h)).trans hc⟩
    · rintro ⟨hD, hDC, h⟩
      exact (isotopic_iff_smoothIsotopic hD (h0 c)).2
        ((SmoothMulticurveClass.mk_eq_mk_iff hDC hC).1 (h.trans hc.symm))
  let f : SmoothMulticurveClass F → basicDiagramClasses F := fun c =>
    ⟨Quot.mk IsotopicB (D₀ c), D₀ c, hD₀ c, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c c' h
      obtain ⟨-, hC, hc⟩ := (key c' (D₀ c)).1 ((hiso _ _).1 (congrArg Subtype.val h))
      exact (hmem c).2.symm.trans hc
    · rintro ⟨_, D, hD, rfl⟩
      obtain ⟨hD0, hDC⟩ := isMulticurve_iff_isSmoothMulticurve.1 hD
      exact ⟨SmoothMulticurveClass.mk D.carrier hDC,
        Subtype.ext ((hiso _ _).2 ((key _ D).2 ⟨hD0, hDC, rfl⟩).symm)⟩
  refine ⟨Equiv.ofBijective f hf, fun c D => (hiso _ _).trans (key c D), fun e he => ?_⟩
  refine Equiv.ext fun c => Subtype.ext ?_
  exact ((he c (D₀ c)).2 ⟨h0 c, hmem c⟩).symm

end SharedLemmasB
