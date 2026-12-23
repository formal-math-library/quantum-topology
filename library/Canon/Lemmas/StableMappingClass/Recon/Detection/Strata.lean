/-
Strata of an orbifold and the star strata of the moduli spaces.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Facts

/-!
# Strata

The detection of classes on the moduli spaces of stable curves adds to an open set one stratum at
a time: the image of a space which in the charts is a linear subspace, with the rest of the chart
in the open set.  For the detection these are the star strata: a central vertex of large genus
with a distinguished leg, every edge at that vertex, the central curve smooth and the other ones
arbitrary stable curves.

## Main definitions

* `StableMappingClass.Recon.IsLinearStratum π W e`: the image of `π` is a stratum of codimension
  `e` on top of `W`.
* `StableMappingClass.Recon.HasEulerClass π W e E`: a class vanishing on `W` with pull-back a
  non-zero multiple of `E`.
* `StableMappingClass.Recon.IsStarGraph Γ G q`: the star graphs.
* `StableMappingClass.Recon.starDomain`, `StableMappingClass.Recon.starMap`: their strata.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli Set

universe u

noncomputable section

namespace StableMappingClass.Recon

section General

variable {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]

/-- Every point of the image of `π` has a chart of dimension `d` in which the image is the common
zero set of `e` independent functionals, the rest of the chart lying in `W`. -/
structure IsLinearStratum (π : C(P, X)) (W : Set X) (d e : ℕ) : Prop where
  disjoint : Disjoint (range π) W
  exists_chart : ∀ x ∈ range π, ∃ (c : OrbifoldChart d X)
    (ℓ : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ)), c.toFun 0 = x ∧ Function.Surjective ℓ ∧
      c.target ⊆ W ∪ range π ∧ ∀ v ∈ c.source, c.toFun v ∈ range π ↔ ℓ v = 0

/-- A class of degree `2 e` vanishing on `W` whose pull-back is a non-zero multiple of `E`. -/
def HasEulerClass (π : C(P, X)) (W : Set X) (e : ℕ) (E : ComplexCohomology P) : Prop :=
  ∃ (T : ComplexCohomology X) (c : ℂ), c ≠ 0 ∧ IsPureDegree (2 * e) T ∧
    ComplexCohomology.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)) T = 0 ∧
    ComplexCohomology.pullback π T = c • E

/-- Multiplication by `E` is injective on the classes of degree `j`. -/
def IsInjectiveMulAt (E : ComplexCohomology P) (j : ℕ) : Prop :=
  ∀ z, IsPureDegree j z → E * z = 0 → z = 0

end General

/-- A star graph with central genus at least `G`: every edge has an end at the vertex of the leg
`q`. -/
structure IsStarGraph {g n : ℕ} (Γ : StableGraph g n) (G : ℕ) (q : Fin n) : Prop where
  genus_le : G ≤ Γ.genus (Γ.legVertex q)
  endVertex_eq : ∀ k, Γ.endVertex k false = Γ.legVertex q ∨ Γ.endVertex k true = Γ.legVertex q

variable (M : ModuliIntersectionData.{1}) {g n : ℕ} (Γ : StableGraph g n) (q : Fin n)

/-- The dimension of the centre. -/
def starDim : ℕ :=
  3 * Γ.genus (Γ.legVertex q) + Γ.valence (Γ.legVertex q) - 3

/-- The curves at the vertices with the central one smooth. -/
def starDomain : Set (∀ v, M.space (Γ.genus v) (Γ.valence v)) :=
  {x | x (Γ.legVertex q) ∈ (M.toModularGluingData.boundary _ _)ᶜ}

/-- The inclusion of these curves. -/
def starInclusion : C(starDomain M Γ q, ∀ v, M.space (Γ.genus v) (Γ.valence v)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The gluing map on these curves. -/
def starMap : C(starDomain M Γ q, M.space g n) :=
  (M.glueGraph Γ).comp (starInclusion M Γ q)

/-- The projection to a vertex. -/
def starProjection (v : Fin Γ.numVertices) :
    C(starDomain M Γ q, M.space (Γ.genus v) (Γ.valence v)) :=
  ⟨fun x => x.1 v, (continuous_apply v).comp continuous_subtype_val⟩

end StableMappingClass.Recon
