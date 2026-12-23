/-
Morphisms to the objects of families of circles with one more circle on a torus.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTheory

/-!
# Bend morphisms

A system of families of circles is carried to one on the surface with a torus in the place of a
disc.  In a theory of necks the object of a vertex off the disc is compared with those of the
vertices of the other system: over short necks the morphism is `x ↦ x × {c}`, where `c` is the
crossing of the coordinate circles of the torus.

## Main definitions

* `RefinedNotions.SignedNaturality.NeckTheory.IsBendNear`: the morphisms near one path.
* `RefinedNotions.SignedNaturality.NeckTheory.IsBendHom`: the morphisms.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C]

/-- A morphism before an identification, and one that is an identification between them. -/
theorem CircleTheory.comp_vertexIso_eq (K : CircleTheory f m C) {S : TupleSystem E}
    {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
    {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
    {u u' : CircleVertex m f S Q a₀ b₀} {t : K.complex u ⟶ K.complex u'}
    (h : (K.vertexIso hQ hR u u').hom = t) (v : CircleVertex m f S Q a₀ b₀) {A : C}
    (b : A ⟶ K.complex u) :
    b ≫ (K.vertexIso hQ hR u v).hom = (b ≫ t) ≫ (K.vertexIso hQ hR u' v).hom := by
  rw [Category.assoc, ← h, K.vertexIso_comp]

namespace NeckTheory

variable {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C} (B : NeckTheory hc K K') {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀') {u : CircleVertex m f S Q a₀ b₀}
  (hu : u.IsGood N)

/-- For the regular paths near the path `R` of the data `A` the morphism `g` from the object of `u`
to that of `v` is the map `x ↦ x × {c}`, followed by the identification. -/
def IsBendNear (A : AnalyticData (hu.place.model hc)) {X : MarkedSurface (N.model hc).Surface}
    (R : EndomorphismPath 𝓘(ℝ, Fin (N.model hc).d → ℂ)
      (SymmetricProductSpace X.Carrier (N.model hc).d))
    (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') (g : K.complex u ⟶ K'.complex v) :
    Prop :=
  ∃ O ∈ 𝓝 R, ∀ q : LowPath A 3 (hu.gens S') X, q.1 ∈ O →
    ∃ b, B.IsNeck (AngleTorus.mk 1 1) u.path (hu.bend hB ⟨A, q⟩).path b ∧
      g = b ≫ (K'.vertexIso hQ' hR' (hu.bend hB ⟨A, q⟩) v).hom

/-- For all short necks over the path `J` on the marked surface `Z`, the morphism `g` from the
object of `u` to that of `v` is the map `x ↦ x × {c}`, followed by the identification. -/
def IsBendOver (Z : MarkedSurface E.Surface)
    (J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Z.Carrier E.d))
    (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') (g : K.complex u ⟶ K'.complex v) :
    Prop :=
  ∀ U ∈ 𝓝 (AngleTorus.mk 1 1), ∀ (κ : ℝ≥0), ∀ l ∈ Ioc (0 : ℝ) 1, ∀ P, IsTorusStructure P →
    ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ (X : MarkedSurface (N.model hc).Surface) R,
      IsNeckOver (Z := Z) hu.place hc u.path.1 J U κ l P b X R →
        ∀ A : AnalyticData (hu.place.model hc),
          (markedData (D := hu.place.model hc) X A).IsPath R →
            B.IsBendNear hB hQ' hR' hu A R v g

/-- **Bend morphisms**: the morphism `g` to the object of the vertex `v` is the map `x ↦ x × {c}`
for all short necks over the vertex `u`, followed by the identification. -/
def IsBendHom (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀')
    (g : K.complex u ⟶ K'.complex v) : Prop :=
  B.IsBendOver hB hQ' hR' hu u.surface u.path.2.1 v g

end NeckTheory

end RefinedNotions.SignedNaturality
