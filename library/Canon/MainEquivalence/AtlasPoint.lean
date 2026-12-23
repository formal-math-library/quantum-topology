import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory
import Canon.Lemmas.MainEquivalence.DeepBundles.FirstCohomology
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints

/-!
# Atlases of twisted points

Let `P → M` be a retraction of affine groups with a unipotent kernel, and `F` a family of torsors
under `M` on a curve with two charts. The torsors under `P` above `F` are glued by twisted points
over the overlap, and two of them give isomorphic torsors if they differ by twisted points over the
charts. A family of twisted points is an atlas if the isomorphisms with each other torsor form an
affine space.

## Main definitions

* `MainEquivalence.IsCohomologyPresentation`: sections over the overlap that span the first
  cohomology, with coordinates for their relations.
* `MainEquivalence.IsAtlasPoint`: atlases of twisted points.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra LanglandsSpectral
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {i : H →ₐc[k] L} {r : L →ₐc[k] H} {C : TwoChartCurve k}

/-- A family `b` of sections over the overlap spans the first cohomology of a bundle, and `κ` are
coordinates for its relations: sections over the charts and coefficients are determined by the
section over the overlap that they give and by the values of `κ`, and both are arbitrary. -/
def IsCohomologyPresentation {R : Type u} [CommRing R] [Algebra k R] (T : TwoChartTorsor L C R)
    {n : ℕ} (c : Fin n → Fin n → L) {a m : ℕ} (b : Fin a → T.P.rows c)
    (κ : ((T.P₀.rows c × T.P₁.rows c) × (Fin a → R)) →ₗ[R] (Fin m → R)) : Prop :=
  Function.Bijective (((T.cechBase c 0).coprod (Fintype.linearCombination R b)).prod κ)

/-- A twisted point `s` over the overlap of a family `U` above `F` is an *atlas* with the
coordinates `K` if for every family `D` above `F` the maps `U ⟶ D` that carry `s` to a given twisted
point, up to twisted points over the charts, form an affine space with the coordinates `K`. -/
structure IsAtlasPoint {F U : ChartFamily L C} (u : F ⟶ U) (s : twistedPoints i r U.family.P)
    {J : Type} (K : ∀ D : ChartFamily L C, (U ⟶ D) → twistedPoints i r D.family.P₀ →
      twistedPoints i r D.family.P₁ → J → D.base) : Prop where
  map_coord {D D' : ChartFamily L C} (w : D ⟶ D') (ψ : U ⟶ D)
    (g₀ : twistedPoints i r D.family.P₀) (g₁ : twistedPoints i r D.family.P₁) (j : J) :
    K D' (ψ ≫ w) (mapTwisted w.map.hom₀ g₀) (mapTwisted w.map.hom₁ g₁) j =
      w.base.hom (K D ψ g₀ g₁ j)
  existsUnique (D : ChartFamily L C) (φ : F ⟶ D) (g : twistedPoints i r D.family.P)
    (z : J → D.base) :
    ∃! p : (U ⟶ D) × twistedPoints i r D.family.P₀ × twistedPoints i r D.family.P₁,
      (u ≫ p.1 = φ ∧ mapTwisted D.family.ι₀ p.2.1 * mapTwisted p.1.map.homOverlap s =
        g * mapTwisted D.family.ι₁ p.2.2) ∧ K D p.1 p.2.1 p.2.2 = z

end MainEquivalence

end
