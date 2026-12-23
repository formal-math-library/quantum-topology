/-
Objects of the paths over all complex structures, and the identifications between them.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.Transport

/-!
# Theories of paths

A theory of paths of a pointed diagram has an object of a category for each path over each complex
structure of the surface and coherent isomorphisms between the objects over one complex structure,
both locally constant along continuous paths.  Then the objects over all complex structures are
identified with each other without monodromy, and maps between two theories that are locally
constant commute with these identifications.

## Main definitions

* `RefinedNotions.SignedNaturality.PathTheory`: the objects and isomorphisms.
* `RefinedNotions.SignedNaturality.PathTheory.transport`: the identifications.

## Main results

* `RefinedNotions.SignedNaturality.PathTheory.transport_trans`: the identifications compose.
* `RefinedNotions.SignedNaturality.PathTheory.transport_eq_pathIso`: over one complex structure they
  are the isomorphisms of the theory.
* `RefinedNotions.SignedNaturality.PathTheory.transport_eq_eqToIso`: along continuous paths they are
  identities.
* `RefinedNotions.SignedNaturality.PathTheory.transport_comp`: locally constant maps are natural.
-/

open CategoryTheory Set Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality (PathDatum IsContinuousDatum basePath exists_basePath
  exists_lowPath_family exists_symm_trans_eq symm_trans_comp_eq)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- A *theory of paths* with values in the category `C`: objects for the paths of all data over all
marked surfaces and coherent isomorphisms between the objects over one marked surface, locally
constant along continuous paths. -/
structure PathTheory (S : Set D.Generator) (C : Type u) [Category.{v} C] where
  /-- The object of a path. -/
  obj {X : MarkedSurface D.Surface} (r : PathDatum S X) : C
  /-- The isomorphism of two paths over one marked surface. -/
  pathIso {X : MarkedSurface D.Surface} (r r' : PathDatum S X) : obj r ≅ obj r'
  pathIso_trans {X : MarkedSurface D.Surface} (r r' r'' : PathDatum S X) :
    pathIso r r' ≪≫ pathIso r' r'' = pathIso r r''
  eventually_pathIso_eq {c : ℝ → MarkedSurface D.Surface} {r r' : ∀ t, PathDatum S (c t)} :
    IsContinuousDatum c r → IsContinuousDatum c r' → ∀ᶠ t in 𝓝 0,
      (⟨(obj (r t), obj (r' t)), pathIso (r t) (r' t)⟩ : Σ Z : C × C, Z.1 ≅ Z.2) =
        ⟨(obj (r 0), obj (r' 0)), pathIso (r 0) (r' 0)⟩

namespace PathTheory

variable {S : Set D.Generator} {C : Type u} [Category.{v} C] (F : PathTheory S C)

/-- The coherent family of the objects. -/
def family : CoherentFamily (MarkedSurface D.Surface) C where
  Datum := PathDatum S
  obj := F.obj
  iso := F.pathIso
  iso_trans := F.pathIso_trans
  IsContinuous := IsContinuousDatum
  eventually_iso_eq := F.eventually_pathIso_eq

variable (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)

include hk hS hord

/-- Smooth families of marked surfaces are plots. -/
theorem isPlot_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : E → MarkedSurface D.Surface} (hX : IsSurfaceFamily univ fun b => (X b).map) :
    F.family.IsPlot X := by
  have m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  exact FurtherProofs.FloerNaturality.isPlot_pathFamily m .minus hk hS hord hX

/-- Every marked surface is joined to the surface of the diagram. -/
theorem isCone_family : F.family.IsCone (MarkedSurface.refl D.Surface) fun Z t => Z.cone t :=
  have m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  have h := FurtherProofs.FloerNaturality.isCone_pathFamily m .minus hk hS hord
  ⟨h.zero, h.one, h.isPlot⟩

/-- The identifications with the object of the path over the surface of the diagram. -/
def baseIso {X : MarkedSurface D.Surface} (r : PathDatum S X) :
    F.obj (basePath hk hS hord) ≅ F.obj r :=
  ((F.isCone_family hk hS hord).exists_isConeIso (basePath hk hS hord)).choose X r

/-- They are compatible along the canonical paths. -/
theorem isConeIso_baseIso : CoherentFamily.IsConeIso (F.isCone_family hk hS hord)
    (basePath hk hS hord) fun _ r => F.baseIso hk hS hord r :=
  ((F.isCone_family hk hS hord).exists_isConeIso (basePath hk hS hord)).choose_spec

variable {X Y Z : MarkedSurface D.Surface}

/-- **The identification of two paths** over any marked surfaces. -/
def transport (r : PathDatum S X) (q : PathDatum S Y) : F.obj r ≅ F.obj q :=
  (F.baseIso hk hS hord r).symm ≪≫ F.baseIso hk hS hord q

/-- The identifications compose. -/
theorem transport_trans (r : PathDatum S X) (q : PathDatum S Y) (p : PathDatum S Z) :
    F.transport hk hS hord r q ≪≫ F.transport hk hS hord q p = F.transport hk hS hord r p := by
  simp [transport]

/-- Over one marked surface the identifications are the isomorphisms of the theory. -/
theorem transport_eq_pathIso (r q : PathDatum S X) :
    F.transport hk hS hord r q = F.pathIso r q := by
  have h := CoherentFamily.IsConeIso.trans_iso (hcone := F.isCone_family hk hS hord)
    (F.isConeIso_baseIso hk hS hord) r q
  rw [transport]
  exact (congrArg ((F.baseIso hk hS hord r).symm ≪≫ ·) h.symm).trans (Iso.symm_self_id_assoc _ _)

/-- **Along continuous paths** over a curve of marked surfaces the objects are equal and the
identifications are identities. -/
theorem transport_eq_eqToIso {c : ℝ → MarkedSurface D.Surface} {r : ∀ t, PathDatum S (c t)}
    (hr : ∀ t₀, IsContinuousDatum (fun t => c (t₀ + t)) fun t => r (t₀ + t)) (t t' : ℝ) :
    ∃ h : F.obj (r t) = F.obj (r t'), F.transport hk hS hord (r t) (r t') = eqToIso h := by
  have hc : IsSurfaceFamily univ fun t => (c t).map := by
    obtain ⟨A, q, -, hq⟩ := hr 0
    have key : ∀ c' : ℝ → MarkedSurface D.Surface, c' = c →
        (IsSurfaceFamily univ fun t => (c' t).map) → IsSurfaceFamily univ fun t => (c t).map := by
      rintro _ rfl h
      exact h
    exact key _ (funext fun t => congrArg c (zero_add t)) hq.isSurfaceFamily
  exact exists_symm_trans_eq (CoherentFamily.IsConeIso.eq_of_isContinuous
    (hcone := F.isCone_family hk hS hord) (F.isConeIso_baseIso hk hS hord)
    (exists_basePath hk hS hord).choose_spec
    (F.isPlot_family hk hS hord (X := fun b : ℝ × ℝ => (c b.1).cone b.2)
      (univ_prod_univ ▸ MarkedSurface.isSurfaceFamily_cone hc)) hr t t')

omit hk hS hord in
/-- **Locally constant maps commute with the identifications.** -/
theorem transport_comp {N : ℕ} {M : MultiDiagram N} {i j i' j' : Fin N} {hij : i ≠ j}
    {hij' : i' ≠ j'} {S : Set (M.Generator i j)} {S' : Set (M.Generator i' j')}
    {F : PathTheory (D := M.pair i j hij) S C} {G : PathTheory (D := M.pair i' j' hij') S' C}
    (hk : M.k = 1) (hS : IsClassClosed (M.pair i j hij) S)
    (hord : HasDomainOrder (M.pair i j hij) S) (hS' : IsClassClosed (M.pair i' j' hij') S')
    (hord' : HasDomainOrder (M.pair i' j' hij') S')
    {φ : ∀ (Z : MarkedSurface M.Surface) (r : PathDatum (D := M.pair i j hij) S Z)
      (q : PathDatum (D := M.pair i' j' hij') S' Z), F.obj r ⟶ G.obj q}
    (hφ : F.family.IsCoherentMap G.family φ) {X Y : MarkedSurface M.Surface}
    (r : PathDatum (D := M.pair i j hij) S X) (r' : PathDatum (D := M.pair i j hij) S Y)
    (q : PathDatum (D := M.pair i' j' hij') S' X) (q' : PathDatum (D := M.pair i' j' hij') S' Y) :
    (F.transport hk hS hord r r').hom ≫ φ Y r' q' =
      φ X r q ≫ (G.transport hk hS' hord' q q').hom :=
  symm_trans_comp_eq
    (hφ.comp_coneIso (hF := F.isCone_family hk hS hord) (hG := G.isCone_family hk hS' hord')
      (F.isConeIso_baseIso hk hS hord) (G.isConeIso_baseIso hk hS' hord') X r q)
    (hφ.comp_coneIso (hF := F.isCone_family hk hS hord) (hG := G.isCone_family hk hS' hord')
      (F.isConeIso_baseIso hk hS hord) (G.isConeIso_baseIso hk hS' hord') Y r' q')

end PathTheory

end RefinedNotions.SignedNaturality
