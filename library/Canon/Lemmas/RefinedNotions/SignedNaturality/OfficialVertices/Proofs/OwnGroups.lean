/-
The Floer groups over the integers of vertices, read on their own surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SurfaceTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.GroupReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlacedMarking

/-!
# Floer groups on their own surfaces

The circles of a vertex of a based manifold are families of circles on its surface, and its path is
one for these families.  In a theory of surfaces its Floer group over the integers, for a system of
orientations with the absolute signs, is the object of this path.  The isomorphisms of the steps on
one embedded surface are then the changes of paths and of circles of the theory.

## Main definitions

* `RefinedNotions.SignedNaturality.ownPath`: the path of a vertex.
* `RefinedNotions.SignedNaturality.OwnGroups`: the Floer groups as objects of a theory of surfaces.
-/

open CategoryTheory Set FloerAnalysis FurtherTheory.FloerNaturality HeegaardFloer
open FurtherProofs.FloerNaturality FarFloer.ContactIndependence StatementNotions
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- The surface of a vertex, marked by itself. -/
abbrev ownSurface (n : FloerVertex X .hat s) (hd : 0 < n.diagram.genus + 1 - 1) :
    MarkedSurface (AnalyticBridge.pointed n.diagram hd).Surface :=
  (isDiagramMarking_refl (n := n.diagram) (hd := hd)).surface

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The path of a vertex** for its circles, over its own surface. -/
def ownPath (n : FloerVertex X .hat s) (hd : 0 < n.diagram.genus + 1 - 1) :
    CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      (isDiagramFamily_lower _) (isDiagramFamily_upper _)
      (AnalyticBridge.pointed n.diagram hd).crosses (ownSurface n hd) :=
  (isDiagramMarking_refl (n := n.diagram) (hd := hd)).vertexDatum _

/-- The Floer groups over the integers of the vertices of a based manifold, for systems with the
absolute signs, *as objects of a theory of surfaces*: those of the paths of the vertices.  The
isomorphisms of the steps on one embedded surface are changes of the path and of the circles, and
diffeomorphisms carry the paths along. -/
structure OwnGroups (T : SurfaceTheory .hat SignedGroup.{0}) (s : X.SpinClass) where
  /-- The Floer group of a vertex is the object of its path. -/
  iso {n : FloerVertex X .hat s} {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
    (hd : 0 < n.diagram.genus + 1 - 1) : officialGroup n o ≅
      (T.on (AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) 0).obj (ownPath n hd)
  /-- Equivalent systems of orientations. -/
  signs {n : FloerVertex X .hat s} {o o' : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
    (ho' : IsAbsoluteFor s o') {ε : n.diagram.Generator → ℤˣ}
    (hε : DifferBySigns o o' (n.diagram.spinGenerators s) ε)
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o'}
    (he : IsInducedBySignedRelation (fun x y => x = y) ε o o' .hat n.path n.path
      (n.diagram.spinGenerators s) (n.diagram.spinGenerators s) e.toLinearMap)
    (hd : 0 < n.diagram.genus + 1 - 1) : officialHom e ≫ (iso ho' hd).hom = (iso ho hd).hom
  /-- Diffeomorphisms of the manifold. -/
  diffeomorphism {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    {δ : BasedDiffeomorphism X X} {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk : IsTransport δ.toDiffeomorph n.diagram n.path n'.diagram n'.path k)
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : ∀ x, Carries k x (Φ x)) (hi : IsImageOrientation Φ n.path n'.path o o')
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap)
    {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
    {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface} (hΨ : ∀ p, Ψ p = k p)
    (h : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ (ownPath n hd) (ownPath n' hd')) {hκ} :
    officialHom e ≫ (iso ho' hd').hom = (iso ho hd).hom ≫ T.carry (0 : Fin 1) (0 : Fin 1) h hκ
  /-- Changes of the path. -/
  count {n : FloerVertex X .hat s} {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
    {J : n.diagram.StructurePath} {hJ : J ∈ GenericPaths n.diagram}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup { n with path := J, mem_generic := hJ } o}
    (he : IsSignedStripCount o n.path J e.toLinearMap) {hd : 0 < n.diagram.genus + 1 - 1} {hk hS} :
    officialHom (n' := { n with path := J, mem_generic := hJ }) e ≫
        (iso (n := { n with path := J, mem_generic := hJ }) ho hd).hom =
      (iso ho hd).hom ≫ ((T.on (AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) 0).pathIso hk hS
        (ownPath n hd) (ownPath { n with path := J, mem_generic := hJ } hd)).hom
  /-- Small changes of the complex structure of the surface and of the path, along which the system
  of orientations is carried: a morphism that commutes with changes of the upper circles. -/
  unchanged {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    (hs : AreJoinedBySmallChanges .hat s n.path n'.path)
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram k)
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : IsIdentificationOver k Φ) (hi : IsTransportedImage Φ n.path n'.path o o')
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap)
    {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
    {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface} (hΨ : ∀ p, Ψ p = k p)
    {Z : MarkedSurface (AnalyticBridge.pointed n.diagram hd).Surface}
    {q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      (isDiagramFamily_lower _) (isDiagramFamily_upper _)
      (AnalyticBridge.pointed n.diagram hd).crosses Z}
    (h : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) {hκ} :
    ∃ g, officialHom e ≫ (iso ho' hd').hom =
        (iso ho hd).hom ≫ g ≫ T.carry (0 : Fin 1) (0 : Fin 1) h hκ ∧
      ∀ {c} {hc : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) c} {hx}
        (H : IsSided (E := AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) .hat
          (spinTuples s n.diagram) ![n.diagram.lower, n.diagram.upper, c] {0} {1, 2}) {hk hS hord}
        (r : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
          (isDiagramFamily_lower _) hc hx (ownSurface n hd))
        (r' : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
          (isDiagramFamily_lower _) hc hx Z),
        g ≫ (T.on _ (0 : Fin 1) 0).upperHom H q r' =
          (T.on _ (0 : Fin 1) 0).upperHom H (ownPath n hd) r ≫
            ((T.on _ (0 : Fin 1) 0).transport hk hS hord r r').hom
  /-- Changes of the upper circles. -/
  upper {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsSignedUpperMap σ o o' e.toLinearMap)
    {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
    {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
    (hΨ : ∀ p, Ψ p = σ.surfaceEquiv p)
    {hc : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) σ.third} {hx}
    (H : IsSided (E := AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) .hat
      (spinTuples s n.diagram) ![n.diagram.lower, n.diagram.upper, σ.third] {0} {1, 2})
    {q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      (isDiagramFamily_lower _) hc hx (ownSurface n hd)}
    (h : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) {hκ} :
    officialHom e ≫ (iso ho' hd').hom = (iso ho hd).hom ≫
      (T.on _ (0 : Fin 1) 0).upperHom H (ownPath n hd) q ≫ T.carry (0 : Fin 1) (0 : Fin 1) h hκ
  /-- Changes of the lower circles. -/
  lower {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsSignedLowerMap σ o o' e.toLinearMap)
    {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
    {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
    (hΨ : ∀ p, Ψ p = σ.surfaceEquiv p)
    {hc : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) σ.third} {hx}
    (H : IsSided (E := AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) .hat
      (spinTuples s n.diagram) ![σ.third, n.diagram.lower, n.diagram.upper] {0, 1} {2})
    {q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      hc (isDiagramFamily_upper _) hx (ownSurface n hd)}
    (h : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) {hκ} :
    officialHom e ≫ (iso ho' hd').hom = (iso ho hd).hom ≫
      (T.on _ (0 : Fin 1) 0).lowerHom H (ownPath n hd) q ≫ T.carry (0 : Fin 1) (0 : Fin 1) h hκ

end RefinedNotions.SignedNaturality
