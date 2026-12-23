/-
Changes of the path of a vertex as changes of paths of the theory of regular paths.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnStrips
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.StripChanges

/-!
# Changes of the path of a vertex

The isomorphism of the Floer groups over the integers that a signed count of strips makes is, on the
signed complexes, the isomorphism of the two paths in the theory of regular paths.

## Main results

* `RefinedNotions.SignedNaturality.pathIso_own_hom_eq`: strips are the isomorphism of two paths.
* `RefinedNotions.SignedNaturality.officialHom_comp_pathIso`: changes of the path of a vertex.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality StatementNotions
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper withCircles)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {ε : n.diagram.Generator → ℤˣ} (hd : 0 < n.diagram.genus + 1 - 1)
  [Fact (1 ≤ (3 : ℝ≥0∞))] {W : C(n.diagram.Surface, Circle)}

/-- The diagram of a vertex as two families of circles on its surface. -/
abbrev ownDiagram (n : FloerVertex X .hat s) (hd : 0 < n.diagram.genus + 1 - 1) : PointedDiagram :=
  withCircles (isDiagramFamily_lower (AnalyticBridge.pointed n.diagram hd))
    (isDiagramFamily_upper (AnalyticBridge.pointed n.diagram hd))
    (AnalyticBridge.pointed n.diagram hd).crosses

/-- **The strips of a family of paths** for the circles of a vertex are the isomorphism of the two
paths. -/
theorem pathIso_own_hom_eq
    {r r' : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      (isDiagramFamily_lower _) (isDiagramFamily_upper _)
      (AnalyticBridge.pointed n.diagram hd).crosses (ownSurface n hd)}
    {N : ℝ → n.diagram.StructurePath} {T : ℝ}
    (hN : ∀ S, IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 S r.2.1 →
      IsLowRegularJoining (AnalyticBridge.data n.diagram hd) 3 S N r.2.1 r'.2.1 T)
    (hf : (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) r).IsMap
      (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) r')
        (matrixMap fun x y : n.diagram.spinGenerators s => strips (a := n.diagram.lower)
          (b := n.diagram.upper) (classTwist W {n.diagram.lower}) N n.diagram.basepoint x.1 y.1))
    (H : HasTranslateIsos (D := ownDiagram n hd) W (0 : Fin 1) {x | x.1 ∈ spinTuples s n.diagram
      (AnalyticBridge.pointed n.diagram hd).lower (AnalyticBridge.pointed n.diagram hd).upper})
    (hk hS) : ((signedTheory H hk hS).pathIso r r').hom = ClassComplex.hom _ hf := by
  obtain ⟨A, hA⟩ := (isDiagramMarking_refl (n := n.diagram) (hd := hd)).exists_data
  set S := {x : (ownDiagram n hd).Generator | x.1 ∈ spinTuples s n.diagram
      (AnalyticBridge.pointed n.diagram hd).lower (AnalyticBridge.pointed n.diagram hd).upper}
  have hN' := hN (markedGenerator (ownDiagram n hd) (ownSurface n hd) '' S) r.2.2.2
  have hK : IsLowRegularJoining (markedData (D := ownDiagram n hd) (ownSurface n hd) A) 3
      (markedGenerator (ownDiagram n hd) (ownSurface n hd) '' S) N r.2.1 r'.2.1 T :=
    ⟨hN'.joins, fun t => hA _ (hN'.isPath t), hN'.bot, hN'.top, hN'.members⟩
  have hm : (matrixMap fun x y : n.diagram.spinGenerators s => strips (a := n.diagram.lower)
      (b := n.diagram.upper) (classTwist W {n.diagram.lower}) N n.diagram.basepoint x.1 y.1) =
      surfaceStrips (X := ownSurface n hd) (ownDiagram n hd) W (0 : Fin 1) S N :=
    congrArg matrixMap (funext fun x => funext fun y => congrArg₂
      (strips (a := n.diagram.lower) (b := n.diagram.upper) (classTwist W {n.diagram.lower}) N
        n.diagram.basepoint) (markedGenerator_own hd x.1).symm (markedGenerator_own hd y.1).symm)
  exact (H.pathIso_hom_eq hk hS hK (hm ▸ hf)).trans (ClassComplex.hom_congr hm).symm

/-- **Changes of the path of a vertex.** -/
theorem officialHom_comp_pathIso
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    {J : n.diagram.StructurePath} {hJ : J ∈ GenericPaths n.diagram}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup { n with path := J, mem_generic := hJ } o}
    (he : IsSignedStripCount o n.path J e.toLinearMap)
    (H : HasTranslateIsos (D := ownDiagram n hd) W (0 : Fin 1) {x | x.1 ∈ spinTuples s n.diagram
      (AnalyticBridge.pointed n.diagram hd).lower (AnalyticBridge.pointed n.diagram hd).upper})
    (hk hS) :
    officialHom (n' := { n with path := J, mem_generic := hJ }) e ≫
        (ownIso (n := { n with path := J, mem_generic := hJ }) hd h).hom =
      (ownIso hd h).hom ≫ ((signedTheory H hk hS).pathIso (ownPath n hd)
        (ownPath { n with path := J, mem_generic := hJ } hd)).hom := by
  obtain ⟨N, T, hN, hf, e'⟩ := exists_strips_comp_ownIso hd h he
  exact e'.trans (congrArg ((ownIso hd h).hom ≫ ·) (pathIso_own_hom_eq hd (r := ownPath n hd)
    (r' := ownPath { n with path := J, mem_generic := hJ } hd) (fun S _ => hN S) hf H hk hS).symm)

end RefinedNotions.SignedNaturality
