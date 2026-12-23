/-
Surgery presentations of a ribbon graph and surgery presentations of a manifold.
-/
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.Export.CGP.SpherePresentation
import Canon.Lemmas.FurtherTheory.ChargeChern.CoordinateTube
import Canon.Lemmas.Manifold3.SurgeryGroupLink

/-!
# Surgery presentations of a ribbon graph and of its manifold

A surgery presentation of a ribbon graph `T` in an oriented 3-manifold `(M, o)` is drawn as one
diagram, with annuli over the components of the framed link.  A surgery presentation of the
manifold alone is an integer-framed link with a map of the 3-sphere to `M`.  The first contains the
second, the framings being the linking numbers of the components with their parallels, and a
manifold that has one of the second kind has one of the first kind for each of its ribbon graphs.

## Main results

* `SharedLemmasB.SurgeryPresentations.isSurgeryPresentation_iff`: what the diagram adds.
* `SharedLemmasB.SurgeryPresentations.exists_surgeryPresentation`: the presentation of the manifold.
* `SharedLemmasB.SurgeryPresentations.exists_isSurgeryPresentation`: back, for every ribbon graph.
-/

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.SurgeryPresentations

open Metric

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- A surgery presentation of a ribbon graph on a framed link is a surgery map of that framed link
together with a diagram whose annuli are the link with the bands of the tube, and whose other
ribbons and coupons are carried onto the graph. -/
theorem isSurgeryPresentation_iff
    {F : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Tb : Knot.Tube F.toLink}
    (hF : ∀ i, (Tb.corePair i).sphereLinkingNumber 0 1 = F.framing i) :
    CGP.IsSurgeryPresentation Tb φ Λ κ T ↔
      Export.IsSurgeryAlong F Tb o φ ∧ Function.Injective κ ∧
        (∀ i, Λ.graph.annular (κ i) = true ∧ Λ.graph.dir (κ i) = true ∧
          CGP.IsAnnulusOf (fun x => Tb i x) Λ (κ i)) ∧
        T.figure = RibbonGraphB.Figure.image I (φ ∘ CGP.sphereChart)
          ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) :=
  ⟨fun h => ⟨⟨hF, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- A surgery presentation of a ribbon graph in `(M, o)` gives a surgery presentation of `(M, o)`:
the same link, framed by the parallels of the tube, and the same map. -/
theorem exists_surgeryPresentation
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    (h : CGP.IsSurgeryPresentation Tb φ Λ κ T) :
    ∃ P : Export.SurgeryPresentation o, P.glue = φ ∧ ∃ e : Fin P.components ≃ Fin n,
      (∀ i t, P.link.toLink i t = L (e i) t) ∧
      ∀ i, P.link.framing i = (Tb.corePair (e i)).sphereLinkingNumber 0 1 :=
  ⟨⟨n, ⟨L, fun i => (Tb.corePair i).sphereLinkingNumber 0 1⟩, φ, Tb, fun _ => rfl, h.1⟩, rfl,
    Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩

end SharedLemmasB.SurgeryPresentations

namespace SharedLemmasB.SurgeryPresentations

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A manifold with a surgery presentation has one for each of its ribbon graphs: it is compact and
connected. -/
theorem exists_isSurgeryPresentation (P : Export.SurgeryPresentation o)
    (T : RibbonGraphB.InManifold C o) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
        RibbonGraphB.Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons), CGP.IsSurgeryPresentation Tb φ Λ κ T := by
  obtain ⟨Tb, -, h⟩ := P.exists_isSurgeryAlong
  have := h.1
  have := h.compactSpace_and_metrizableSpace.1
  obtain ⟨hM, hTb, h', r, s, he, hes, ho, hhs, hho, hcov, hdet, hglue, -⟩ := h
  have hD : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) Tb 0 1 o :=
    ⟨hM, hTb, _, h', r, s, he, hes, ho, hhs, hho, hcov, hdet, hglue⟩
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hD.pathConnectedSpace
  exact CGP.exists_isSurgeryPresentation T

end SharedLemmasB.SurgeryPresentations

end
