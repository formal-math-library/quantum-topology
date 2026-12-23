/-
Pushing the framing of a ribbon graph forward under a map that fixes its strands.
-/
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Pushing a framing forward

A smooth map of the manifold that fixes the strands of a ribbon graph, keeps their framings off the
strands and does not change them at the coupons gives the graph new framings.

## Main definitions

* `Links5.RibbonRelation.FixesStrands`: the maps.
* `Links5.RibbonRelation.pushFraming`: the graph with the new framings.

## Main results

* `Links5.RibbonRelation.mem_ribbons_pushFraming`
-/

universe u v w

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (EmbeddedRibbonGraph TangleEnd)
open Canon.Skein (RibbonPicture RibbonPoint)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The map `f` fixes the strands of the graph, keeps the framings independent of them, and does not
change the framings at the coupons. -/
structure FixesStrands (T : EmbeddedRibbonGraph κ Coupon I M) (f : M → M) : Prop where
  smooth : ContMDiff I I ∞ f
  apply_curve : ∀ e, ∀ t ∈ T.domain e, f (T.curve e t) = T.curve e t
  independent : ∀ e, ∀ t ∈ T.domain e, LinearIndependent ℝ
    ![T.velocity e t, (mfderiv I I f (T.curve e t) (T.band e t).2 : E)]
  ends : ∀ i (b : Fin 2) q, T.endpoint (i, b) = Sum.inl q →
    (mfderiv I I f (T.edge i ((b : ℕ) : ℝ)).proj (T.edge i ((b : ℕ) : ℝ)).2 : E) =
      (T.edge i ((b : ℕ) : ℝ)).2

variable {T : EmbeddedRibbonGraph κ Coupon I M} {f : M → M} (h : FixesStrands T f)

/-- The framed point with its vector pushed forward and its place kept. -/
def pushVector (f : M → M) (b : TangentBundle I M) : TangentBundle I M :=
  ⟨b.proj, (mfderiv I I f b.proj b.2 : E)⟩

omit [IsManifold I ∞ M] in
/-- At a fixed point the vector is pushed forward by the tangent map. -/
theorem pushVector_eq {b : TangentBundle I M} (hb : f b.proj = b.proj) :
    pushVector f b = tangentMap I I f b :=
  Bundle.TotalSpace.ext hb.symm HEq.rfl

include h in
/-- The new framings are smooth. -/
theorem FixesStrands.contMDiffOn (e : T.Strand) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t => pushVector f (T.band e t)) (T.domain e) :=
  ((h.smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
    (T.contMDiffOn_band e)).congr fun t ht => pushVector_eq (h.apply_curve e t ht)

/-- The graph with the framings pushed forward. -/
def pushFraming : EmbeddedRibbonGraph κ Coupon I M where
  numLoops := T.numLoops
  numEdges := T.numEdges
  numCoupons := T.numCoupons
  numEnds := T.numEnds
  loop i t := pushVector f (T.loop i t)
  edge i t := pushVector f (T.edge i t)
  coupon := T.coupon
  loopColour := T.loopColour
  edgeColour := T.edgeColour
  label := T.label
  endpoint := T.endpoint
  isFramedLinkBand :=
    { smooth := fun i => contMDiffOn_univ.1 (h.contMDiffOn (.inl i))
      periodic := fun i t => congrArg (pushVector f) (T.isFramedLinkBand.periodic i t)
      injective := T.isFramedLinkBand.injective
      independent := fun i t => by
        have := h.independent (.inl i) t (mem_univ t)
        rwa [EmbeddedRibbonGraph.velocity, show T.domain (.inl i) = univ from rfl,
          mfderivWithin_univ] at this }
  smooth_edge i := h.contMDiffOn (.inr i)
  independent_edge i t ht := h.independent (.inr i) t ht
  smooth_coupon := T.smooth_coupon
  immersed_coupon := T.immersed_coupon
  injOn_edge := T.injOn_edge
  injOn_coupon := T.injOn_coupon
  loop_ne_edge := T.loop_ne_edge
  loop_notMem_coupon := T.loop_notMem_coupon
  edge_notMem_coupon := T.edge_notMem_coupon
  end_notMem_coupon := T.end_notMem_coupon
  attached i b c p hb := by
    obtain ⟨h1, h2, h3, a, e, ha, hae, hv, hn⟩ := T.attached i b c p hb
    exact ⟨h1, h2, h3, a, e, ha, hae, hv, (h.ends i b _ hb).trans hn⟩

/-- The points of the new graph are those of the graph with the framing vectors pushed forward. -/
theorem mem_ribbons_pushFraming {d : RibbonPoint κ I M} :
    d ∈ (RibbonPicture.ofGraph (pushFraming h)).ribbons ↔
      ∃ d₀ ∈ (RibbonPicture.ofGraph T).ribbons,
        d = (pushVector f d₀.framed, d₀.direction, d₀.colour) := by
  constructor
  · rintro ⟨e, t, ht, r, hr, rfl⟩
    exact ⟨_, ⟨e, t, ht, r, hr, rfl⟩, by rcases e with i | i <;> rfl⟩
  · rintro ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩
    exact ⟨e, t, ht, r, hr, by rcases e with i | i <;> rfl⟩

end Links5.RibbonRelation

end
