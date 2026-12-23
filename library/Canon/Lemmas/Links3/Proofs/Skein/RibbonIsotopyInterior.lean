/-
Isotopy of ribbon graphs in three-manifolds with boundary, compact or not.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Isotopy
import Canon.Lemmas.Links2.Proofs.Skein.GraphInSpace
import Canon.Lemmas.Links2.RibbonSkein.Embedding
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# Isotopy of ribbon graphs in three-manifolds with boundary

A ribbon graph without ends lies in the interior of the manifold.  An isotopy of the manifold moves
the interior in itself, and a deformation inside a drawing takes place there.  So two ribbon graphs
are isotopic in a manifold exactly if they are isotopic in its interior.  The interior need not be
compact, but there, too, the graphs are isotopic exactly if smooth families of curves, framings and
squares join them.

## Main results

* `RibbonSkein.EmbeddedRibbonGraph.exists_graphImage_eq`: every ribbon graph is one of the interior.
* `RibbonSkein.EmbeddedRibbonGraph.isotopic_graphImage_iff`: isotopy in a manifold and in its
  interior.
* `RibbonSkein.EmbeddedRibbonGraph.isotopic_iff_isIsotopic`: isotopy and families of curves,
  framings and squares, for every oriented three-manifold.
-/

universe v u

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.EmbeddedRibbonGraph

open Published2.RibbonSkein (graphImage graph_mapDrawing mapDrawing isotopic_graphImage)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  {o : Manifold.Orientation I N} {o' : Manifold.Orientation I' M} {φ : N → M}
  (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ) (ho : o.Preserves o' φ)
  (hr : I'.interior M ⊆ range φ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] in
/-- The points of the image are the images of the points. -/
theorem support_graphImage (T : InManifold V o) :
    (graphImage T hφ hinj ho).support = φ '' T.support := by
  rw [InManifold.support_eq_carrier, InManifold.support_eq_carrier]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] in
/-- An embedding carries different ribbon graphs to different ribbon graphs. -/
theorem graphImage_injective : Injective fun T : InManifold V o => graphImage T hφ hinj ho := by
  refine fun T T' h => InManifold.ext_figure (Prod.ext
    (image_injective.2 ?_ (congrArg InManifold.strands h))
    (image_injective.2 (fun w w' hw => ?_) (congrArg InManifold.coupons h)))
  · rintro ⟨x, v⟩ ⟨y, v'⟩ hxy
    obtain rfl := hinj (congrArg Sigma.fst hxy)
    obtain ⟨A, hA, -⟩ := ho x
    have h1 := eq_of_heq (Sigma.mk.inj hxy).2
    simp only [Prod.mk.injEq, ← hA, A.injective.eq_iff] at h1
    exact congrArg _ (Prod.ext h1.1 (Prod.ext h1.2.1 h1.2.2))
  · exact Prod.ext (hinj.comp_left (Prod.ext_iff.1 hw).1) (Prod.ext_iff.1 hw).2

include hr in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] [ChartedSpace H N]
  [TopologicalSpace N] in
/-- A drawing of a ribbon graph lies in the interior. -/
theorem chart_mem_range (P : InManifold.Drawing V o') {p : ℝ × ℝ × ℝ} (hp : p ∈ P.nhd) :
    P.chart p ∈ range φ :=
  hr <| (((P.preservesAt_chart p hp).isLocalDiffeomorphAt
    (BoundarylessManifold.isInteriorPoint' p) (by
      filter_upwards [P.isOpen_nhd.mem_nhds hp] with q hq
      exact P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hq))).isInteriorPoint_iff
        (by simp)).1 (BoundarylessManifold.isInteriorPoint' p)

include hφ hinj ho in
/-- The inverse of an open embedding is smooth. -/
theorem contMDiffOn_invFun_range [Nonempty N] : ContMDiffOn I' I ∞ (invFun φ) (range φ) := by
  have hl := ho.isLocalDiffeomorph hφ
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ E'
  refine Manifold.contMDiffOn_invFun_of_isOpenEmbedding
    (hl.isLocalHomeomorph.isOpenEmbedding_of_injective hinj) hφ fun p => ?_
  obtain ⟨A, hA, -⟩ := ho p
  exact funext hA ▸ A.bijective

/-- A drawing of a ribbon graph of the manifold, in the interior. -/
def liftDrawing [Nonempty N] (P : InManifold.Drawing V o') : InManifold.Drawing V o :=
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (invFun φ ∘ P.chart) P.nhd :=
    (contMDiffOn_invFun_range hφ hinj ho).comp P.contMDiffOn_chart fun _ =>
      chart_mem_range hr P
  have he : ∀ p ∈ P.nhd, φ (invFun φ (P.chart p)) = P.chart p := fun _ hp =>
    invFun_eq (chart_mem_range hr P hp)
  .mk P.diagram P.nhd (invFun φ ∘ P.chart) P.isOpen_nhd P.support_subset_nhd hs
    (fun p hp q hq h => P.injOn_chart hp hq
      ((he p hp).symm.trans ((congrArg φ h).trans (he q hq)))) fun p hp =>
    Manifold.Orientation.PreservesAt.of_comp_left (ho _)
      ((P.preservesAt_chart p hp).congr_of_eventuallyEq (by
        filter_upwards [P.isOpen_nhd.mem_nhds hp] with q hq
        exact (he q hq).symm)) (hφ.mdifferentiable (by simp) _)
      ((hs.contMDiffAt (P.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp))

/-- The image of the graph drawn in the interior is the graph. -/
theorem graphImage_liftDrawing [Nonempty N] (P : InManifold.Drawing V o') :
    graphImage (liftDrawing hφ hinj ho hr P).graph hφ hinj ho = P.graph := by
  rw [← graph_mapDrawing]
  refine InManifold.ext_figure (Figure.image_congr (fun z hz => ?_) fun w hw => funext fun q => ?_)
  · filter_upwards [P.isOpen_nhd.mem_nhds (P.support_subset_nhd (by
      rw [Diagram.support_eq_figure]
      exact Or.inl ⟨z, hz, rfl⟩))] with q hq
    exact invFun_eq (chart_mem_range hr P hq)
  · refine invFun_eq (chart_mem_range hr P (P.support_subset_nhd ?_))
    rw [Diagram.support_eq_figure]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)

include hr in
/-- **Every ribbon graph is a ribbon graph of the interior.** -/
theorem exists_graphImage_eq (A : InManifold V o') :
    ∃ T : InManifold V o, graphImage T hφ hinj ho = A := by
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨InManifold.void o, InManifold.eq_of_support_eq_empty ?_ ?_⟩
    · rw [support_graphImage, InManifold.void_support, image_empty]
    · obtain rfl | ⟨P, rfl⟩ := A.eq_void_or_exists_graph_eq
      · exact InManifold.void_support o'
      · refine eq_empty_of_forall_notMem fun x hx => ?_
        rw [InManifold.support_eq_carrier] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨y, -⟩ := chart_mem_range hr P (P.support_subset_nhd hp)
        exact isEmptyElim y
  · obtain rfl | ⟨P, rfl⟩ := A.eq_void_or_exists_graph_eq
    · refine ⟨InManifold.void o, InManifold.eq_of_support_eq_empty ?_ (InManifold.void_support o')⟩
      rw [support_graphImage, InManifold.void_support, image_empty]
    · exact ⟨_, graphImage_liftDrawing hφ hinj ho hr P⟩

include hr in
/-- Ribbon graphs of the interior that are isotopic in the manifold are isotopic in the
interior. -/
theorem isotopic_of_isotopic_graphImage [T2Space M] {A B : InManifold V o'} (h : Isotopic A B)
    {T T' : InManifold V o} (hA : graphImage T hφ hinj ho = A)
    (hB : graphImage T' hφ hinj ho = B) : Isotopic T T' := by
  have : T2Space N := T2Space.of_injective_continuous hinj hφ.continuous
  have hi := graphImage_injective (V := V) hφ hinj ho
  induction h generalizing T T' with
  | rel A B h =>
    rcases isEmpty_or_nonempty N with hN | hN
    · have hs : ∀ S : InManifold V o, S.support = ∅ := fun S =>
        eq_empty_of_forall_notMem fun x => isEmptyElim x
      rw [InManifold.eq_of_support_eq_empty (hs T) (hs T')]
      exact Isotopic.refl _
    obtain ⟨Φ, hΦ, h0, hd, him⟩ | ⟨P, P', hn, hc, hdef, rfl, rfl⟩ := h
    · choose e he using hd
      have he0 : e 0 = Diffeomorph.refl I' M ∞ := Diffeomorph.ext fun x => (he 0 ▸ h0 x :)
      have hes : ContMDiff (𝓘(ℝ, ℝ).prod I') I' ∞ fun x : ℝ × M => e x.1 x.2 := by
        simpa only [he] using hΦ
      have hoe := o'.preserves_of_diffeomorph_family e hes he0
      obtain rfl | ⟨P, rfl⟩ := A.eq_void_or_exists_graph_eq
      · have hsT : T.support = ∅ := by
          have h := congrArg InManifold.support hA
          rwa [support_graphImage, InManifold.void_support, image_eq_empty] at h
        have hsT' : T'.support = ∅ := by
          have h := congrArg InManifold.support hB
          rwa [support_graphImage, ← him.image_support, InManifold.void_support, image_empty,
            image_eq_empty] at h
        rw [InManifold.eq_of_support_eq_empty hsT hsT']
        exact Isotopic.refl _
      have key : ∀ t {S : InManifold V o} {S' : InManifold V o'}, graphImage S hφ hinj ho = S' →
          InManifold.IsImage (Φ t) P.graph S' →
          (liftDrawing hφ hinj ho hr (mapDrawing P (e t).contMDiff (e t).injective (hoe t))).graph =
            S := fun t S S' hS h => by
        refine hi (((graphImage_liftDrawing hφ hinj ho hr _).trans ?_).trans hS.symm)
        rw [graph_mapDrawing]
        rw [← he t] at h
        exact InManifold.ext_figure (Prod.ext h.1 h.2).symm
      have h1 := isotopic_graph_of_family (U := P.nhd) (Q := fun t => liftDrawing hφ hinj ho hr
        (mapDrawing P (e t).contMDiff (e t).injective (hoe t))) (fun _ => rfl) (fun _ => rfl)
        ((contMDiffOn_invFun_range hφ hinj ho).comp (hes.comp_contMDiffOn
          (contMDiffOn_fst.prodMk (P.contMDiffOn_chart.comp contMDiffOn_snd fun _ hx => hx.2)))
            fun x hx => chart_mem_range hr
              (mapDrawing P (e x.1).contMDiff (e x.1).injective (hoe x.1)) hx.2) 0 1
      rwa [key 1 hB him, key 0 hA (by
        rw [show Φ 0 = id from funext h0]
        exact (InManifold.carries_id _).isImage)] at h1
    · obtain rfl := hi ((graphImage_liftDrawing hφ hinj ho hr P).trans hA.symm)
      obtain rfl := hi ((graphImage_liftDrawing hφ hinj ho hr P').trans hB.symm)
      exact IsDrawnIsotopy.isotopic ⟨liftDrawing hφ hinj ho hr P, liftDrawing hφ hinj ho hr P', hn,
        congrArg (invFun φ ∘ ·) hc, hdef, rfl, rfl⟩
  | refl A =>
    obtain rfl := hi (hA.trans hB.symm)
    exact Isotopic.refl _
  | symm A B _ ih => exact (ih hB hA).symm
  | trans A B C _ _ ih ih' =>
    obtain ⟨S, hS⟩ := exists_graphImage_eq hφ hinj ho hr B
    exact (ih hA hS).trans (ih' hS hB)

include hr in
/-- **Ribbon graphs are isotopic in a manifold exactly if they are isotopic in its interior.** -/
theorem isotopic_graphImage_iff [T2Space M] {T T' : InManifold V o} :
    Isotopic (graphImage T hφ hinj ho) (graphImage T' hφ hinj ho) ↔ Isotopic T T' :=
  ⟨fun h => isotopic_of_isotopic_graphImage hφ hinj ho hr h rfl rfl,
    isotopic_graphImage hφ hinj ho⟩

/-- **Isotopy of ribbon graphs in an oriented three-manifold**, compact or not, with or without
boundary.  Let the three-manifold `N` without boundary be the interior of `M`, by the embedding `φ`.
Ribbon graphs of `M` are isotopic exactly if smooth families of curves, framings and squares of `N`
join them. -/
theorem isotopic_iff_isIsotopic [T2Space M] {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    [Nonempty N] {o : Manifold.Orientation (𝓡 3) N} {φ : N → M} (hφ : ContMDiff (𝓡 3) I' ∞ φ)
    (hinj : Injective φ) (ho : o.Preserves o' φ) (hr : I'.interior M ⊆ range φ)
    {S S' : Canon.ClosedEmbeddedRibbonGraph V (Canon.CouponColour V) (𝓡 3) N}
    {A A' : InManifold V o} (hA : OtherBridge.IsPictureOf S A)
    (hA' : OtherBridge.IsPictureOf S' A') :
    Isotopic (graphImage A hφ hinj ho) (graphImage A' hφ hinj ho) ↔ S.IsIsotopic S' := by
  have : T2Space N := T2Space.of_injective_continuous hinj hφ.continuous
  exact (isotopic_graphImage_iff hφ hinj ho hr).trans
    (Published2.Links.RibbonGraph.isIsotopic_iff_isotopic
      (Published2.Links.RibbonSkein.exists_isUprightIn o) hA hA').symm

end RibbonSkein.EmbeddedRibbonGraph
