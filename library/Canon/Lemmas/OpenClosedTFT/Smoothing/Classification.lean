/-
The classification of connected surfaces with half plane charts and circle collars.
-/
import Canon.Lemmas.OpenClosedTFT.Smoothing.AdaptedCollar
import Canon.Lemmas.OpenClosedTFT.Smoothing.CircleGerms
import Canon.Lemmas.Bordism.EulerGenus
import Canon.Bordism.Relabel

/-!
# Connected surfaces with marked half plane charts and circle collars

Let two connected compact oriented surfaces with boundary carry adapted collars of half plane
charts and circle collars over the same index sets.  If the successors of the segments along the
boundary agree, and the surfaces have equally many boundary circles and the same Euler
characteristic, an orientation-preserving diffeomorphism carries each chart to the corresponding
one near the segment `[-1, 1]` and each circle collar to the corresponding one near its bottom.
The diffeomorphism of the boundaries is built first, and the classification of the connected
bordisms by their genus extends it.

## Main results

* `OpenClosedTFT.AdaptedCollar.card_noArc_add`: the boundary circles with and without segments.
* `OpenClosedTFT.AdaptedCollar.exists_diffeomorph`: the classification.
-/

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT

open BordismB

namespace AdaptedCollar

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι κ : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {e : ι → EuclideanHalfSpace 2 → S} {d : κ → EuclideanHalfSpace 1 × Circle → S}

/-- The boundary circles are the circles with segments, which are the cycles of the successor,
and those without. -/
theorem card_noArc_add [Finite ι] (C : AdaptedCollar o e d) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid C.arcs.circleArcs.boundaryArcs.succ)) +
        Nat.card {c : ConnectedComponents C.base.carrier // ∀ i, C.arcs.comp i ≠ c} =
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) := by
  classical
  have hz : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLineMk 0 := fun t h =>
    halfLine_ext ((show halfLineCoord t = 0 from h).trans
      (halfLineCoord_mk_of_nonneg le_rfl).symm)
  let f : C.base.carrier → (𝓡∂ 2).boundary S := fun x => ⟨C.collar (halfLineMk 0, x), by
    rw [C.boundary_eq]
    exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩⟩
  have hf : Continuous f :=
    (C.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (Continuous.prodMk_right _)).subtype_mk _
  have hbij : Bijective f := by
    refine ⟨fun x y h => (Prod.ext_iff.1 (C.injective_collar (congrArg Subtype.val h))).2,
      fun ⟨w, hw⟩ => ?_⟩
    rw [C.boundary_eq] at hw
    obtain ⟨⟨t, x⟩, ht, rfl⟩ := hw
    exact ⟨x, Subtype.ext (congrArg C.collar (Prod.ext (hz t ht).symm rfl))⟩
  let φ : C.base.carrier ≃ₜ (𝓡∂ 2).boundary S :=
    hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  let g : Quotient (Equiv.Perm.SameCycle.setoid C.arcs.circleArcs.boundaryArcs.succ) →
      {c : ConnectedComponents C.base.carrier // ∃ i, C.arcs.comp i = c} :=
    Quotient.lift (fun i => ⟨C.arcs.comp i, i, rfl⟩) fun i j h =>
      Subtype.ext ((C.arcs.circleArcs.sameCycle_succ_iff i j).1 h)
  have hg : Bijective g := by
    refine ⟨?_, fun ⟨c, i, hi⟩ => ⟨⟦i⟧, Subtype.ext hi⟩⟩
    rintro ⟨i⟩ ⟨j⟩ h
    exact Quotient.sound ((C.arcs.circleArcs.sameCycle_succ_iff i j).2 (congrArg Subtype.val h))
  rw [Nat.card_congr (Equiv.ofBijective g hg), ← Nat.card_congr φ.connectedComponentsEquiv,
    ← Nat.card_congr (Equiv.sumCompl fun c => ∃ i, C.arcs.comp i = c), Nat.card_sum]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c => not_exists.symm)

variable [CompactSpace S] [ConnectedSpace S]
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ConnectedSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
  {o' : Manifold.Orientation (𝓡∂ 2) S'} {e' : ι → EuclideanHalfSpace 2 → S'}
  {d' : κ → EuclideanHalfSpace 1 × Circle → S'}

/-- **The classification of connected surfaces with segments and circles marked on the
boundary.** -/
theorem exists_diffeomorph [Finite ι] (C : AdaptedCollar o e d) (C' : AdaptedCollar o' e' d')
    (hdd : Pairwise (Disjoint on fun k => range (d k)))
    (hed : ∀ i k, Disjoint (range (e i)) (range (d k)))
    (hdd' : Pairwise (Disjoint on fun k => range (d' k)))
    (hed' : ∀ i k, Disjoint (range (e' i)) (range (d' k)))
    (hsucc : C.arcs.circleArcs.boundaryArcs.succ = C'.arcs.circleArcs.boundaryArcs.succ)
    (hcard : Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) =
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S')))
    (hχ : AlgebraicTopology.eulerCharacteristic S = AlgebraicTopology.eulerCharacteristic S') :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' Φ ∧
      (∀ i, ∀ᶠ y in 𝓝ˢ planeSegment, Φ (e i y) = e' i y) ∧
      ∀ k z, ∀ᶠ q in 𝓝 ((halfLineMk 0, z) : EuclideanHalfSpace 1 × Circle),
        Φ (d k q) = d' k q := by
  classical
  have hnoarc : Nat.card {c : ConnectedComponents C.base.carrier // ∀ i, C.arcs.comp i ≠ c} =
      Nat.card {c : ConnectedComponents C'.base.carrier // ∀ i, C'.arcs.comp i ≠ c} := by
    have h := C.card_noArc_add
    have h' := C'.card_noArc_add
    rw [hsucc] at h
    omega
  -- the marked circles meet no segment and are disjoint
  have hbot : ∀ k z, C.collar (halfLineMk 0, C.circles k z) = d k (halfLineMk 0, z) :=
    fun k z => (C.eventually_collar_circles k z).self_of_nhds
  have hbot' : ∀ k z, C'.collar (halfLineMk 0, C'.circles k z) = d' k (halfLineMk 0, z) :=
    fun k z => (C'.eventually_collar_circles k z).self_of_nhds
  obtain ⟨g, hg, hgarc, hgcirc⟩ := exists_diffeomorph_of_arcs C.arcs C'.arcs
    C.isLocalDiffeomorph_arc C'.isLocalDiffeomorph_arc hsucc hnoarc C.circles C'.circles
    C.isLocalDiffeomorph_circles C'.isLocalDiffeomorph_circles C.injective_circles
    C'.injective_circles C.reverses_circles C'.reverses_circles
    (fun k l hne => Set.disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ =>
      Set.disjoint_left.1 (hdd hne) ⟨(halfLineMk 0, z), rfl⟩
        ⟨(halfLineMk 0, w), by rw [← hbot, ← hbot, hz, hw]⟩)
    (fun k l hne => Set.disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ =>
      Set.disjoint_left.1 (hdd' hne) ⟨(halfLineMk 0, z), rfl⟩
        ⟨(halfLineMk 0, w), by rw [← hbot', ← hbot', hz, hw]⟩)
    (fun k i ⟨z, hz⟩ => Set.disjoint_left.1 (hed i k)
      ⟨edgePoint (-0), rfl⟩ ⟨(halfLineMk 0, z), by rw [← hbot, hz, C.collar_arc]⟩)
    (fun k i ⟨z, hz⟩ => Set.disjoint_left.1 (hed' i k)
      ⟨edgePoint (-0), rfl⟩ ⟨(halfLineMk 0, z), by rw [← hbot', hz, C'.collar_arc]⟩)
  -- the two bordisms
  let W : BordismB (ClosedOrientedManifold.empty 1) C.base :=
    { carrier := S
      orientation := o
      inCollar := fun p => isEmptyElim p.2
      outCollar := C.collar
      isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
      injective_inCollar := fun p => isEmptyElim p.2
      preserves_inCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_outCollar := C.isLocalDiffeomorph_collar
      injective_outCollar := C.injective_collar
      reverses_outCollar := C.reverses_collar
      disjoint_range := by
        rw [range_eq_empty (fun p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.empty 1).carrier
          => (isEmptyElim p.2 : S))]
        exact empty_disjoint _
      boundary_eq := C.boundary_eq.trans ((empty_union _).symm.trans
        (congrArg (fun s => s ∪ _) (image_eq_empty.2 (eq_empty_of_isEmpty _)).symm)) }
  let W' : BordismB (ClosedOrientedManifold.empty 1) C'.base :=
    { carrier := S'
      orientation := o'
      inCollar := fun p => isEmptyElim p.2
      outCollar := C'.collar
      isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
      injective_inCollar := fun p => isEmptyElim p.2
      preserves_inCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_outCollar := C'.isLocalDiffeomorph_collar
      injective_outCollar := C'.injective_collar
      reverses_outCollar := C'.reverses_collar
      disjoint_range := by
        rw [range_eq_empty (fun p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.empty 1).carrier
          => (isEmptyElim p.2 : S'))]
        exact empty_disjoint _
      boundary_eq := C'.boundary_eq.trans ((empty_union _).symm.trans
        (congrArg (fun s => s ∪ _) (image_eq_empty.2 (eq_empty_of_isEmpty _)).symm)) }
  let V : BordismB (ClosedOrientedManifold.empty 1) C'.base := W.relabelOut g hg
  have : ConnectedSpace V.carrier := inferInstanceAs (ConnectedSpace S)
  have : ConnectedSpace W'.carrier := inferInstanceAs (ConnectedSpace S')
  have hgenus : ∀ c c', genus V c = genus W' c' := by
    intro c c'
    have h := (eulerCharacteristic_eq_and_eq_zero_of_connectedSpace V (γ := genus V c)
      fun k => by rw [Subsingleton.elim k c]).1
    have h' := (eulerCharacteristic_eq_and_eq_zero_of_connectedSpace W' (γ := genus W' c')
      fun k => by rw [Subsingleton.elim k c']).1
    have e1 : AlgebraicTopology.eulerCharacteristic V.carrier =
        AlgebraicTopology.eulerCharacteristic W'.carrier := hχ
    rw [h, h'] at e1
    omega
  obtain ⟨ψ, hψ, -, ε, hε, hout⟩ := equiv_of_genus_eq V W' hgenus
  let Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S' := ψ
  have key : ∀ (t : EuclideanHalfSpace 1) (x : C.base.carrier), t.1 0 < ε →
      Φ (C.collar (t, x)) = C'.collar (t, g x) := fun t x ht => by
    have h : Φ (C.collar (t, g.symm (g x))) = C'.collar (t, g x) := hout (t, g x) ht
    rwa [Diffeomorph.symm_apply_apply] at h
  refine ⟨Φ, hψ, fun i => eventually_nhdsSet_iff_forall.2 fun y hy => ?_, fun k z => ?_⟩
  · have hy1 : -(y.1 1) ∈ Icc (-1 : ℝ) 1 := by
      have h : |y.1 1| ≤ 1 := hy.2
      rw [abs_le] at h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    have hc1 : Continuous fun y' : EuclideanHalfSpace 2 => -(y'.1 1) :=
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).neg
    have hc0 : Continuous fun y' : EuclideanHalfSpace 2 => y'.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have hlt : ∀ᶠ y' in 𝓝 y, y'.1 0 < ε :=
      hc0.continuousAt.eventually_lt_const (lt_of_eq_of_lt (show y.1 0 = 0 from hy.1) hε)
    filter_upwards [C.eventually_collar_arc i y hy, C'.eventually_collar_arc i y hy,
      hc1.continuousAt.eventually (hgarc i _ hy1), hlt] with y' h h' harc hy'
    rw [← h, ← h', key _ _ ?_, harc]
    show halfLineCoord (halfLineMk (y'.1 0)) < ε
    rw [halfLineCoord_mk_of_nonneg (show 0 ≤ y'.1 0 from planeCoord_mem y')]
    exact hy'
  · have hlt : ∀ᶠ q in 𝓝 ((halfLineMk 0, z) : EuclideanHalfSpace 1 × Circle),
        halfLineCoord q.1 < ε :=
      (continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt_const (by
        show halfLineCoord (halfLineMk 0) < ε
        rw [halfLineCoord_mk_of_nonneg le_rfl]
        exact hε)
    filter_upwards [C.eventually_collar_circles k z, C'.eventually_collar_circles k z, hlt]
      with q h h' hq
    rw [← h, ← h', key _ _ hq, hgcirc]

end AdaptedCollar

end OpenClosedTFT
