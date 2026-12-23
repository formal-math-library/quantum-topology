/-
Unions of disjoint multicurves of a marked surface and of the links that they draw.
-/
import Canon.Lemmas.Skein.BoundaryParallel
import Canon.Lemmas.Skein.StackUnion
import Canon.Lemmas.SurfaceDiagram.Basic
import Canon.Lemmas.MixedLemmas.Skein.FlatDrawing
import Canon.Skein.DiagramSkein
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Unions of disjoint multicurves and of their links

If a link of a marked surface lies above another one, wherever both lie over the same point, their
union is their stack, and so its class is the product of their classes.  Two disjoint multicurves
that draw links along one flow, at heights less than a number for the first and greater than it for
the second, draw the union of these links.

## Main definitions

* `Supplements.IsDrawnAlong φ η L C`: the curves `C` draw the link `L` along the flow `φ`.
* `Supplements.EndsBefore o B C C'`: the ends of the curves `C` come before those of `C'`.

## Main results

* `Supplements.mk_mul_mk_eq_mk_union`: the product of a link and a link above it is their union.
* `Supplements.IsDrawnAlong.union`: the union of two disjoint links is drawn by both curves.
* `Supplements.exists_isMulticurve_union`: the union of two disjoint multicurves.
* `Supplements.exists_heights`: heights which separate two sets of curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein MixedLemmas.Skein

noncomputable section

namespace Supplements

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

open TangleStack in
/-- **The product as a union.**  If a link of a marked surface lies above another one, wherever both
lie over the same point of the surface, then their union is their stack. -/
theorem mk_mul_mk_eq_mk_union {L₁ L₂ U : MarkedLink I B}
    (hd : ∀ p ∈ L₁.1, ∀ q ∈ L₂.1, p.1 = q.1 → p.2 < q.2) (hU : U.1 = L₂.1 ∪ L₁.1) :
    MarkedLinkClass.mk L₁ * MarkedLinkClass.mk L₂ = MarkedLinkClass.mk U := by
  obtain ⟨n₁, m₁, c₁, a₁, hP₁, e₁⟩ := L₁.2
  obtain ⟨n₂, m₂, c₂, a₂, hP₂, e₂⟩ := L₂.2
  refine Quot.sound ⟨n₂ + n₁, m₂ + m₁,
    fun u => Fin.append (fun i => Prod.map id (Height.unitUp u) ∘ c₂ i)
      (fun i => Prod.map id (Height.unitDown u) ∘ c₁ i),
    fun u => Fin.append (fun j => Prod.map id (Height.unitUp u) ∘ a₂ j)
      (fun j => Prod.map id (Height.unitDown u) ∘ a₁ j), ?_, fun u _ => ?_, ?_, ?_⟩
  · exact isSmoothBandDeformation_append
      (isSmoothBandDeformation_push (isSmoothBandDeformation_const hP₂.1) Height.contDiff_unitUp)
      (isSmoothBandDeformation_push (isSmoothBandDeformation_const hP₁.1) Height.contDiff_unitDown)
  · refine (hP₂.prodMap_id (Height.contDiff_mix_apply Height.contDiff_up contDiff_id u)
      (Height.deriv_unitUp_pos u)).append (hP₁.prodMap_id
        (Height.contDiff_mix_apply Height.contDiff_down contDiff_id u)
        (Height.deriv_unitDown_pos u)) ?_
    rw [bandSystemSet_comp, bandSystemSet_comp, ← e₁, ← e₂]
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    have h1 := congrArg Prod.fst e
    exact (Height.unitDown_lt_unitUp u (hd p hp q hq h1)).ne (congrArg Prod.snd e)
  · show Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' L₁.1 = _
    rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, ← e₁, ← e₂,
      (funext Height.unitUp_zero : Height.unitUp 0 = Height.up),
      (funext Height.unitDown_zero : Height.unitDown 0 = Height.down)]
  · rw [hU, bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, ← e₁, ← e₂,
      (funext Height.unitUp_one : Height.unitUp 1 = id),
      (funext Height.unitDown_one : Height.unitDown 1 = id), Prod.map_id, image_id, image_id]

end Stack

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {C C' : Set F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The link `L` of a marked surface is pushed along the flow `φ` to the graph of the heights `η`,
and its centre lines, which end over marked points, are pushed onto the curves `C`. -/
def IsDrawnAlong (φ : ℝ → F → F) (η : F → ℝ) (L : MarkedLink (𝓡∂ 2) B) (C : Set F) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
    IsMarkedLinkParam (𝓡∂ 2) B c a ∧ L.1 = bandSystemSet c a ∧
    (∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B) ∧
    (∀ x ∈ L.1, x.2 = η (push φ x)) ∧ C = push φ '' relCoreSet c a

/-- The curves `C` end **before** the curves `C'` on the boundary of the oriented surface `F`
outside the marked points `B`: when a side of an oriented half-disc has no point of `B`, an end of
`C` and an end of `C'`, the former comes first in the direction of the boundary, which is that of
decreasing second coordinate. -/
def EndsBefore (o : Manifold.Orientation (𝓡∂ 2) F) (B C C' : Set F) : Prop :=
  ∀ ψ : EuclideanHalfSpace 2 → F, IsOrientedHalfDisc o ψ →
    (∀ z ∈ standardHalfDisc, z.1 0 = 0 → ψ z ∉ B) →
    ∀ u ∈ standardHalfDisc, ∀ v ∈ standardHalfDisc, u.1 0 = 0 → v.1 0 = 0 →
      ψ u ∈ C → ψ v ∈ C' → v.1 1 < u.1 1

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The union of two disjoint links is drawn by the union of their curves. -/
theorem IsDrawnAlong.union {φ : ℝ → F → F} {η : F → ℝ} {L L' U : MarkedLink (𝓡∂ 2) B}
    (h : IsDrawnAlong φ η L C) (h' : IsDrawnAlong φ η L' C')
    (hd : Disjoint L.1 L'.1) (hU : U.1 = L.1 ∪ L'.1) : IsDrawnAlong φ η U (C ∪ C') := by
  obtain ⟨n, m, c, a, hp, hL, hB, hη, rfl⟩ := h
  obtain ⟨n', m', c', a', hp', hL', hB', hη', rfl⟩ := h'
  refine ⟨_, _, _, _, hp.append hp' (by rwa [← hL, ← hL']), ?_, fun j => ?_, fun x hx => ?_, ?_⟩
  · rw [hU, hL, hL', TangleStack.bandSystemSet_append]
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hB j
    | right j => rw [Fin.append_right]; exact hB' j
  · rw [hU] at hx
    exact hx.elim (hη x) (hη' x)
  · rw [← image_union]
    congr 1
    ext x
    constructor
    · rintro ((⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩) | ⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
      · exact Or.inl ⟨Fin.castAdd n' i, s, by rw [Fin.append_left]⟩
      · exact Or.inr ⟨Fin.castAdd m' j, s, h0, h1, by rw [Fin.append_left]⟩
      · exact Or.inl ⟨Fin.natAdd n i, s, by rw [Fin.append_right]⟩
      · exact Or.inr ⟨Fin.natAdd m j, s, h0, h1, by rw [Fin.append_right]⟩
    · rintro (⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
      · induction i using Fin.addCases with
        | left i => exact Or.inl (Or.inl ⟨i, s, by rw [Fin.append_left]⟩)
        | right i => exact Or.inr (Or.inl ⟨i, s, by rw [Fin.append_right]⟩)
      · induction j using Fin.addCases with
        | left j => exact Or.inl (Or.inr ⟨j, s, h0, h1, by rw [Fin.append_left]⟩)
        | right j => exact Or.inr (Or.inr ⟨j, s, h0, h1, by rw [Fin.append_right]⟩)

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The connected components of a closed set stay components when a disjoint closed set is added. -/
theorem connectedComponentIn_union (hC : IsClosed C) (hC' : IsClosed C') (hd : Disjoint C C')
    {p : F} (hp : p ∈ C) : connectedComponentIn (C ∪ C') p = connectedComponentIn C p := by
  have h1 : p ∈ connectedComponentIn (C ∪ C') p := mem_connectedComponentIn (Or.inl hp)
  have hs := connectedComponentIn_subset (C ∪ C') p
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn h1
    fun x hx => (hs hx).resolve_right fun hx' => ?_) (connectedComponentIn_mono p subset_union_left)
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn C C' hC
    hC' hs ⟨p, h1, hp⟩ ⟨x, hx, hx'⟩
  exact disjoint_left.1 hd hy hy'

/-- The union of two disjoint multicurves is a multicurve. -/
theorem exists_isMulticurve_union [T2Space F] {D D' : SurfaceDiagram B} (hD : D.IsMulticurve)
    (hD' : D'.IsMulticurve) (hd : Disjoint D.carrier D'.carrier) :
    ∃ U : SurfaceDiagram B, U.carrier = D.carrier ∪ D'.carrier ∧ U.IsMulticurve := by
  have hloc : ∀ {D D' : SurfaceDiagram B}, D.crossings = ∅ → Disjoint D.carrier D'.carrier →
      ∀ p ∈ D.carrier, SurfaceDiagram.IsArcAt (D.carrier ∪ D'.carrier) p ∨
        SurfaceDiagram.IsEndAt (D.carrier ∪ D'.carrier) p := by
    intro D D' h0 hd p hp
    have hU := D'.isCompact_carrier.isClosed.isOpen_compl
    have hpU : p ∈ D'.carrierᶜ := disjoint_left.1 hd hp
    have he : D.carrier ∩ D'.carrierᶜ = (D.carrier ∪ D'.carrier) ∩ D'.carrierᶜ := by
      rw [union_inter_distrib_right, inter_compl_self, union_empty]
    rcases D.local_model p hp with h | h | h
    · exact Or.inl ((SurfaceDiagram.isArcAt_congr hU hpU he).1 h)
    · exact (h0 ▸ (show p ∈ D.crossings from h) : p ∈ (∅ : Set F)).elim
    · exact Or.inr ((SurfaceDiagram.isEndAt_congr hU hpU he).1 h)
  have hl : ∀ p ∈ D.carrier ∪ D'.carrier, SurfaceDiagram.IsArcAt (D.carrier ∪ D'.carrier) p ∨
      SurfaceDiagram.IsEndAt (D.carrier ∪ D'.carrier) p := by
    rintro p (hp | hp)
    · exact hloc hD.1 hd p hp
    · exact union_comm D'.carrier D.carrier ▸ hloc hD'.1 hd.symm p hp
  let U : SurfaceDiagram B :=
    { carrier := D.carrier ∪ D'.carrier
      mark := fun p => ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)
      isCompact_carrier := D.isCompact_carrier.union D'.isCompact_carrier
      local_model := fun p hp => (hl p hp).elim Or.inl fun h => Or.inr (Or.inr h)
      mark_eq := fun _ _ => rfl
      end_mem := fun p hp hb => hp.elim (D.end_mem p · hb) (D'.end_mem p · hb) }
  refine ⟨U, rfl, eq_empty_of_forall_notMem fun p (hp : SurfaceDiagram.IsCrossingAt _ p _) => ?_,
    fun p hp h => ?_⟩
  · rcases hl p (U.crossings_subset hp) with h | h
    · exact SurfaceDiagram.not_isCrossingAt_of_isArcAt h _ hp
    · exact SurfaceDiagram.not_isCrossingAt_of_isEndAt h _ hp
  · have hc := D.isCompact_carrier.isClosed
    have hc' := D'.isCompact_carrier.isClosed
    rcases hp with hp | hp
    · exact hD.2 p hp (connectedComponentIn_union hc hc' hd hp ▸ h)
    · have h1 := connectedComponentIn_union hc' hc hd.symm hp
      rw [union_comm] at h1
      exact hD'.2 p hp (h1 ▸ h)

/-- **Heights which separate two sets of curves.**  There is a smooth function that is less than `r`
on the closed set `C`, greater than `r` on the disjoint closed set `C'`, and constant near finitely
many points of these sets, with given values. -/
theorem exists_heights [T2Space F] [SecondCountableTopology F] (hC : IsClosed C) (hC' : IsClosed C')
    (hd : Disjoint C C') {E : Set F} (hE : E.Finite) {h : F → ℝ} {r : ℝ}
    (he : ∀ e ∈ E, e ∈ C ∧ h e < r ∨ e ∈ C' ∧ r < h e) :
    ∃ η : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧ (∀ e ∈ E, ∀ᶠ x in 𝓝 e, η x = h e) ∧
      (∀ x ∈ C, η x < r) ∧ ∀ x ∈ C', r < η x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := F) (𝓡∂ 2)
  obtain ⟨W, hW, hWd⟩ := hE.t2_separation
  -- closed neighbourhoods of the points
  have hN : ∀ e ∈ E, ∃ N ∈ 𝓝 e, IsClosed N ∧ N ⊆ W e ∧
      (Disjoint N C' ∧ h e < r ∨ Disjoint N C ∧ r < h e) := fun e hm => by
    rcases he e hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨N, hN, hc, hs⟩ := exists_mem_nhds_isClosed_subset (inter_mem
        ((hW e).2.mem_nhds (hW e).1) (hC'.isOpen_compl.mem_nhds (disjoint_left.1 hd h1)))
      exact ⟨N, hN, hc, hs.trans inter_subset_left,
        Or.inl ⟨disjoint_left.2 fun x hx => (hs hx).2, h2⟩⟩
    · obtain ⟨N, hN, hc, hs⟩ := exists_mem_nhds_isClosed_subset (inter_mem
        ((hW e).2.mem_nhds (hW e).1) (hC.isOpen_compl.mem_nhds (disjoint_right.1 hd h1)))
      exact ⟨N, hN, hc, hs.trans inter_subset_left,
        Or.inr ⟨disjoint_left.2 fun x hx => (hs hx).2, h2⟩⟩
  choose! N hN hNc hNW hNr using hN
  let t : F → Set ℝ := fun y => {v | (∀ e ∈ E, y ∈ N e → v = h e) ∧ (y ∈ C → v < r) ∧
    (y ∈ C' → r < v)}
  have ht : ∀ y, Convex ℝ (t y) := fun y => OrdConnected.convex ⟨fun v hv w hw z hz =>
    ⟨fun e he hy => le_antisymm (hz.2.trans (hw.1 e he hy).le) ((hv.1 e he hy).ge.trans hz.1),
      fun hy => hz.2.trans_lt (hw.2.1 hy), fun hy => (hv.2.2 hy).trans_le hz.1⟩⟩
  have hopen : ∀ E' ⊆ E, IsOpen (⋃ e ∈ E', N e)ᶜ := fun E' hE' =>
    ((hE.subset hE').isClosed_biUnion fun e he => hNc e (hE' he)).isOpen_compl
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) (𝓡∂ 2) ht
    fun x => by
      by_cases hx : ∃ e ∈ E, x ∈ N e
      · obtain ⟨e, hm, hx⟩ := hx
        have h1 : x ∈ (⋃ e' ∈ E \ {e}, N e')ᶜ := fun h1 => by
          obtain ⟨e', he', hx'⟩ := mem_iUnion₂.1 h1
          exact disjoint_left.1 (hWd hm he'.1 (Ne.symm he'.2)) (hNW e hm hx) (hNW e' he'.1 hx')
        have h2 : ∀ y ∈ (⋃ e' ∈ E \ {e}, N e')ᶜ, ∀ e' ∈ E, y ∈ N e' → h e = h e' :=
          fun y hy e' he' hy' => by
            by_contra hne
            exact hy (mem_biUnion (show e' ∈ E \ {e} from ⟨he', fun h => hne (h ▸ rfl)⟩) hy')
        refine ⟨h e, ?_⟩
        rcases hNr e hm with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · filter_upwards [(hopen _ sdiff_subset).mem_nhds h1,
            hC'.isOpen_compl.mem_nhds (disjoint_left.1 h3 hx)] with y hy hy'
          exact ⟨h2 y hy, fun _ => h4, fun h => (hy' h).elim⟩
        · filter_upwards [(hopen _ sdiff_subset).mem_nhds h1,
            hC.isOpen_compl.mem_nhds (disjoint_left.1 h3 hx)] with y hy hy'
          exact ⟨h2 y hy, fun h => (hy' h).elim, fun _ => h4⟩
      · have h1 : x ∈ (⋃ e ∈ E, N e)ᶜ := fun h1 => hx (by simpa using h1)
        have h2 : ∀ y ∈ (⋃ e ∈ E, N e)ᶜ, ∀ e ∈ E, y ∉ N e := fun y hy e he h =>
          hy (mem_biUnion he h)
        by_cases hxC : x ∈ C
        · refine ⟨r - 1, ?_⟩
          filter_upwards [(hopen _ subset_rfl).mem_nhds h1,
            hC'.isOpen_compl.mem_nhds (disjoint_left.1 hd hxC)] with y hy hy'
          exact ⟨fun e he h => (h2 y hy e he h).elim, fun _ => by linarith, fun h => (hy' h).elim⟩
        · refine ⟨r + 1, ?_⟩
          filter_upwards [(hopen _ subset_rfl).mem_nhds h1, hC.isOpen_compl.mem_nhds hxC]
            with y hy hy'
          exact ⟨fun e he h => (h2 y hy e he h).elim, fun h => (hy' h).elim, fun _ => by linarith⟩
  exact ⟨g, g.contMDiff, fun e he => mem_of_superset (hN e he) fun x hx => (hg x).1 e he hx,
    fun x hx => (hg x).2.1 hx, fun x hx => (hg x).2.2 hx⟩

end Supplements
