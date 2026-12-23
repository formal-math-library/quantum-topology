/-
A bicollared surface separates its component exactly when it separates its two sides.
-/
import Canon.Published3.Topology.SeparatesComponent
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Separating surfaces with a bicollar

## Main result

* `Published3.separatesComponent_range_iff`: a compact connected surface with a bicollar separates
  the component that contains it exactly when no connected set off the surface joins its sides.
-/

namespace Published3

open Set Topology

/-- The two sides of a surface: a compact connected surface with a bicollar `C` in a Hausdorff
space separates the component that contains it exactly when no connected set that avoids the
surface meets both the copy of the surface at level `1` of the bicollar and the copy at
level `-1`. -/
theorem separatesComponent_range_iff {F M : Type*} [TopologicalSpace F]
    [CompactSpace F] [ConnectedSpace F] [TopologicalSpace M] [T2Space M] (f : C(F, M))
    (C : f.Bicollar) :
    SeparatesComponent (range f) ↔ ∀ T : Set M, IsPreconnected T → Disjoint T (range f) →
      (∃ x, C.toFun (x, 1) ∈ T) → ∀ x, C.toFun (x, -1) ∉ T := by
  have hR : IsClosed (range f) := (isCompact_range f.continuous).isClosed
  have hconn : IsConnected (range f) := isConnected_range f.continuous
  have hinj := C.isOpenEmbedding.injective
  have hmem : ∀ p : F × ℝ, C.toFun p ∈ range f ↔ p.2 = 0 := by
    rintro ⟨x, t⟩
    constructor
    · rintro ⟨y, hy⟩
      rw [← C.zero] at hy
      exact (congrArg Prod.snd (hinj hy)).symm
    · rintro (rfl : t = 0)
      exact ⟨x, (C.zero x).symm⟩
  have hcomp : ∀ x ∈ range f, ∀ p, C.toFun p ∈ connectedComponent x := by
    rintro _ ⟨y, rfl⟩ p
    have h : IsPreconnected (range C.toFun) := isPreconnected_range C.toFun.continuous
    exact h.subset_connectedComponent ⟨(y, 0), C.zero y⟩ ⟨p, rfl⟩
  constructor
  · rintro ⟨-, h⟩ T hT hTR ⟨x, hx⟩ y hy
    refine h (f x) ⟨x, rfl⟩ ?_
    have hTK : T ⊆ connectedComponent (f x) := by
      rw [connectedComponent_eq (hcomp _ ⟨x, rfl⟩ (x, 1))]
      exact hT.subset_connectedComponent hx
    -- the two sides of the surface and the set `T` form a connected set `W`
    have hpos : IsPreconnected (C.toFun '' (univ ×ˢ Ioi 0)) :=
      (isPreconnected_univ.prod isPreconnected_Ioi).image _ C.toFun.continuous.continuousOn
    have hneg : IsPreconnected (C.toFun '' (univ ×ˢ Iio 0)) :=
      (isPreconnected_univ.prod isPreconnected_Iio).image _ C.toFun.continuous.continuousOn
    have hW : IsPreconnected (T ∪ C.toFun '' (univ ×ˢ Ioi 0) ∪ C.toFun '' (univ ×ˢ Iio 0)) :=
      IsPreconnected.union _ (Or.inl hy) ⟨(y, -1), by simp, rfl⟩
        (IsPreconnected.union _ hx ⟨(x, 1), by simp, rfl⟩ hT hpos) hneg
    set W := T ∪ C.toFun '' (univ ×ˢ Ioi 0) ∪ C.toFun '' (univ ×ˢ Iio 0) with hWdef
    have hWK : W ⊆ connectedComponent (f x) \ range f := by
      rintro z ((hz | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · exact ⟨hTK hz, fun hz' => hTR.le_bot ⟨hz, hz'⟩⟩
      · exact ⟨hcomp _ ⟨x, rfl⟩ p, fun h' => (hp.2 : 0 < p.2).ne' ((hmem p).1 h')⟩
      · exact ⟨hcomp _ ⟨x, rfl⟩ p, fun h' => (hp.2 : p.2 < 0).ne ((hmem p).1 h')⟩
    have hcol : ∀ z ∈ range C.toFun, z ∉ range f → z ∈ W := by
      rintro _ ⟨p, rfl⟩ hp
      rcases lt_trichotomy p.2 0 with h0 | h0 | h0
      · exact Or.inr ⟨p, ⟨mem_univ _, h0⟩, rfl⟩
      · exact absurd ((hmem p).2 h0) hp
      · exact Or.inl (Or.inr ⟨p, ⟨mem_univ _, h0⟩, rfl⟩)
    -- an open set that contains `W` and a point of another open set would disconnect the component
    have key : ∀ u v : Set M, IsOpen u → IsOpen v →
        connectedComponent (f x) \ range f ⊆ u ∪ v → W ⊆ u →
        ((connectedComponent (f x) \ range f) ∩ v).Nonempty →
        ((connectedComponent (f x) \ range f) ∩ (u ∩ v)).Nonempty := by
      rintro u v hu hv huv hWu ⟨z, hz, hzv⟩
      obtain ⟨w, hw, hwu, hwv⟩ := isPreconnected_connectedComponent (x := f x)
        (u ∪ range C.toFun) (v ∩ (range f)ᶜ) (hu.union C.isOpenEmbedding.isOpen_range)
        (hv.inter hR.isOpen_compl) (fun w hw => by
          by_cases hwR : w ∈ range f
          · obtain ⟨y', rfl⟩ := hwR
            exact Or.inl (Or.inr ⟨(y', 0), C.zero y'⟩)
          · rcases huv ⟨hw, hwR⟩ with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr ⟨h', hwR⟩)
        ⟨f x, mem_connectedComponent, Or.inr ⟨(x, 0), C.zero x⟩⟩ ⟨z, hz.1, hzv, hz.2⟩
      refine ⟨w, ⟨hw, hwv.2⟩, ?_, hwv.1⟩
      rcases hwu with h' | h'
      · exact h'
      · exact hWu (hcol w h' hwv.2)
    rintro u v hu hv huv hu' hv'
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : W ⊆ u ∨ W ⊆ v := by
      by_contra hcon
      rw [not_or, not_subset, not_subset] at hcon
      obtain ⟨⟨a, haW, hau⟩, b, hbW, hbv⟩ := hcon
      obtain ⟨c, hc, hc'⟩ := hW u v hu hv (hWK.trans huv)
        ⟨b, hbW, (huv (hWK hbW)).resolve_right hbv⟩ ⟨a, haW, (huv (hWK haW)).resolve_left hau⟩
      exact eq_empty_iff_forall_notMem.1 hne c ⟨hWK hc, hc'⟩
    rcases hsub with h' | h'
    · exact (key u v hu hv huv h' hv').ne_empty hne
    · refine (key v u hv hu (by rwa [union_comm]) h' hu').ne_empty ?_
      rwa [inter_comm v u]
  · refine fun h => ⟨hconn, ?_⟩
    rintro _ ⟨x, rfl⟩ hpre
    refine h _ hpre disjoint_sdiff_left ⟨x, hcomp _ ⟨x, rfl⟩ _, fun h' => ?_⟩ x
      ⟨hcomp _ ⟨x, rfl⟩ _, fun h' => ?_⟩
    · exact one_ne_zero ((hmem _).1 h')
    · exact (neg_ne_zero.2 one_ne_zero) ((hmem _).1 h')

end Published3
