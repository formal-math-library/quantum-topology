/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Skein.Centre.VertexLoop.Main
import Canon.Lemmas.Skein.Peripheral.AddLoops
import Canon.Lemmas.Skein.ThreadedIndependent
import Canon.Lemmas.Surface.IdealRealization.SmoothExists
import Canon.Lemmas.Surface.NormalCurve.Isotopic
import Canon.Lemmas.Surface.PeripheralAroundLoop

/-!
# The loops around the punctures of a triangulated surface

Let `lam` be a smooth ideal triangulation of a connected oriented surface without boundary. Its
ideal vertices are the punctures of the surface, and every peripheral loop of the surface is
isotopic to the loop around one of them, which in normal position meets every edge once for each
end of the edge at this vertex.

## Main statements

* `Surface.IdealTriangulation.exists_vertexLoops`: pairwise disjoint smooth loops around the ideal
  vertices, away from a given compact subset, such that every smooth peripheral loop is isotopic to
  one of them.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Surface

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

open Classical in
/-- The numbers of ends of the edges at an ideal vertex determine the vertex. -/
theorem IdealTriangulation.eq_of_vertexNumbers_eq {v w : lam.Vertex}
    (h : ∀ f j, (if lam.vertex f j = v then (1 : ℤ) else 0) +
        (if lam.vertex f (j + 1) = v then 1 else 0) =
      (if lam.vertex f j = w then 1 else 0) + (if lam.vertex f (j + 1) = w then 1 else 0)) :
    v = w := by
  obtain ⟨f, j, rfl⟩ : ∃ f j, lam.vertex f j = v := by
    obtain ⟨⟨f, j⟩, hv⟩ := Quot.exists_rep v
    exact ⟨f, j, hv⟩
  by_contra hne
  have h1 := h f j
  have h2 := h f (j + 1)
  have h3 := h f (j + 1 + 1)
  rw [show j + 1 + 1 + 1 = j by omega] at h3
  rw [if_pos rfl, if_neg hne] at h1 h3
  split_ifs at h1 h2 h3 <;> simp_all

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A connected union of the curves of a curve system is one of them. -/
theorem IsCurveSystem.exists_range_eq [T2Space S] {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) (hc : IsConnected (⋃ i, range (γ i))) :
    ∃ i, range (γ i) = ⋃ i, range (γ i) := by
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hcl : ∀ j, IsClosed (range (γ j)) := fun j => by
    rw [← (hγ.periodic j).image_Icc one_pos 0]
    exact (isCompact_Icc.image (hγ.contMDiff j).continuous).isClosed
  refine ⟨i, (subset_iUnion (fun i => range (γ i)) i).antisymm ?_⟩
  by_contra hnot
  obtain ⟨y, hy, hyi⟩ := not_subset.1 hnot
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  have hji : j ≠ i := fun h => hyi (h ▸ hj)
  obtain ⟨z, -, ⟨s, rfl⟩, hz⟩ := isPreconnected_closed_iff.1 hc.isPreconnected _
    (⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (γ j)) (hcl i)
    ((toFinite _).isClosed_biUnion fun j _ => hcl j)
    (iUnion_subset fun j w hw => (em (j = i)).imp (fun h : j = i => h ▸ hw) fun h =>
      mem_biUnion h hw)
    ⟨x, hx, hi⟩ ⟨y, hy, mem_biUnion hji hj⟩
  obtain ⟨k, hk, t, ht⟩ := mem_iUnion₂.1 hz
  exact hk (hγ.eq_imp k i t s ht).1

/-- A smooth simple closed curve with the class of a nonempty smooth multicurve in the skein algebra
bounds no smooth disc. -/
theorem IsSmoothMulticurve.not_boundsSmoothDisk_of_curveClass_eq [T2Space S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {C D : Set S}
    (hD : IsSmoothMulticurve D) (hne : D.Nonempty)
    (h : Skein.curveClass o ℤ 1 C = Skein.curveClass o ℤ 1 D) : ¬ BoundsSmoothDisk C := by
  intro hC
  obtain ⟨b, hb⟩ := Skein.exists_basis_curveClass_smoothMulticurveClass o ℤ 1
  have hE : IsSmoothMulticurve (∅ : Set S) :=
    ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, (iUnion_of_empty _).symm⟩
  have hone : Skein.curveClass o ℤ 1 (∅ : Set S) = 1 := by
    rw [Skein.curveClass_of_forall_isInteriorPoint o ℤ _ (C := (∅ : Set S)) (fun _ h => h.elim),
      Set.empty_prod, Skein.FramedLink.ofSet_empty]
    rfl
  rw [Skein.curveClass_of_boundsSmoothDisk o ℤ 1 hC, ← hone, ← hb (.mk ∅ hE) ∅ ⟨hE, rfl⟩,
    ← hb (.mk D hD) D ⟨hD, rfl⟩] at h
  have h1 : SmoothMulticurveClass.mk ∅ hE ≠ SmoothMulticurveClass.mk D hD := fun he => by
    obtain ⟨Φ, -, -, hΦ⟩ := (SmoothMulticurveClass.mk_eq_mk_iff hE hD).1 he
    rw [image_empty] at hΦ
    exact hne.ne_empty hΦ.symm
  have h2 := congrArg (fun z => b.repr z (.mk D hD)) h
  simp [h1] at h2

namespace IdealTriangulation

open Classical in
/-- **The loops around the punctures.** Let `lam` be a smooth ideal triangulation of a connected
oriented surface without boundary, and `K` a compact subset of the surface. Around the ideal
vertices `v` of `lam` there are pairwise disjoint smooth peripheral loops `c v` which do not meet
`K`; in normal position the loop `c v` meets every edge once for each end of the edge at `v`. Every
smooth peripheral loop of the surface is isotopic to one of them. -/
theorem exists_vertexLoops [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S]
    [ConnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {K : Set S}
    (hK : IsCompact K) :
    ∃ c : lam.Vertex → Set S,
      (∀ v, IsSmoothSimpleClosedCurve (c v) ∧ IsPeripheralLoop (c v) ∧ Disjoint (c v) K ∧
        ∃ (D : Set S) (k : E → ℤ), lam.IsNormalCurve D k ∧ SmoothIsotopic (c v) D ∧
          ∀ f j, k (lam.side f j) = (if lam.vertex f j = v then 1 else 0) +
            (if lam.vertex f (j + 1) = v then 1 else 0)) ∧
      Pairwise (Function.onFun Disjoint c) ∧
      ∀ C, IsSmoothSimpleClosedCurve C → IsPeripheralLoop C → ∃ v, SmoothIsotopic C (c v) := by
  have hfin := lam.finite_faces
  have := Fintype.ofFinite F
  have hs : SideLeTwo lam.side := lam.sideLeTwo
  have : Fact (SideLeTwo lam.side) := ⟨hs⟩
  have hb : ∀ f k, ¬ IdealRealization.IsBoundarySide lam.side f k := fun f k hbs =>
    not_isBoundaryEdge_of_boundaryless (lam := lam) (lam.side f k)
      ⟨(f, k), rfl, fun p hp => hbs p hp⟩
  have : ConnectedSpace (IdealRealization lam.side) :=
    lam.toHomeomorph.symm.surjective.connectedSpace lam.toHomeomorph.symm.continuous
  have : Nonempty F := by
    obtain ⟨⟨f, -⟩⟩ : Nonempty (IdealRealization lam.side) := inferInstance
    exact ⟨f⟩
  -- the surface is a closed surface without one point for each ideal vertex
  obtain ⟨X, _, _, _, oX, P, j, _, _, hbd, hP, hj, hr, hPcard⟩ :=
    IdealRealization.exists_isOpenEmbedding_compl (side := lam.side) hb
  obtain ⟨g, hg⟩ := exists_isOfType_of_isOpenEmbedding_compl oX hbd hP hj hr
  obtain ⟨ι, hι⟩ := (hg.of_homeomorph lam.toHomeomorph).exists_isPuncturedSurface
  have : CompactSpace (standard g) := hι.1.compactSpace
  have : T2Space (standard g) := hι.1.t2Space
  -- the normal loop around an ideal vertex goes around one puncture
  choose k hk using lam.exists_vertexNumbers
  choose D hD hDp using fun v => exists_isNormalCurve_isPeripheralLoop h v (hk v)
  have hDs : ∀ v, IsSmoothSimpleClosedCurve (D v) ∧ ¬ BoundsSmoothDisk (D v) := fun v => by
    obtain ⟨n, γ, hγ, he, -⟩ := hD v
    obtain ⟨c, hc, hcD⟩ := (hDp v).isSimpleClosedCurve
    obtain ⟨i, hi⟩ := hγ.toIsCurveSystem.exists_range_eq
      (he ▸ hcD ▸ isConnected_range hc.continuous)
    rw [he, ← hi]
    exact ⟨hγ.isSmoothSimpleClosedCurve i, hγ.not_boundsSmoothDisk_range h i⟩
  choose p hp hDa using fun v => (hDp v).exists_isPeripheralLoopAround hι.2.1 hι.2.2.1
  have hpinj : Function.Injective fun v => (⟨p v, hp v⟩ : ↥(range ι)ᶜ) := fun v w hvw => by
    have hvw' : p v = p w := congrArg Subtype.val hvw
    have h1 := Skein.KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround o ℤ 1
      hι (hDs v).1 (hDs w).1 (hDa v) (hvw' ▸ hDa w)
    have h2 := (hD v).eq_of_smoothIsotopic h (hD w)
      ((Skein.ThreadedDiagram.curveClass_eq_iff_smoothIsotopic o ℤ 1 (hDs v).1 (hDs v).2 (hDs w).1
        (hDs w).2).1 h1)
    exact eq_of_vertexNumbers_eq fun f j => by rw [← hk v, ← hk w, h2]
  have hpbij : Function.Bijective fun v => (⟨p v, hp v⟩ : ↥(range ι)ᶜ) := by
    have : Finite ↥(range ι)ᶜ := hι.2.2.1
    refine hpinj.bijective_of_nat_card_le ?_
    rw [Nat.card_coe_set_eq, hι.2.2.2, hPcard]
    exact le_rfl
  -- smooth loops around the punctures which do not meet the compact subset
  obtain ⟨c, hc, hcd⟩ := Skein.KCF.exists_disjoint_peripheral_loops o hι hK
  have hiso : ∀ v C, IsSmoothSimpleClosedCurve C →
      IsPeripheralLoopAround (range ι)ᶜ (p v) (ι '' C) → SmoothIsotopic C (D v) := by
    intro v C hC hCv
    have h1 := Skein.KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround o ℤ 1
      hι hC (hDs v).1 hCv (hDa v)
    have hDm : IsSmoothMulticurve (D v) :=
      ⟨1, fun _ => D v, fun _ => hDs v, fun i j hij => absurd (Subsingleton.elim i j) hij,
        (iUnion_const _).symm⟩
    have hne : (D v).Nonempty := by
      obtain ⟨c, hc, hcD⟩ := (hDp v).isSimpleClosedCurve
      exact hcD ▸ range_nonempty c
    exact (Skein.ThreadedDiagram.curveClass_eq_iff_smoothIsotopic o ℤ 1 hC
      (hDm.not_boundsSmoothDisk_of_curveClass_eq o hne h1) (hDs v).1 (hDs v).2).1 h1
  refine ⟨fun v => c (p v), fun v => ⟨(hc _ (hp v)).1,
    IsPeripheralLoopAround.isPeripheralLoop hι.2.1.isEmbedding (hc _ (hp v)).2.1,
    (hc _ (hp v)).2.2, D v, k v, hD v, hiso v _ (hc _ (hp v)).1 (hc _ (hp v)).2.1, hk v⟩,
    fun v w hvw => hcd _ _ (hp v) (hp w) fun he => hvw (hpinj (Subtype.ext he)),
    fun C hC hCp => ?_⟩
  obtain ⟨u, hu, hCu⟩ := hCp.exists_isPeripheralLoopAround hι.2.1 hι.2.2.1
  obtain ⟨v, hv⟩ := hpbij.surjective ⟨u, hu⟩
  obtain rfl : p v = u := congrArg Subtype.val hv
  exact ⟨v, (hiso v C hC hCu).trans (hiso v _ (hc _ (hp v)).1 (hc _ (hp v)).2.1).symm⟩

end IdealTriangulation

end Surface
