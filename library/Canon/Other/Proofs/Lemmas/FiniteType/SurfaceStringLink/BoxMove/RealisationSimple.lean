import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Recentre
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationObstacles
import Mathlib.Topology.Separation.Lemmas

/-!
# Realisation by simple strict trees

A word is realised as soon as surgery on a strict tree in the box that is simple for the slots,
with one disk-leaf at each slot, turns them into the strands of the word moved by a diffeomorphism
fixed outside the box: recentring the disk-leaves puts the slots into the holes of the leaves.

## Main results

* `Canon.SlabTangle.IsRealised.of_isSimpleFor`, `Canon.SlabTangle.IsRealised.of_image_iUnion`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SlabTangle

open Clasper

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ}

/-- At the top of the box a strand is over the place of its slot. -/
private theorem strand_apply_two (w : BraidWord N) (p : Fin N) :
    BraidWord.strand w p 2 = !₂[(p : ℝ) + 1, 0, 2] := by
  have hu : (w.length : ℝ) * (1 - 2) ≤ 0 := by
    linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]
  simp only [BraidWord.strand, BraidWord.strandX_above w p hu, BraidWord.strandY_above w p hu]

/-- If a map fixing the outside of the box turns the slots into the strands of a word moved by a
diffeomorphism with the same property, it turns each slot into the strand from the same place at
the top. -/
theorem image_slot_eq_of_iUnion {w : BraidWord N} {ψ : V → V} {Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}
    (hψc : ∀ p, ContinuousOn ψ (slot (N := N) p)) (hψ : ∀ x ∉ interior (slotBox N), ψ x = x)
    (hΦ : ∀ x ∉ slotBox N, Φ x = x)
    (h : ψ '' (⋃ p : Fin N, slot p) = Φ '' ⋃ p, BraidWord.strand w p '' Icc (-1) 2) (p : Fin N) :
    ψ '' slot p = Φ '' (BraidWord.strand w p '' Icc (-1) 2) := by
  set S : Fin N → Set V := fun q => Φ '' (BraidWord.strand w q '' Icc (-1) 2) with hS
  have hdisj : ∀ {q q' : Fin N} {x : V}, x ∈ S q → x ∈ S q' → q = q' := by
    rintro q q' x ⟨_, ⟨y, -, rfl⟩, rfl⟩ ⟨_, ⟨z, -, rfl⟩, e⟩
    have e' := Φ.injective e
    have h0 := congrArg (fun v : V => v 0) e'
    have h1 := congrArg (fun v : V => v 1) e'
    have h2 := congrArg (fun v : V => v 2) e'
    simp [BraidWord.strand] at h0 h1 h2
    subst h2
    exact (BraidWord.strandXY_injective w h0 h1).symm
  have hclosed : ∀ q, IsClosed (S q) := fun q =>
    ((isCompact_Icc.image (BraidWord.contDiff_strand w q).continuous).image
      Φ.continuous).isClosed
  -- a slot goes into the strand with the same top, as its image is connected
  have hle : ∀ q : Fin N, ψ '' slot q ⊆ S q := fun q => by
    have hconn : IsPreconnected (ψ '' slot q) :=
      (isPreconnected_Icc.image _ (BraidWord.contDiff_strand _ q).continuous.continuousOn).image _
        (hψc q)
    have hsub : ψ '' slot q ⊆ S q ∪ ⋃ q' : {q' // q' ≠ q}, S q' := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨_, hm, e⟩ := h.subset (mem_image_of_mem ψ (mem_iUnion.2 ⟨q, hx⟩))
      obtain ⟨q', hq'⟩ := mem_iUnion.1 hm
      have hmem : ψ x ∈ S q' := e ▸ mem_image_of_mem _ hq'
      by_cases hqq : q' = q
      · exact .inl (hqq ▸ hmem)
      · exact .inr (mem_iUnion.2 ⟨⟨q', hqq⟩, hmem⟩)
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _ (hclosed q)
      (isClosed_iUnion_of_finite fun q' => hclosed _) hsub ?_).resolve_right fun hout => ?_
    · refine eq_empty_of_forall_notMem fun x ⟨_, hx, hx'⟩ => ?_
      obtain ⟨⟨q', hne⟩, hq'⟩ := mem_iUnion.1 hx'
      exact hne (hdisj hq' hx)
    -- both maps fix the point at the top
    set T : V := !₂[(q : ℝ) + 1, 0, 2] with hT
    have hTc : T ∈ closure (slotBox N)ᶜ := by
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (f := fun t : ℝ => !₂[(q : ℝ) + 1, 0, 2 + t]) ?_ (eventually_nhdsWithin_of_forall
          fun t (ht : 0 < t) hm => ?_)
      · have hc : Continuous fun t : ℝ => (!₂[(q : ℝ) + 1, 0, 2 + t] : V) := by fun_prop
        simpa [hT] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · have := hm.2.2.2
        simp at this
        linarith
    have hψT : ψ T = T := hψ T fun hm => by
      rw [closure_compl] at hTc
      exact hTc hm
    have hΦT : Φ T = T :=
      EqOn.closure (f := Φ) (g := id) (fun x hx => hΦ x hx) Φ.continuous continuous_id hTc
    have hT1 : T ∈ ψ '' slot q := ⟨T, ⟨2, by norm_num, strand_apply_two _ q⟩, hψT⟩
    have hT2 : T ∈ S q := ⟨T, ⟨2, by norm_num, strand_apply_two w q⟩, hΦT⟩
    obtain ⟨⟨q', hne⟩, hq'⟩ := mem_iUnion.1 (hout hT1)
    exact hne (hdisj hq' hT2)
  refine Subset.antisymm (hle p) fun y hy => ?_
  obtain ⟨x, hm, rfl⟩ := h.symm.subset (image_mono (subset_iUnion (fun q : Fin N =>
    BraidWord.strand w q '' Icc (-1) 2) p) hy)
  obtain ⟨q, hxq⟩ := mem_iUnion.1 hm
  obtain rfl := hdisj (hle q (mem_image_of_mem _ hxq)) hy
  exact mem_image_of_mem _ hxq

/-- A point of a slot lies over the place of the slot. -/
theorem slot_apply_zero {p : Fin N} {x : V} (hx : x ∈ slot p) : x 0 = (p : ℝ) + 1 := by
  obtain ⟨z, -, rfl⟩ := hx
  simp [BraidWord.strand, BraidWord.strandX]

/-- A strict tree in the box that is simple for the slots, with one disk-leaf at each slot, shows
that the word to whose strands surgery on it turns the slots is realised. -/
theorem IsRealised.of_isSimpleFor {k : ℕ} {w : BraidWord N}
    (T : GraphClasper (standardOrientation 3)) (leaf : Fin N → Fin T.numConstituents)
    {ψ : V → V} {Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (htree : T.IsTree) (hstrict : T.IsStrict)
    (hk : k ≤ T.numNodes) (hreg : T.region ⊆ interior (slotBox N))
    (hfor : T.IsSimpleFor (⋃ p : Fin N, slot p)) (hleaf : ∀ p, T.kind (leaf p) = .diskLeaf)
    (hsurj : ∀ v, T.kind v = .diskLeaf → ∃ p, leaf p = v)
    (hmeet : ∀ p, ∃ x ∈ Clasper.slab, T.constituentChart (leaf p) x ∈ slot p)
    (hψ : T.IsTamingMap ψ) (hΦ : ∀ x ∉ slotBox N, Φ x = x)
    (hstr : ∀ p, ψ '' slot p = Φ '' (BraidWord.strand w p '' Icc (-1) 2)) : IsRealised k w := by
  obtain ⟨h, χ, hfor', hχ, heq, hd⟩ := hfor.exists_recentred hψ
  have hmeet' : ∀ p, ∃ r ∈ Clasper.slab, h.recentred.constituentChart (leaf p) r ∈ slot p := by
    intro p
    obtain ⟨x, hx, hxp⟩ := hmeet p
    obtain ⟨r, hr, rfl⟩ := (h.isShift (leaf p)).surjOn hx
    exact ⟨r, hr, hxp⟩
  refine ⟨h.recentred, leaf, χ, Φ, htree, hstrict, hk, h.region_recentred.trans_subset hreg,
    ⟨hfor', fun v hv => ⟨{(0, 0)}, ⟨fun a ha => by
        rw [Finset.mem_singleton.1 ha]; norm_num, fun r hr => (hd v hv r hr).trans (by
        simp [Prod.ext_iff])⟩, Finset.card_singleton _⟩⟩, hleaf, hsurj,
    fun p => ⟨hmeet' p, fun q r hr hrq => ?_⟩, hχ, hΦ, fun p => ?_⟩
  · -- the centre line of the disk-leaf lies in one slot
    have hzero : ∀ {q : Fin N} {r : V}, r ∈ Clasper.slab →
        h.recentred.constituentChart (leaf p) r ∈ slot q → r 0 = 0 ∧ r 1 = 0 :=
      fun hr hm => (hd (leaf p) (hleaf p) _ hr).1 (mem_iUnion.2 ⟨_, hm⟩)
    obtain ⟨r₀, hr₀, hr₀p⟩ := hmeet' p
    obtain ⟨e0, e1⟩ := hzero hr hrq
    obtain ⟨f0, f1⟩ := hzero hr₀ hr₀p
    refine ⟨?_, by rw [e0, e1]; norm_num⟩
    let L : ℝ → V := fun z => !₂[0, 0, z]
    have hchart : Continuous (h.recentred.constituentChart (leaf p)) := by
      have hemb := h.recentred.constituentChart_isPositiveEmbeddingOn (leaf p)
      rw [show h.recentred.kind (leaf p) = .diskLeaf from hleaf p] at hemb
      exact continuousOn_univ.1 hemb.2.1.continuousOn
    have hcont : Continuous fun z : ℝ => (h.recentred.constituentChart (leaf p) (L z)) 0 :=
      (by fun_prop : Continuous fun y : V => y 0).comp (hchart.comp (by fun_prop))
    have hconn : IsPreconnected ((fun z : ℝ => (h.recentred.constituentChart (leaf p) (L z)) 0) ''
        Icc (-2) 2) := isPreconnected_Icc.image _ hcont.continuousOn
    have hsub : (fun z : ℝ => (h.recentred.constituentChart (leaf p) (L z)) 0) '' Icc (-2) 2 ⊆
        range fun q : Fin N => (q : ℝ) + 1 := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨q', hq'⟩ := mem_iUnion.1 ((hd (leaf p) (hleaf p) (L z)
        ⟨by simp [L], by simp [L], by simpa [L] using hz⟩).2 ⟨by simp [L], by simp [L]⟩)
      exact ⟨q', (slot_apply_zero hq').symm⟩
    have hline : ∀ {r : V}, r 0 = 0 → r 1 = 0 → L (r 2) = r := fun h0 h1 => by
      ext i
      fin_cases i <;> simp [L, h0, h1]
    have e := (finite_range fun q : Fin N => (q : ℝ) + 1).countable.isTotallyDisconnected
      _ hsub hconn ⟨r 2, hr.2.2, rfl⟩ ⟨r₀ 2, hr₀.2.2, rfl⟩
    simp only [hline e0 e1, hline f0 f1, slot_apply_zero hrq, slot_apply_zero hr₀p,
      add_left_inj, Nat.cast_inj] at e
    exact Fin.ext e
  · rw [(heq.mono (subset_iUnion (fun p : Fin N => slot p) p)).image_eq, hstr p]

/-- It suffices that surgery turns the slots, taken together, into the strands of the word moved
by a diffeomorphism fixed outside the box. -/
theorem IsRealised.of_image_iUnion {k : ℕ} {w : BraidWord N}
    (T : GraphClasper (standardOrientation 3)) (leaf : Fin N → Fin T.numConstituents)
    {ψ : V → V} {Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (htree : T.IsTree) (hstrict : T.IsStrict)
    (hk : k ≤ T.numNodes) (hreg : T.region ⊆ interior (slotBox N))
    (hfor : T.IsSimpleFor (⋃ p : Fin N, slot p)) (hleaf : ∀ p, T.kind (leaf p) = .diskLeaf)
    (hsurj : ∀ v, T.kind v = .diskLeaf → ∃ p, leaf p = v)
    (hmeet : ∀ p, ∃ x ∈ Clasper.slab, T.constituentChart (leaf p) x ∈ slot p)
    (hψ : T.IsTamingMap ψ) (hΦ : ∀ x ∉ slotBox N, Φ x = x)
    (hstr : ψ '' (⋃ p : Fin N, slot p) = Φ '' ⋃ p, BraidWord.strand w p '' Icc (-1) 2) :
    IsRealised k w := by
  refine .of_isSimpleFor T leaf htree hstrict hk hreg hfor hleaf hsurj hmeet hψ hΦ fun p => ?_
  obtain ⟨τ, σ, hτ, g, hout⟩ := hψ
  refine image_slot_eq_of_iUnion (fun q => g.contMDiffOn.continuousOn.mono fun x hx hm => ?_)
    (fun x hx => hout x fun hm => hx (hreg hm)) hΦ hstr p
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  exact GraphClasper.notMem_halfEdgeImage_hairpin hfor.1 i ((hτ.2 i).2.1 ▸ hi)
    (mem_iUnion.2 ⟨q, hx⟩)

end Canon.SlabTangle

end
