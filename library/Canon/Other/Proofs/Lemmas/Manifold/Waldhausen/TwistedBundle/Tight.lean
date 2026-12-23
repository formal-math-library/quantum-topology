import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.ColourInjective
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.FaceUnique
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.HalfDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.OuterPieces
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.RimCrossings
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamEnds
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Surgery

/-!
# Tight carvings

Among the slab systems of a transverse carving one has fewest crossings. When the surface of a
lean carving has least rank weight and the slabs have fewest crossings, the carving is tight if
the group of the boundary has index two in that of the manifold.

## Main results

* `Canon.Carving.IsTransverse.exists_isCrossingMinimal`
* `Canon.Carving.IsLean.exists_isTight`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Carving

variable {W : Type} [TopologicalSpace W] {K : Carving W}

/-- A transverse carving has one with the same surface and band and fewest crossings. -/
theorem IsTransverse.exists_isCrossingMinimal (ht : K.IsTransverse) :
    ∃ K' : Carving W, K'.IsCrossingMinimal ∧ K'.complexity = K.complexity ∧
      (K.IsLean → K'.IsLean) := by
  classical
  have hex : ∃ n, ∃ K' : Carving W, K'.body = K.body ∧ K'.bandSides = K.bandSides ∧
      K'.seam = K.seam ∧ K'.numSlabs = K.numSlabs ∧ K'.IsTransverse ∧ K'.crossingCount = n :=
    ⟨_, K, rfl, rfl, rfl, rfl, ht, rfl⟩
  obtain ⟨K', hbody, hsides, hseam, hnum, ht', hcount⟩ := Nat.find_spec hex
  have houter : K'.outer = K.outer := by
    change manifoldBoundary 3 W ∩ K'.body = manifoldBoundary 3 W ∩ K.body
    rw [hbody]
  let K₀ : Carving W :=
    { K with
      numSlabs := K'.numSlabs
      slab := K'.slab
      slabsInBody := by
        have h : SlabsInBody K'.slab K'.body (K'.outer ∪ K'.bandSides) := K'.slabsInBody
        rw [hbody, houter, hsides] at h
        exact h
      nonempty_homeomorph_ball := by
        have h : ∀ z ∈ slabComplement K'.slab K'.body,
            Nonempty (connectedComponentIn (slabComplement K'.slab K'.body) z ≃ₜ
              closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := K'.nonempty_homeomorph_ball
        rw [hbody] at h
        exact h
      subset_ball := by
        have h : ∀ z ∈ slabComplement K'.slab K'.body,
            connectedComponentIn K'.body z ∩ slabComplement K'.slab K'.body ⊆
              connectedComponentIn (slabComplement K'.slab K'.body) z := K'.subset_ball
        rw [hbody] at h
        exact h }
  have hcr : ∀ i, K₀.crossings i = K'.crossings i := fun i => by
    change {z | _ ∧ K'.slab i (z, _) ∈ K.seam} = {z | _ ∧ K'.slab i (z, _) ∈ K'.seam}
    rw [hseam]
  have htr : K₀.IsTransverse :=
    ⟨fun i => (hcr i).symm ▸ ht'.finite_crossings i, fun i z t hz => by
      change K'.slab i (z, t) ∈ K.seam ↔ K'.slab i (z, _) ∈ K.seam
      rw [← hseam]
      exact ht'.slab_mem_seam_iff i z t hz⟩
  refine ⟨K₀, ⟨htr, fun L hb hs hse hn hL => ?_⟩, rfl, fun h => h⟩
  have hK₀ : K₀.crossingCount = K'.crossingCount :=
    Finset.sum_congr rfl fun i _ => congrArg ncard (hcr i)
  rw [hK₀, hcount]
  exact Nat.find_min' hex ⟨L, hb, hs, hse, hn.trans hnum, hL, rfl⟩

/-- When the boundary is connected and π₁-injective, with group of index two in that of the
manifold, a manifold with a lean transverse carving has a tight one. -/
theorem IsLean.exists_isTight [T2Space W] [CompactSpace W] [ConnectedSpace W]
    (hW : IsTopologicalManifoldWithBoundary 3 W) [PreconnectedSpace (manifoldBoundary 3 W)]
    (hbd : IsPi1Injective (manifoldBoundary 3 W))
    (hidx : ∀ x : manifoldBoundary 3 W, (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 W, W)) x).range.index = 2)
    (hK : K.IsLean) (hKt : K.IsTransverse) : ∃ K' : Carving W, K'.IsTight := by
  classical
  have hex : ∃ n, ∃ L : Carving W, L.IsLean ∧ L.IsTransverse ∧ L.complexity = n :=
    ⟨_, K, hK, hKt, rfl⟩
  obtain ⟨L, hLl, hLt, hLn⟩ := Nat.find_spec hex
  obtain ⟨M, hM, hMn, hMl⟩ := hLt.exists_isCrossingMinimal
  have hMl := hMl hLl
  have ht := hM.isTransverse
  have hmin : ∀ (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (H : (M.shrink hr).HalfDisc),
      ¬ H.IsEssential := by
    intro r hr H hH
    obtain ⟨N, hNl, hNt, hN⟩ := hH.exists_complexity_lt hW hMl
    refine Nat.find_min hex ?_ ⟨N, hNl, hNt, rfl⟩
    rw [← hLn, ← hMn]
    exact hN
  have hinjO := hMl.isPi1Injective_outer hW hbd
  have hinjB := hMl.isPi1Injective_bandSides hW
  have ho := hM.isFaceUniqueIn hW (.inl rfl)
  have hb := hM.isFaceUniqueIn hW (.inr rfl)
  have hbi := isBoundaryIncompressible_of_moves hW ht hinjB ho hb
    (fun x hx i t ht0 u v hu hv huo hvb =>
      hM.exists_crossing_of_both_colours hW hx i t ht0 u v hu hv huo hvb)
    (exists_seam_homotopic_of_inessential hW hmin)
  have h4 := ht.four_le_crossings_of_incompressible hinjO hinjB hbi
  exact ⟨M, ht, h4, fun x hx => hMl.seam_meets_slab hW hx,
    ht.seam_ends_ne_of_faceUnique ho hb h4, encard_outer_pieces_le hW hidx ht ho hbi⟩

end Canon.Carving

end
