/-
When each vertex of the tree of a collared set has two neighbours.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.ExtremalPiece
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.PieceMap
import Mathlib.Topology.Subpath

/-!
# Two neighbours at each vertex

If from each side of a collared set one gets back to it, off it in between, along a way that is
not homotopic into it, then each vertex of its tree has two neighbours.  The condition does not
mention the collar, so homeomorphisms carry it.

## Main results

* `NormalSurfaces.TorusPosition.exists_adj_ne_of_returns`
-/

noncomputable section

open Set Topology Filter Canon
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open scoped unitInterval

namespace NormalSurfaces.TorusPosition

variable {M : Type*} [TopologicalSpace M]

/-- A path out of the collared set leads to an end of its edge. -/
theorem exists_side_of_path_out (D : TwoSidedCut M) {x₀ x y : M} (hx : x ∈ D.surface)
    (hy : y ∉ D.surface) (θ : Path x y) (hθ : ∀ t : I, t ≠ 0 → θ t ∉ D.surface)
    (q : Quotient x₀ x) :
    ∃ (c : ℝ) (hc : c ≠ 0), Piece.of (W := D.surfaceᶜ) hy (q.trans (qmk θ)) =
      D.side hc (Piece.of hx q) := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
    ((θ.continuous.tendsto' 0 x θ.source).eventually_mem
      (D.isOpenEmbedding.isOpen_range.mem_nhds (D.surface_subset_range hx)))
  let t₁ : I := ⟨min (r / 2) 1, le_min (half_pos hr).le zero_le_one, min_le_right _ _⟩
  have ht₁ : (0 : ℝ) < t₁ := lt_min (half_pos hr) one_pos
  have h01 : (0 : I) ≤ t₁ := t₁.2.1
  have hin : ∀ u, θ.subpath 0 t₁ u ∈ range D.collar := fun u => by
    obtain ⟨v, hv, he⟩ := (θ.range_subpath_of_le 0 t₁ h01).le (mem_range_self u)
    rw [← he]
    refine hr' ?_
    rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg v.2.1]
    calc (v : ℝ) ≤ t₁ := hv.2
      _ ≤ r / 2 := min_le_left _ _
      _ < r := half_lt_self hr
  have hout : ∀ u, θ.subpath t₁ 1 u ∈ D.surfaceᶜ := fun u => by
    obtain ⟨v, hv, he⟩ := (θ.range_subpath_of_le t₁ 1 t₁.2.2).le (mem_range_self u)
    rw [← he]
    exact hθ v fun h => absurd hv.1 (not_le.2 (show (v : I) < t₁ from h ▸ ht₁))
  let θ₁ : Path x (θ t₁) := (θ.subpath 0 t₁).cast θ.source.symm rfl
  let θ₂ : Path (θ t₁) y := (θ.subpath t₁ 1).cast rfl θ.target.symm
  have hθe : qmk θ = (qmk θ₁).trans (qmk θ₂) := by
    obtain ⟨H⟩ : Nonempty (((θ.subpath 0 t₁).trans (θ.subpath t₁ 1)).Homotopy (θ.subpath 0 1)) :=
      ⟨Path.Homotopy.subpathTransSubpath θ 0 t₁ 1⟩
    rw [← Path.Homotopic.Quotient.mk_trans,
      show θ₁.trans θ₂ = ((θ.subpath 0 t₁).trans (θ.subpath t₁ 1)).cast θ.source.symm θ.target.symm
        from Path.ext (funext fun u => by simp [θ₁, θ₂, Path.trans_apply]),
      Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.eq.2 ⟨H⟩,
      ← Path.Homotopic.Quotient.mk_cast, Path.subpath_zero_one]
    exact congrArg qmk (Path.ext rfl)
  have hzS : θ t₁ ∈ D.surfaceᶜ := hθ t₁ fun h => by simp [h] at ht₁
  have hzR : θ t₁ ∈ range D.collar := by simpa using hin 1
  rw [hθe, ← Path.Homotopic.Quotient.trans_assoc,
    Piece.of_trans (W := D.surfaceᶜ) hzS hy _ θ₂ fun u => hout u]
  have hc : (D.coord ⟨θ t₁, hzR⟩).2 ≠ 0 := fun h => hzS (by
    rw [← show _ = θ t₁ from D.collar_coord ⟨θ t₁, hzR⟩, ← Prod.mk.eta (p := D.coord _)]
    exact D.collar_mem_surface_iff.2 h)
  refine ⟨_, hc, ?_⟩
  have key : ∀ {u : M} (hu : u ∈ D.surfaceᶜ) (he : u = D.collar ((D.coord ⟨θ t₁, hzR⟩).1,
      (D.coord ⟨θ t₁, hzR⟩).2)) (ζ : Path x u), (∀ t, ζ t ∈ range D.collar) →
      Piece.of hu (q.trans (qmk ζ)) = D.side hc (Piece.of hx q) := by
    rintro _ hu rfl ζ hζ
    exact D.of_trans_collar hx hc hc (mul_self_pos.2 hc) ζ hζ q
  exact key hzS (D.collar_coord ⟨θ t₁, hzR⟩).symm θ₁ fun u => hin u

/-- If from each side of a collared set a way leads back to it, off it in between, that with the
way out is not homotopic into it, then each vertex of its tree has two neighbours. -/
theorem exists_adj_ne_of_returns [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (D : TwoSidedCut M)
    (hback : ∀ s ∈ D.surface, ∀ (y : M) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ D.surface) →
      ∃ s' ∈ D.surface, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ D.surface) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ D.surface) ∧ (θ.trans θ'.symm).Homotopic η)
    (b : M) {v w : Piece b D.surfaceᶜ} (hvw : (D.graph b).Adj v w) :
    ∃ w', (D.graph b).Adj v w' ∧ w' ≠ w := by
  obtain ⟨c, hc, e, hcv, hcw⟩ : ∃ (c : ℝ) (hc : c ≠ 0) (e : Piece b D.surface),
      D.side hc e = v ∧ D.side (neg_ne_zero.2 hc) e = w := by
    rcases (D.graph_adj_iff hloc).1 hvw with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact ⟨-1, by norm_num, e, h1, (D.side_eq_side _ one_ne_zero (by norm_num) e).trans h2⟩
    · exact ⟨1, one_ne_zero, e, h2, h1⟩
  obtain ⟨s, hs, q, rfl⟩ := e.exists_of
  let θ : Path s (D.collar (⟨s, hs⟩, c)) :=
    (D.fibrePath ⟨s, hs⟩ 0 c).cast (D.collar_zero ⟨s, hs⟩).symm rfl
  have hθ : ∀ t : I, t ≠ 0 → θ t ∉ D.surface := fun t ht h => by
    have h' : D.collar (⟨s, hs⟩, AffineMap.lineMap 0 c (t : ℝ)) ∈ D.surface := h
    rw [D.collar_mem_surface_iff, AffineMap.lineMap_apply_ring', sub_zero, add_zero] at h'
    exact mul_ne_zero (fun h0 => ht (Subtype.ext h0)) hc h'
  obtain ⟨s', hs', θ', hθ', hne⟩ := hback s hs _ θ hθ
  have hyS : D.collar (⟨s, hs⟩, c) ∉ D.surface := fun h => hc (D.collar_mem_surface_iff.1 h)
  set q' := (q.trans (qmk θ)).trans (qmk θ').symm with hq'
  obtain ⟨c', hc', he'⟩ := exists_side_of_path_out D hs' hyS θ' hθ' q'
  have hv' : D.side hc' (Piece.of hs' q') = v := by
    rw [← he', hq', Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, ← hcv]
    have key := D.of_trans_collar hs hc hc (mul_self_pos.2 hc) θ (fun u => ⟨_, rfl⟩) q
    exact key
  have hee : Piece.of hs' q' ≠ Piece.of hs q := fun h => hne (by
    obtain ⟨η, hη, hh⟩ := Piece.of_eq_of_iff.1 h.symm
    refine ⟨η, hη, Path.Homotopic.Quotient.eq.1 ?_⟩
    have := congrArg (Path.Homotopic.Quotient.trans q.symm) hh
    simp only [hq', ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at this
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, this])
  have hadj : ∀ {d : ℝ} (hd : d ≠ 0) (f : Piece b D.surface),
      (D.graph b).Adj (D.side hd f) (D.side (neg_ne_zero.2 hd) f) := fun {d} hd f => by
    rcases hd.lt_or_gt with h | h
    · rw [D.side_eq_side hd (neg_ne_zero.2 one_ne_zero) (by linarith),
        D.side_eq_side (neg_ne_zero.2 hd) one_ne_zero (by linarith)]
      exact D.adj_ends hloc f
    · rw [D.side_eq_side hd one_ne_zero (by linarith),
        D.side_eq_side (neg_ne_zero.2 hd) (neg_ne_zero.2 one_ne_zero) (by linarith)]
      exact (D.adj_ends hloc f).symm
  refine ⟨_, hv' ▸ hadj hc' (Piece.of hs' q'), fun hw => hee ?_⟩
  rcases lt_trichotomy (c' * c) 0 with h | h | h
  · exfalso
    refine D.minus_ne_plus hloc (Piece.of hs' q') (Piece.of hs q) ?_
    rcases hc'.lt_or_gt with h' | h'
    · have hc0 : 0 < c := by nlinarith
      rw [D.side_eq_side hc' (neg_ne_zero.2 one_ne_zero) (by linarith)] at hv'
      rw [D.side_eq_side (neg_ne_zero.2 hc') one_ne_zero (by linarith)] at hw
      rw [D.side_eq_side hc one_ne_zero (by linarith)] at hcv
      rw [D.side_eq_side (neg_ne_zero.2 hc) (neg_ne_zero.2 one_ne_zero) (by linarith)] at hcw
      exact ⟨hv'.trans hcv.symm, hw.trans hcw.symm⟩
    · have hc0 : c < 0 := by nlinarith
      rw [D.side_eq_side hc' one_ne_zero (by linarith)] at hv'
      rw [D.side_eq_side (neg_ne_zero.2 hc') (neg_ne_zero.2 one_ne_zero) (by linarith)] at hw
      rw [D.side_eq_side hc (neg_ne_zero.2 one_ne_zero) (by linarith)] at hcv
      rw [D.side_eq_side (neg_ne_zero.2 hc) one_ne_zero (by linarith)] at hcw
      exact ⟨hw.trans hcw.symm, hv'.trans hcv.symm⟩
  · exact absurd h (mul_ne_zero hc' hc)
  · have hc1 := D.side_eq_side hc' hc h (Piece.of hs' q')
    have hc2 := D.side_eq_side (neg_ne_zero.2 hc') (neg_ne_zero.2 hc) (by linarith)
      (Piece.of hs' q')
    rw [hc1] at hv'
    rw [hc2] at hw
    rcases hc.lt_or_gt with h' | h'
    · rw [D.side_eq_side hc (neg_ne_zero.2 one_ne_zero) (by linarith)] at hv' hcv
      rw [D.side_eq_side (neg_ne_zero.2 hc) one_ne_zero (by linarith)] at hw hcw
      exact D.ends_injective hloc (hv'.trans hcv.symm) (hw.trans hcw.symm)
    · rw [D.side_eq_side hc one_ne_zero (by linarith)] at hv' hcv
      rw [D.side_eq_side (neg_ne_zero.2 hc) (neg_ne_zero.2 one_ne_zero) (by linarith)] at hw hcw
      exact D.ends_injective hloc (hw.trans hcw.symm) (hv'.trans hcv.symm)

end NormalSurfaces.TorusPosition

end
