/-
Gluing tangles which end at the cables of banded points.
-/
import Canon.Lemmas.Skein.Relative.CollaredGluing
import Canon.Lemmas.Skein.Relative.Reparam
import Canon.Lemmas.WRT.PointStateSpace.Cables
import Canon.Lemmas.WRT.PointStateSpace.Relabel

/-!
# Gluing tangles along surfaces with banded points

Two tangles which end at the same cables from the two sides of a gluing of bordisms make a framed
link of the glued bordism.  A tangle glued with a tangle which runs through from the cables of one
system of banded points to those of another is a tangle at the other end.

A tangle which runs through has the framed points `W.outCollar (0, Q.cable j t)` and
`W.inCollar (0, P.cable j (-t))`: a straight strand runs through its two ends in opposite
directions.

## Main results

* `WRT.BandedPoints.IsTangle.exists_framedLink_union`: two tangles at the same cables.
* `WRT.BandedPoints.IsTangle.union_through`: a tangle, then one which runs through.
-/

open scoped Manifold ContDiff
open BordismB Set Manifold

noncomputable section

namespace Skein

/-- A relative framed link of a whole manifold without framed points is a framed link. -/
theorem Directed.IsRelLink.exists_framedLink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} {L : Set W} (hk : k = 0) (h : Directed.IsRelLink I N ξ L) :
    ∃ L' : FramedLink I W, (L' : Set W) = L := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  obtain rfl : m = 0 := by
    rcases m with _ | m
    · rfl
    · obtain ⟨i, -⟩ := hp.2.2.2.2.2.2.2.1 0
      exact (Fin.cast hk i).elim0
  refine ⟨⟨bandSet b, n, b, hp.1, rfl⟩, ?_⟩
  have ha : arcSet a = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => Fin.elim0 j
  exact (union_empty _).symm.trans (congrArg (bandSet b ∪ ·) ha.symm)

end Skein

namespace WRT.BandedPoints

variable {S T : ExtendedSurface} {P : BandedPoints S} {Q : BandedPoints T}

section

variable {M R : ClosedOrientedManifold 2}

/-- **Two tangles at the same cables make a framed link** in every gluing along the surface. -/
theorem IsTangle.exists_framedLink_union {W₁ : BordismB M S.surface} {W₂ : BordismB S.surface R}
    {X : BordismB M R} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) {L : Set W₁.carrier} {K : Set W₂.carrier}
    (hL : P.IsTangle W₁.outCollar L) (hK : P.IsTangle W₂.inCollar K) :
    ∃ LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.carrier, (LX : Set X.carrier) = j₁ '' L ∪ j₂ '' K := by
  have hLr := hL.isRelLink
  have hKr := hK.isRelLink
  obtain ⟨-, ε₁, hε₁, hL'⟩ := hL
  obtain ⟨-, ε₂, hε₂, hK'⟩ := hK
  exact (h.exists_relLink_union P.contMDiffOn_cable P.mfderivWithin_cable_ne_zero
    (fun _ _ _ ht _ ht' => cable_eq_cable ht ht') (F₁ := Fin.elim0) (fun i => i.elim0)
    (hLr.reindex (finCongr (Nat.zero_add _)) fun i t _ => by rw [Fin.elim0_append]; rfl) hε₁ hL'
    (F₂ := Fin.elim0) (fun i => i.elim0)
    (hKr.comp_neg.reindex (finCongr (Nat.zero_add _)) fun i t _ => by
      rw [Fin.elim0_append]; rfl) hε₂ hK').exists_framedLink rfl

/-- **A tangle, then one which runs through**, is a tangle at the far cables. -/
theorem IsTangle.union_through {W₁ : BordismB M S.surface} {W₂ : BordismB S.surface T.surface}
    {X : BordismB M T.surface} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) {L : Set W₁.carrier} {V : Set W₂.carrier}
    (hL : P.IsTangle W₁.outCollar L)
    (hV : Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ
      (Fin.append (fun j t => W₂.outCollar (halfLineMk 0, Q.cable j t))
        fun j t => W₂.inCollar (halfLineMk 0, P.cable j (-t))) V)
    {εi : ℝ} (hεi : 0 < εi) (hVi : ∀ q, halfLineCoord q.1 < εi →
      (W₂.inCollar q ∈ V ↔ q.2 ∈ P.cableSet))
    {εo : ℝ} (hεo : 0 < εo) (hVo : ∀ q, halfLineCoord q.1 < εo →
      (W₂.outCollar q ∈ V ↔ q.2 ∈ Q.cableSet)) :
    Q.IsTangle X.outCollar (j₁ '' L ∪ j₂ '' V) := by
  have hLr := hL.isRelLink
  obtain ⟨-, ε₁, hε₁, hL'⟩ := hL
  obtain ⟨ε₀, hε₀, hout⟩ := h.exists_outCollar
  refine .of_outCollar ((h.exists_relLink_union P.contMDiffOn_cable P.mfderivWithin_cable_ne_zero
    (fun _ _ _ ht _ ht' => cable_eq_cable ht ht') (F₁ := Fin.elim0) (fun i => i.elim0)
    (hLr.reindex (finCongr (Nat.zero_add _)) fun i t _ => by rw [Fin.elim0_append]; rfl) hε₁ hL'
    (F₂ := fun j t => W₂.outCollar (halfLineMk 0, Q.cable j t))
    (fun i t _ ⟨q, _, he⟩ => disjoint_left.1 W₂.disjoint_range ⟨q, he⟩ (mem_range_self _))
    hV hεi hVi).reindex (finCongr (Nat.zero_add _).symm) fun i t _ => ?_)
    (lt_min hε₀ hεo) fun q hq => ?_
  · rw [show (finCongr (Nat.zero_add _).symm) i = Fin.natAdd 0 i from
      Fin.ext (Nat.zero_add _).symm, Fin.append_right]
    exact (hout _ (by simpa [halfLineMk] using hε₀)).symm
  · rw [← hout q (hq.trans_le (min_le_left _ _)), ← hVo q (hq.trans_le (min_le_right _ _))]
    refine ⟨?_, fun hq' => Or.inr ⟨_, hq', rfl⟩⟩
    rintro (⟨x, -, hx⟩ | ⟨x, hx', hx⟩)
    · obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 hx
      exact (disjoint_left.1 W₂.disjoint_range ⟨_, hy.symm⟩ (mem_range_self q)).elim
    · rwa [← h.injective_right hx]

end

end WRT.BandedPoints

end
