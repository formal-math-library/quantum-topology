/-
The frame of the line layer over the atlas of the flags.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.LayerVectors
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.Frame

/-!
# The frame of the line layer

At the same point of two charts the vectors of the layer span one space: the functional of a step
is a combination of those of the steps above it, the vector of a step is one of those of the steps
below it up to the level `0`, and the staircase is monotone.  So they are a projective frame over
the atlas of the flags; its projective bundle is the space of the configuration.

* `HodgeRiemann.Configuration.IsValidWith.layerVec_mem_span`
* `HodgeRiemann.Configuration.IsValidWith.layerFrame`: the frame.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace HodgeRiemann.Configuration.IsValidWith

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow} (h : c.IsValidWith arr) (hn : c.IsNested)
  (ha : ∀ a, (arr a).IsNested)

/-- **The vectors of one chart lie in the span of those of another at the same point.** -/
theorem layerVec_mem_span {σ τ : c.PickIndex} {u : Fin c.nodeDim → ℂ}
    (hu : u ∈ (h.valid.nodeAtlas hn).dom σ τ) (o : Option (c.Entry arr)) :
    h.layerVec hn ha σ u o ∈ Submodule.span ℂ
      (Set.range (h.layerVec hn ha τ ((h.valid.nodeAtlas hn).trans σ τ u))) := by
  set w := (h.valid.nodeAtlas hn).trans σ τ u with hw
  choose e he using fun b => (h.baseBundle hn b).exists_minors_trans hu
  rw [← hw] at he
  cases o with
  | none =>
    have h0 : h.layerVec hn ha σ u none = (∏ b, e b) • h.layerVec hn ha τ w none := by
      funext p
      cases p with
      | inl f => simp [layerVec, he, Finset.prod_mul_distrib]
      | inr p => simp [layerVec]
    rw [h0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
  | some x =>
    obtain ⟨a, ⟨r, s⟩, hrs⟩ := x
    set Cs := h.valid.srcChain hn (h.arrow a) (ha a) σ u
    set Ds := h.valid.srcChain hn (h.arrow a) (ha a) τ w
    set Ct := h.valid.tgtChain hn (h.arrow a) (ha a) σ u
    set Dt := h.valid.tgtChain hn (h.arrow a) (ha a) τ w
    have hsp : ∀ v o, (h.valid.optBundle hn v o).space τ w =
        (h.valid.optBundle hn v o).space σ u :=
      fun v o => (h.valid.optBundle hn v o).space_trans hu
    -- the functional in the other chart
    have hψ : Cs.stepForm r = ∑ i, Cs.stepForm r (Ds.stepVec i) • Ds.stepForm i := by
      refine Ds.eq_sum_stepForm (fun y hy => ?_) fun y hy => ?_
      · exact Cs.stepForm_eq_zero_of_mem (Fin.zero_le _) ((hsp (arr a).srcBlock _).le hy)
      · refine Cs.stepForm_eq_zero_of_vanish fun b hb => hy b ?_
        simp only [(h.arrow a).src_last, IsValid.coords_optBundle] at hb ⊢
        exact hb
    have hx : ∀ i, i < r → Cs.stepForm r (Ds.stepVec i) = 0 := fun i hi =>
      Cs.stepForm_eq_zero_of_mem (Fin.succ_le_castSucc_iff.2 hi)
        ((hsp (arr a).srcBlock _).le (Ds.stepVec_mem i))
    -- the vector in the other chart
    have hmem : Ct.stepVec s ∈
        (h.valid.optBundle hn (arr a).tgtBlock ((arr a).tgt s.succ)).space τ w :=
      (hsp _ _).ge (Ct.stepVec_mem s)
    have hy : ∀ j, s < j → Dt.stepForm j (Ct.stepVec s) = 0 := fun j hj =>
      Dt.stepForm_eq_zero_of_mem (Fin.succ_le_castSucc_iff.2 hj) hmem
    have hlast : minorWedge ((h.baseBundle hn a).minors τ w)
        (Ct.stepVec s - ∑ j, Dt.stepForm j (Ct.stepVec s) • Dt.stepVec j) = 0 := by
      refine minorWedge_eq_zero _ ?_
      rw [EchelonBundle.span_vectors]
      exact Dt.sub_sum_mem s.succ hmem
    have hC : minorWedge ((h.baseBundle hn a).minors σ u) (Ct.stepVec s) = e a • ∑ j,
        Dt.stepForm j (Ct.stepVec s) •
          minorWedge ((h.baseBundle hn a).minors τ w) (Dt.stepVec j) := by
      rw [map_sub, sub_eq_zero, map_sum] at hlast
      simp only [map_smul] at hlast
      rw [he a, map_smul, LinearMap.smul_apply, hlast]
    have hO : h.otherMinors hn σ u a =
        (∏ b : {b // b ≠ a}, e b.1) • h.otherMinors hn τ w a := by
      funext f
      simp [otherMinors, he, Finset.prod_mul_distrib]
    have hexp : h.layerVec hn ha σ u (some ⟨a, (r, s), hrs⟩) = h.arrowIncl hn a (entryTensor
        ((∏ b : {b // b ≠ a}, e b.1) • h.otherMinors hn τ w a)
        (∑ i, Cs.stepForm r (Ds.stepVec i) • Ds.stepForm i)
        (e a • ∑ j, Dt.stepForm j (Ct.stepVec s) •
          minorWedge ((h.baseBundle hn a).minors τ w) (Dt.stepVec j))) := by
      rw [← hO, ← hψ, ← hC]
      rfl
    rw [hexp, entryTensor_sum]
    simp only [map_sum, map_smul]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    by_cases hij : (j : ℕ) < (arr a).stair i.succ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some ⟨a, (i, j), hij⟩, rfl⟩)
    · rcases lt_or_ge i r with hi | hi
      · rw [hx i hi]
        simp
      · have hs : s < j := by
          have h1 : (arr a).stair r.succ ≤ (arr a).stair i.succ :=
            (h.arrow a).stair_mono (Fin.succ_le_succ_iff.2 hi)
          have h2 : ((arr a).stair r.succ : ℕ) ≤ (arr a).stair i.succ := h1
          rw [Fin.lt_def]
          dsimp only at hrs
          omega
        rw [hy j hs]
        simp

/-- A numbering of the zero root and the entries. -/
def rootNumbering (c : Configuration X V) (arr : Fin k → c.Arrow) :
    Fin (Fintype.card (c.Entry arr) + 1) ≃ Option (c.Entry arr) :=
  (Fintype.equivFinOfCardEq Fintype.card_option).symm

/-- **The frame of the line layer.** -/
def layerFrame : ChartAtlas.ProjectiveFrame (h.valid.nodeAtlas hn) (h.LayerCoord hn)
    (Fintype.card (c.Entry arr)) where
  vec σ u i := h.layerVec hn ha σ u (rootNumbering c arr i)
  contDiff_vec σ i := h.contDiff_layerVec hn ha σ (rootNumbering c arr i)
  independent σ u :=
    (h.linearIndependent_layerVec hn ha σ u).comp _ (rootNumbering c arr).injective
  mem_span σ τ u hu i := by
    change _ ∈ Submodule.span ℂ (Set.range
      (h.layerVec hn ha τ ((h.valid.nodeAtlas hn).trans σ τ u) ∘ rootNumbering c arr))
    rw [EquivLike.range_comp]
    exact h.layerVec_mem_span hn ha hu _

end HodgeRiemann.Configuration.IsValidWith
