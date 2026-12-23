/-
The echelon chains of an arrow with nested chains.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.EchelonChain
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.ChainLines

/-!
# The chains of an arrow

If the spaces of the two chains of an arrow increase with the level at all choices and
parameters, their frames are echelon chains in every chart, and a transition keeps their spaces.

* `HodgeRiemann.Configuration.Arrow.IsNested`: the hypothesis.
* `HodgeRiemann.Configuration.IsValid.srcChain`, `HodgeRiemann.Configuration.IsValid.tgtChain`
* `HodgeRiemann.Configuration.EchelonBundle.exists_minors_trans`: a transition multiplies the
  minors by a factor.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

/-- The spaces of both chains of an arrow increase with the level, at all choices and
parameters. -/
structure Arrow.IsNested (a : c.Arrow) : Prop where
  src : ∀ pick, c.IsPick pick → ∀ z (r : Fin a.srcLen),
    c.space pick z a.srcBlock (a.src r.castSucc) ≤ c.space pick z a.srcBlock (a.src r.succ)
  tgt : ∀ pick, c.IsPick pick → ∀ z (r : Fin a.tgtLen),
    c.space pick z a.tgtBlock (a.tgt r.castSucc) ≤ c.space pick z a.tgtBlock (a.tgt r.succ)

theorem IsValid.srcChain (h : c.IsValid) (hn : c.IsNested) {a : c.Arrow} (ha : a.IsValid)
    (hna : a.IsNested) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    IsEchelonChain (fun r => (h.optBundle hn a.srcBlock (a.src r)).coords σ)
      (fun r => (h.optBundle hn a.srcBlock (a.src r)).frame σ u) where
  echelon _ := EchelonBundle.isEchelon _ σ u
  subset r := by simpa only [coords_optBundle] using (ha.src_step σ.1 σ.2 r).1
  card r := by simpa only [coords_optBundle] using (ha.src_step σ.1 σ.2 r).2
  space_le r := by
    have h' := hna.src σ.1 σ.2 (h.chartParam σ u) r
    rw [← h.space_optBundle hn, ← h.space_optBundle hn] at h'
    exact h'

theorem IsValid.tgtChain (h : c.IsValid) (hn : c.IsNested) {a : c.Arrow} (ha : a.IsValid)
    (hna : a.IsNested) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    IsEchelonChain (fun r => (h.optBundle hn a.tgtBlock (a.tgt r)).coords σ)
      (fun r => (h.optBundle hn a.tgtBlock (a.tgt r)).frame σ u) where
  echelon _ := EchelonBundle.isEchelon _ σ u
  subset r := by simpa only [coords_optBundle] using (ha.tgt_step σ.1 σ.2 r).1
  card r := by simpa only [coords_optBundle] using (ha.tgt_step σ.1 σ.2 r).2
  space_le r := by
    have h' := hna.tgt σ.1 σ.2 (h.chartParam σ u) r
    rw [← h.space_optBundle hn, ← h.space_optBundle hn] at h'
    exact h'

/-- A transition multiplies the minors of a sub bundle by a factor. -/
theorem EchelonBundle.exists_minors_trans {h : c.IsValid} {hn : c.IsNested}
    (B : EchelonBundle h hn) {σ τ : c.PickIndex} {u : Fin c.nodeDim → ℂ}
    (hu : u ∈ (h.nodeAtlas hn).dom σ τ) :
    ∃ e : ℂ, B.minors σ u = e • B.minors τ ((h.nodeAtlas hn).trans σ τ u) := by
  set w := (h.nodeAtlas hn).trans σ τ u
  refine ⟨(Matrix.of fun i l => B.vectors σ u i (B.numbering τ l : X)).det, ?_⟩
  rw [minors, minors, ← tupleMinor_changed]
  congr 1
  funext i
  have hmem : B.vectors σ u i ∈ echelonSpace (B.coords τ) (B.frame τ w) := by
    rw [B.compatible σ τ u hu]
    exact (B.isEchelon σ u).mem (B.numbering σ i).2
  conv_lhs => rw [mem_echelonSpace.1 hmem, ← Finset.sum_coe_sort, ← (B.numbering τ).sum_comp]
  rfl

/-- The residual at a fixed vector is holomorphic in the parameters. -/
theorem EchelonBundle.contDiff_residual {h : c.IsValid} {hn : c.IsNested}
    (B : EchelonBundle h hn) (σ : c.PickIndex) (y : X → ℂ) (x : X) :
    ContDiff ℂ ∞ fun u => residual (B.coords σ) (B.frame σ u) y x := by
  simp only [residual_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact contDiff_const.sub (ContDiff.sum fun b _ => contDiff_const.mul (B.contDiff_frame σ b x))

end HodgeRiemann.Configuration
