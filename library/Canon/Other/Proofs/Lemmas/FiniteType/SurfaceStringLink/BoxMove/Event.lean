import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventBend
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventBox
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventCongruence
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Main

/-!
# Moves across an event

When a bar meets a component transversely, moves in thin boxes just before and just after are
isotopic to moves in bands bent to either side of the component. In the box about all the slots
and the component these are the braid carried behind the component and in front of it, so they
agree modulo heavier moves. So moves with equal data on isotopic tangles do.

## Main results

* `Canon.SlabTangle.BarFamily.eventually_isCongruent_of_event`
* `Canon.SlabTangle.IsDataMove.isCongruent`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n l N : ℕ}

namespace BarFamily

variable {d : MoveData n l N} {X : Fin (N + 2) → Set V}

/-- Moves with one insertion in thin boxes just before and just after a single transverse meeting
are congruent modulo heavier moves. -/
theorem eventually_isCongruent_of_event
    (hX : IsInsertion d.obstacles (BraidGroup.ofWord d.word) X) (F : BarFamily d) {a b : ℝ}
    {q : ℝ × ℝ × (Fin n ⊕ Fin l) × ℝ} (hab : q.1 ∈ Ioo a b)
    (honly : {r ∈ F.meetings | r.1 ∈ Icc a b} = {q}) (hx : q.2.1 ∈ Ioo (0 : ℝ) (N + 2 + 1))
    (ht : q.2.2.2 ∈ Ioo (0 : ℝ) 1) (htr : F.IsTransverse q) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y,
      IsInserted (F.chart a ∘ barShrink δ) d.obstacles X (F.tangle a) x →
      IsInserted (F.chart b ∘ barShrink δ) d.obstacles X (F.tangle b) y →
      IsCongruent (d.weight + 1) x y := by
  obtain ⟨G, c, r, hc, hr, hGt, hone, he₀, hup, hbent⟩ :=
    F.exists_bent_transfers d.toPerm_word hX hab honly hx ht htr
  have hqm : q ∈ F.meetings :=
    (honly.symm ▸ rfl : q ∈ {r ∈ F.meetings | r.1 ∈ Icc a b}).1
  have hxp : ∀ p : Fin (N + 2), q.2.1 ≠ (p : ℕ) + 1 := hqm.2.2.1
  obtain ⟨k, g, f, hg, hg', ⟨R, hR⟩, hfs, hf, hfg, hgf, hg0, hgN, hgk, hgp⟩ :=
    exists_slot_reparam hx hxp
  obtain ⟨H, hHt, hHc, hHm⟩ :=
    G.exists_extend hone ht he₀ hup (k := k) hg hg' hg0 hgN hgk hgp
  -- a box about all the slots and the component
  obtain ⟨Δ, hcross, hΔ, hΔr⟩ : ∃ Δ, CrossesStraight (H.chart 0 ∘ barShrink Δ)
      (d.extend k q.2.2.1).obstacles (H.tangle 0) ∧ 0 < Δ ∧ Δ < r := by
    obtain ⟨Δ, h₁, h₂⟩ := ((H.eventually_crossesStraight (a := 0) (b := 0)
      fun z hz => by simp [hHm] at hz).and (Ioo_mem_nhdsGT hr)).exists
    exact ⟨Δ, h₁.1 0 ⟨le_rfl, le_rfl⟩, h₂.1, h₂.2⟩
  set E := H.chart 0 ∘ barShrink Δ with hE
  set γ := F.tangle q.1
  have hcr : Crosses E (d.extend k q.2.2.1).obstacles γ := by
    have h' := hcross.crosses (isPositiveEmbedding_comp_barShrink (H.isPositiveEmbedding 0) hΔ)
    rwa [hHt, hGt] at h'
  -- the profiles bent to either side
  set β : ContDiffBump (((k : ℕ) : ℝ) + 1) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ with hβ
  set h : Bool → ℝ → ℝ := fun s y => -PlaneMotion.crossingSign s / 4 * β y
  set P : Bool → ℝ → ℝ := fun s x => Δ * h s (f x)
  have habs : ∀ s, |PlaneMotion.crossingSign s| = 1 := fun s => by
    cases s <;> simp [PlaneMotion.crossingSign]
  have hhb : ∀ s y, |h s y| ≤ 1 / 4 := fun s y => by
    simp only [h, abs_mul, abs_div, abs_neg, habs, abs_of_nonneg β.nonneg]
    norm_num
    linarith [β.le_one (x := y)]
  have hfk : f q.2.1 = (k : ℕ) + 1 := by rw [← hgk, hfg]
  have hfp : ∀ p : Fin (N + 2), f ((p : ℕ) + 1) = (k.succAbove p : ℕ) + 1 := fun p => by
    rw [← hgp p, hfg]
  have hhp : ∀ s (p : Fin (N + 2)), h s ((k.succAbove p : ℕ) + 1) = 0 := fun s p => by
    have h0 : β (((k.succAbove p : ℕ) : ℝ) + 1) = 0 := β.zero_of_le_dist (by
      have h1 : (1 : ℤ) ≤ |((k.succAbove p : ℕ) : ℤ) - ((k : ℕ) : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.2 fun e => Fin.succAbove_ne k p (Fin.ext (by exact_mod_cast e)))
      have h2 : (1 : ℝ) ≤ |((k.succAbove p : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by exact_mod_cast h1
      rw [Real.dist_eq, show (((k.succAbove p : ℕ) : ℝ) + 1) - (((k : ℕ) : ℝ) + 1) =
        ((k.succAbove p : ℕ) : ℝ) - ((k : ℕ) : ℝ) by ring]
      rw [show β.rOut = 1 / 2 from rfl]
      linarith)
    simp [h, h0]
  have hhk : ∀ s, h s ((k : ℕ) + 1) = -PlaneMotion.crossingSign s / 4 := fun s => by
    simp [h, β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]
  have hP : ∀ s, ContDiff ℝ ∞ (P s) ∧ (∀ᶠ x in atTop, P s x = 0) ∧
      (∀ p : Fin (N + 2), P s ((p : ℕ) + 1) = 0) ∧ ∀ x, |P s x| < r := fun s => by
    refine ⟨contDiff_const.mul ((contDiff_const.mul β.contDiff).comp hfs), ?_,
      fun p => by simp [P, hfp, hhp], fun x => ?_⟩
    · filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (((k : ℕ) : ℝ) + 2)] with x h₁ h₂
      have h0 : β x = 0 := β.zero_of_le_dist (le_trans
        (show β.rOut ≤ x - (((k : ℕ) : ℝ) + 1) by
          rw [show β.rOut = 1 / 2 from rfl]; linarith) (le_abs_self _))
      simp [P, h, (hR x h₁).2, h0]
    · calc |P s x| = Δ * |h s (f x)| := by rw [abs_mul, abs_of_pos hΔ]
        _ ≤ Δ * (1 / 4) := mul_le_mul_of_nonneg_left (hhb _ _) hΔ.le
        _ < r := by linarith
  have hPk : ∀ s, c * P s q.2.1 = -(Δ / 4) * (c * PlaneMotion.crossingSign s) := fun s => by
    simp only [P, hfk, hhk]
    ring
  -- the side of each end
  set s : Bool := decide (0 < c) with hs
  have hsign : 0 < c * PlaneMotion.crossingSign s ∧ c * PlaneMotion.crossingSign (!s) < 0 := by
    rcases hc.lt_or_gt with h' | h'
    · simp [hs, not_lt.2 h'.le, h', PlaneMotion.crossingSign]
    · simp [hs, h', PlaneMotion.crossingSign]
  obtain ⟨hP₁, hP₂, hP₃, hP₄⟩ := hP s
  obtain ⟨hQ₁, hQ₂, hQ₃, hQ₄⟩ := hP (!s)
  have ha := (hbent _ hP₁ hP₂ hP₃ hP₄).1 (by rw [hPk]; nlinarith [hsign.1])
  have hb := (hbent _ hQ₁ hQ₂ hQ₃ hQ₄).2 (by rw [hPk]; nlinarith [hsign.2])
  have hband : ∀ s δ, E ∘ bandMap f (h s) (δ / Δ) =
      G.chart q.1 ∘ barBend (P s) ∘ barShrink δ := fun s δ => funext fun v => by
    simp only [E, hHc, comp_apply]
    congr 1
    ext i
    fin_cases i <;>
      simp [BraidWord.coordMap, barShrink, bandMap, barBend_apply, P, hgf (v 0)] <;>
      field_simp
  filter_upwards [ha, hb, Ioo_mem_nhdsGT (show (0 : ℝ) < Δ / 4 by linarith)]
    with δ ha hb hδ x y hx hy
  obtain ⟨x', hx', hxx⟩ := ha x hx
  obtain ⟨y', hy', hyy⟩ := hb y hy
  have hε : δ / Δ ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨div_pos hδ.1 hΔ, by rw [div_lt_iff₀ hΔ]; linarith [hδ.2]⟩
  have hf₀ : f 0 = 0 := by conv_lhs => rw [← hg0, hfg]
  have hfN : f (N + 3) = N + 4 := by rw [← hgN, hfg]
  have hside : ∀ s, PlaneMotion.crossingSign s * h s ((k : ℕ) + 1) < -(δ / Δ) := fun s => by
    rw [hhk, show PlaneMotion.crossingSign s * (-PlaneMotion.crossingSign s / 4) =
      -(PlaneMotion.crossingSign s * PlaneMotion.crossingSign s) / 4 by ring,
      PlaneMotion.crossingSign_mul_self]
    linarith [hε.2]
  have hcarry : ∀ s z, IsInserted (G.chart q.1 ∘ barBend (P s) ∘ barShrink δ) d.obstacles X γ z →
      ∃ X', IsInsertion (d.extend k q.2.2.1).obstacles
          (BraidGroup.ofWord (PlaneMotion.carriedWord k s d.word)) X' ∧
        IsInserted E (d.extend k q.2.2.1).obstacles X' γ z := fun s z hz =>
    IsInserted.exists_carried hX hcr (hband s δ ▸ hz) hf hfs hg hgf hfg hf₀ hfN hfp
      (contDiff_const.mul β.contDiff) (hhp s) (hhb s) hε (hside s)
  obtain ⟨A, hA, hAx⟩ := hcarry s x' hx'
  obtain ⟨B, hB, hBy⟩ := hcarry (!s) y' hy'
  have hmid : IsCongruent (d.weight + 1) x' y' := by
    cases hs' : s <;> simp only [hs', Bool.not_false, Bool.not_true] at hA hB
    · exact .symm _ _ (isCongruent_of_carriedWord d k _ hB hA hBy hAx)
    · exact isCongruent_of_carriedWord d k _ hA hB hAx hBy
  exact .trans _ _ _ (hxx.isCongruent _) (.trans _ _ _ hmid
    ((IsIsotopic.isCongruent hyy _).symm _ _))

end BarFamily

/-- Moves with equal data on isotopic tangles are congruent modulo heavier moves. -/
theorem IsDataMove.isCongruent {d : MoveData n l N} {γ γ' δ δ' : SlabTangle n l}
    (hγ : IsDataMove d γ γ') (hδ : IsDataMove d δ δ') (hi : γ.IsIsotopic δ) :
    IsCongruent (d.weight + 1) γ' δ' := by
  obtain ⟨X, -, -, hX, -⟩ := id hγ
  exact isCongruent_of_isDataMove hX
    (fun F _ _ _ => F.eventually_isCongruent_of_event hX) hi hγ hδ

end Canon.SlabTangle
