import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.DiscCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.CollarBody
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The collared body of a part between discs

A part between discs, less a thin collar, is a body whose defining function may be taken to be
`|ψ - 1|² · height - δ` on all of the collar down to the level `δ / 3`.

## Main results

* `Canon.Sutured.Piece.IsBody.congr`
* `Canon.Sutured.Piece.CutsOffPart.isClosed_above`
* `Canon.Sutured.Piece.CutsOffPart.eventually_exists_collaredBody`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

section

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Being a body depends on the side alone. -/
theorem IsBody.congr {k k' : N → ℝ} (hk : P.IsBody k) (hk' : Chartwise.IsCompactSide k')
    (h : {x | 0 ≤ k' x} = {x | 0 ≤ k x}) : P.IsBody k' := by
  have hpos : {x | 0 < k' x} = {x | 0 < k x} := by
    rw [← hk'.interior_eq, h, hk.isCompactSide.interior_eq]
  have hzero : {x | k' x = 0} = {x | k x = 0} := by
    ext x
    have h1 := Set.ext_iff.1 h x
    have h2 := Set.ext_iff.1 hpos x
    simp only [mem_ofPred_eq] at h1 h2 ⊢
    constructor <;> intro he
    · exact le_antisymm (not_lt.1 fun h' => absurd (h2.2 h') (by rw [he]; exact lt_irrefl _))
        (h1.1 he.ge)
    · exact le_antisymm (not_lt.1 fun h' => absurd (h2.1 h') (by rw [he]; exact lt_irrefl _))
        (h1.2 he.ge)
  have hdisc : Chartwise.DiscsRetreat P.side {x | k' x = 0} := hzero ▸ hk.exists_disc
  exact ⟨hk', h ▸ hk.subset, h ▸ hk.isConnected, hzero ▸ hk.isConnected_edge,
    hpos ▸ hk.spheresBoundBalls, hasInjectiveEdge_of_discsRetreat hdisc fun x hx =>
      le_of_lt (show 0 < P.height x from hk.subset (h ▸ hx)), hdisc⟩

end

variable {P : Piece SphereThree} {ψ : SphereThree → ℂ} {g : SphereThree → ℝ}

/-- Where the weight is at least a positive value the part is closed. -/
theorem CutsOffPart.isClosed_above (h₀ : P.CutsOffPart ψ g) (hψ : P.IsDiscSystem ψ) {a : ℝ}
    (ha : 0 < a) :
    IsClosed {x | (0 < P.height x ∧ 0 < g x) ∧ a ≤ cutGauge ψ x * P.height x} := by
  have heq : {x | (0 < P.height x ∧ 0 < g x) ∧ a ≤ cutGauge ψ x * P.height x} =
      {x | 0 ≤ P.height x} ∩ {x | 0 ≤ g x} ∩ {x | a ≤ cutGauge ψ x * P.height x} := by
    ext x
    refine ⟨fun hx => ⟨⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩, hx.2⟩, fun ⟨⟨hh, hg⟩, hx⟩ => ?_⟩
    have hpos := ha.trans_le (show a ≤ cutGauge ψ x * P.height x from hx)
    refine ⟨⟨pos_of_mul_pos_right hpos (Complex.normSq_nonneg _),
      (show 0 ≤ g x from hg).lt_of_ne fun h => ?_⟩, hx⟩
    rw [cutGauge, h₀.eq_one x hh h.symm, sub_self, map_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  rw [heq]
  exact ((isClosed_le continuous_const P.continuous_height).inter
    (isClosed_le continuous_const h₀.contMDiff.continuous)).inter
      (isClosed_le continuous_const ((contMDiff_cutGauge hψ.contMDiff).continuous.mul
        P.continuous_height))

/-- **The collared body.** For small `δ` the part above the level `δ` is a body, given down to the
level `δ / 3` by the weight less `δ`, and each class of it comes from the piece. -/
theorem CutsOffPart.eventually_exists_collaredBody (h₀ : P.CutsOffPart ψ g)
    (hψ : P.IsDiscSystem ψ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ k : SphereThree → ℝ, P.IsBody k ∧
      {x | -(δ / 2) ≤ k x} =
        {x | (0 < P.height x ∧ 0 < g x) ∧ δ / 2 ≤ cutGauge ψ x * P.height x} ∧
      (∀ x, (0 < P.height x ∧ 0 < g x) → δ / 3 ≤ cutGauge ψ x * P.height x →
        k x = cutGauge ψ x * P.height x - δ) ∧
      ∀ c : SphereThree → Circle, ContinuousOn c {x | 0 ≤ k x} →
        ∃ G : SphereThree → Circle, ContinuousOn G P.side ∧
          HasLiftOn (fun x => G x / c x) {x | 0 ≤ k x} := by
  classical
  filter_upwards [h₀.eventually_exists_body hψ, self_mem_nhdsWithin,
    hψ.eventually_regular_level] with δ ⟨k₀, hk₀, hside, hclass⟩ (hδ : 0 < δ) hreg
  set q : SphereThree → ℝ := fun x => cutGauge ψ x * P.height x
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q :=
    (contMDiff_cutGauge hψ.contMDiff).mul P.isCompactSide.contMDiff
  set V : Set SphereThree := {x | 0 < P.height x ∧ 0 < g x}
  let s : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ / 4) / (δ / 12))
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hs0 : ∀ t ≤ δ / 4, s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hs1 : ∀ t, δ / 3 ≤ t → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  let w : SphereThree → ℝ := fun x => if x ∈ V then s (q x) * q x else 0
  have hw : ∀ x, δ / 2 ≤ w x ↔ x ∈ V ∧ δ / 2 ≤ q x := fun x => by
    by_cases hx : x ∈ V
    · simp only [w, if_pos hx, hx, true_and]
      refine ⟨fun h => not_lt.1 fun hlt => ?_, fun h => by rwa [hs1 _ (by linarith), one_mul]⟩
      rcases le_or_gt (q x) 0 with h0 | h0
      · linarith [show s (q x) * q x ≤ 0 from
          mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) h0]
      · linarith [show s (q x) * q x ≤ q x from
          mul_le_of_le_one_left h0.le (Real.smoothTransition.le_one _)]
    · simp only [w, if_neg hx, hx, false_and, iff_false]
      linarith
  have hwq : ∀ x, x ∈ V → δ / 3 ≤ q x → w x = q x := fun x hx h => by
    simp only [w, if_pos hx, hs1 _ h, one_mul]
  have hwc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w := fun x => by
    by_cases hx : x ∈ V
    · refine (((hs.contMDiff.comp hq).mul hq) x).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_lt continuous_const P.continuous_height).inter
        (isOpen_lt continuous_const h₀.contMDiff.continuous)).mem_nhds hx] with y hy
      exact if_pos hy
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(h₀.isClosed_above hψ (a := δ / 4) (by linarith)).isOpen_compl.mem_nhds
        fun h => hx h.1] with y hy
      by_cases hyV : y ∈ V
      · show w y = 0
        simp only [w, if_pos hyV]
        rw [hs0 (q y) (le_of_lt (not_le.1 fun h => hy ⟨hyV, h⟩)), zero_mul]
      · exact if_neg hyV
  let k : SphereThree → ℝ := fun x => w x - δ
  have hband : {x | -(δ / 2) ≤ k x} = {x | x ∈ V ∧ δ / 2 ≤ q x} := by
    ext x
    rw [mem_ofPred, mem_ofPred, ← hw x]
    constructor <;> intro h <;> simp only [k] at h ⊢ <;> linarith
  have hk0 : {x | 0 ≤ k x} = {x | 0 ≤ k₀ x} := by
    rw [hside]
    ext x
    refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
    · have h' : w x - δ ≥ 0 := h
      obtain ⟨hV, hh⟩ := (hw x).1 (by linarith)
      rw [hwq x hV (by linarith [show δ / 2 ≤ q x from hh])] at h'
      exact ⟨hV.1, hV.2, show δ ≤ q x by linarith⟩
    · show 0 ≤ w x - δ
      rw [hwq x ⟨h1, h2⟩ (show δ / 3 ≤ q x by linarith [show δ ≤ q x from h3])]
      linarith [show δ ≤ q x from h3]
  have hside' : Chartwise.IsCompactSide k := by
    refine ⟨hwc.sub contMDiff_const, fun x hx => ?_, hk0 ▸ hk₀.isCompactSide.isCompact⟩
    obtain ⟨hV, hh⟩ := (hw x).1 (by linarith [show w x - δ = 0 from hx])
    have hqx : q x = δ := by
      linarith [hwq x hV (by linarith [show δ / 2 ≤ q x from hh]), show w x - δ = 0 from hx]
    have heq : k =ᶠ[𝓝 x] fun y => q y - δ := by
      filter_upwards [((isOpen_lt continuous_const P.continuous_height).inter
        (isOpen_lt continuous_const h₀.contMDiff.continuous)).mem_nhds hV,
        (isOpen_lt continuous_const hq.continuous).mem_nhds (show δ / 2 < q x by linarith)]
        with y hy hy'
      show w y - δ = q y - δ
      rw [hwq y hy (by linarith [show δ / 2 < q y from hy'])]
    rw [heq.mfderiv_eq, show (fun y => q y - δ) = q - fun _ => δ from rfl,
      ((hq x).mdifferentiableAt (by simp)).hasMFDerivAt.sub (hasMFDerivAt_const δ x) |>.mfderiv]
    intro hc
    exact hreg x hV.1.le hqx (sub_eq_zero.1 hc)
  exact ⟨k, hk₀.congr hside' hk0, hband, fun x hx h => by rw [show k x = w x - δ from rfl,
    hwq x hx h], hk0 ▸ hclass⟩

end Canon.Sutured.Piece

end
