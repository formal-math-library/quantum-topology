import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.DiscCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# Deformations along the collar of a part between discs

A flow that raises the weight `|ψ - 1|² · height` at unit speed pushes what of a part lies above a
level onto what lies above a higher one, within the part. If it keeps a sheet then the sheet
runs, from where it crosses a level, down to the edge of the piece.

## Main results

* `Canon.Sutured.Piece.CutsOffPart.exists_collarPush`
* `Canon.Sutured.Piece.IsDiscSystem.component_sheet_inter_edge_nonempty`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece.CutsOffPart

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {ψ φ : N → ℂ} {g : N → ℝ}

/-- Where the weight is positive the part and the rest are apart. -/
theorem mem_of_isPreconnected (h₀ : P.CutsOffPart ψ g) {S : Set N} (hS : IsPreconnected S)
    (hpos : ∀ y ∈ S, 0 < cutGauge ψ y * P.height y) {x : N} (hxS : x ∈ S) (hg : 0 < g x) :
    ∀ y ∈ S, 0 < P.height y ∧ 0 < g y := by
  intro y hy
  have hh : ∀ z ∈ S, 0 < P.height z := fun z hz =>
    pos_of_mul_pos_right (hpos z hz) (Complex.normSq_nonneg _)
  refine ⟨hh y hy, not_le.1 fun hle => ?_⟩
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hy hxS h₀.contMDiff.continuous.continuousOn
    ⟨hle, hg.le⟩
  have := hpos z hz
  rw [cutGauge, h₀.eq_one z (hh z hz).le hz0, sub_self, map_zero, zero_mul] at this
  exact lt_irrefl _ this

/-- **The push along the collar.** -/
theorem exists_collarPush (h₀ : P.CutsOffPart ψ g) (hψ : P.IsDiscSystem ψ) {a b : ℝ}
    (ha : a ∈ Ioc 0 b) {Φ : ℝ → N → N} (hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hmove : ∀ x, (0 < P.height x ∧ 0 < g x) → cutGauge ψ x * P.height x ∈ Icc a b →
      ∀ t ∈ Icc (a - cutGauge ψ x * P.height x) (b - cutGauge ψ x * P.height x),
        cutGauge ψ (Φ t x) * P.height (Φ t x) = cutGauge ψ x * P.height x + t ∧
          (φ (Φ t x) = 1 ↔ φ x = 1)) :
    ∃ H : ℝ × N → N, Continuous H ∧ ∀ x, (0 < P.height x ∧ 0 < g x) →
      a ≤ cutGauge ψ x * P.height x → H (0, x) = x ∧
      b ≤ cutGauge ψ (H (1, x)) * P.height (H (1, x)) ∧
      (cutGauge ψ x * P.height x ≤ b →
        cutGauge ψ (H (1, x)) * P.height (H (1, x)) = b) ∧
      (b ≤ cutGauge ψ x * P.height x → ∀ t, H (t, x) = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (0 < P.height (H (t, x)) ∧ 0 < g (H (t, x))) ∧
        cutGauge ψ x * P.height x ≤ cutGauge ψ (H (t, x)) * P.height (H (t, x)) ∧
        (φ (H (t, x)) = 1 ↔ φ x = 1) := by
  set q : N → ℝ := fun y => cutGauge ψ y * P.height y
  have hq : Continuous q :=
    ((contMDiff_cutGauge hψ.contMDiff).continuous).mul P.continuous_height
  refine ⟨fun p => Φ (p.1 * max 0 (b - q p.2)) p.2, hΦ.comp ((continuous_fst.mul
    (continuous_const.max (continuous_const.sub (hq.comp continuous_snd)))).prodMk
      continuous_snd), fun x hx hxa => ?_⟩
  have hfix : b ≤ q x → ∀ t : ℝ, Φ (t * max 0 (b - q x)) x = x := fun h t => by
    rw [max_eq_left (by linarith), mul_zero, hΦ0]
  rcases le_or_gt b (q x) with hb | hb
  · refine ⟨hfix hb 0, (by show b ≤ q (Φ _ x); rw [hfix hb]; exact hb), fun h => ?_, hfix,
      fun t _ => ?_⟩
    · show q (Φ (1 * _) x) = b
      rw [hfix hb]
      exact le_antisymm h hb
    · show (0 < P.height (Φ (t * _) x) ∧ 0 < g (Φ (t * _) x)) ∧ q x ≤ q (Φ (t * _) x) ∧
        (φ (Φ (t * _) x) = 1 ↔ _)
      rw [hfix hb]
      exact ⟨hx, le_rfl, Iff.rfl⟩
  have hs : ∀ t ∈ Icc (0 : ℝ) 1,
      t * max 0 (b - q x) ∈ Icc (a - q x) (b - q x) ∧ 0 ≤ t * max 0 (b - q x) := fun t ht => by
    rw [max_eq_right (by linarith)]
    exact ⟨⟨by nlinarith [ht.1, show a ≤ q x from hxa], by nlinarith [ht.2]⟩, by nlinarith [ht.1]⟩
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, q (Φ (t * max 0 (b - q x)) x) = q x + t * max 0 (b - q x) ∧
      (φ (Φ (t * max 0 (b - q x)) x) = 1 ↔ φ x = 1) := fun t ht =>
    hmove x hx ⟨hxa, hb.le⟩ _ (hs t ht).1
  have h1 : q (Φ (1 * max 0 (b - q x)) x) = b := by
    rw [(hm 1 (right_mem_Icc.2 zero_le_one)).1, max_eq_right (by linarith)]
    ring
  refine ⟨by simp only [zero_mul, hΦ0], h1.ge, fun _ => h1, fun h => absurd h hb.not_ge,
    fun t ht => ⟨?_, by show q x ≤ q (Φ _ x); linarith [(hm t ht).1, (hs t ht).2], (hm t ht).2⟩⟩
  refine h₀.mem_of_isPreconnected (isPreconnected_Icc.image
    (fun s => Φ (s * max 0 (b - q x)) x) (hΦ.comp ((continuous_id.mul continuous_const).prodMk
      continuous_const)).continuousOn) ?_ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ?_ _ ⟨t, ht, rfl⟩
  · rintro _ ⟨s, hs', rfl⟩
    show 0 < q _
    linarith [(hm s hs').1, (hs s hs').2, ha.1, show a ≤ q x from hxa]
  · simp only [zero_mul, hΦ0]
    exact hx.2

/-- **The sheet leads out.** From a point where the sheet is at the weight `b` it leads within
what lies below this weight to the edge. -/
theorem _root_.Canon.Sutured.Piece.IsDiscSystem.component_sheet_inter_edge_nonempty
    (hψ : P.IsDiscSystem ψ) (hφ : Continuous φ)
    (hpos : IsDiscSystem.IsTransversal P ψ φ) {x : N} (hx : x ∈ P.sheet φ) {b : ℝ} (hb : 0 < b)
    (hxb : cutGauge ψ x * P.height x = b)
    (hflow : ∀ a ∈ Ioc 0 b, ∃ Φ : ℝ → N → N, (Continuous fun p : ℝ × N => Φ p.1 p.2) ∧
      (∀ y, Φ 0 y = y) ∧ ∀ t ∈ Icc (a - b) 0,
        cutGauge ψ (Φ t x) * P.height (Φ t x) = b + t ∧ (φ (Φ t x) = 1 ↔ φ x = 1))
    {R : Set N} (hR : IsClosed R) (hsub : {y | cutGauge ψ y * P.height y ≤ b} ⊆ R) :
    (connectedComponentIn (P.sheet φ ∩ R) x ∩ P.edge).Nonempty := by
  set q : N → ℝ := fun y => cutGauge ψ y * P.height y
  have hq : Continuous q :=
    ((contMDiff_cutGauge hψ.contMDiff).continuous).mul P.continuous_height
  set S := P.sheet φ ∩ R
  have hxS : x ∈ S := ⟨hx, hsub hxb.le⟩
  have hS : IsCompact S := (P.isCompact_side.inter_right
    (isClosed_singleton.preimage hφ)).inter_right hR
  set C := connectedComponentIn S x
  have hC : IsCompact C := by
    have := isCompact_iff_compactSpace.1 hS
    rw [show C = _ from connectedComponentIn_eq_image hxS]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  obtain ⟨z, hzC, hmin⟩ := hC.exists_isMinOn ⟨x, mem_connectedComponentIn hxS⟩ hq.continuousOn
  have hz := connectedComponentIn_subset S x hzC
  have hle : ∀ a ∈ Ioc 0 b, q z ≤ a := fun a ha => by
    obtain ⟨Φ, hΦ, hΦ0, hm⟩ := hflow a ha
    have hseg : (fun t => Φ t x) '' Icc (a - b) 0 ⊆ C := by
      refine (isPreconnected_Icc.image _ (hΦ.comp (continuous_id.prodMk continuous_const)
        ).continuousOn).subset_connectedComponentIn ⟨0, ⟨by linarith [ha.2], le_rfl⟩, hΦ0 x⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := hm t ht
      refine ⟨⟨?_, h2.2 hx.2⟩, hsub (show q (Φ t x) ≤ b by linarith [ht.2])⟩
      exact (pos_of_mul_pos_right (show 0 < q (Φ t x) by linarith [ht.1, ha.1])
        (Complex.normSq_nonneg _)).le
    have h := hmin (hseg ⟨a - b, ⟨le_rfl, by linarith [ha.2]⟩, rfl⟩)
    linarith [show q z ≤ q (Φ (a - b) x) from h, (hm (a - b) ⟨le_rfl, by linarith [ha.2]⟩).1]
  have hz0 : q z = 0 := le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => by
      exact (hle (min a b) ⟨lt_min ha hb, min_le_right _ _⟩).trans (min_le_left _ _))
    (mul_nonneg (Complex.normSq_nonneg _) hz.1.1)
  rcases mul_eq_zero.1 hz0 with hg0 | hh0
  · have hψz : ψ z = 1 := sub_eq_zero.1 (Complex.normSq_eq_zero.1 hg0)
    set A := connectedComponentIn (P.sheet ψ ∩ φ ⁻¹' {1}) z
    have hA := connectedComponentIn_subset (P.sheet ψ ∩ φ ⁻¹' {1}) z
    have hAS : A ⊆ S := fun y hy => ⟨⟨(hA hy).1.1, (hA hy).2⟩, hsub (by
      show q y ≤ b
      simp only [q, cutGauge, show ψ y = 1 from (hA hy).1.2, sub_self, map_zero, zero_mul]
      exact hb.le)⟩
    obtain ⟨w, hw, hwE⟩ := hpos.arcs z ⟨hz.1.1, hψz⟩ hz.1.2
    refine ⟨w, ?_, hwE⟩
    rw [show C = connectedComponentIn S z from connectedComponentIn_eq hzC]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn
        (show z ∈ P.sheet ψ ∩ φ ⁻¹' {1} from ⟨⟨hz.1.1, hψz⟩, hz.1.2⟩)) hAS hw
  · exact ⟨z, hzC, hh0⟩

end Canon.Sutured.Piece.CutsOffPart

end
