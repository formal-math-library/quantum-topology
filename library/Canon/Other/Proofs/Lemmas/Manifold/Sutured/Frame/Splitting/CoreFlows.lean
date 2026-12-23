import Canon.Other.Proofs.Lemmas.Manifold.LevelFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs

/-!
# Flows that push off the edges of the cores and off the edge of the piece

The product of all the negated cores, negated, has the sign of the greatest core, as the cores are
disjoint. A flow raises it and keeps the sign of the height, and one raises the height and keeps the
sign of each core.

## Main results

* `Canon.Sutured.Frame.exists_coreFlow`
* `Canon.Sutured.Frame.exists_edgeFlow`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} (F : Frame O P)

/-- The negated product of the negated cores. -/
private def coresUnion (x : N) : ℝ := -∏ i, -F.core i x

private theorem contMDiff_coresUnion : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F.coresUnion :=
  (contMDiff_finsetProd fun i _ => (F.isStage i).isCompactSide.contMDiff.neg).neg

private theorem coresUnion_eq (i : Fin F.card) (x : N) :
    F.coresUnion x = F.core i x * ∏ j ∈ Finset.univ.erase i, -F.core j x := by
  rw [coresUnion, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), neg_mul, neg_neg]

private theorem prod_erase_pos {i : Fin F.card} {x : N} (hx : 0 ≤ F.core i x) :
    0 < ∏ j ∈ Finset.univ.erase i, -F.core j x :=
  Finset.prod_pos fun _ hj => neg_pos.2 (not_le.1 fun h =>
    (F.disjoint (Finset.ne_of_mem_erase hj)).le_bot ⟨h, hx⟩)

/-- On a core the sign of the product is that of the core. -/
private theorem sign_coresUnion {i : Fin F.card} {x : N} (hx : 0 ≤ F.core i x) :
    0 ≤ F.coresUnion x ∧ (0 < F.coresUnion x ↔ 0 < F.core i x) ∧
      (F.coresUnion x = 0 ↔ F.core i x = 0) := by
  have hp := F.prod_erase_pos hx
  rw [F.coresUnion_eq i x]
  exact ⟨mul_nonneg hx hp.le, mul_pos_iff_of_pos_right hp, mul_eq_zero.trans (or_iff_left hp.ne')⟩

/-- Off the cores the product is negative. -/
private theorem coresUnion_neg {x : N} (hx : ∀ i, F.core i x < 0) : F.coresUnion x < 0 :=
  neg_lt_zero.2 (Finset.prod_pos fun i _ => neg_pos.2 (hx i))

private theorem exists_nonneg {x : N} (hx : 0 ≤ F.coresUnion x) : ∃ i, 0 ≤ F.core i x := by
  by_contra! h
  exact hx.not_gt (F.coresUnion_neg h)

private theorem isCompact_coresUnion_zeros : IsCompact {x | F.coresUnion x = 0} :=
  (isCompact_iUnion fun i => (F.isStage i).isCompactSide.isCompact).of_isClosed_subset
    (isClosed_eq F.contMDiff_coresUnion.continuous continuous_const) fun _ hx =>
      mem_iUnion.2 (F.exists_nonneg hx.ge)

/-- At a zero of the product its differential and that of the height are independent. -/
private theorem exists_mfderiv {x : N} (hx : F.coresUnion x = 0) (c v : ℝ) :
    ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.coresUnion x w = c ∧
      (P.height x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x w = v) := by
  obtain ⟨i, hi⟩ := F.exists_nonneg hx.ge
  have hi0 : F.core i x = 0 := (F.sign_coresUnion hi).2.2.1 hx
  set p : N → ℝ := fun y => ∏ j ∈ Finset.univ.erase i, -F.core j y
  have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) p x := (contMDiff_finsetProd fun j _ =>
    (F.isStage j).isCompactSide.contMDiff.neg).mdifferentiableAt (n := ∞) (by simp)
  have hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x :=
    (F.isStage i).isCompactSide.contMDiff.mdifferentiableAt (by simp)
  have hd : ∀ w : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x w = (c / p x : ℝ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.coresUnion x w = c := fun w hw => by
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) p x
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x
    rw [show F.coresUnion = F.core i * p from funext (F.coresUnion_eq i),
      (hk.hasMFDerivAt.mul hp.hasMFDerivAt).mfderiv]
    show F.core i x * A w + p x * B w = c
    rw [hi0, zero_mul, zero_add, show B w = c / p x from hw,
      mul_div_cancel₀ _ (F.prod_erase_pos hi).ne']
  by_cases h0 : P.height x = 0
  · obtain ⟨w, hw, hw'⟩ := exists_mfderiv_pair
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) hk (F.core_transverse i x h0 hi0) v
        (c / p x)
    exact ⟨w, hd w hw', fun _ => hw⟩
  · obtain ⟨w, hw⟩ := exists_mfderiv_single ((F.isStage i).isCompactSide.regular x hi0) (c / p x)
    exact ⟨w, hd w hw, fun h => absurd h h0⟩

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A curve along which the product is not negative stays in one core. -/
private theorem nonneg_of_curve {γ : ℝ → N} (hγ : Continuous γ) {S : Set ℝ} (hS : IsPreconnected S)
    (hu : ∀ s ∈ S, 0 ≤ F.coresUnion (γ s)) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) {i : Fin F.card}
    (hi : 0 ≤ F.core i (γ a)) : 0 ≤ F.core i (γ b) := by
  have hcl : ∀ j, IsClosed (γ ⁻¹' {x | 0 ≤ F.core j x}) := fun j =>
    (isClosed_le continuous_const (F.continuous_core j)).preimage hγ
  by_contra hbi
  obtain ⟨j, hj⟩ := F.exists_nonneg (hu b hb)
  obtain ⟨s, -, hs, hs'⟩ := isPreconnected_closed_iff.1 hS (γ ⁻¹' {x | 0 ≤ F.core i x})
    (⋃ k ∈ {k | k ≠ i}, γ ⁻¹' {x | 0 ≤ F.core k x}) (hcl i)
    ((toFinite _).isClosed_biUnion fun k _ => hcl k)
    (fun s hs => by
      obtain ⟨k, hk⟩ := F.exists_nonneg (hu s hs)
      by_cases h : k = i
      · exact .inl (h ▸ hk)
      · exact .inr (mem_biUnion (show k ∈ {k | k ≠ i} from h) hk))
    ⟨a, ha, hi⟩
    ⟨b, hb, mem_biUnion (show j ∈ {k | k ≠ i} from fun (h : j = i) => hbi (h ▸ hj)) hj⟩
  obtain ⟨k, hk, hsk⟩ := mem_iUnion₂.1 hs'
  exact (F.disjoint hk).le_bot ⟨hsk, hs⟩

/-- A flow into the cores: it keeps the sign of the height and, near the edge, the height; what is
in a core goes into it strictly, and backwards what is off them goes strictly off. -/
theorem exists_coreFlow :
    ∃ Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (Continuous fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ t x, (0 < P.height (Φ t x) ↔ 0 < P.height x) ∧
        (P.height (Φ t x) = 0 ↔ P.height x = 0)) ∧
      (∀ t x, P.height x = 0 → (fun y => P.height (Φ t y)) =ᶠ[𝓝 x] P.height) ∧
      (∀ i t x, 0 < t → 0 ≤ F.core i x → 0 < F.core i (Φ t x)) ∧
      ∀ t x, t < 0 → (∀ i, F.core i x ≤ 0) → ∀ i, F.core i (Φ t x) < 0 := by
  obtain ⟨Φ, hc, h0, hmono, hup, hdown, hsign, hnear⟩ := exists_levelFlow F.contMDiff_coresUnion
    P.isCompactSide.contMDiff F.isCompact_coresUnion_zeros fun x hx => F.exists_mfderiv hx
  refine ⟨Φ, hc, h0, hsign, hnear, fun i t x ht hx => ?_, fun t x ht hx i => ?_⟩
  · have h1 := hup t ht x (F.sign_coresUnion hx).1
    have h2 := F.nonneg_of_curve (γ := fun s => Φ s x)
      (hc.comp (continuous_id.prodMk continuous_const)) isPreconnected_Icc
      (fun s hs => (F.sign_coresUnion hx).1.trans (hmono s hs.1 x))
      (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) (i := i) (by simpa [h0] using hx)
    exact (F.sign_coresUnion h2).2.1.1 h1
  · have h : F.coresUnion x ≤ 0 := not_lt.1 fun h => by
      obtain ⟨j, hj⟩ := F.exists_nonneg h.le
      exact ((F.sign_coresUnion hj).2.1.1 h).not_ge (hx j)
    exact not_le.1 fun hi => (hdown t ht x h).not_ge (F.sign_coresUnion hi).1

/-- A flow into the piece: it keeps the sign of each core and takes what is in the piece strictly
into it. -/
theorem exists_edgeFlow :
    ∃ Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (Continuous fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ t x, 0 ≤ t → P.height x ≤ P.height (Φ t x)) ∧
      (∀ t x, 0 < t → 0 ≤ P.height x → 0 < P.height (Φ t x)) ∧
      ∀ i t x, (0 ≤ F.core i x → 0 ≤ F.core i (Φ t x)) ∧
        (0 < F.core i x → 0 < F.core i (Φ t x)) ∧ (F.core i x = 0 → F.core i (Φ t x) = 0) := by
  obtain ⟨Φ, hc, h0, hmono, hup, -, hsign, -⟩ := exists_levelFlow P.isCompactSide.contMDiff
    F.contMDiff_coresUnion P.isCompactSide.isCompact_zeros fun x h0 c v => by
      by_cases hu : F.coresUnion x = 0
      · obtain ⟨w, hw, hw'⟩ := F.exists_mfderiv hu v c
        exact ⟨w, hw' h0, fun _ => hw⟩
      · obtain ⟨w, hw⟩ := exists_mfderiv_single (P.isCompactSide.regular x h0) c
        exact ⟨w, hw, fun h => absurd h hu⟩
  refine ⟨Φ, hc, h0, fun t x ht => hmono t ht x, fun t x ht hx => hup t ht x hx, fun i t x => ?_⟩
  have hu : ∀ s, 0 ≤ F.core i x → 0 ≤ F.coresUnion (Φ s x) := fun s hx => by
    rcases (F.sign_coresUnion hx).1.eq_or_lt with h | h
    exacts [((hsign s x).2.2 h.symm).ge, ((hsign s x).1.2 h).le]
  have hnn : 0 ≤ F.core i x → 0 ≤ F.core i (Φ t x) := fun hx =>
    F.nonneg_of_curve (γ := fun s => Φ s x) (hc.comp (continuous_id.prodMk continuous_const))
      isPreconnected_univ (fun s _ => hu s hx) (mem_univ 0) (mem_univ t) (by simpa [h0] using hx)
  exact ⟨hnn, fun hx => (F.sign_coresUnion (hnn hx.le)).2.1.1
      ((hsign t x).1.2 ((F.sign_coresUnion hx.le).2.1.2 hx)),
    fun hx => (F.sign_coresUnion (hnn hx.ge)).2.2.1
      ((hsign t x).2.2 ((F.sign_coresUnion hx.ge).2.2.2 hx))⟩

end Canon.Sutured.Frame

end
