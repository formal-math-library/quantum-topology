/-
The integral of the vertical field that belongs to one circle.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Sutured.DiagramModel.Integral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The integral of a circle

## Main results

* `Sutured.DiagramModel.IsVertical.exists_tubeIntegral`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {j : S × ℝ → N}
  {k : ι → ℂ × ℝ → N} {s : N → ℝ} {V : N → EuclideanSpace ℝ (Fin 3)}

/-- In a tube there is a function that vanishes exactly on the circle and is one off the tube. -/
theorem IsSignedTubes.exists_tubeFunction [T2Space S] (h : IsSignedTubes a ε) (i : ι) :
    ∃ ψ : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ y ∉ range (a i), ψ y = 1) ∧
      ∀ z, ψ (a i z) = Real.smoothTransition (z.2 ^ 2) := by
  let f : Circle × ℝ → ℝ := fun z => 1 - Real.smoothTransition (z.2 ^ 2)
  have hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.pow 2))).contMDiff.comp
      contMDiff_snd
  have h0 : ∀ z ∉ (univ ×ˢ Icc (-1) 1 : Set (Circle × ℝ)), f z = 0 := fun z hz => by
    refine sub_eq_zero.2 (Real.smoothTransition.one_of_one_le ?_).symm
    by_contra h1
    exact hz ⟨mem_univ _, abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (not_le.1 h1).le)⟩
  have hψ := contMDiff_extend_zero (h.isLocalDiffeomorph i) (h.injective i) hf
    (isCompact_univ.prod isCompact_Icc) h0
  refine ⟨fun y => 1 - extend (a i) f 0 y, ?_, fun y hy => ?_, fun z => ?_⟩
  · exact (contDiff_const.sub contDiff_id).contMDiff.comp hψ
  · change 1 - extend (a i) f 0 y = 1
    rw [extend_apply' _ _ _ hy, Pi.zero_apply, sub_zero]
  · change 1 - extend (a i) f 0 (a i z) = _
    rw [(h.injective i).extend_apply, sub_sub_cancel]

/-- **The integral of a circle**: a function that the vertical field does not change on the side of
the circle, that is one off its tube and vanishes on the middle level exactly on the circle. -/
theorem IsVertical.exists_tubeIntegral [T2Space S]
    (hV : IsVertical a ε j k s V) (h : IsSignedTubes a ε) (P : IsModelSpace a ε j k)
    (hsj : ∀ x ∉ slits a ε, s (j x) = x.2)
    (hsk : ∀ i p, s (k i p) = ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2)) (i : ι) :
    ∃ G : N → ℝ,
      (∀ m, 0 ≤ ε i * s m → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ G m ∧
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G m (V m)) = 0) ∧
      (∀ x ∉ slits a ε, x.1 ∉ range (a i) → G (j x) = 1) ∧
      (∀ y, G (j (y, 0)) = 0 ↔ ∃ z, a i (z, 0) = y) ∧ G (k i 0) = 0 ∧
      ∀ m, G m = 0 → ε i * s m = 1 → m = k i 0 := by
  classical
  obtain ⟨ψ, hψ, hψ1, hψa⟩ := h.exists_tubeFunction i
  let φ : ι → ℝ → ℝ := fun l => if l = i then Real.smoothTransition else 1
  have hφi : φ i = Real.smoothTransition := if_pos rfl
  have hφ1 : ∀ l ≠ i, φ l = 1 := fun l hl => if_neg hl
  obtain ⟨G, hG, hGk, hG'⟩ := hV.exists_integral P hψ (T := {l | ε l = ε i}) (φ := φ)
    (fun l _ => by
      rcases eq_or_ne l i with rfl | hl
      · exact hφi ▸ Real.smoothTransition.contDiff
      · exact hφ1 l hl ▸ contDiff_const)
    fun l hl z => by
      rcases eq_or_ne l i with rfl | hne
      · rw [hφi, hψa]
      · rw [hφ1 l hne, Pi.one_apply]
        exact hψ1 _ fun hz => disjoint_left.1 (h.disjoint l i hne hl) ⟨z, rfl⟩ hz
  -- the level on the axes of the other side has the other sign
  have hneg : ∀ l, ε l ≠ ε i → ∀ p, ε i * s (k l p) < 0 := fun l hl p => by
    have h1 : ε i * ε l = -1 := by
      rcases h.eq_or_eq_neg i with h1 | h1 <;> rcases h.eq_or_eq_neg l with h2 | h2 <;>
        rw [h1, h2] at hl ⊢ <;> simp at hl ⊢
    rw [hsk, ← mul_assoc, h1, neg_one_mul, neg_lt_zero]
    exact Real.exp_pos _
  have hslit : ∀ y : S, (y, (0 : ℝ)) ∉ slits a ε := fun y ⟨l, z, _, hl⟩ => by
    rw [mul_zero] at hl
    exact hl.not_gt one_pos
  have hzero : ∀ y : S, ψ y = 0 ↔ ∃ z, a i (z, 0) = y := fun y => by
    constructor
    · intro hy
      obtain ⟨⟨z, t⟩, rfl⟩ : y ∈ range (a i) := by
        by_contra hn
        exact one_ne_zero ((hψ1 y hn).symm.trans hy)
      rw [hψa, Real.smoothTransition.zero_iff_nonpos] at hy
      obtain rfl : t = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hy (sq_nonneg t))
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      rw [hψa, Real.smoothTransition.zero_iff_nonpos]
      simp
  refine ⟨G, fun m hm => hG' m fun l hl p _ hp => ?_, fun x hx hxi => ?_, fun y => ?_, ?_,
    fun m hm hs => ?_⟩
  · exact hm.not_gt (hp ▸ hneg l hl p)
  · rw [hG x hx, hψ1 _ hxi]
  · rw [hG _ (hslit y), hzero]
  · rw [hGk i rfl, hφi, Real.smoothTransition.zero_iff_nonpos]
    simp
  · rcases P.cover m with ⟨x, hx, rfl⟩ | ⟨l, p, hp, rfl⟩
    · rw [hG x hx, hzero] at hm
      obtain ⟨z, hz⟩ := hm
      rw [hsj x hx] at hs
      exact absurd ⟨i, z, hz, hs.ge⟩ hx
    · have hl : ε l = ε i := by
        by_contra hl
        exact absurd hs ((hneg l hl p).trans one_pos).ne
      have hp0 : p.1 = 0 := hp
      obtain rfl : l = i := by
        by_contra hne
        rw [hGk l hl, hφ1 l hne] at hm
        exact one_ne_zero hm
      rw [hsk, ← mul_assoc, h.mul_self, one_mul, Real.exp_eq_one_iff, hp0, norm_zero,
        zero_pow two_ne_zero, sub_zero, pow_eq_zero_iff two_ne_zero] at hs
      rw [show p = 0 from Prod.ext hp0 hs]

end Sutured.DiagramModel

end
