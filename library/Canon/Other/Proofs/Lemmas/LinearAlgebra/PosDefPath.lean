import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Positive definiteness along a path

A continuous path of Hermitian matrices without zero determinants that is positive definite at one
point is positive definite everywhere.

## Main statements

* `Canon.posDef_of_continuousOn`
-/

open Matrix Set
open scoped ComplexOrder

namespace Canon

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- A continuous path of Hermitian matrices on a preconnected compact set, invertible throughout
and positive definite at one point, is positive definite throughout. -/
theorem posDef_of_continuousOn [DecidableEq n] {T : Type*} [TopologicalSpace T] [T2Space T]
    {s : Set T} (hs : IsPreconnected s) (hc : IsCompact s) {M : T → Matrix n n 𝕜}
    (hM : ContinuousOn M s) (hH : ∀ t ∈ s, (M t).IsHermitian)
    (hdet : ∀ t ∈ s, (M t).det ≠ 0) {a : T} (ha : a ∈ s) (h0 : (M a).PosDef) :
    ∀ t ∈ s, (M t).PosDef := by
  classical
  let f : T → (n → 𝕜) → ℝ := fun t x => RCLike.re (star x ⬝ᵥ M t *ᵥ x)
  have hf : ContinuousOn (fun p : T × (n → 𝕜) => f p.1 p.2) (s ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : T × (n → 𝕜) => M p.1) (s ×ˢ univ) :=
      hM.comp continuousOn_fst fun p hp => hp.1
    have h2 : Continuous fun q : Matrix n n 𝕜 × (n → 𝕜) =>
        RCLike.re (star q.2 ⬝ᵥ q.1 *ᵥ q.2) :=
      RCLike.continuous_re.comp (continuous_snd.star.dotProduct
        (continuous_fst.matrix_mulVec continuous_snd))
    have h3 := Continuous.comp_continuousOn (g := fun q : Matrix n n 𝕜 × (n → 𝕜) =>
      RCLike.re (star q.2 ⬝ᵥ q.1 *ᵥ q.2)) h2
      (h1.prodMk (continuous_snd.continuousOn (s := s ×ˢ univ)))
    simpa [f, Function.comp_def] using h3
  have hfx : ∀ x, ContinuousOn (fun t => f t x) s := fun x => by
    have h := ContinuousOn.comp (g := fun p : T × (n → 𝕜) => f p.1 p.2) (f := fun t => (t, x))
      hf (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, trivial⟩
    exact h
  let B : Set T := Prod.fst '' {p ∈ s ×ˢ Metric.sphere (0 : n → 𝕜) 1 | f p.1 p.2 ≤ 0}
  let G : Set T := {t ∈ s | ∀ x, 0 ≤ f t x}
  have hB : IsClosed B := by
    refine (IsCompact.image ?_ continuous_fst).isClosed
    have hK := hc.prod (isCompact_sphere (0 : n → 𝕜) 1)
    exact hK.of_isClosed_subset
      ((hf.mono (prod_mono_right (subset_univ _))).preimage_isClosed_of_isClosed
      hK.isClosed isClosed_Iic) fun p hp => hp.1
  have hG : IsClosed G := by
    have : G = s ∩ ⋂ x, {t ∈ s | 0 ≤ f t x} := by
      ext t; simp only [G, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1, fun x => ⟨h.1, h.2 x⟩⟩, fun h => ⟨h.1, fun x => (h.2 x).2⟩⟩
    rw [this]
    exact hc.isClosed.inter (isClosed_iInter fun x =>
      (hfx x).preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici)
  have hpd : ∀ t ∈ G, ∀ x, x ≠ 0 → 0 < f t x := fun t ht x hx => by
    have hPS : (M t).PosSemidef := .of_dotProduct_mulVec_nonneg (hH t ht.1) fun y => by
      rw [RCLike.nonneg_iff]
      exact ⟨ht.2 y, (hH t ht.1).im_star_dotProduct_mulVec_self y⟩
    exact (RCLike.pos_iff.1 ((hPS.posDef_iff_det_ne_zero.2 (hdet t ht.1)).dotProduct_mulVec_pos
      hx)).1
  intro t ht
  suffices t ∈ G by
    refine .of_dotProduct_mulVec_pos (hH t ht) fun x hx => ?_
    rw [RCLike.pos_iff]
    exact ⟨hpd t this x hx, (hH t ht).im_star_dotProduct_mulVec_self x⟩
  by_contra hnot
  have hcover : s ⊆ G ∪ B := fun u hu => by
    by_cases h : u ∈ G
    · exact Or.inl h
    obtain ⟨x, hx⟩ : ∃ x, f u x < 0 := by
      simpa [G, hu] using h
    have hx0 : x ≠ 0 := fun e => by simp [f, e] at hx
    refine Or.inr ⟨(u, (‖x‖⁻¹ : 𝕜) • x), ⟨⟨hu, by simp [norm_smul, hx0]⟩, ?_⟩, rfl⟩
    have e : f u ((‖x‖⁻¹ : 𝕜) • x) = ‖x‖⁻¹ * ‖x‖⁻¹ * f u x := by
      simp only [f, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [show (star ((‖x‖⁻¹ : 𝕜)) : 𝕜) = ((‖x‖⁻¹ : ℝ) : 𝕜) by simp,
        show ((‖x‖⁻¹ : 𝕜)) = ((‖x‖⁻¹ : ℝ) : 𝕜) by simp, ← mul_assoc, ← RCLike.ofReal_mul,
        RCLike.re_ofReal_mul]
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le
  have haG : a ∈ G := ⟨ha, fun x => (RCLike.nonneg_iff.1
    (h0.posSemidef.dotProduct_mulVec_nonneg x)).1⟩
  have htB : t ∈ B := (hcover ht).resolve_left hnot
  obtain ⟨u, -, huG, p, ⟨⟨-, hp1⟩, hp⟩, rfl⟩ := isPreconnected_closed_iff.1 hs G B hG hB hcover
    ⟨a, ha, haG⟩ ⟨t, ht, htB⟩
  refine (hpd _ huG p.2 (fun e => ?_)).not_ge hp
  simp [e] at hp1

end Canon
