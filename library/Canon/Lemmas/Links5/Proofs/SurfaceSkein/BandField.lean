/-
Vectors in the bands of a moving ribbon over a surface.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Field
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Frames

/-!
# Vectors in the bands of a moving ribbon over a surface

A moving ribbon over a surface is a smooth family of curves, whose directions are independent of
vectors normal to the band. Vectors that form positive frames with these are vectors in the band.
They exist along the whole ribbon, periodic ones along an annulus, and near the ends of a ribbon
they can be prescribed.

## Main results

* `Links5.SurfaceSkein.exists_band`: vectors in the band that are given near the ends.
* `Links5.SurfaceSkein.exists_band_periodic`: periodic vectors in the band.

This file contains auxiliary lemmas only.
-/

open Set Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Links5.SurfaceSkein

open RibbonGraphB (det3 IsOrientedAtlas level)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {γ : ℝ × ℝ → M × ℝ} {T N : ℝ × ℝ → (ℝ × ℝ) × ℝ}

/-- The vectors that form a positive frame with two given ones are a convex set. -/
theorem convex_det3_pos (a c : (ℝ × ℝ) × ℝ) :
    Convex ℝ {v : (ℝ × ℝ) × ℝ | 0 < det3 (triple a) (triple v) (triple c)} := by
  refine convex_halfSpace_gt (𝕜 := ℝ) (f := fun v => det3 (triple a) (triple v) (triple c))
    ⟨fun v w => ?_, fun x v => ?_⟩ 0
  · simp only [map_add, det3, Prod.fst_add, Prod.snd_add]
    ring
  · simp only [map_smul, det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- **Vectors in the band of a moving ribbon** with given values near the ends. -/
theorem exists_band (hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ γ)
    (hT : Continuous fun p =>
      (⟨γ p, T p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)))
    (hN : Continuous fun p =>
      (⟨γ p, N p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)))
    (hi : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![triple (T p), triple (N p)])
    {O : Bool → Set (ℝ × ℝ)} (hO : ∀ e, IsOpen (O e))
    (hend : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (t, level e) ∈ O e) {b : Bool → ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hb : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun p =>
      (⟨γ p, b e p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) (O e))
    (hpos : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (triple (T (t, level e)))
      (triple (b e (t, level e))) (triple (N (t, level e)))) :
    ∃ v : ℝ × ℝ → (ℝ × ℝ) × ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun p =>
        (⟨γ p, v p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        0 < det3 (triple (T p)) (triple (v p)) (triple (N p))) ∧
      ∃ δ > 0, ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s - level e| ≤ δ → v (t, s) = b e (t, s) := by
  -- the given vectors are good in a strip along each end
  set W : Bool → Set (ℝ × ℝ) := fun e => O e ∩
    {p | ∀ᶠ q in 𝓝 p, 0 < det3 (triple (T q)) (triple (b e q)) (triple (N q))} with hW
  have hWo : ∀ e, IsOpen (W e) := fun e => (hO e).inter isOpen_setOfPred_eventually_nhds
  have hWe : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (t, level e) ∈ W e := fun e t ht =>
    ⟨hend e t ht, eventually_det3_pos hT.continuousAt
      ((hb e).contMDiffAt ((hO e).mem_nhds (hend e t ht))).continuousAt hN.continuousAt
      (hpos e t ht)⟩
  have hstrip : ∀ e, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s - level e| ≤ δ → (t, s) ∈ W e := by
    intro e
    obtain ⟨Qt, Qs, -, hQs, hQt, hQs0, hQ⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_singleton (x := level e)) (hWo e)
      (by rintro ⟨t, s⟩ ⟨ht, rfl⟩; exact hWe e t ht)
    obtain ⟨δ, hδ, hδs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hQs.mem_nhds (hQs0 (mem_singleton _)))
    exact ⟨δ, hδ, fun t ht s hs => hQ ⟨hQt ht, hδs (by simpa [Real.dist_eq] using hs)⟩⟩
  choose δ₀ hδ₀ hδ₀W using hstrip
  set δ : ℝ := min (min (δ₀ false) (δ₀ true)) (1 / 4) with hδ
  have hδp : 0 < δ := lt_min (lt_min (hδ₀ _) (hδ₀ _)) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδe : ∀ e, δ ≤ δ₀ e := fun e => (min_le_left _ _).trans (by
    cases e
    exacts [min_le_left _ _, min_le_right _ _])
  set K : Bool → Set (ℝ × ℝ) := fun e => {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ |p.2 - level e| ≤ δ} with hK
  have hKc : ∀ e, IsClosed (K e) := fun e => (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)
  have hKW : ∀ e, K e ⊆ W e := fun e p hp => hδ₀W e p.1 hp.1 p.2 (hp.2.trans (hδe e))
  have hdisj : ∀ e e', e ≠ e' → ∀ p ∈ K e, p ∉ K e' := by
    intro e e' he p hp hp'
    have h1 := abs_le.1 hp.2
    have h2 := abs_le.1 hp'.2
    cases e <;> cases e' <;> simp only [level, ne_eq, not_true_eq_false, reduceCtorEq,
      not_false_eq_true, Bool.false_eq_true, if_false, if_true] at he h1 h2 <;> linarith
  suffices h : ∃ v : ℝ × ℝ → (ℝ × ℝ) × ℝ,
      (∀ p, v p ∈ {v | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
        0 < det3 (triple (T p)) (triple v) (triple (N p))} ∩ {v | ∀ e, p ∈ K e → v = b e p}) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ fun p =>
        (⟨γ p, v p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)) by
    obtain ⟨v, hv, hvs⟩ := h
    exact ⟨v, hvs, fun p hp => (hv p).1 hp, δ, hδp, fun e t ht s hs => (hv (t, s)).2 e ⟨ht, hs⟩⟩
  refine exists_field (fun p => ?_) fun p => ?_
  · refine Convex.inter ?_ ?_
    · by_cases hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      · simpa only [hp, forall_const] using convex_det3_pos (T p) (N p)
      · simpa only [hp, false_imp_iff, ofPred_true] using convex_univ
    · simp only [ofPred_forall]
      exact convex_iInter fun e => convex_iInter fun _ => convex_singleton _
  · by_cases hp : ∃ e, p ∈ K e
    · obtain ⟨e, he⟩ := hp
      refine ⟨b e, ?_, ?_⟩
      · have hfar : ∀ᶠ q in 𝓝 p, ∀ e', e' ≠ e → q ∉ K e' := by
          refine eventually_all.2 fun e' => ?_
          by_cases h : e' = e
          · exact .of_forall fun q h' => absurd h h'
          · exact ((hKc e').isOpen_compl.eventually_mem (hdisj e e' (Ne.symm h) p he)).mono
              fun q hq _ => hq
        filter_upwards [(hKW e he).2, hfar] with q hq hq'
        refine ⟨fun _ => hq, fun e' he' => ?_⟩
        by_cases h : e' = e
        · rw [h]
        · exact absurd he' (hq' e' h)
      · filter_upwards [(hO e).mem_nhds (hKW e he).1] with q hq
        exact (hb e).contMDiffAt ((hO e).mem_nhds hq)
    · have hfar : ∀ᶠ q in 𝓝 p, ∀ e, q ∉ K e := eventually_all.2 fun e =>
        (hKc e).isOpen_compl.eventually_mem fun h => hp ⟨e, h⟩
      by_cases hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      · obtain ⟨v, hv, hvs⟩ := exists_positive_near (.of_forall fun q => hγ.contMDiffAt)
          hT.continuousAt hN.continuousAt (hi p hp')
        exact ⟨v, (hv.and hfar).mono fun q hq => ⟨fun _ => hq.1, fun e he => absurd he (hq.2 e)⟩,
          hvs⟩
      · obtain ⟨V, -, hV⟩ := exists_field_apply_eq (γ p).1 0
        refine ⟨fun q => (V (γ q).1, 0), ?_,
          eventually_contMDiffAt_extension (.of_forall fun q => hγ.contMDiffAt) hV 0⟩
        filter_upwards [(isClosed_Icc.prod isClosed_Icc).isOpen_compl.eventually_mem hp', hfar]
          with q hq hq'
        exact ⟨fun h => absurd h hq, fun e he => absurd he (hq' e)⟩

/-- **Periodic vectors in the band of a moving annulus.** -/
theorem exists_band_periodic (hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ γ)
    (hT : Continuous fun p =>
      (⟨γ p, T p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)))
    (hN : Continuous fun p =>
      (⟨γ p, N p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)))
    (hi : ∀ p, LinearIndependent ℝ ![triple (T p), triple (N p)])
    (hγ' : ∀ p, γ (p + (0, 1)) = γ p) (hT' : ∀ p, T (p + (0, 1)) = T p)
    (hN' : ∀ p, N (p + (0, 1)) = N p) :
    ∃ v : ℝ × ℝ → (ℝ × ℝ) × ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (fun p =>
        (⟨γ p, v p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) ∧
      (∀ p, 0 < det3 (triple (T p)) (triple (v p)) (triple (N p))) ∧
      ∀ p, v (p + (0, 1)) = v p := by
  obtain ⟨v, hv, hv', hvs⟩ := exists_field_periodic (I := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (γ := γ)
    (Q := fun p => {v | 0 < det3 (triple (T p)) (triple v) (triple (N p))}) (e := (0, 1))
    (l := .snd ℝ ℝ ℝ) rfl hγ' (fun p => by rw [hT', hN']) (fun p => convex_det3_pos _ _)
    fun p => exists_positive_near (.of_forall fun q => hγ.contMDiffAt) hT.continuousAt
      hN.continuousAt (hi p)
  exact ⟨v, hvs, hv, hv'⟩

end Links5.SurfaceSkein

end
