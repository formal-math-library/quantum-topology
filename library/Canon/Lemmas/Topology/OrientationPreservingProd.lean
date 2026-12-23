/-
The local degree of a product with the identity.
-/
import Canon.Lemmas.Topology.LocalDegree

/-!
# Products with the identity preserve orientation

* `IsOrientationPreservingAt.prodMap_id`: if `g` preserves orientation at `x`, then `g × id`
  preserves orientation at every point `(x, t)`.
-/

open Metric Set Filter Topology unitInterval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- If `g` preserves orientation at `x`, then `g × id` preserves orientation at `(x, t)`: a
deformation of `y ↦ g y - g x` without zeros, rescaled to the length `‖y - x‖`, extends by zero
to `y = x`, and with the second coordinate it has no zeros off `(x, t)`. -/
theorem IsOrientationPreservingAt.prodMap_id {g : E → E} {x : E}
    (h : IsOrientationPreservingAt g x) (t : F) :
    IsOrientationPreservingAt (Prod.map g id) (x, t) := by
  classical
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 h.eventually_continuousAt
  obtain ⟨hg, ε₀, hε₀, φ₀, ψ₀, hφ₀, hψ₀, hom₀⟩ := h
  obtain ⟨φ, ψ, hφ, hψ, hom⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ₀ hψ₀ hom₀ (min_le_left ε₀ δ)
  obtain ⟨G⟩ := hom
  set ε := min ε₀ δ with hεdef
  have hε : 0 < ε := lt_min hε₀ hδ
  have hmem : ∀ q : {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}}, q.1.1 ∈ ball x ε := fun q => by
    have := q.2.1
    rw [mem_ball, Prod.dist_eq] at this
    exact mem_ball.2 (lt_of_le_of_lt (le_max_left _ _) this)
  have hpunct : ∀ q : {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}}, q.1.1 ≠ x →
      q.1.1 ∈ ball x ε \ {x} := fun q hq => ⟨hmem q, hq⟩
  -- the rescaled deformation, extended by zero over `q.1 = x`
  let K : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} → E := fun p =>
    if hq : p.2.1.1 = x then 0 else
    (‖p.2.1.1 - x‖ / ‖(G (p.1, ⟨p.2.1.1, hpunct p.2 hq⟩) : E)‖) •
      (G (p.1, ⟨p.2.1.1, hpunct p.2 hq⟩) : E)
  have hK : ∀ p, ‖K p‖ = ‖p.2.1.1 - x‖ := fun p => by
    by_cases hq : p.2.1.1 = x
    · simp [K, hq]
    · simp only [K, dif_neg hq]
      rw [norm_smul, norm_div, norm_norm, norm_norm,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 (G (p.1, ⟨p.2.1.1, hpunct p.2 hq⟩)).2)]
  have hc : Continuous fun p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} => p.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hKc : Continuous K := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hq : p.2.1.1 = x
    · have hKp : K p = 0 := by simp [K, hq]
      show Tendsto K (𝓝 p) (𝓝 (K p))
      rw [hKp, tendsto_zero_iff_norm_tendsto_zero, funext hK]
      have h0 : Continuous fun p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} =>
          ‖p.2.1.1 - x‖ := (hc.sub continuous_const).norm
      have := h0.tendsto p
      simpa [hq] using this
    · have hopen : IsOpen {p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} | p.2.1.1 ≠ x} :=
        isOpen_ne_fun hc (continuous_const (y := x))
      suffices ContinuousOn K
          {p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} | p.2.1.1 ≠ x} from
        this.continuousAt (hopen.mem_nhds hq)
      rw [continuousOn_iff_continuous_domRestrict]
      have hG : Continuous fun p :
          {p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} | p.2.1.1 ≠ x} =>
          (G (p.1.1, ⟨p.1.2.1.1, hpunct p.1.2 p.2⟩) : E) := by fun_prop
      refine (((((hc.comp continuous_subtype_val).sub (continuous_const (y := x))).norm).div hG.norm
        fun p => norm_ne_zero_iff.2 (G (p.1.1, ⟨p.1.2.1.1, hpunct p.1.2 p.2⟩)).2).smul hG).congr
        fun p => ?_
      simp only [domRestrict_apply, K, dif_neg (show ¬ p.1.2.1.1 = x from p.2)]
      rfl
  have hne : ∀ p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}}, (K p, p.2.1.2 - t) ≠ 0 :=
    fun p hp => by
    have h1 : K p = 0 := congrArg Prod.fst hp
    have h2 : p.2.1.2 - t = 0 := congrArg Prod.snd hp
    have h3 : p.2.1.1 = x := by rw [← sub_eq_zero, ← norm_eq_zero, ← hK p, h1, norm_zero]
    exact p.2.2.2 (Prod.ext h3 (sub_eq_zero.1 h2))
  obtain ⟨φ₁, ψ₁, hφ₁, hψ₁, hom₁⟩ := ContinuousMap.exists_homotopic_of_ne_zero
    (fun p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} => (K p, p.2.1.2 - t))
    (by fun_prop) hne
  -- the segment from the given map to the rescaled one
  let C₀ : {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} → E := fun q => K (0, q)
  have hgc : Continuous fun q : {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} => g q.1.1 := by
    refine ContinuousOn.comp_continuous (s := ball x δ) ?_ (by fun_prop) fun q =>
      ball_subset_ball (min_le_right _ _) (hmem q)
    exact fun y hy => (hδball hy).continuousWithinAt
  let S : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} → E × F := fun p =>
    ((1 - (p.1 : ℝ)) • (g p.2.1.1 - g x) + (p.1 : ℝ) • C₀ p.2, p.2.1.2 - t)
  have hSc : Continuous S := by
    have : Continuous fun p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} => g p.2.1.1 :=
      hgc.comp continuous_snd
    have h0 : Continuous fun p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} => C₀ p.2 :=
      hKc.comp (Continuous.prodMk continuous_const continuous_snd)
    have hp : Continuous fun p : I × {q : E × F // q ∈ ball (x, t) ε \ {(x, t)}} => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact (((continuous_const.sub hp).smul (this.sub continuous_const)).add (hp.smul h0)).prodMk
      (((continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).sub continuous_const)
  have hSne : ∀ p, S p ≠ 0 := fun p hp => by
    have h1 : (1 - (p.1 : ℝ)) • (g p.2.1.1 - g x) + (p.1 : ℝ) • C₀ p.2 = 0 :=
      congrArg Prod.fst hp
    have h2 : p.2.1.2 - t = 0 := congrArg Prod.snd hp
    by_cases hq : p.2.1.1 = x
    · exact p.2.2.2 (Prod.ext hq (sub_eq_zero.1 h2))
    · set w : E := g p.2.1.1 - g x with hwdef
      have hGw : (G ((0 : I), ⟨p.2.1.1, hpunct p.2 hq⟩) : E) = w := by
        rw [G.apply_zero, hφ]
      have hw : w ≠ 0 := hGw ▸ (G ((0 : I), ⟨p.2.1.1, hpunct p.2 hq⟩)).2
      have hC : C₀ p.2 = (‖p.2.1.1 - x‖ / ‖w‖) • w := by
        simp only [C₀, K, dif_neg hq, hGw]
      rw [hC, smul_smul, ← add_smul] at h1
      have hpos : 0 < (1 - (p.1 : ℝ)) + (p.1 : ℝ) * (‖p.2.1.1 - x‖ / ‖w‖) := by
        rcases eq_or_lt_of_le p.1.2.1 with h0 | h0
        · rw [← h0]
          norm_num
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 p.1.2.2) (mul_pos h0
            (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hq)) (norm_pos_iff.2 hw)))
      exact hw ((smul_eq_zero.1 h1).resolve_left hpos.ne')
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, hom₂⟩ := ContinuousMap.exists_homotopic_of_ne_zero S hSc hSne
  refine ⟨hg.prodMap continuousAt_id, ε, hε, φ₂, ψ₁, fun q => ?_, fun q => ?_, ?_⟩
  · rw [hφ₂]
    simp [S, Prod.map, Prod.sub_def]
  · rw [hψ₁]
    refine Prod.ext ?_ rfl
    by_cases hq : q.1.1 = x
    · simp [K, hq]
    · simp only [K, dif_neg hq, G.apply_one, hψ]
      rw [div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hq)), one_smul]
      rfl
  · have hmid : ψ₂ = φ₁ := by
      ext1 q
      refine Subtype.ext ?_
      rw [hψ₂, hφ₁]
      simp [S, C₀]
    exact hom₂.trans (hmid ▸ hom₁)
