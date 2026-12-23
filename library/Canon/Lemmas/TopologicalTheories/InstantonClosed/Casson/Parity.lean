/-
Lemmas only: the parity of a spectral flow from finite determinants at its ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.ReducedOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Sign

/-!
# The parity of the spectral flow

Let `L t` be a continuous path of self-adjoint operators with discrete spectrum in a gap, injective
at the ends, and let continuous finite borders `U t`, `V t`, `N t` make `(L t, U t; V t, N t)`
invertible all along.  Then `(-1)` to the spectral flow of `L` is the product of the signs of the
Schur complements `N - V L⁻¹ U` at the ends.

## Main results

* `FarTopology.InstantonClosed.Casson.flow_parity_of_schur`: the bordered form.
-/

open Module Filter Topology Set SpectralFlow
open SpectralFlow.CompactResolvent (toPMap)
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {X 𝓗 W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup E] [Module ℝ E] {j : X →L[ℝ] 𝓗} {g α β : ℝ}

/-- A bordering without kernel of an operator with compact resolvent is invertible. -/
theorem isInvertible_bordering_of_injective {T : X →L[ℝ] 𝓗} (h : CompactResolvent j T)
    (U : W →L[ℝ] 𝓗) (V : X →L[ℝ] W) (N : W →L[ℝ] W)
    (hinj : Function.Injective (bordering j T U V N 0)) :
    (bordering j T U V N 0).IsInvertible := by
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  obtain ⟨c, hc⟩ := h.exists_bijective
  set e : (X × W) ≃L[ℝ] 𝓗 × W :=
    (CompactResolvent.equivOfBijective hc).prodCongr (ContinuousLinearEquiv.refl ℝ W)
  -- what is left passes through the compact inclusion and through `W`
  have hcpt : IsCompactOperator
      ((ContinuousLinearMap.inl ℝ 𝓗 W ∘L (c • j)) ∘L ContinuousLinearMap.fst ℝ X W +
        ((U.prod (N - ContinuousLinearMap.id ℝ W)) ∘L ContinuousLinearMap.snd ℝ X W +
          ContinuousLinearMap.inr ℝ 𝓗 W ∘L (V ∘L ContinuousLinearMap.fst ℝ X W)) :
        X × W →L[ℝ] 𝓗 × W) :=
    (((h.isCompactOperator.smul c).clm_comp (ContinuousLinearMap.inl ℝ 𝓗 W)).comp_clm
      (ContinuousLinearMap.fst ℝ X W)).add
      (((isCompactOperator_of_locallyCompactSpace_rng
          (U.prod (N - ContinuousLinearMap.id ℝ W))).comp_clm (ContinuousLinearMap.snd ℝ X W)).add
        ((isCompactOperator_of_locallyCompactSpace_dom
          (V ∘L ContinuousLinearMap.fst ℝ X W)).clm_comp (ContinuousLinearMap.inr ℝ 𝓗 W)))
  have he : bordering j T U V N 0 = (e : X × W →L[ℝ] 𝓗 × W) +
      ((ContinuousLinearMap.inl ℝ 𝓗 W ∘L (c • j)) ∘L ContinuousLinearMap.fst ℝ X W +
        ((U.prod (N - ContinuousLinearMap.id ℝ W)) ∘L ContinuousLinearMap.snd ℝ X W +
          ContinuousLinearMap.inr ℝ 𝓗 W ∘L (V ∘L ContinuousLinearMap.fst ℝ X W))) := by
    refine ContinuousLinearMap.ext fun ⟨x, w⟩ => ?_
    simp [bordering_apply, e]
    constructor <;> abel
  have hbij : Function.Bijective (bordering j T U V N 0) :=
    he ▸ CompactResolvent.bijective_add_of_isCompactOperator e hcpt (he ▸ hinj)
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2), ContinuousLinearMap.ext fun _ => rfl⟩

omit [CompleteSpace 𝓗] in
/-- Invertibility of a bordering near zero holds uniformly over a compact interval. -/
theorem exists_pos_forall_isInvertible {L : ℝ → X →L[ℝ] 𝓗} {U : ℝ → W →L[ℝ] 𝓗}
    {V : ℝ → X →L[ℝ] W} {N : ℝ → W →L[ℝ] W} (hL : ContinuousOn L (Icc α β))
    (hU : ContinuousOn U (Icc α β)) (hV : ContinuousOn V (Icc α β))
    (hN : ContinuousOn N (Icc α β))
    (hR : ∀ t ∈ Icc α β, (bordering j (L t) (U t) (V t) (N t) 0).IsInvertible) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Icc α β, ∀ s : ℝ, |s| ≤ ε →
      (bordering j (L t) (U t) (V t) (N t) s).IsInvertible := by
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun s t => t ∈ Icc α β → (bordering j (L t) (U t) (V t) (N t) s).IsInvertible)
    fun t ht => by
      have hsnd : ContinuousWithinAt (fun p : ℝ × ℝ => p.2) (univ ×ˢ Icc α β) (0, t) :=
        continuousWithinAt_snd
      have hmap : MapsTo (fun p : ℝ × ℝ => p.2) (univ ×ˢ Icc α β) (Icc α β) := fun p hp => hp.2
      have hs := continuousWithinAt_bordering (j := j) (T := fun p : ℝ × ℝ => L p.2)
        (U := fun p => U p.2) (V := fun p => V p.2) (N := fun p => N p.2) (c := fun p => p.1)
        ((hL t ht).comp hsnd hmap) ((hU t ht).comp hsnd hmap) ((hV t ht).comp hsnd hmap)
        ((hN t ht).comp hsnd hmap) continuousWithinAt_fst
      obtain ⟨e, he⟩ := hR t ht
      have hmem := hs.preimage_mem_nhdsWithin (ContinuousLinearEquiv.isOpen.mem_nhds
        (show bordering j (L t) (U t) (V t) (N t) 0 ∈
          range ((↑) : ((X × W) ≃L[ℝ] 𝓗 × W) → (X × W →L[ℝ] 𝓗 × W)) from ⟨e, he⟩))
      filter_upwards [mem_nhdsWithin_iff_eventually.1 hmem] with p hp hpt
      exact hp ⟨trivial, hpt⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ε / 2, half_pos hε, fun t ht s hs =>
    hball (by rw [Real.dist_eq, sub_zero]; linarith) t ht ht⟩

/-- **The parity of the flow of a bordered path**: the flow is even exactly if the reduced
operators have determinants of one sign at the ends. -/
theorem flow_parity_of_bordering {L : ℝ → X →L[ℝ] 𝓗} {U : ℝ → W →L[ℝ] 𝓗} {V : ℝ → X →L[ℝ] W}
    {N : ℝ → W →L[ℝ] W} (hαβ : α ≤ β) (hg : 0 < g)
    (hreg : ∀ t ∈ Icc α β, GapResolvent j (L t) g)
    (hL : ContinuousOn L (Icc α β)) (hU : ContinuousOn U (Icc α β))
    (hV : ContinuousOn V (Icc α β)) (hN : ContinuousOn N (Icc α β))
    (hR : ∀ t ∈ Icc α β, (bordering j (L t) (U t) (V t) (N t) 0).IsInvertible)
    (hα : Function.Injective (L α)) (hβ : Function.Injective (L β))
    (e : 𝓗 →ₗ[ℝ] E) (he : Function.Injective e) {D : ℝ → (E →ₗ.[ℝ] E)}
    (hD : ∀ t ∈ Icc α β, ∀ μ,
      SpectralFlow.eigenspace (D t) μ = (SpectralFlow.eigenspace (toPMap j (L t)) μ).map e)
    {n : ℤ} (hn : IsSpectralFlow D α β n) :
    0 < (-1 : ℝ) ^ n * ((reducedOperator j (L α) (U α) (V α) (N α) 0).det *
      (reducedOperator j (L β) (U β) (V β) (N β) 0).det) := by
  obtain ⟨ε, hε, hinv⟩ := exists_pos_forall_isInvertible (j := j) hL hU hV hN hR
  set γ := min g ε
  have hγ : 0 < γ := lt_min hg hε
  have hreg' : ∀ t ∈ Icc α β, GapResolvent j (L t) γ := fun t ht =>
    (hreg t ht).mono (min_le_left g ε)
  obtain ⟨k, t, a, h0, hk, htI, hstep⟩ := GapResolvent.exists_partition hαβ hL hγ hreg'
  have hgap : ∀ i, IsGapLevel D (t i) (t (i + 1)) (a i) := fun i => by
    have hsub : Icc (t i) (t (i + 1)) ⊆ Icc α β := Icc_subset_Icc (htI i).1 (htI (i + 1)).2
    exact IsGapLevel.of_eigenspace_eq_map e he (fun s hs μ _ => hD s (hsub hs) μ)
      (GapResolvent.isGapLevel (hstep i).2.1.1 (hstep i).2.1.2 (hL.mono hsub)
        (fun s hs => hreg' s (hsub hs)) (hstep i).2.2)
  set d : ℝ → ℝ → ℝ := fun τ c => (reducedOperator j (L τ) (U τ) (V τ) (N τ) c).det
  set Z : ℝ → ℝ → ℕ := fun τ b => eigenCount (toPMap j (L τ)) (Icc 0 b)
  have hcount : n = ∑ i ∈ Finset.range k, ((Z (t (i + 1)) (a i) : ℤ) - Z (t i) (a i)) := by
    have hZ : ∀ τ ∈ Icc α β, ∀ b, (Z τ b : ℤ) = eigenCount (D τ) (Icc 0 b) := fun τ hτ b =>
      congrArg Nat.cast (eigenCount_eq_of_forall_eigenspace e he fun μ _ => hD τ hτ μ).symm
    refine hn.unique ⟨k, t, a, h0, hk, fun i _ => ⟨(hstep i).1, hgap i⟩,
      Finset.sum_congr rfl fun i _ => ?_⟩
    rw [hZ _ (htI _), hZ _ (htI _)]
  have hwin : ∀ τ ∈ Icc α β, ∀ x y, 0 ≤ x → x ≤ y → y < γ →
      Function.Injective (L τ - x • j) → Function.Injective (L τ - y • j) →
      0 < (-1 : ℝ) ^ eigenCount (toPMap j (L τ)) (Icc x y) * (d τ x * d τ y) :=
    fun τ hτ x y hx hxy hy h1 h2 => det_reducedOperator_mul_pos (hreg' τ hτ) (by linarith) hxy hy
      (fun s hs => hinv τ hτ s
        (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, min_le_right g ε]⟩))
      h1 h2
  -- at a node the product does not depend on the level
  have hlevel : ∀ τ ∈ Icc α β, ∀ b b', 0 < b → b < γ → 0 < b' → b' < γ →
      Function.Injective (L τ - b • j) → Function.Injective (L τ - b' • j) →
      0 < (-1 : ℝ) ^ Z τ b * d τ b * ((-1 : ℝ) ^ Z τ b' * d τ b') := by
    intro τ hτ b b' hb hbγ hb' hb'γ h1 h2
    wlog hle : b ≤ b' generalizing b b'
    · rw [mul_comm]
      exact this b' b hb' hb'γ hb hbγ h2 h1 (not_le.1 hle).le
    rw [show Z τ b' = Z τ b + eigenCount (toPMap j (L τ)) (Icc b b') from
      eigenCount_Icc_add (hreg' τ hτ) (neg_lt_zero.2 hγ) hb.le hle hb'γ h1, pow_add]
    calc (0 : ℝ) < (-1 : ℝ) ^ eigenCount (toPMap j (L τ)) (Icc b b') * (d τ b * d τ b') :=
          hwin τ hτ b b' hb.le hle hb'γ h1 h2
      _ = ((-1 : ℝ) ^ Z τ b * (-1 : ℝ) ^ Z τ b) *
            ((-1 : ℝ) ^ eigenCount (toPMap j (L τ)) (Icc b b') * (d τ b * d τ b')) := by
          rw [← mul_pow]; norm_num
      _ = _ := by ring
  have hmain : ∀ i ≤ k, ∀ b, 0 < b → b < γ → Function.Injective (L (t i) - b • j) →
      0 < (-1 : ℝ) ^ (∑ l ∈ Finset.range i, ((Z (t (l + 1)) (a l) : ℤ) - Z (t l) (a l))) *
        d α 0 * ((-1 : ℝ) ^ Z (t i) b * d (t i) b) := by
    intro i
    induction i with
    | zero =>
      intro _ b hb hbγ hinj
      rw [Finset.sum_range_zero, zpow_zero, one_mul, h0] at *
      calc (0 : ℝ) < _ := hwin α (left_mem_Icc.2 hαβ) 0 b le_rfl hb.le hbγ (by simpa using hα) hinj
        _ = _ := by ring
    | succ i ih =>
      intro hi b hb hbγ hinj
      obtain ⟨hle, ⟨ha, haγ⟩, hseg⟩ := hstep i
      have h1 := ih (Nat.le_of_succ_le hi) (a i) ha haγ (hseg _ (left_mem_Icc.2 hle)).1
      have hsub : Icc (t i) (t (i + 1)) ⊆ Icc α β := Icc_subset_Icc (htI i).1 (htI (i + 1)).2
      have h2 : 0 < d (t i) (a i) * d (t (i + 1)) (a i) :=
        mul_pos_of_continuousOn_ne_zero (f := fun τ => d τ (a i)) hle
          (fun τ hτ => ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
            (continuousWithinAt_reducedOperator (T := L) (U := U) (V := V) (N := N)
              (c := fun _ => a i)
              ((hL τ (hsub hτ)).mono hsub) ((hU τ (hsub hτ)).mono hsub)
              ((hV τ (hsub hτ)).mono hsub) ((hN τ (hsub hτ)).mono hsub) continuousWithinAt_const
              (hinv τ (hsub hτ) _ (by
                rw [abs_of_pos ha]; linarith [min_le_right g ε]))))
          fun τ hτ => det_reducedOperator_ne_zero (hinv τ (hsub hτ) _ (by
            rw [abs_of_pos ha]; linarith [min_le_right g ε])) (hseg τ hτ).1
      have h3 := hlevel _ (htI (i + 1)) (a i) b ha haγ hb hbγ (hseg _ (right_mem_Icc.2 hle)).1 hinj
      have hne : (-1 : ℝ) ≠ 0 := by norm_num
      rw [Finset.sum_range_succ, zpow_add₀ hne, zpow_sub₀ hne, zpow_natCast, zpow_natCast]
      set P := (-1 : ℝ) ^ (∑ l ∈ Finset.range i, ((Z (t (l + 1)) (a l) : ℤ) - Z (t l) (a l)))
      rcases neg_one_pow_eq_or ℝ (Z (t i) (a i)) with hs | hs <;> rw [hs] at h1 ⊢ <;>
        nlinarith [mul_pos h1 (mul_pos h2 h3),
          mul_self_nonneg (d (t (i + 1)) (a i) * d (t i) (a i))]
  obtain ⟨b, hb, hbγ, hinjb, -⟩ :=
    (hreg' β (right_mem_Icc.2 hαβ)).exists_pos_level hγ le_rfl
  have h1 := hmain k le_rfl b hb hbγ (hk ▸ hinjb)
  rw [← hcount, hk] at h1
  have h2 := hwin β (right_mem_Icc.2 hαβ) 0 b le_rfl hb.le hbγ (by simpa using hβ) hinjb
  change 0 < (-1 : ℝ) ^ n * (d α 0 * d β 0)
  nlinarith [mul_pos h1 h2, mul_self_nonneg ((-1 : ℝ) ^ Z β b * d β b)]

omit [CompleteSpace X] [CompleteSpace 𝓗] [FiniteDimensional ℝ W] in
/-- Where the operator has a right inverse on the border the reduced operator inverts the Schur
complement. -/
theorem det_reducedOperator_mul_det_schur {T : X →L[ℝ] 𝓗} {U : W →L[ℝ] 𝓗} {V : X →L[ℝ] W}
    {N : W →L[ℝ] W} (hR : (bordering j T U V N 0).IsInvertible) (G : W →L[ℝ] X)
    (hG : ∀ w, T (G w) = U w) :
    (reducedOperator j T U V N 0).det * (N - V ∘L G).det = 1 := by
  have h : (reducedOperator j T U V N 0 : W →ₗ[ℝ] W) ∘ₗ ((N - V ∘L G : W →L[ℝ] W) : W →ₗ[ℝ] W) =
      LinearMap.id := by
    refine LinearMap.ext fun w => reducedOperator_eq_of_bordering hR (x := -(G w)) ?_
    simp [bordering_apply, hG, neg_add_eq_sub]
  have h' := congrArg LinearMap.det h
  rwa [LinearMap.det_comp, LinearMap.det_id] at h'

/-- **The parity of the flow from Schur complements**: if `G` solves `L G = U` at the two ends,
the flow is even exactly if `N - V G` have determinants of one sign there. -/
theorem flow_parity_of_schur {L : ℝ → X →L[ℝ] 𝓗} {U : ℝ → W →L[ℝ] 𝓗} {V : ℝ → X →L[ℝ] W}
    {N : ℝ → W →L[ℝ] W} (hαβ : α ≤ β) (hg : 0 < g)
    (hreg : ∀ t ∈ Icc α β, GapResolvent j (L t) g)
    (hL : ContinuousOn L (Icc α β)) (hU : ContinuousOn U (Icc α β))
    (hV : ContinuousOn V (Icc α β)) (hN : ContinuousOn N (Icc α β))
    (hR : ∀ t ∈ Icc α β, (bordering j (L t) (U t) (V t) (N t) 0).IsInvertible)
    (hα : Function.Injective (L α)) (hβ : Function.Injective (L β))
    {Gα Gβ : W →L[ℝ] X} (hGα : ∀ w, L α (Gα w) = U α w) (hGβ : ∀ w, L β (Gβ w) = U β w)
    (e : 𝓗 →ₗ[ℝ] E) (he : Function.Injective e) {D : ℝ → (E →ₗ.[ℝ] E)}
    (hD : ∀ t ∈ Icc α β, ∀ μ,
      SpectralFlow.eigenspace (D t) μ = (SpectralFlow.eigenspace (toPMap j (L t)) μ).map e)
    {n : ℤ} (hn : IsSpectralFlow D α β n) :
    0 < (-1 : ℝ) ^ n * ((N α - V α ∘L Gα).det * (N β - V β ∘L Gβ).det) := by
  have h := flow_parity_of_bordering hαβ hg hreg hL hU hV hN hR hα hβ e he hD hn
  have h1 := det_reducedOperator_mul_det_schur (hR α (left_mem_Icc.2 hαβ)) Gα hGα
  have h2 := det_reducedOperator_mul_det_schur (hR β (right_mem_Icc.2 hαβ)) Gβ hGβ
  set a := (reducedOperator j (L α) (U α) (V α) (N α) 0).det
  set a' := (N α - V α ∘L Gα).det
  set b := (reducedOperator j (L β) (U β) (V β) (N β) 0).det
  set b' := (N β - V β ∘L Gβ).det
  have ha : a' ≠ 0 := fun h0 => by simp [h0] at h1
  have hb : b' ≠ 0 := fun h0 => by simp [h0] at h2
  calc (0 : ℝ) < (a' * b') ^ 2 * ((-1 : ℝ) ^ n * (a * b)) :=
        mul_pos (pow_two_pos_of_ne_zero (mul_ne_zero ha hb)) h
    _ = (-1 : ℝ) ^ n * (a' * b') * ((a * a') * (b * b')) := by ring
    _ = _ := by rw [h1, h2, one_mul, mul_one]

end FarTopology.InstantonClosed.Casson
