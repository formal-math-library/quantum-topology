import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.StraightSlab
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.UnitSlab
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Straight embeddings in the time of the unit interval

A straight slab, read in the time of the unit interval, is straight again after a change of that
time which has the length of the slab as its slope near `0` and `1` and fixes the times outside
two product bands. So the slab in the unit time is the image of a straight embedding between `0`
and `1`.

## Main results

* `Canon.Bordism.exists_timeScale`: a change of time with given slope near `0`.
* `Canon.Bordism.exists_unitTimeScale`: one with given slope near both ends of the unit interval.
* `Canon.Bordism.exists_isStraight_unitSlab`.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold (halfLineCoord)

/-- A change of time with any positive slope near and before `0` which fixes all later times. -/
theorem exists_timeScale {L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ) :
    ∃ (g : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ε ≤ θ ∧ ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
      (∀ t ≤ ε, g t = L * t) ∧ ∀ t, θ ≤ t → g t = t := by
  have hSd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hSd.continuousOn
  have hbound : ∀ x, |deriv Real.smoothTransition x| ≤ |C| := fun x ↦ by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hC x hx).trans (le_abs_self C)
    · have h0 : deriv Real.smoothTransition x = 0 := by
        rcases not_and_or.1 hx with h | h
        · exact (Filter.eventuallyEq_of_mem (Iio_mem_nhds (not_le.1 h)) fun y hy ↦
            Real.smoothTransition.zero_of_nonpos (le_of_lt hy)).deriv_eq.trans (deriv_const x 0)
        · exact (Filter.eventuallyEq_of_mem (Ioi_mem_nhds (not_le.1 h)) fun y hy ↦
            Real.smoothTransition.one_of_one_le (le_of_lt hy)).deriv_eq.trans (deriv_const x 1)
      rw [h0, abs_zero]
      exact abs_nonneg C
  set l := Real.log L
  set Λ := |C| * |l| + 1
  have hΛ : 0 < Λ := by positivity
  set a := θ * Real.exp (-Λ)
  have ha : 0 < a := mul_pos hθ (Real.exp_pos _)
  have haθ : a ≤ θ := mul_le_of_le_one_right hθ.le (Real.exp_le_one_iff.2 (by linarith))
  have hla : Real.log θ - Real.log a = Λ := by
    simp only [a, Real.log_mul hθ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  let f : ℝ → ℝ := fun t ↦
    Real.exp ((1 - Real.smoothTransition ((Real.log t - Real.log a) / Λ)) * l) * t
  let g : ℝ → ℝ := fun t ↦ if t ≤ a then L * t else f t
  have hfa : ∀ t, 0 < t → t ≤ a → f t = L * t := fun t ht hta ↦ by
    have h : (Real.log t - Real.log a) / Λ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (Real.log_le_log ht hta)) hΛ.le
    simp only [f, Real.smoothTransition.zero_of_nonpos h, sub_zero, one_mul, l, Real.exp_log hL]
  have hgf : ∀ t, 0 < t → g t = f t := fun t ht ↦ by
    simp only [g]
    split_ifs with h
    · exact (hfa t ht h).symm
    · rfl
  have hlo : ∀ t, t < a → g =ᶠ[𝓝 t] fun s ↦ L * s := fun t ht ↦
    Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun s hs ↦ if_pos (le_of_lt hs)
  have hhi : ∀ t, 0 < t → g =ᶠ[𝓝 t] f := fun t ht ↦
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hgf s hs
  refine ⟨g, a, ha, haθ, ?_, fun t ↦ ?_, fun t ht ↦ if_pos ht, fun t ht ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
    rcases lt_or_ge t a with h | h
    · exact (contDiffAt_const.mul contDiffAt_id).congr_of_eventuallyEq (hlo t h)
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hhi t (ha.trans_le h))
      exact (Real.contDiff_exp.contDiffAt.comp t ((contDiffAt_const.sub
        (Real.smoothTransition.contDiff.contDiffAt.comp t (((Real.contDiffAt_log.2
          (ha.trans_le h).ne').sub contDiffAt_const).div_const Λ))).mul contDiffAt_const)).mul
        contDiffAt_id
  · rcases lt_or_ge t a with h | h
    · rw [(hlo t h).deriv_eq, deriv_const_mul_field]
      simpa using hL
    have ht : 0 < t := ha.trans_le h
    rw [(hhi t ht).deriv_eq]
    set u := (Real.log t - Real.log a) / Λ
    set D := deriv Real.smoothTransition u
    set E := Real.exp ((1 - Real.smoothTransition u) * l)
    have hu : HasDerivAt (fun s ↦ (Real.log s - Real.log a) / Λ) (t⁻¹ / Λ) t :=
      ((Real.hasDerivAt_log ht.ne').sub_const _).div_const Λ
    have hS : HasDerivAt Real.smoothTransition D u :=
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) u).hasDerivAt
    have hf : HasDerivAt f (E * (1 - D * l / Λ)) t := by
      refine (((((hS.comp t hu).const_sub 1).mul_const l).exp).mul (hasDerivAt_id t)).congr_deriv ?_
      simp only [Function.comp_apply, id_eq]
      field_simp
      ring
    rw [hf.deriv]
    refine mul_pos (Real.exp_pos _) (sub_pos.2 ((div_lt_one hΛ).2 ?_))
    calc D * l ≤ |D * l| := le_abs_self _
      _ ≤ |C| * |l| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbound u) (abs_nonneg l)
      _ < Λ := lt_add_one _
  · have ht0 : 0 < t := hθ.trans_le ht
    have h : 1 ≤ (Real.log t - Real.log a) / Λ := (one_le_div hΛ).2 (by
      rw [← hla]; linarith [Real.log_le_log hθ ht])
    rw [hgf t ht0]
    simp [f, Real.smoothTransition.one_of_one_le h]

/-- A change of time of the unit interval with given slope near both ends, fixing the times
outside two bands. -/
theorem exists_unitTimeScale {L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) :
    ∃ (G : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ε ≤ θ ∧ ContDiff ℝ ∞ G ∧ (∀ t, 0 < deriv G t) ∧
      (∀ t ≤ ε, G t = L * t) ∧ (∀ t, 1 - ε ≤ t → G t = 1 - L * (1 - t)) ∧
      ∀ t ∈ Icc θ (1 - θ), G t = t := by
  obtain ⟨g, ε, hε, hεθ, hg, hgd, hlo, hhi⟩ := exists_timeScale hL hθ
  let G : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then g t else 1 - g (1 - t)
  have h₁ : ∀ t, t < 1 - θ → G t = g t := fun t ht ↦ by
    simp only [G]
    split_ifs with h
    · rfl
    · rw [hhi (1 - t) (by linarith), hhi t (by linarith)]; ring
  have h₂ : ∀ t, θ < t → G t = 1 - g (1 - t) := fun t ht ↦ by
    simp only [G]
    split_ifs with h
    · rw [hhi t ht.le, hhi (1 - t) (by linarith)]; ring
    · rfl
  refine ⟨G, ε, hε, hεθ, contDiff_iff_contDiffAt.2 fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases lt_or_ge t (1 / 2) with h | h
    · exact hg.contDiffAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : t < 1 - θ)) h₁)
    · exact (contDiffAt_const.sub ((hg.comp (contDiff_const.sub contDiff_id)).contDiffAt)
        ).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by linarith : θ < t)) h₂)
  · rcases lt_or_ge t (1 / 2) with h | h
    · rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : t < 1 - θ)) h₁).deriv_eq]
      exact hgd t
    · rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by linarith : θ < t)) h₂).deriv_eq,
        deriv_const_sub, deriv_comp_const_sub, neg_neg]
      exact hgd _
  · rw [h₁ t (by linarith), hlo t ht]
  · rw [h₂ t (by linarith), hlo _ (by linarith)]
  · rcases lt_or_ge t (1 - θ) with h | h
    · rw [h₁ t h, hhi t ht.1]
    · rw [h₂ t (by linarith), hhi (1 - t) (by linarith [ht.2])]; ring

/-- The slab of a straight slab in the time of the unit interval is the image of a straight
embedding. -/
theorem exists_isStraight_unitSlab {d R : ℕ} {M N : ClosedManifold d} {k : Fin 1 → ℕ}
    {σ : BordismFamilyOfDim (d + 1) 1 1 k 0} {W : UnorientedBordism M N}
    {a : M.carrier → ℕ → ℝ} {b : N.carrier → ℕ → ℝ} (h : IsStraightSlab σ W a b)
    (hR : ∀ p ∈ σ.part 0, ∀ j, R ≤ j → p.1.1 j = 0) :
    ∃ η ι, IsStraight W a b 0 1 η ι ∧ IsImmersedIn W R ι ∧
      ∀ e : (Fin R → ℝ) × (Fin 1 → ℝ), (extendByZero e.1, e.2 0) ∈ range ι ↔
        e.2 0 ∈ Icc (0 : ℝ) 1 ∧ (e, stdSimplex.vertex 0) ∈ unitSlab σ R := by
  obtain ⟨η, ι, hD, hst, hσ⟩ := h
  let s : TopologicalSimplex 0 := stdSimplex.vertex 0
  let I := σ.intervals 0
  set c₀ := I.outerStart s
  set c₁ := I.outerStop s
  set L := I.outerLength s
  have hL : 0 < L := I.outerLength_pos s
  have hc₁ : c₁ = c₀ + L := (add_sub_cancel c₀ c₁).symm
  replace hst : IsStraight W a b c₀ c₁ η ι := hst
  have hpart : ∀ (x : ℕ → ℝ) (t : ℝ), t ∈ Icc c₀ c₁ →
      ((((x, fun _ ↦ t), s) : Point 1 0) ∈ σ.part 0 ↔ (x, t) ∈ range ι) := by
    intro x t ht
    have hb : timeParam (((x, fun _ ↦ t), s) : Point 1 0) ∈ σ.intervals.box := fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact ⟨(I.lo_lt_outerStart s).trans_le ht.1, ht.2.trans_lt (I.outerStop_lt_hi s)⟩
    rw [show σ.part 0 = (elementFamily hD).part 0 by rw [hσ]]
    refine ⟨?_, fun hx ↦ ⟨hb, Or.inl (Or.inl hx)⟩⟩
    rintro ⟨-, (hx | ⟨⟨m, hm⟩, hle⟩) | ⟨⟨n, hn⟩, hge⟩⟩
    · exact hx
    · exact ⟨W.inCollar (m, 0),
        (hst.apply_in m).trans (Prod.ext hm (le_antisymm ht.1 hle))⟩
    · exact ⟨W.outCollar (n, 0),
        (hst.apply_out n).trans (Prod.ext hn (le_antisymm hge ht.2))⟩
  set η₀ := η / L
  have hη₀ : 0 < η₀ := div_pos hst.pos hL
  have hη₀' : η₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hL]; linarith [hst.separated]
  set θ := min η₀ (1 / 4)
  obtain ⟨G, ε, hε, hεθ, hG, hGd, hG₀, hG₁, hGmid⟩ :=
    exists_unitTimeScale hL (lt_min hη₀ (by norm_num)) (min_le_right η₀ (1 / 4))
  have hθ : θ ≤ η₀ := min_le_left _ _
  have hθ4 : θ ≤ 1 / 4 := min_le_right _ _
  have hmono : StrictMono G := strictMono_of_deriv_pos hGd
  have hG0 : G 0 = 0 := by rw [hG₀ 0 hε.le, mul_zero]
  have hG1 : G 1 = 1 := by rw [hG₁ 1 (by linarith), sub_self, mul_zero, sub_zero]
  have hGη : G η₀ = η₀ := hGmid _ ⟨hθ, by linarith⟩
  have hGη' : G (1 - η₀) = 1 - η₀ := hGmid _ ⟨by linarith, by linarith⟩
  have hsurj : ∀ t ∈ Icc (0 : ℝ) 1, ∃ τ ∈ Icc (0 : ℝ) 1, G τ = t := fun t ht ↦
    intermediate_value_Icc zero_le_one hG.continuous.continuousOn (by rwa [hG0, hG1])
  let τ : W.carrier → ℝ := fun w ↦ ((ι w).2 - c₀) / L
  have hτ : ∀ w, c₀ + τ w * L = (ι w).2 := fun w ↦ by
    simp only [τ, div_mul_cancel₀ _ hL.ne']; ring
  have hτI : ∀ w, τ w ∈ Icc (0 : ℝ) 1 := fun w ↦
    ⟨div_nonneg (sub_nonneg.2 (hst.time_mem w).1) hL.le,
      (div_le_one hL).2 (by linarith [(hst.time_mem w).2])⟩
  let κ : W.carrier → (ℕ → ℝ) × ℝ := fun w ↦ ((ι w).1, G (τ w))
  have hLτ : ∀ {x : ℝ}, η₀ * L = η ∧ (x < η₀ ↔ x * L < η) := fun {x} ↦
    ⟨div_mul_cancel₀ η hL.ne', lt_div_iff₀ hL⟩
  -- positions near the two ends
  have hin : ∀ w, τ w < η₀ → (ι w).1 ∈ range a := fun w hw ↦
    hst.slice_in w (by linarith [hτ w, hLτ.2.1 hw])
  have hout : ∀ w, 1 - η₀ < τ w → (ι w).1 ∈ range b := fun w hw ↦ by
    refine hst.slice_out w ?_
    have h1 : (1 - τ w) * L < η := hLτ.2.1 (by linarith)
    linarith [hτ w]
  have hrange : ∀ x t, t ∈ Icc (0 : ℝ) 1 → ((x, t) ∈ range κ ↔ (x, c₀ + t * L) ∈ range ι) := by
    intro x t ht
    obtain ⟨u, hu, rfl⟩ := hsurj t ht
    have key : (x, G u) ∈ range κ ↔ (x, c₀ + u * L) ∈ range ι := by
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w, Prod.ext (congrArg Prod.fst hw :) ?_⟩
        rw [← hτ w, hmono.injective (congrArg Prod.snd hw :)]
      · rintro ⟨w, hw⟩
        refine ⟨w, Prod.ext (congrArg Prod.fst hw :) (congrArg G ?_)⟩
        show ((ι w).2 - c₀) / L = u
        rw [show (ι w).2 = c₀ + u * L from (congrArg Prod.snd hw :), add_sub_cancel_left,
          mul_div_cancel_right₀ _ hL.ne']
    rw [key]
    -- within the two bands both sides say that the position is on an end
    have hbandIn : ∀ v : ℝ, 0 ≤ v → v < η₀ →
        ((x, c₀ + v * L) ∈ range ι ↔ x ∈ range a) := fun v hv hv' ↦ by
      have h1 := hLτ.2.1 hv'
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
      · have h3 : (ι w).1 = x := congrArg Prod.fst hw
        exact h3 ▸ hst.slice_in w (by rw [hw]; linarith)
      · exact hm ▸ hst.product_in m _ ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
    have hbandOut : ∀ v : ℝ, 1 - η₀ < v → v ≤ 1 →
        ((x, c₀ + v * L) ∈ range ι ↔ x ∈ range b) := fun v hv hv' ↦ by
      have h1 : (1 - v) * L < η := hLτ.2.1 (by linarith)
      have h2 : v * L ≤ L := mul_le_of_le_one_left hL.le hv'
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · have h3 : (ι w).1 = x := congrArg Prod.fst hw
        exact h3 ▸ hst.slice_out w (by rw [hw]; linarith)
      · exact hn ▸ hst.product_out n _ ⟨by linarith, by linarith⟩
    rcases lt_or_ge u η₀ with h | h
    · rw [hbandIn u hu.1 h, hbandIn (G u) (hG0 ▸ hmono.monotone hu.1) (hGη ▸ hmono h)]
    rcases lt_or_ge (1 - η₀) u with h' | h'
    · rw [hbandOut u h' hu.2, hbandOut (G u) (hGη' ▸ hmono h') (hG1 ▸ hmono.monotone hu.2)]
    · rw [hGmid u ⟨hθ.trans h, by linarith⟩]
  -- the embedding is immersed in `R` coordinates
  have hιR : ∀ w j, R ≤ j → (ι w).1 j = 0 := fun w j hj ↦
    hR _ ((hpart (ι w).1 (ι w).2 (hst.time_mem w)).2 ⟨w, rfl⟩) j hj
  obtain ⟨R', hR'⟩ := hst.exists_immersed
  have hι : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ (truncate R ∘ ι) := by
    obtain ⟨h1, h2⟩ := (contMDiff_prod_module_iff _).1 hR'.contMDiff
    refine ContMDiff.prodMk_space (contMDiff_pi_space.2 fun i ↦ ?_) h2
    by_cases hi : (i : ℕ) < R'
    · exact contMDiff_pi_space.1 h1 ⟨i, hi⟩
    · simpa [hR'.eq_zero _ _ (not_lt.1 hi)] using contMDiff_const
  let Φ : (Fin R → ℝ) × ℝ → (Fin R → ℝ) × ℝ := fun q ↦ (q.1, G ((q.2 - c₀) / L))
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_fst.prodMk (hG.comp ((contDiff_snd.sub contDiff_const).div_const L))
  have hκimm : IsImmersedIn W R κ := by
    refine ⟨hιR, hΦ.contMDiff.comp hι, fun w ↦ ?_⟩
    have hd : Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (truncate R ∘ ι) w) := by
      refine injective_mfderiv_of_comp (g := truncate R' ∘ ι)
        (φ := fun y : (Fin R → ℝ) × ℝ ↦
          ((fun i ↦ if hi : (i : ℕ) < R then y.1 ⟨i, hi⟩ else 0 : Fin R' → ℝ), y.2))
        ((hι w).mdifferentiableAt (by simp)) ?_
        (Eventually.of_forall fun v ↦ Prod.ext (funext fun i ↦ ?_) rfl) (hR'.injective_mfderiv w)
      · refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun i ↦ ?_) (by fun_prop)
        by_cases hi : (i : ℕ) < R <;> simp only [hi, dite_true, dite_false] <;> fun_prop
      · by_cases hi : (i : ℕ) < R
        · simp [truncate, hi]
        · simp [truncate, hi, hιR _ _ (not_lt.1 hi)]
    have hGi : ∀ q, Injective (fderiv ℝ Φ q) := fun q ↦ by
      have h1 : HasFDerivAt (fun y : (Fin R → ℝ) × ℝ ↦ G ((y.2 - c₀) / L))
          (deriv G ((q.2 - c₀) / L) • (L⁻¹ • ContinuousLinearMap.snd ℝ (Fin R → ℝ) ℝ)) q :=
        ((hG.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt q (by
          simpa [div_eq_inv_mul] using ((hasFDerivAt_snd (p := q)).sub_const c₀).const_mul L⁻¹)
      have h2 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ (Fin R → ℝ) ℝ).prod
          (deriv G ((q.2 - c₀) / L) • (L⁻¹ • ContinuousLinearMap.snd ℝ (Fin R → ℝ) ℝ))) q :=
        hasFDerivAt_fst.prodMk h1
      rw [h2.fderiv]
      intro x y hxy
      refine Prod.ext (congrArg (fun z : (Fin R → ℝ) × ℝ ↦ z.1) hxy :) ?_
      have := (congrArg (fun z : (Fin R → ℝ) × ℝ ↦ z.2) hxy :)
      simpa [(hGd _).ne', hL.ne'] using this
    have hc : mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (Φ ∘ (truncate R ∘ ι)) w =
        (fderiv ℝ Φ ((truncate R ∘ ι) w)).comp
          (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (truncate R ∘ ι) w) :=
      (((hΦ.differentiable (by simp)) _).hasFDerivAt.hasMFDerivAt.comp w
        ((hι w).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    show Injective (mfderiv (collarModel d) _ (Φ ∘ (truncate R ∘ ι)) w)
    rw [hc]
    exact (hGi _).comp hd
  set η₁ := min (min η η₀) (L * ε)
  have hη₁ : 0 < η₁ := lt_min (lt_min hst.pos hη₀) (mul_pos hL hε)
  have hη₁₀ : η₁ ≤ η₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hη₁η : η₁ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hη₁ε : η₁ ≤ L * ε := min_le_right _ _
  refine ⟨η₁, κ, ⟨⟨⟨R, hκimm⟩, fun w w' hw ↦ hst.injective (Prod.ext (congrArg Prod.fst hw :)
      ?_), hη₁, by linarith, fun m ↦ ?_, fun n ↦ ?_, fun w ↦ ?_, fun m t ht ↦ ?_, fun n t ht ↦ ?_,
      fun w hw ↦ ?_, fun w hw ↦ ?_⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, hκimm, fun e ↦ ?_⟩
  · rw [← hτ w, hmono.injective (congrArg Prod.snd hw :), hτ w']
  · simp [κ, τ, hst.apply_in m, hG0]
  · simp [κ, τ, hst.apply_out n, hc₁, hL.ne', hG1]
  · exact ⟨hG0 ▸ hmono.monotone (hτI w).1, hG1 ▸ hmono.monotone (hτI w).2⟩
  · refine (hrange _ _ ⟨ht.1, by linarith [ht.2]⟩).2 (hst.product_in m _ ⟨?_, ?_⟩)
    · exact le_add_of_nonneg_right (mul_nonneg ht.1 hL.le)
    · linarith [hLτ.2.1 (show t < η₀ by linarith [ht.2])]
  · refine (hrange _ _ ⟨by linarith [ht.1], ht.2⟩).2 (hst.product_out n _ ⟨?_, ?_⟩)
    · have h1 : (1 - t) * L < η := hLτ.2.1 (by linarith [ht.1])
      linarith
    · linarith [mul_le_of_le_one_left hL.le ht.2]
  · exact hin w (hmono.lt_iff_lt.1 (by rw [hGη]; linarith [show G (τ w) < 0 + η₁ from hw]))
  · exact hout w (hmono.lt_iff_lt.1 (by rw [hGη']; linarith [show 1 - η₁ < G (τ w) from hw]))
  · have hp' : halfLineCoord p.2 / L ≤ ε := (div_le_iff₀ hL).2 (by linarith)
    simp [κ, τ, hst.straight_in p (hp.trans_le hη₁η), hG₀ _ hp', mul_div_cancel₀ _ hL.ne']
  · have hp' : halfLineCoord p.2 / L ≤ ε := (div_le_iff₀ hL).2 (by linarith)
    have hg := hG₁ (1 - halfLineCoord p.2 / L) (by linarith)
    have hτp : (c₁ - halfLineCoord p.2 - c₀) / L = 1 - halfLineCoord p.2 / L := by
      rw [hc₁]; field_simp; ring
    simp [κ, τ, hst.straight_out p (hp.trans_le hη₁η), hτp, hg, mul_div_cancel₀ _ hL.ne']
  · have key : e.2 0 ∈ Icc (0 : ℝ) 1 →
        ((extendByZero e.1, e.2 0) ∈ range κ ↔ (e, s) ∈ unitSlab σ R) := fun ht ↦ by
      rw [hrange _ _ ht, mem_unitSlab_iff, ← hpart _ _ ⟨le_add_of_nonneg_right
        (mul_nonneg ht.1 hL.le), by linarith [mul_le_of_le_one_left hL.le ht.2]⟩]
      refine Eq.to_iff (congrArg (· ∈ σ.part 0) (Prod.ext (Prod.ext rfl (funext fun i ↦ ?_)) rfl))
      rw [Subsingleton.elim i 0]
      rfl
    refine ⟨fun he ↦ ?_, fun he ↦ (key he.1).2 he.2⟩
    have ht : e.2 0 ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨w, hw⟩ := he
      show (extendByZero e.1, e.2 0).2 ∈ Icc (0 : ℝ) 1
      rw [← congrArg Prod.snd hw]
      exact ⟨hG0 ▸ hmono.monotone (hτI w).1, hG1 ▸ hmono.monotone (hτI w).2⟩
    exact ⟨ht, (key ht).1 he⟩

end Canon.Bordism
