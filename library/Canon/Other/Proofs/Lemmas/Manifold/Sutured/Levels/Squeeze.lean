import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Canon.Other.Proofs.Lemmas.Manifold.RisingField
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width

/-!
# Squeezing a sheet towards one end of a slab

A field that climbs the slab at unit speed and rises at the edge, cut off near the edge and near
both levels, pushes whatever is inside past all but the top of the slab. So a sheet to which the
field is tangent near its boundary and near the bottom level becomes tangent to it below the top.
A falling field squeezes towards the bottom.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_squeeze`
* `Canon.Sutured.Piece.IsSheet.exists_squeeze_down`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {φ : N → ℂ} {z : N → ℝ}
  {v : (y : N) → TangentSpace (𝓡 3) y}

/-- A cut-off near the edge and near both levels, equal to one on the rest of the slab but a collar
of width `η` below the top. -/
private def squeezeCutoff (P : Piece N) (z : N → ℝ) (a b δ η : ℝ) (y : N) : ℝ :=
  Real.smoothTransition (2 * P.height y / δ - 1) *
    Real.smoothTransition (2 * (z y - a) / δ - 1) *
      Real.smoothTransition (4 * (b - z y) / η - 1)

/-- Push a sheet up: below the top collar the field is tangent to the pushed sheet, if it was
tangent to the sheet near its boundary and near the bottom level. The push is the identity near
the edge and off the slab. -/
theorem IsSheet.exists_squeeze (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) N)) {σ a b η : ℝ}
      (hσ : 0 < σ)
    (hη : 0 < η) (hvz : ∀ x ∈ P.side, z x ∈ Icc a b → mvfderiv (𝓡 3) z x (v x) = 1)
    (hvh : ∀ x ∈ P.edge, z x ∈ Icc a b → 0 < σ * mvfderiv (𝓡 3) P.height x (v x))
    {O : Set N} (hO : IsOpen O)
    (hOv : ∀ y ∈ O, mvfderiv (𝓡 3) (fun p => (φ p).im) y (v y) = 0)
    (hOs : ∀ x ∈ P.sheet φ, z x ∈ Icc a b → P.height x = 0 ∨ z x = a → x ∈ O) :
    ∃ (Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (T : ℝ) (U : Set N), 0 ≤ T ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      IsOpen U ∧ {x | P.height x ≤ 0 ∨ z x ∉ Ioo a b} ⊆ U ∧ (∀ t, ∀ x ∈ U, Φ t x = x) ∧
      (∀ t, 0 ≤ t → ∀ x, z x ≤ z (Φ t x)) ∧ (∀ t, P.IsSheet (φ ∘ (Φ t).symm)) ∧
      ∀ x ∈ P.sheet (φ ∘ (Φ T).symm), z x ∈ Icc a (b - η) → ∃ w, mvfderiv (𝓡 3) z x w = 1 ∧
        mvfderiv (𝓡 3) (fun p => ((φ ∘ (Φ T).symm) p).im) x w = 0 ∧
          (P.height x = 0 → 0 < σ * mvfderiv (𝓡 3) P.height x w) := by
  set q := fun p => (φ p).im
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hH := P.isCompactSide.contMDiff
  have hcont : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      Continuous fun y => mvfderiv (𝓡 3) f y (v y) := fun hf =>
    continuousOn_univ.1 (continuousOn_mfderiv_field hv isOpen_univ hf.contMDiffOn)
  have hslab : IsCompact (P.side ∩ z ⁻¹' Icc a b) :=
    P.isCompact_side.inter_right (isClosed_Icc.preimage hz.continuous)
  -- the widths
  obtain ⟨d₁, hd₁, hfall⟩ := (hslab.inter_right
    (isClosed_le (hcont hH) continuous_const)).exists_forall_le' (f := P.height) (a := 0)
    P.continuous_height.continuousOn fun x hx => hx.1.1.lt_of_ne' fun h0 =>
      absurd (pos_of_mul_pos_right (hvh x h0 hx.1.2) hσ.le) (not_lt.2 hx.2)
  have hK : IsCompact (((P.side ∩ z ⁻¹' Icc a b) ∩ φ ⁻¹' {1}) \ O) :=
    (hslab.inter_right (isClosed_singleton.preimage hφ.contMDiff.continuous)).diff hO
  obtain ⟨d₂, hd₂, hfar⟩ := hK.exists_forall_le' (f := fun x => min (P.height x) (z x - a)) (a := 0)
    (P.continuous_height.min (hz.continuous.sub continuous_const)).continuousOn fun x hx => by
      obtain ⟨⟨⟨hs, hzx⟩, h1⟩, hxO⟩ := hx
      exact lt_min (hs.lt_of_ne' fun h0 => hxO (hOs x ⟨hs, h1⟩ hzx (.inl h0)))
        (sub_pos.2 (hzx.1.lt_of_ne fun h0 => hxO (hOs x ⟨hs, h1⟩ hzx (.inr h0.symm))))
  set δ := min d₁ d₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hd₁ hd₂)
  have hδ₁ : δ < d₁ := (half_lt_self (lt_min hd₁ hd₂)).trans_le (min_le_left _ _)
  have hδ₂ : δ < d₂ := (half_lt_self (lt_min hd₁ hd₂)).trans_le (min_le_right _ _)
  have hrise : ∀ x ∈ P.side, z x ∈ Icc a b → P.height x ≤ δ →
      0 < mvfderiv (𝓡 3) P.height x (v x) := fun x hs hzx hx => by
    by_contra! hle
    exact ((hfall x ⟨⟨hs, hzx⟩, hle⟩).trans hx).not_gt hδ₁
  -- the field
  set β := squeezeCutoff P z a b δ η
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ β :=
    (((Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const δ).sub
      contDiff_const)).contMDiff.comp hH).mul
        ((Real.smoothTransition.contDiff.comp (((contDiff_const.mul
          (contDiff_id.sub (contDiff_const (c := a)))).div_const δ).sub
            contDiff_const)).contMDiff.comp
            hz)).mul
      ((Real.smoothTransition.contDiff.comp (((contDiff_const.mul
        ((contDiff_const (c := b)).sub contDiff_id)).div_const η).sub
          contDiff_const)).contMDiff.comp
          hz)
  have hβ0 : ∀ y, 0 ≤ β y := fun y => mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)
  have hβ1 : ∀ y, δ ≤ P.height y → a + δ ≤ z y → z y ≤ b - η / 2 → β y = 1 := fun y h1 h2 h3 => by
    simp only [β, squeezeCutoff]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
      Real.smoothTransition.one_of_one_le, one_mul, one_mul]
    all_goals rw [le_sub_iff_add_le, le_div_iff₀ (by assumption)]; linarith
  set U := {y | P.height y < δ / 2} ∪ {y | z y < a + δ / 2} ∪ {y | b - η / 4 < z y}
  have hU : IsOpen U := ((isOpen_lt P.continuous_height continuous_const).union
    (isOpen_lt hz.continuous continuous_const)).union (isOpen_lt continuous_const hz.continuous)
  have hUsub : {x | P.height x ≤ 0 ∨ z x ∉ Ioo a b} ⊆ U := fun x hx => by
    rcases hx with hx | hx
    · exact .inl (.inl (show P.height x < δ / 2 by linarith))
    · rcases not_and_or.1 hx with h | h
      · exact .inl (.inr (show z x < a + δ / 2 by linarith [not_lt.1 h]))
      · exact .inr (show b - η / 4 < z x by linarith [not_lt.1 h])
  have hβU : ∀ y ∈ U, β y = 0 := fun y hy => by
    simp only [β, squeezeCutoff, mul_eq_zero]
    rcases hy with (hy | hy) | hy
    · refine .inl (.inl (Real.smoothTransition.zero_of_nonpos ?_))
      rw [sub_nonpos, div_le_one hδ]; linarith [show P.height y < δ / 2 from hy]
    · refine .inl (.inr (Real.smoothTransition.zero_of_nonpos ?_))
      rw [sub_nonpos, div_le_one hδ]; linarith [show z y < a + δ / 2 from hy]
    · refine .inr (Real.smoothTransition.zero_of_nonpos ?_)
      rw [sub_nonpos, div_le_one hη]; linarith [show b - η / 4 < z y from hy]
  have hsupp : ∀ y, β y ≠ 0 → 0 < P.height y ∧ z y ∈ Icc a b := fun y hy => by
    have h : ¬ (P.height y ≤ 0 ∨ z y ∉ Ioo a b) := fun h => hy (hβU y (hUsub h))
    rw [not_or, not_le, not_not] at h
    exact ⟨h.1, Ioo_subset_Icc_self h.2⟩
  let X : (y : N) → TangentSpace (𝓡 3) y := fun y => β y • v y
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) N) :=
    hβ.smul_section hv
  have hX0 : ∀ y ∉ P.side, X y = 0 := fun y hy => by
    rw [show X y = β y • v y from rfl, hβU y (hUsub (.inl (not_le.1 hy).le)), zero_smul]
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX P.isCompact_side hX0
  have hΦ := contMDiff_flow_of_eq_zero hX hΦ0 hint P.isCompact_side hX0
  have hΦt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ t) := fun t =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  let e : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := fun t =>
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, hΦ0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, hΦ0]
      contMDiff_toFun := hΦt t
      contMDiff_invFun := hΦt (-t) }
  have hfix : ∀ x, β x = 0 → ∀ t, Φ t x = x := fun x hx t => by
    have hXx : X x = 0 := by rw [show X x = β x • v x from rfl, hx, zero_smul]
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hX.of_le (by simp)) (hint x) (isMIntegralCurve_const hXx) (hΦ0 x)) t
  have hfixU : ∀ t, ∀ x ∈ U, Φ t x = x := fun t x hx => hfix x (hβU x hx) t
  have hcancel : ∀ t x, Φ t (Φ (-t) x) = x := fun t x => by rw [← hadd, add_neg_cancel, hΦ0]
  have hback : ∀ t x, Φ t x ∈ U → Φ t x = x := fun t x hx => by
    have := hfixU (-t) _ hx
    rwa [← hadd, neg_add_cancel, hΦ0, eq_comm] at this
  -- derivatives along the orbits
  have hdz : ∀ x t, HasDerivAt (fun s => z (Φ s x)) (β (Φ t x)) t := fun x t => by
    refine hasDerivAt_map_curve (G := z) (hint x) ((hz _).mdifferentiableAt (by simp)) ?_
    show mvfderiv (𝓡 3) z (Φ t x) (β (Φ t x) • v (Φ t x)) = β (Φ t x)
    rw [map_smul, smul_eq_mul]
    by_cases hne : β (Φ t x) = 0
    · rw [hne, zero_mul]
    · rw [hvz _ (hsupp _ hne).1.le (hsupp _ hne).2, mul_one]
  have hmono : ∀ x, Monotone fun s => z (Φ s x) := fun x =>
    monotone_of_hasDerivAt_nonneg (hdz x) fun t => hβ0 _
  have hsheet : ∀ t, P.IsSheet (φ ∘ (e t).symm) := fun t =>
    hφ.comp_symm (e t) hU (fun x hx => hUsub (.inl hx)) (hfixU t)
  refine ⟨e, |b - a| + 1, U, by positivity, hΦ, hΦ0, hU, hUsub, hfixU,
    fun t ht x => (congrArg z (hΦ0 x).symm).trans_le (hmono x ht), hsheet, fun x hx hzx => ?_⟩
  set T := |b - a| + 1
  have hT : 0 ≤ T := by positivity
  -- the point comes from where the field is tangent
  set p := Φ (-T) x with hp
  have hxp : Φ T p = x := hcancel T x
  have hps : 0 ≤ P.height p := by
    by_contra! hlt
    rw [hp, hback (-T) x (hUsub (.inl hlt.le))] at hlt
    exact hlt.not_ge hx.1
  have hle : z p ≤ z x := by
    have := hmono p hT
    simpa [hΦ0, hxp] using this
  have hpa : a ≤ z p := by
    by_contra! hlt
    have := hfixU T p (hUsub (.inr fun h => hlt.not_gt h.1))
    rw [hxp] at this
    linarith [hzx.1, congrArg z this]
  have hpO : p ∈ O := by
    by_contra hpO
    have hfp := (le_min_iff.1 (hfar p ⟨⟨⟨hps, hpa, by linarith [hle, hzx.2]⟩, hx.2⟩, hpO⟩))
    have hz' : ∀ s ∈ Icc 0 T, z (Φ s p) ∈ Icc (a + δ) (b - η) := fun s hs => by
      have h1 : z p ≤ z (Φ s p) := (congrArg z (hΦ0 p).symm).trans_le (hmono p hs.1)
      have h2 : z (Φ s p) ≤ z x := hxp ▸ hmono p hs.2
      exact ⟨by linarith [hfp.2], h2.trans hzx.2⟩
    have hh' : ∀ s ∈ Icc 0 T, δ ≤ P.height (Φ s p) := by
      have hd : ∀ s, HasDerivAt (fun r => P.height (Φ r p))
          (mvfderiv (𝓡 3) P.height (Φ s p) (X (Φ s p))) s := fun s =>
        hasDerivAt_map_curve (G := P.height) (hint p) ((hH _).mdifferentiableAt (by simp)) rfl
      intro s hs
      refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => δ) (f' := fun _ => 0)
        continuousOn_const (fun r _ => (hasDerivAt_const r δ).hasDerivWithinAt) ?_
        (fun r _ => (hd r).continuousAt.continuousWithinAt)
        (fun r _ => (hd r).hasDerivWithinAt) (fun r hr he => ?_) hs
      · simp only [hΦ0]
        linarith [hfp.1]
      · have hr' := hz' r (Ico_subset_Icc_self hr)
        show (0 : ℝ) < mvfderiv (𝓡 3) P.height (Φ r p) (β (Φ r p) • v (Φ r p))
        rw [hβ1 _ (le_of_eq he) hr'.1 (by linarith [hr'.2]), one_smul]
        exact hrise _ (show 0 ≤ P.height _ by rw [← he]; exact hδ.le)
          ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ he.ge
    have hlin := constant_of_has_deriv_right_zero (f := fun s => z (Φ s p) - s) (a := 0) (b := T)
      (fun s _ => ((hdz p s).sub (hasDerivAt_id s)).continuousAt.continuousWithinAt)
      (fun s hs => by
        have h := (hdz p s).sub (hasDerivAt_id s)
        rw [hβ1 _ (hh' s (Ico_subset_Icc_self hs)) (hz' s (Ico_subset_Icc_self hs)).1
          (by linarith [(hz' s (Ico_subset_Icc_self hs)).2]), sub_self] at h
        exact h.hasDerivWithinAt) T ⟨hT, le_rfl⟩
    simp only [hΦ0, hxp, sub_zero] at hlin
    linarith [hpa, hzx.2, le_abs_self (b - a)]
  -- there the pushed sheet follows the field
  have hq' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (q ∘ Φ (-T)) := hq.comp (hΦt (-T))
  have hF : ∀ y, Φ (-T) y ∈ O → mvfderiv (𝓡 3) (q ∘ Φ (-T)) y (v y) = 0 := by
    intro y hy
    by_contra hne
    have hkey : ∀ y, Φ (-T) y ∈ O → β y * mvfderiv (𝓡 3) (q ∘ Φ (-T)) y (v y) = 0 := by
      intro y hy
      have h1 : HasDerivAt (fun s => q (Φ (-T) (Φ s y)))
          (mvfderiv (𝓡 3) (q ∘ Φ (-T)) y (X y)) 0 := by
        have h := hasDerivAt_map_curve (G := q ∘ Φ (-T)) (hint y) (t := 0)
          ((hq' _).mdifferentiableAt (by simp)) rfl
        rw [show mvfderiv (𝓡 3) (q ∘ Φ (-T)) y (X y) =
          mvfderiv (𝓡 3) (q ∘ Φ (-T)) (Φ 0 y) (X (Φ 0 y)) by rw [hΦ0]]
        exact h
      have h2 : HasDerivAt (fun s => q (Φ (-T) (Φ s y))) 0 0 := by
        have h := hasDerivAt_map_curve (G := q) (hint y) (t := -T + 0)
          ((hq _).mdifferentiableAt (by simp)) (v := 0) (by
            show mvfderiv (𝓡 3) q (Φ (-T + 0) y) (β (Φ (-T + 0) y) • v (Φ (-T + 0) y)) = 0
            rw [map_smul, hOv _ (by rwa [add_zero]), smul_zero])
        have h' := h.comp_const_add (-T) 0
        simp only [hadd] at h'
        exact h'
      rw [← h1.unique h2]
      show β y * _ = mvfderiv (𝓡 3) (q ∘ Φ (-T)) y (β y • v y)
      rw [map_smul, smul_eq_mul]
    have hz0 : ∀ᶠ w in 𝓝 y, Φ (-T) w = w := by
      filter_upwards [((hcont hq').continuousAt.eventually_ne hne),
        ((hΦt (-T)).continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hy))] with w hw hwO
      exact hfix w ((mul_eq_zero.1 (hkey w hwO)).resolve_right hw) _
    refine hne ?_
    have hev : (q ∘ Φ (-T)) =ᶠ[𝓝 y] q := hz0.mono fun w hw => congrArg q hw
    rw [show mvfderiv (𝓡 3) (q ∘ Φ (-T)) y (v y) = mvfderiv (𝓡 3) q y (v y) by
      simp only [mvfderiv, hev.mfderiv_eq]; rfl]
    exact hOv y (hz0.self_of_nhds ▸ hy)
  exact ⟨v x, hvz x hx.1 ⟨hzx.1, by linarith [hzx.2]⟩, hF x hpO,
    fun h0 => hvh x h0 ⟨hzx.1, by linarith [hzx.2]⟩⟩

/-- Push a sheet down: the mirror image of `exists_squeeze`. -/
theorem IsSheet.exists_squeeze_down (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) N)) {σ a b η : ℝ}
      (hσ : σ < 0)
    (hη : 0 < η) (hvz : ∀ x ∈ P.side, z x ∈ Icc a b → mvfderiv (𝓡 3) z x (v x) = 1)
    (hvh : ∀ x ∈ P.edge, z x ∈ Icc a b → 0 < σ * mvfderiv (𝓡 3) P.height x (v x))
    {O : Set N} (hO : IsOpen O)
    (hOv : ∀ y ∈ O, mvfderiv (𝓡 3) (fun p => (φ p).im) y (v y) = 0)
    (hOs : ∀ x ∈ P.sheet φ, z x ∈ Icc a b → P.height x = 0 ∨ z x = b → x ∈ O) :
    ∃ (Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (T : ℝ) (U : Set N), 0 ≤ T ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      IsOpen U ∧ {x | P.height x ≤ 0 ∨ z x ∉ Ioo a b} ⊆ U ∧ (∀ t, ∀ x ∈ U, Φ t x = x) ∧
      (∀ t, 0 ≤ t → ∀ x, z (Φ t x) ≤ z x) ∧ (∀ t, P.IsSheet (φ ∘ (Φ t).symm)) ∧
      ∀ x ∈ P.sheet (φ ∘ (Φ T).symm), z x ∈ Icc (a + η) b → ∃ w, mvfderiv (𝓡 3) z x w = 1 ∧
        mvfderiv (𝓡 3) (fun p => ((φ ∘ (Φ T).symm) p).im) x w = 0 ∧
          (P.height x = 0 → 0 < σ * mvfderiv (𝓡 3) P.height x w) := by
  have hneg : ∀ (x : N) (w : TangentSpace (𝓡 3) x),
      mvfderiv (𝓡 3) (fun p => -z p) x w = -mvfderiv (𝓡 3) z x w := fun x w => by
    rw [show (fun p => -z p) = -z from rfl, mvfderiv_neg]
    rfl
  have hmem : ∀ {c d r : ℝ}, -r ∈ Icc (-d) (-c) ↔ r ∈ Icc c d := fun {c d r} => by
    simp only [mem_Icc, neg_le_neg_iff, and_comm]
  obtain ⟨Φ, T, U, hT, hΦ, h0, hU, hUsub, hfix, hmono, hsheet, hw⟩ :=
    hφ.exists_squeeze (v := fun y => -v y) (σ := -σ) (a := -b) (b := -a) (η := η)
      (z := fun p => -z p)
      hz.neg hv.neg_section (neg_pos.2 hσ) hη
      (fun x hx hzx => by simp [hneg, hvz x hx (hmem.1 hzx)])
      (fun x hx hzx => by simpa [map_neg] using hvh x hx (hmem.1 hzx))
      hO (fun y hy => by simp [hOv y hy])
      (fun x hx hzx h => hOs x hx (hmem.1 hzx) (h.imp_right neg_inj.1))
  refine ⟨Φ, T, U, hT, hΦ, h0, hU, fun x hx => hUsub (hx.imp_right fun h h' =>
    h ⟨neg_lt_neg_iff.1 h'.2, neg_lt_neg_iff.1 h'.1⟩), hfix,
    fun t ht x => neg_le_neg_iff.1 (hmono t ht x), hsheet, fun x hx hzx => ?_⟩
  obtain ⟨w, h1, h2, h3⟩ := hw x hx ⟨neg_le_neg hzx.2, by linarith [hzx.1]⟩
  refine ⟨-w, ?_, by rw [map_neg, h2, neg_zero], fun h => ?_⟩
  · rw [map_neg, ← hneg]
    exact h1
  · simpa [map_neg] using h3 h

end Canon.Sutured.Piece

end
