import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Isotopy
import Canon.Lemmas.SymplecticKhovanov.TransportFields
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Transport

/-!
# Rescaled parallel transport for a Kähler potential, by vector fields

Let a vector space have the Kähler metric `g(v, w) = ω(v, i w)` of the form `ω = -ddᶜΦ`, and let a
holomorphic map `π` be a submersion along its fibres over a smooth path `γ`.  The parallel transport
field `H` projects to the velocity of the path and is orthogonal to the fibres, and the Liouville
field `Z` is the gradient of `Φ` along the fibres.  Rescaled parallel transport follows `H - σ Z`
over the path and then `Z` in the last fibre.

## Main results

* `KahlerPotential.isTransportLine_preimage_iff`, `KahlerPotential.isLiouvilleLine_preimage_iff`,
  `KahlerPotential.isRescaledTransport_preimage_iff`: the definitions by these fields agree with
  those by the fibres alone.
-/

open EmbeddedKahler EmbeddedKahler.TransportFields Filter Function Set Topology
open scoped ContDiff

namespace KahlerPotential

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {Φ : E → ℝ} {π : E → W} {γ : ℝ → W}

namespace TransportFields

/-- The two-form of a potential is additive in its first vector. -/
theorem kahlerForm_sub_left (hΦ : ContDiff ℝ 2 Φ) (y v v' w : E) :
    kahlerForm Φ y (v - v') w = kahlerForm Φ y v w - kahlerForm Φ y v' w := by
  simp only [kahlerForm_eq hΦ, smul_sub, map_sub, sub_apply]
  ring

variable {y H Z : E}

/-- A vector that is orthogonal to the fibre pairs with it to zero. -/
theorem kahlerForm_eq_zero
    (hH : ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y H (Complex.I • w) = 0) {w : E}
    (hw : fderiv ℂ π y w = 0) : kahlerForm Φ y H w = 0 := by
  have h := hH (-Complex.I • w) (by rw [map_smul, hw, smul_zero])
  rwa [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h

/-- The gradient along the fibre is dual to the one-form of the potential. -/
theorem kahlerForm_gradient
    (hZ : ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y Z (Complex.I • w) = fderiv ℝ Φ y w) {w : E}
    (hw : fderiv ℂ π y w = 0) : kahlerForm Φ y Z w = liouvilleForm Φ y w := by
  have h := hZ (-Complex.I • w) (by rw [map_smul, hw, smul_zero])
  rwa [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul, map_neg] at h

/-- A vector tangent to the fibre that pairs with the fibre to zero vanishes. -/
theorem eq_zero_of_kahlerForm (hΦ : IsKahlerPotential Φ) {v : E} (hv : fderiv ℂ π y v = 0)
    (h : ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y v w = 0) : v = 0 := by
  by_contra hv0
  exact (hΦ.pos y v hv0).ne' (h _ (by rw [map_smul, hv, smul_zero]))

/-- A velocity over that of the path pairs with the fibre as the transport asks if it is that of the
field. -/
theorem forall_kahlerForm_iff (hΦ : IsKahlerPotential Φ) {σ : ℝ}
    (hH : ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y H (Complex.I • w) = 0)
    (hZ : fderiv ℂ π y Z = 0 ∧
      ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y Z (Complex.I • w) = fderiv ℝ Φ y w) {V : E}
    (hV : fderiv ℂ π y V = fderiv ℂ π y H) :
    (∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y V w + σ * liouvilleForm Φ y w = 0) ↔
      V = H - σ • Z := by
  have hΦ2 : ContDiff ℝ 2 Φ := contDiff_infty.1 hΦ.contDiff 2
  have h2 : ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y (H - σ • Z) w = -(σ * liouvilleForm Φ y w) :=
    fun w hw => by
      rw [kahlerForm_sub_left hΦ2, kahlerForm_smul_left hΦ2, kahlerForm_eq_zero hH hw,
        kahlerForm_gradient hZ.2 hw, zero_sub]
  refine ⟨fun h => sub_eq_zero.1 (eq_zero_of_kahlerForm (π := π) (y := y) hΦ ?_ fun w hw => ?_),
    ?_⟩
  · rw [map_sub, map_sub, hV, ← Complex.coe_smul, map_smul, hZ.1, smul_zero, sub_zero, sub_self]
  · rw [kahlerForm_sub_left hΦ2, h2 w hw, sub_neg_eq_add, h w hw]
  · rintro rfl w hw
    rw [h2 w hw, neg_add_cancel]

end TransportFields

open TransportFields

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]

/-- If the critical values of the potential on the fibres over a path are bounded, then all fibres
have points if one has. -/
theorem TransportFields.nonempty_fibre (hΦ : ContDiff ℝ ∞ Φ) (hπ : ContDiff ℝ ∞ π)
    (hd : Differentiable ℂ π) (hγ : ContDiff ℝ ∞ γ)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → Surjective (fderiv ℂ π y))
    (hK : ∀ a, IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ π p.2 = γ p.1 ∧ Φ p.2 ≤ a}) {c : ℝ}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s →
      (∀ w, fderiv ℂ π y w = 0 → fderiv ℝ Φ y w = 0) → Φ y < c)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : E} (hy : π y = γ s) {r : ℝ} (hr' : r ∈ Icc (0 : ℝ) 1) :
    ∃ x, π x = γ r := by
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  have h1 : {t : Icc (0 : ℝ) 1 | ∃ x, π x = γ t} = Subtype.val ⁻¹' (Prod.fst ''
      {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ π p.2 = γ p.1 ∧ Φ p.2 ≤ c}) := by
    refine Set.ext fun t => ⟨fun ⟨x, hx⟩ => ?_, fun ⟨p, hp, hpt⟩ => ⟨p.2, hpt ▸ hp.2.1⟩⟩
    -- the point where the potential is least is critical
    have hKt : IsCompact {z : E | π z = γ t ∧ Φ z ≤ Φ x} := by
      refine ((hK (Φ x)).image continuous_snd).of_isClosed_subset ((isClosed_eq hπ.continuous
        continuous_const).inter (isClosed_le hΦ.continuous continuous_const)) fun z hz => ?_
      exact ⟨(t, z), ⟨t.2, hz.1, hz.2⟩, rfl⟩
    obtain ⟨m, hm, hmin⟩ := hKt.exists_isMinOn ⟨x, hx, le_rfl⟩ hΦ.continuous.continuousOn
    refine ⟨(t, m), ⟨t.2, hm.1, (hc t t.2 m hm.1 fun w hw => ?_).le⟩, rfl⟩
    obtain ⟨u, hu0, hu, hu'⟩ := exists_curve (γ := fun _ => γ t) (s := 0) hπ hd contDiff_const
      (hr t t.2 m hm.1) hm.1 (by rw [hw, deriv_const])
    have h2 : HasDerivAt (fun q => Φ (u q)) (fderiv ℝ Φ m w) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hΦ.differentiable (by simp) m).hasFDerivAt hu
        hu0.symm
    refine IsLocalMin.hasDerivAt_eq_zero (f := fun q => Φ (u q)) (hu'.mono fun q hq => ?_) h2
    change Φ (u 0) ≤ Φ (u q)
    rw [hu0]
    rcases le_total (Φ (u q)) (Φ x) with h3 | h3
    · exact hmin ⟨hq, h3⟩
    · exact hm.2.trans h3
  have h2 : IsClopen {t : Icc (0 : ℝ) 1 | ∃ x, π x = γ t} := by
    refine ⟨h1 ▸ ((hK c).image continuous_fst).isClosed.preimage continuous_subtype_val,
      isOpen_iff_mem_nhds.2 fun t ⟨x, hx⟩ => ?_⟩
    obtain ⟨V, hV⟩ := hr t t.2 x hx (deriv γ t)
    obtain ⟨u, -, -, hu⟩ := exists_curve hπ hd hγ (hr t t.2 x hx) hx hV
    exact ((continuous_subtype_val.tendsto t).eventually hu).mono fun q hq => ⟨_, hq⟩
  rcases isClopen_iff.1 h2 with h3 | h3
  · exact (eq_empty_iff_forall_notMem.1 h3 ⟨s, hs⟩ ⟨y, hy⟩).elim
  · exact eq_univ_iff_forall.1 h3 ⟨r, hr'⟩

/-- **Symplectic parallel transport.**  Let the holomorphic map `π` be a submersion along its fibres
over the path `γ`.  The parallel transport field `H` projects to the velocity of the path and is
orthogonal to the fibres, for the metric `ω(v, i w)` of the form `ω = -ddᶜΦ`, and `Z` is the
gradient of `Φ` along the fibres.  Then the transport lines are the integral curves of `H - σ Z`
over the path. -/
theorem isTransportLine_preimage_iff (hΦ : IsKahlerPotential Φ) (hπ : ContDiff ℝ ∞ π)
    (hd : Differentiable ℂ π) (hγ : Differentiable ℝ γ) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hr : ∀ s ∈ I, ∀ y, π y = γ s → Surjective (fderiv ℂ π y)) {H : ℝ → E → E} {Z : E → E}
    (hH : ∀ s ∈ I, ∀ y, π y = γ s → fderiv ℂ π y (H s y) = deriv γ s ∧
      ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y (H s y) (Complex.I • w) = 0)
    (hZ : ∀ s ∈ I, ∀ y, π y = γ s → fderiv ℂ π y (Z y) = 0 ∧
      ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y (Z y) (Complex.I • w) = fderiv ℝ Φ y w)
    {σ : ℝ} {u : ℝ → E} :
    KahlerPotential.IsTransportLine Φ (fun s => π ⁻¹' {γ s}) σ u I ↔
      ∀ s ∈ I, π (u s) = γ s ∧ HasDerivWithinAt u (H s (u s) - σ • Z (u s)) I s := by
  have hV : ∀ s ∈ I, ∀ y, π y = γ s → ∀ V, fderiv ℂ π y V = deriv γ s →
      ((∀ w ∈ tangent (π ⁻¹' {γ s}) y, kahlerForm Φ y V w + σ * liouvilleForm Φ y w = 0) ↔
        V = H s y - σ • Z y) := fun s hs y hy V hV => by
    simp_rw [mem_tangent_iff hπ hd (hr s hs) hy]
    exact forall_kahlerForm_iff hΦ (hH s hs y hy).2 (hZ s hs y hy)
      (hV.trans (hH s hs y hy).1.symm)
  refine ⟨fun h s hs => ?_, fun h s hs => ?_⟩
  · obtain ⟨hus, V, hV', ho⟩ := h s hs
    have h2 := fderiv_velocity hd hγ hI (fun s hs => (h s hs).1) hs hV'
    exact ⟨hus, (hV s hs _ hus V h2).1 ho ▸ hV'⟩
  · refine ⟨(h s hs).1, _, (h s hs).2, (hV s hs _ (h s hs).1 _ ?_).2 rfl⟩
    exact fderiv_velocity hd hγ hI (fun s hs => (h s hs).1) hs (h s hs).2

/-- **The Liouville flow** of a fibre is the flow of the gradient of the potential along it. -/
theorem isLiouvilleLine_preimage_iff (hΦ : IsKahlerPotential Φ) (hπ : ContDiff ℝ ∞ π)
    (hd : Differentiable ℂ π) {x : W} (hr : ∀ y, π y = x → Surjective (fderiv ℂ π y)) {Z : E → E}
    (hZ : ∀ y, π y = x → fderiv ℂ π y (Z y) = 0 ∧
      ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y (Z y) (Complex.I • w) = fderiv ℝ Φ y w)
    {u : ℝ → E} {I : Set ℝ} :
    KahlerPotential.IsLiouvilleLine Φ (π ⁻¹' {x}) u I ↔
      ∀ s ∈ I, π (u s) = x ∧ HasDerivWithinAt u (Z (u s)) I s := by
  have hΦ2 : ContDiff ℝ 2 Φ := contDiff_infty.1 hΦ.contDiff 2
  refine forall₂_congr fun s _ => and_congr_right fun hus => ⟨?_, fun h => ?_⟩
  · rintro ⟨V, hVt, hV, ho⟩
    rw [mem_tangent_iff hπ hd hr hus] at hVt
    have h2 : V = Z (u s) := by
      refine sub_eq_zero.1 (eq_zero_of_kahlerForm (π := π) hΦ (y := u s) ?_ fun w hw => ?_)
      · rw [map_sub, hVt, (hZ _ hus).1, sub_zero]
      · rw [kahlerForm_sub_left hΦ2, ho w ((mem_tangent_iff hπ hd hr hus).2 hw),
          kahlerForm_gradient (hZ _ hus).2 hw, sub_self]
    exact h2 ▸ hV
  · exact ⟨_, (mem_tangent_iff hπ hd hr hus).2 (hZ _ hus).1, h, fun w hw =>
      kahlerForm_gradient (hZ _ hus).2 ((mem_tangent_iff hπ hd hr hus).1 hw)⟩

/-- **Rescaled symplectic parallel transport.**  Let the holomorphic map `π` be a submersion along
its fibres over the path `γ`, and let the Kähler potential `Φ` be proper and bounded below on them.
The parallel transport field `H` projects to the velocity of the path and is orthogonal to the
fibres, for the metric `ω(v, i w)` of the form `ω = -ddᶜΦ`, and `Z` is the gradient of `Φ` along the
fibres.  Then `U` is rescaled transport at the level `c`, which is above the critical values of `Φ`
on the fibres, exactly if `H - σ Z` lowers `Φ` where `Φ = c`, and each `U y` follows this field for
times in `[0, 1]` and then `Z` for the time `σ`. -/
theorem isRescaledTransport_preimage_iff (hΦ : IsKahlerPotential Φ) (hπ : ContDiff ℝ ∞ π)
    (hd : Differentiable ℂ π) (hγ : ContDiff ℝ ∞ γ)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → Surjective (fderiv ℂ π y))
    (hK : ∀ a, IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ π p.2 = γ p.1 ∧ Φ p.2 ≤ a})
    {H : ℝ → E → E} {Z : E → E}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → fderiv ℂ π y (H s y) = deriv γ s ∧
      ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y (H s y) (Complex.I • w) = 0)
    (hZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → fderiv ℂ π y (Z y) = 0 ∧
      ∀ w, fderiv ℂ π y w = 0 → kahlerForm Φ y (Z y) (Complex.I • w) = fderiv ℝ Φ y w)
    {c σ : ℝ} {U : E → ℝ → E} :
    KahlerPotential.IsRescaledTransport Φ (fun s => π ⁻¹' {γ s}) c σ U ↔
      0 < c ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s →
        (∀ w, fderiv ℂ π y w = 0 → fderiv ℝ Φ y w = 0) → Φ y < c) ∧
      0 < σ ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → Φ y = c →
        fderiv ℝ Φ y (H s y - σ • Z y) < 0) ∧
      ∀ y, π y = γ 0 → Φ y ≤ c → U y 0 = y ∧
        (∀ s ∈ Icc (0 : ℝ) 1, π (U y s) = γ s ∧
          HasDerivWithinAt (U y) (H s (U y s) - σ • Z (U y s)) (Icc 0 1) s) ∧
        ∀ s ∈ Icc 1 (1 + σ), π (U y s) = γ 1 ∧
          HasDerivWithinAt (U y) (Z (U y s)) (Icc 1 (1 + σ)) s := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → ∀ w,
      w ∈ tangent (π ⁻¹' {γ s}) y ↔ fderiv ℂ π y w = 0 := fun s hs y hy w =>
    mem_tangent_iff hπ hd (hr s hs) hy
  have hV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s → ∀ V, fderiv ℂ π y V = deriv γ s →
      ((∀ w ∈ tangent (π ⁻¹' {γ s}) y, kahlerForm Φ y V w + σ * liouvilleForm Φ y w = 0) ↔
        V = H s y - σ • Z y) := fun s hs y hy V hV => by
    simp_rw [hT s hs y hy]
    exact forall_kahlerForm_iff hΦ (hH s hs y hy).2 (hZ s hs y hy)
      (hV.trans (hH s hs y hy).1.symm)
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hγ' : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hline : ∀ u : ℝ → E,
      KahlerPotential.IsTransportLine Φ (fun s => π ⁻¹' {γ s}) σ u (Icc 0 1) ↔
        ∀ s ∈ Icc (0 : ℝ) 1, π (u s) = γ s ∧
          HasDerivWithinAt u (H s (u s) - σ • Z (u s)) (Icc 0 1) s := fun u =>
    isTransportLine_preimage_iff hΦ hπ hd hγ' hU hr hH hZ
  have hliou : ∀ (u : ℝ → E) (I : Set ℝ), KahlerPotential.IsLiouvilleLine Φ (π ⁻¹' {γ 1}) u I ↔
      ∀ s ∈ I, π (u s) = γ 1 ∧ HasDerivWithinAt u (Z (u s)) I s := fun u I =>
    isLiouvilleLine_preimage_iff hΦ hπ hd (hr 1 h1) (hZ 1 h1)
  have hcrit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s →
      ((∀ w ∈ tangent (π ⁻¹' {γ s}) y, fderiv ℝ Φ y w = 0) ↔
        ∀ w, fderiv ℂ π y w = 0 → fderiv ℝ Φ y w = 0) := fun s hs y hy =>
    forall_congr' fun w => by rw [hT s hs y hy w]
  constructor
  · intro h
    have hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, π y = γ s →
        (∀ w, fderiv ℂ π y w = 0 → fderiv ℝ Φ y w = 0) → Φ y < c := fun s hs y hy h2 =>
      h.critical_lt s hs y hy ((hcrit s hs y hy).2 h2)
    refine ⟨h.level_pos, hc, h.rescaling_pos, fun s hs y hy hyc => ?_, fun y hy hyc =>
      ⟨h.start y hy hyc, (hline _).1 (h.isTransportLine y hy hyc),
        (hliou _ _).1 (h.isLiouvilleLine y hy hyc)⟩⟩
    have hf : ∀ r : Icc (0 : ℝ) 1, ∃ x, π x = γ r := fun r =>
      nonempty_fibre hΦ.contDiff hπ hd hγ hr hK hc hs hy r.2
    have hVy : fderiv ℂ π y (H s y - σ • Z y) = deriv γ s := by
      rw [map_sub, (hH s hs y hy).1, ← Complex.coe_smul, map_smul, (hZ s hs y hy).1, smul_zero,
        sub_zero]
    obtain ⟨u, hus, hu, hu'⟩ := exists_curve hπ hd hγ (hr s hs y hy) hy hVy
    choose x hx using hf
    classical
    let v : ℝ → E := fun r => if π (u r) = γ r then u r else
      if hr : r ∈ Icc (0 : ℝ) 1 then x ⟨r, hr⟩ else 0
    have hv1 : v =ᶠ[𝓝 s] u := hu'.mono fun r hr => if_pos hr
    have hvs : v s = y := hv1.self_of_nhds.trans hus
    have hv2 : ∀ r ∈ Icc (0 : ℝ) 1, v r ∈ π ⁻¹' {γ r} := fun r hr => by
      by_cases h2 : π (u r) = γ r
      · simp [v, h2]
      · simpa [v, h2, hr.1, hr.2] using hx ⟨r, hr⟩
    have h2 := h.isInwardAtLevel v hv2 s hs (by rw [hvs, hyc]) _
      (hu.congr_of_eventuallyEq hv1).hasDerivWithinAt (by
        rw [hvs]
        exact (hV s hs y hy _ hVy).2 rfl)
    rwa [hvs] at h2
  · rintro ⟨hc, hcr, hσ, hin, hUy⟩
    refine ⟨hΦ, fun s hs y hy => isSmoothFamilyAt hπ hd hγ (hr s hs y hy) _, hK, hc,
      fun s hs y hy h => hcr s hs y hy ((hcrit s hs y hy).1 h), hσ, ?_,
      fun y hy hyc => (hUy y hy hyc).1, fun y hy hyc => (hline _).2 (hUy y hy hyc).2.1,
      fun y hy hyc => (hliou _ _).2 (hUy y hy hyc).2.2⟩
    intro u hu s hs huc V hV' ho
    rw [(hV s hs _ (hu s hs) V (fderiv_velocity hd hγ' hU hu hs hV')).1 ho]
    exact hin s hs (u s) (hu s hs) huc

end KahlerPotential
