/-
A half sheet above a plane, moved to the half plane perpendicular to it.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.SkeinStructure.Sector.HalfPlaneJoin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Order.IntermediateValue

/-!
# A half sheet transverse to a plane

Let `G` be a chart of `ℂ × ℝ` at the origin that fixes the axis `{0} × ℝ`, and let the sheet that
`G` carries to the half plane `im = 0 ≤ re` lie above the plane `im = 0` off the axis. Joining the
sheet to each of the two halves of the plane, and folding each quadrant above the plane onto a
half space, gives a chart at the origin that is the identity below the plane and carries the half
plane `re = 0 ≤ im` onto the sheet.

## Main results

* `SkeinStructure.exists_transverse`
-/

noncomputable section

open Set Filter Topology Metric

namespace SkeinStructure

/-- The reflection of the plane in its imaginary axis, times the line. -/
private def mirrorRe : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  (Complex.conjLIE.toHomeomorph.trans (Homeomorph.neg ℂ)).prodCongr (Homeomorph.refl ℝ)

/-- The fold of a quadrant of the plane onto the upper half plane, which fixes the half axis
`0 ≤ re` and turns the half axis `0 ≤ im` to `re ≤ 0`. -/
private def quadrantFold (w : ℂ) : ℂ := ⟨|w.re| - |w.im|, min |w.re| |w.im|⟩

/-- The fold is continuous. -/
private theorem continuous_quadrantFold : Continuous quadrantFold := by
  have : quadrantFold = fun w : ℂ =>
      ((|w.re| - |w.im| : ℝ) : ℂ) + ((min |w.re| |w.im| : ℝ) : ℂ) * Complex.I := by
    funext w
    apply Complex.ext <;> simp [quadrantFold]
  rw [this]
  fun_prop

/-- The fold determines the absolute values of the two coordinates. -/
private theorem quadrantFold_abs {w w' : ℂ} (h : quadrantFold w = quadrantFold w') :
    |w.re| = |w'.re| ∧ |w.im| = |w'.im| := by
  simp only [quadrantFold, Complex.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total |w.re| |w.im| with a | a <;> rcases le_total |w'.re| |w'.im| with b | b <;>
    simp only [a, b, min_eq_left, min_eq_right] at h2 <;> constructor <;> linarith

/-- Of a join of the half plane `im = 0 ≤ re` with its preimage under `G` and its conjugate, one
sends a small upper half cylinder above the plane `im = 0` and covers the part near the origin
below the plane by its lower half, provided the preimage lies above the plane. -/
private theorem exists_upperJoin (G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ))
    {δ : ℝ} {Om : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)} (hδ : 0 < δ)
    (hsrc : Om.source = {p | ‖p.1‖ < δ ∧ |p.2| < δ}) (htgt : Om.target ⊆ G.source)
    (hray : ∀ r y : ℝ, 0 ≤ r → r < δ → |y| < δ →
      Om ((r : ℂ), y) = ((r : ℂ), y) ∧ G (Om (-(r : ℂ), y)) = ((r : ℂ), y))
    (havoid : ∀ p : ℂ × ℝ, ‖p.1‖ < δ → |p.2| < δ → p.1.im ≠ 0 →
      ¬ ((Om p).1.im = 0 ∧ 0 ≤ (Om p).1.re) ∧ ¬ ((G (Om p)).1.im = 0 ∧ 0 ≤ (G (Om p)).1.re))
    (hlow : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ),
      p.1.im ≤ 0 → (G p).1.im = 0 → 0 ≤ (G p).1.re → p.1 = 0) :
    ∃ η > 0, ∃ Om' : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ),
      Om'.source = ball 0 δ ∧ Om'.target ⊆ G.source ∧
      (∀ r y : ℝ, 0 ≤ r → r < δ → |y| < δ →
        Om' ((r : ℂ), y) = ((r : ℂ), y) ∧ G (Om' (-(r : ℂ), y)) = ((r : ℂ), y)) ∧
      (∀ p ∈ ball (0 : ℂ × ℝ) δ, p.1.im ≠ 0 →
        ¬ ((Om' p).1.im = 0 ∧ 0 ≤ (Om' p).1.re) ∧
          ¬ ((G (Om' p)).1.im = 0 ∧ 0 ≤ (G (Om' p)).1.re)) ∧
      ball (0 : ℂ × ℝ) η ⊆ Om'.target ∧
      (∀ q ∈ ball (0 : ℂ × ℝ) η, q.1.im ≤ 0 → ¬ (q.1.im = 0 ∧ 0 ≤ q.1.re) →
        (Om'.symm q).1.im < 0) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), 0 < p.1.im → 0 < (Om' p).1.im := by
  have hball : ∀ p : ℂ × ℝ, p ∈ ball (0 : ℂ × ℝ) δ ↔ ‖p.1‖ < δ ∧ |p.2| < δ := fun p => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  replace hsrc : Om.source = ball 0 δ := by ext p; rw [hsrc, hball]; rfl
  have h00 : Om 0 = 0 := by simpa [Prod.mk_zero_zero] using (hray 0 0 le_rfl hδ (by simpa)).1
  have h0s : (0 : ℂ × ℝ) ∈ Om.source := hsrc ▸ mem_ball_self hδ
  -- the low region is in the image and off the two rays
  obtain ⟨η, hη, hηt⟩ := nhds_basis_ball.mem_iff.1
    (inter_mem (Om.open_target.mem_nhds (h00 ▸ Om.map_source h0s)) hlow)
  let C : Set (ℂ × ℝ) := ball 0 η ∩ {q | q.1.im ≤ 0 ∧ ¬ (q.1.im = 0 ∧ 0 ≤ q.1.re)}
  have hCc : IsPreconnected C := by
    have hconv : Convex ℝ (ball (0 : ℂ × ℝ) η ∩ {q | q.1.im < 0}) := (convex_ball _ _).inter
      (convex_halfSpace_lt ⟨fun _ _ => by simp, fun _ _ => by simp⟩ 0)
    refine hconv.isPreconnected.subset_closure
      (fun q hq => ⟨hq.1, le_of_lt hq.2, fun h => (ne_of_lt hq.2) h.1⟩) ?_
    rintro q ⟨hq, hqi, -⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨t, ⟨ht, htb⟩, htp⟩ : ∃ t : ℝ,
        ((q.1 - (t : ℂ) * Complex.I, q.2) ∈ U ∧
          (q.1 - (t : ℂ) * Complex.I, q.2) ∈ ball (0 : ℂ × ℝ) η) ∧ 0 < t := by
      have hc : Continuous fun t : ℝ => ((q.1 - (t : ℂ) * Complex.I, q.2) : ℂ × ℝ) := by fun_prop
      have hev : ∀ᶠ t : ℝ in 𝓝 0, ((q.1 - (t : ℂ) * Complex.I, q.2) : ℂ × ℝ) ∈ U ∩ ball 0 η :=
        hc.tendsto' 0 q (by simp) (inter_mem hU (isOpen_ball.mem_nhds hq))
      exact ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
    exact ⟨_, ht, htb, by simp; linarith⟩
  have hne : ∀ q ∈ C, (Om.symm q).1.im ≠ 0 := by
    rintro q ⟨hq, hqi, hqH⟩ hi
    have hqt := (hηt hq).1
    have hp := (hball _).1 (hsrc ▸ Om.map_target hqt)
    have heq : (Om.symm q).1 = ((Om.symm q).1.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    rcases le_total 0 (Om.symm q).1.re with hr | hr
    · have h := (hray _ (Om.symm q).2 hr (by
        have := hp.1; rw [heq] at this; simpa [abs_of_nonneg hr] using this) hp.2).1
      rw [← heq, Prod.mk.eta, Om.right_inv hqt] at h
      rw [h] at hqH
      exact hqH ⟨hi, hr⟩
    · have h := (hray _ (Om.symm q).2 (neg_nonneg.2 hr) (by
        have := hp.1; rw [heq] at this; simpa [abs_of_nonpos hr] using this) hp.2).2
      rw [Complex.ofReal_neg, neg_neg, ← heq, Prod.mk.eta, Om.right_inv hqt] at h
      have hzero := (hηt hq).2 hqi (by simp [h, hi]) (by simp [h, hr])
      exact hqH ⟨by simp [hzero], by simp [hzero]⟩
  -- the sign on the low region
  let q₀ : ℂ × ℝ := (((-(η / 2) : ℝ) : ℂ), 0)
  have hq₀ : q₀ ∈ C := by
    refine ⟨?_, by simp [q₀], fun h => ?_⟩
    · rw [mem_ball_zero_iff, Prod.norm_def]
      simp [q₀, abs_of_pos hη, hη]
    · have : 0 ≤ -(η / 2) := by simpa [q₀] using h.2
      linarith
  have hsign : ∀ Om' : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), C ⊆ Om'.target →
      (∀ q ∈ C, (Om'.symm q).1.im ≠ 0) → (Om'.symm q₀).1.im < 0 →
        ∀ q ∈ C, (Om'.symm q).1.im < 0 := by
    intro Om' hsub hne' h₀ q hq
    by_contra hn
    obtain ⟨z, hz, he⟩ := hCc.intermediate_value hq₀ hq
      ((by fun_prop : Continuous fun p : ℂ × ℝ => p.1.im).comp_continuousOn
        (Om'.continuousOn_symm.mono hsub)) ⟨h₀.le, not_lt.1 hn⟩
    exact hne' z hz he
  -- the rest, for the choice with the right sign
  have main : ∀ Om' : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), Om'.source = ball 0 δ → Om' 0 = 0 →
      (∀ p ∈ ball (0 : ℂ × ℝ) δ, p.1.im ≠ 0 → ¬ ((Om' p).1.im = 0 ∧ 0 ≤ (Om' p).1.re)) →
      (∀ q ∈ C, (Om'.symm q).1.im < 0) →
      ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), 0 < p.1.im → 0 < (Om' p).1.im := by
    intro Om' hs h0 hav hC
    have h0' : (0 : ℂ × ℝ) ∈ Om'.source := hs ▸ mem_ball_self hδ
    filter_upwards [Om'.open_source.mem_nhds h0',
      (Om'.continuousAt h0').preimage_mem_nhds (isOpen_ball.mem_nhds
        (show Om' 0 ∈ ball (0 : ℂ × ℝ) η by rw [h0]; exact mem_ball_self hη))] with p hp hpb hpi
    by_contra hn
    have := hC _ ⟨hpb, not_lt.1 hn, hav p (hs ▸ hp) hpi.ne'⟩
    rw [Om'.left_inv hp] at this
    linarith
  rcases lt_or_gt_of_ne (hne q₀ hq₀) with h | h
  · have hC := hsign Om (fun q hq => (hηt hq.1).1) hne h
    exact ⟨η, hη, Om, hsrc, htgt, hray, fun p hp => havoid p ((hball p).1 hp).1 ((hball p).1 hp).2,
      fun q hq => (hηt hq).1, fun q h1 h2 h3 => hC q ⟨h1, h2, h3⟩,
      main Om hsrc h00
        (fun p hp hi => (havoid p ((hball p).1 hp).1 ((hball p).1 hp).2 hi).1) hC⟩
  · let e : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
      Complex.conjLIE.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
    let Om' := e.toOpenPartialHomeomorph.trans Om
    have happ : ∀ p : ℂ × ℝ, Om' p = Om (starRingEnd ℂ p.1, p.2) := fun p => rfl
    have hs : Om'.source = ball 0 δ := by
      ext p
      simp [Om', hsrc, e, hball]
    have htg : ∀ q, q ∈ Om'.target ↔ q ∈ Om.target := fun q => by simp [Om']
    have hsy : ∀ q, (Om'.symm q).1.im = -(Om.symm q).1.im := fun q => by
      simp [Om', e]
    have hray' : ∀ r y : ℝ, 0 ≤ r → r < δ → |y| < δ →
        Om' ((r : ℂ), y) = ((r : ℂ), y) ∧ G (Om' (-(r : ℂ), y)) = ((r : ℂ), y) :=
      fun r y h1 h2 h3 => by simpa [happ] using hray r y h1 h2 h3
    have hav : ∀ p ∈ ball (0 : ℂ × ℝ) δ, p.1.im ≠ 0 →
        ¬ ((Om' p).1.im = 0 ∧ 0 ≤ (Om' p).1.re) ∧
          ¬ ((G (Om' p)).1.im = 0 ∧ 0 ≤ (G (Om' p)).1.re) := fun p hp hi => by
      rw [happ]
      exact havoid _ (by simpa [Complex.norm_conj] using ((hball p).1 hp).1)
        ((hball p).1 hp).2 (by simpa using hi)
    have hC := hsign Om' (fun q hq => (htg q).2 (hηt hq.1).1)
      (fun q hq => by rw [hsy]; exact neg_ne_zero.2 (hne q hq)) (by rw [hsy]; linarith)
    exact ⟨η, hη, Om', hs, fun q hq => htgt ((htg q).1 hq), hray', hav,
      fun q hq => (htg q).2 (hηt hq).1, fun q h1 h2 h3 => hC q ⟨h1, h2, h3⟩,
      main Om' hs (by rw [happ]; simpa [Prod.mk_zero_zero] using h00)
        (fun p hp hi => (hav p hp hi).1) hC⟩

/-- **A half sheet above a plane is transverse to it.** If a chart fixing the axis carries a half
sheet above the plane `im = 0` onto the half plane `im = 0 ≤ re`, then a chart that is the
identity below the plane carries the half plane `re = 0 ≤ im` onto the sheet. -/
theorem exists_transverse (G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ))
    (h0 : (0 : ℂ × ℝ) ∈ G.source)
    (hG : ∀ y : ℝ, ((0 : ℂ), y) ∈ G.source → G (0, y) = (0, y))
    (hlow : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ),
      p.1.im ≤ 0 → (G p).1.im = 0 → 0 ≤ (G p).1.re → p.1 = 0) :
    ∃ Ψ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), (0 : ℂ × ℝ) ∈ Ψ.source ∧ Ψ.target ⊆ G.source ∧
      ∀ q ∈ Ψ.source, (q.1.im ≤ 0 → Ψ q = q) ∧ (0 < q.1.im → 0 < (Ψ q).1.im) ∧
        ((G (Ψ q)).1.im = 0 ∧ 0 ≤ (G (Ψ q)).1.re ↔ q.1.re = 0 ∧ 0 ≤ q.1.im) := by
  have hT : ∀ p : ℂ × ℝ, mirrorRe p = (-starRingEnd ℂ p.1, p.2) := fun _ => rfl
  have hT0 : mirrorRe (0 : ℂ × ℝ) = 0 := by rw [hT]; simp
  -- the two joins
  let G₂ := mirrorRe.toOpenPartialHomeomorph.trans G
  have hG₂ : ∀ p, G₂ p = G (mirrorRe p) := fun _ => rfl
  have hs₂ : ∀ p, p ∈ G₂.source ↔ mirrorRe p ∈ G.source := fun p => by simp [G₂]
  have hlow₂ : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ),
      p.1.im ≤ 0 → (G₂ p).1.im = 0 → 0 ≤ (G₂ p).1.re → p.1 = 0 := by
    filter_upwards [(mirrorRe.continuous.tendsto' 0 0 hT0).eventually hlow] with p hp h1 h2 h3
    simpa [hT] using hp (by simpa [hT] using h1) h2 h3
  have hd : ∀ (G' : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)),
      (∀ᶠ p in 𝓝 (0 : ℂ × ℝ), p.1.im ≤ 0 → (G' p).1.im = 0 → 0 ≤ (G' p).1.re → p.1 = 0) →
      ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), p.1.im = 0 → 0 < p.1.re →
        ¬ ((G' p).1.im = 0 ∧ 0 ≤ (G' p).1.re) := fun G' h => by
    filter_upwards [h] with p hp h1 h2 h3
    have := hp h1.le h3.1 h3.2
    simp [this] at h2
  obtain ⟨δ₁, hδ₁, Om₁, a1, a2, a3, a4⟩ := exists_halfPlaneJoin G h0 hG (hd G hlow)
  obtain ⟨η₁, hη₁, P, hPs, hPt, hPr, hPa, hPη, hPlow, hPup⟩ :=
    exists_upperJoin G hδ₁ a1 a2 a3 a4 hlow
  obtain ⟨δ₂, hδ₂, Om₂, b1, b2, b3, b4⟩ := exists_halfPlaneJoin G₂
    ((hs₂ 0).2 (hT0.symm ▸ h0))
    (fun y hy => by
      have he : mirrorRe ((0 : ℂ), y) = ((0 : ℂ), y) := by rw [hT]; simp
      rw [hG₂, he]
      exact hG y (he ▸ (hs₂ _).1 hy))
    (hd G₂ hlow₂)
  obtain ⟨η₂, hη₂, Q, hQs, hQt, hQr, hQa, hQη, hQlow, hQup⟩ :=
    exists_upperJoin G₂ hδ₂ b1 b2 b3 b4 hlow₂
  have hP0 : P 0 = 0 := by simpa [Prod.mk_zero_zero] using (hPr 0 0 le_rfl hδ₁ (by simpa)).1
  have hQ0 : Q 0 = 0 := by simpa [Prod.mk_zero_zero] using (hQr 0 0 le_rfl hδ₂ (by simpa)).1
  have hPs0 : (0 : ℂ × ℝ) ∈ P.source := hPs ▸ mem_ball_self hδ₁
  have hQs0 : (0 : ℂ × ℝ) ∈ Q.source := hQs ▸ mem_ball_self hδ₂
  -- a small ball
  have hQc : Tendsto (fun p => mirrorRe (Q p)) (𝓝 0) (𝓝 0) := by
    have := (mirrorRe.continuous.continuousAt).comp (Q.continuousAt hQs0)
    rwa [ContinuousAt, Function.comp_apply, hQ0, hT0] at this
  have hPc : Tendsto P (𝓝 0) (𝓝 0) := by simpa [ContinuousAt, hP0] using P.continuousAt hPs0
  obtain ⟨ρ, hρ, hsmall⟩ := nhds_basis_ball.mem_iff.1
    (inter_mem (inter_mem (inter_mem (P.open_source.mem_nhds hPs0) (Q.open_source.mem_nhds hQs0))
      (inter_mem hPup hQup))
      (inter_mem (inter_mem (hPc.eventually hlow) (hQc.eventually hlow))
        (inter_mem (hQc.eventually (isOpen_ball.mem_nhds (mem_ball_self hη₁)))
          (inter_mem (G.open_source.mem_nhds h0) hlow))))
  simp only [subset_def, mem_inter_iff, mem_ofPred_eq] at hsmall
  -- the second join is on the other side of the first
  have hside : ∀ p ∈ ball (0 : ℂ × ℝ) ρ, 0 < p.1.im → (P.symm (mirrorRe (Q p))).1.im < 0 := by
    let U : Set (ℂ × ℝ) := ball 0 ρ ∩ {p | 0 < p.1.im}
    have hUc : IsPreconnected U := ((convex_ball _ _).inter
      (convex_halfSpace_gt ⟨fun _ _ => by simp, fun _ _ => by simp⟩ 0)).isPreconnected
    have hmem : ∀ p ∈ ball (0 : ℂ × ℝ) ρ, mirrorRe (Q p) ∈ P.target := fun p hp =>
      hPη (hsmall p hp).2.2.1
    have hpQ : ∀ p ∈ ball (0 : ℂ × ℝ) ρ, p ∈ Q.source := fun p hp => (hsmall p hp).1.1.2
    have hf : ContinuousOn (fun p => (P.symm (mirrorRe (Q p))).1.im) (ball (0 : ℂ × ℝ) ρ) :=
      (by fun_prop : Continuous fun p : ℂ × ℝ => p.1.im).comp_continuousOn
        (P.continuousOn_symm.comp (mirrorRe.continuous.comp_continuousOn
          (Q.continuousOn.mono hpQ)) hmem)
    have hne : ∀ p ∈ U, (P.symm (mirrorRe (Q p))).1.im ≠ 0 := by
      rintro p ⟨hp, hpi : 0 < p.1.im⟩ he
      have hup : 0 < (Q p).1.im := (hsmall p hp).1.2.2 hpi
      have hQp := hQa p (hQs ▸ hpQ p hp) hpi.ne'
      set z := P.symm (mirrorRe (Q p)) with hz
      have hzs : z ∈ ball (0 : ℂ × ℝ) δ₁ := hPs ▸ P.map_target (hmem p hp)
      have hzr : z.1 = (z.1.re : ℂ) := Complex.ext (by simp) (by simp [he])
      have hzn : |z.1.re| < δ₁ ∧ |z.2| < δ₁ := by
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, hzr] at hzs
        simpa using hzs
      have hPz : P z = mirrorRe (Q p) := P.right_inv (hmem p hp)
      rcases le_total 0 z.1.re with hr | hr
      · have h := (hPr _ z.2 hr ((le_abs_self _).trans_lt hzn.1) hzn.2).1
        rw [← hzr, Prod.mk.eta, hPz, hT] at h
        have := congrArg (fun x => x.1.im) h
        simp [he] at this
        linarith
      · have h := (hPr _ z.2 (neg_nonneg.2 hr) ((neg_le_abs _).trans_lt hzn.1) hzn.2).2
        rw [Complex.ofReal_neg, neg_neg, ← hzr, Prod.mk.eta, hPz] at h
        exact hQp.2 ⟨by simp [hG₂, h, he], by simp [hG₂, h, hr]⟩
    have hr0 : (((ρ / 2 : ℝ) : ℂ), (0 : ℝ)) ∈ ball (0 : ℂ × ℝ) ρ := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      simp [abs_of_pos hρ, hρ]
    have hQr0 : mirrorRe (Q (((ρ / 2 : ℝ) : ℂ), 0)) = (((-(ρ / 2) : ℝ) : ℂ), 0) := by
      have hm := hQs ▸ hpQ _ hr0
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hm
      rw [(hQr _ 0 (by linarith) (by simpa [abs_of_pos hρ] using hm.1) (by simpa using hm.2)).1,
        hT, Complex.conj_ofReal, Complex.ofReal_neg]
    have hneg : (P.symm (mirrorRe (Q (((ρ / 2 : ℝ) : ℂ), 0)))).1.im < 0 := by
      rw [hQr0]
      refine hPlow _ (hQr0 ▸ (hsmall _ hr0).2.2.1) (by simp) fun h => ?_
      have : 0 ≤ -(ρ / 2) := by simpa using h.2
      linarith
    obtain ⟨p₀, hp₀, hp₀U⟩ : ∃ p, (P.symm (mirrorRe (Q p))).1.im < 0 ∧ p ∈ U := by
      have hc : Continuous fun t : ℝ => ((((ρ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I, 0) : ℂ × ℝ) := by
        fun_prop
      have hev : ∀ᶠ t : ℝ in 𝓝 0,
          ((((ρ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I, 0) : ℂ × ℝ) ∈
            {p | (P.symm (mirrorRe (Q p))).1.im < 0} ∩ ball 0 ρ :=
        hc.tendsto' 0 (((ρ / 2 : ℝ) : ℂ), 0) (by simp)
        (inter_mem ((hf.continuousAt (isOpen_ball.mem_nhds hr0)).eventually
          (gt_mem_nhds hneg)) (isOpen_ball.mem_nhds hr0))
      obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
        ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
      exact ⟨_, h1, h2, by simpa using ht⟩
    intro p hp hpi
    by_contra hn
    obtain ⟨z, hz, he⟩ := hUc.intermediate_value hp₀U ⟨hp, hpi⟩ (hf.mono inter_subset_left)
      ⟨hp₀.le, not_lt.1 hn⟩
    exact hne z hz he
  -- the chart
  let fold : ℂ × ℝ → ℂ × ℝ := fun q => (quadrantFold q.1, q.2)
  have hfold : Continuous fold :=
    (continuous_quadrantFold.comp continuous_fst).prodMk continuous_snd
  obtain ⟨D, hDo, hD0, hDρ, hDf⟩ : ∃ D : Set (ℂ × ℝ), IsOpen D ∧ (0 : ℂ × ℝ) ∈ D ∧
      D ⊆ ball 0 ρ ∧ ∀ q ∈ D, fold q ∈ ball (0 : ℂ × ℝ) ρ :=
    ⟨ball 0 ρ ∩ fold ⁻¹' ball 0 ρ, isOpen_ball.inter (isOpen_ball.preimage hfold),
      ⟨mem_ball_self hρ, by
        have : fold 0 = 0 := by simp [fold, quadrantFold, Complex.ext_iff, Prod.ext_iff]
        rw [mem_preimage, this]; exact mem_ball_self hρ⟩, inter_subset_left, fun q hq => hq.2⟩
  let f : ℂ × ℝ → ℂ × ℝ := fun q =>
    if q.1.im ≤ 0 then q else if 0 ≤ q.1.re then P (fold q) else mirrorRe (Q (fold q))
  have hreal : ∀ q ∈ D, q.1.im = 0 → (0 ≤ q.1.re → P (fold q) = q) ∧
      (q.1.re ≤ 0 → mirrorRe (Q (fold q)) = q) := by
    intro q hq hi
    have he : fold q = (((|q.1.re| : ℝ) : ℂ), q.2) := by
      simp [fold, quadrantFold, hi, Complex.ext_iff, Prod.ext_iff]
    have hm := hDf q hq
    have h1 := (hsmall _ hm).1.1
    rw [hPs, hQs, he, mem_ball_zero_iff, mem_ball_zero_iff, Prod.norm_def, max_lt_iff,
      max_lt_iff] at h1
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_abs] at h1
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · rw [he, (hPr _ q.2 (abs_nonneg _) h1.1.1 h1.1.2).1]
      exact Prod.ext (Complex.ext (by simp [abs_of_nonneg hr]) (by simp [hi])) rfl
    · rw [he, (hQr _ q.2 (abs_nonneg _) h1.2.1 h1.2.2).1, hT]
      exact Prod.ext (Complex.ext (by simp [abs_of_nonpos hr]) (by simp [hi])) rfl
  have himag : ∀ q ∈ D, q.1.re = 0 → G (P (fold q)) = (((|q.1.im| : ℝ) : ℂ), q.2) ∧
      P (fold q) = mirrorRe (Q (fold q)) := by
    intro q hq hr
    have he : fold q = (-((|q.1.im| : ℝ) : ℂ), q.2) := by
      simp [fold, quadrantFold, hr, Complex.ext_iff, Prod.ext_iff]
    have hm := hDf q hq
    have h1 := (hsmall _ hm).1.1
    have h1' := h1
    rw [hPs, hQs, he, mem_ball_zero_iff, mem_ball_zero_iff, Prod.norm_def, max_lt_iff,
      max_lt_iff] at h1
    simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_abs] at h1
    have k1 := (hPr _ q.2 (abs_nonneg _) h1.1.1 h1.1.2).2
    have k2 := (hQr _ q.2 (abs_nonneg _) h1.2.1 h1.2.2).2
    rw [← he] at k1 k2
    rw [hG₂] at k2
    exact ⟨k1, G.injOn (hPt (P.map_source h1'.1)) ((hs₂ _).1 (hQt (Q.map_source h1'.2)))
      (k1.trans k2.symm)⟩
  have hfA : ∀ q ∈ D, q.1.im ≤ 0 → f q = q := fun q _ hi => if_pos hi
  have hfP : ∀ q ∈ D, 0 ≤ q.1.im → 0 ≤ q.1.re → f q = P (fold q) := by
    intro q hq hi hr
    rcases hi.eq_or_lt with hi | hi
    · rw [hfA q hq hi.ge]; exact ((hreal q hq hi.symm).1 hr).symm
    · simp [f, not_le.2 hi, hr]
  have hfQ : ∀ q ∈ D, 0 ≤ q.1.im → q.1.re ≤ 0 → f q = mirrorRe (Q (fold q)) := by
    intro q hq hi hr
    rcases hi.eq_or_lt with hi | hi
    · rw [hfA q hq hi.ge]; exact ((hreal q hq hi.symm).2 hr).symm
    · rcases hr.eq_or_lt with hr | hr
      · rw [hfP q hq hi.le hr.ge]; exact (himag q hq hr).2
      · simp [f, not_le.2 hi, not_le.2 hr]
  have hcont : ContinuousOn f D := by
    intro q hq
    have hA : IsClosed {p : ℂ × ℝ | p.1.im ≤ 0} := isClosed_le (by fun_prop) continuous_const
    have hI : IsClosed {p : ℂ × ℝ | 0 ≤ p.1.im} := isClosed_le continuous_const (by fun_prop)
    have hB : IsClosed {p : ℂ × ℝ | 0 ≤ p.1.im ∧ 0 ≤ p.1.re} :=
      hI.inter (isClosed_le continuous_const (by fun_prop) : IsClosed {p : ℂ × ℝ | 0 ≤ p.1.re})
    have hC : IsClosed {p : ℂ × ℝ | 0 ≤ p.1.im ∧ p.1.re ≤ 0} :=
      hI.inter (isClosed_le (by fun_prop) continuous_const : IsClosed {p : ℂ × ℝ | p.1.re ≤ 0})
    have piece : ∀ (g : ℂ × ℝ → ℂ × ℝ) (S : Set (ℂ × ℝ)), IsClosed S → ContinuousOn g D →
        EqOn f g (D ∩ S) → ContinuousWithinAt f (D ∩ S) q := by
      intro g S hS hg heq
      by_cases hqS : q ∈ S
      · exact ((hg q hq).mono inter_subset_left).congr (fun p hp => heq hp) (heq ⟨hq, hqS⟩)
      · refine continuousWithinAt_of_notMem_closure fun h => hqS ?_
        exact hS.closure_subset (closure_mono inter_subset_right h)
    have h1 := piece id _ hA continuousOn_id fun p hp => hfA p hp.1 hp.2
    have h2 := piece _ _ hB (P.continuousOn.comp hfold.continuousOn fun p hp =>
      (hsmall _ (hDf p hp)).1.1.1) fun p hp => hfP p hp.1 hp.2.1 hp.2.2
    have h3 := piece _ _ hC (mirrorRe.continuous.comp_continuousOn (Q.continuousOn.comp
      hfold.continuousOn fun p hp => (hsmall _ (hDf p hp)).1.1.2))
        fun p hp => hfQ p hp.1 hp.2.1 hp.2.2
    refine ((h1.union (h2.union h3))).mono fun p hp => ?_
    rcases le_total p.1.im 0 with h | h
    · exact Or.inl ⟨hp, h⟩
    · rcases le_total 0 p.1.re with h' | h'
      · exact Or.inr (Or.inl ⟨hp, h, h'⟩)
      · exact Or.inr (Or.inr ⟨hp, h, h'⟩)
  -- where the parts go
  have hon : ∀ q ∈ D, q.1.im > 0 → q.1.re = 0 →
      G (f q) = ((q.1.im : ℂ), q.2) ∧ 0 < (f q).1.im := by
    intro q hq hi hr
    have he := (himag q hq hr).1
    rw [← hfP q hq hi.le hr.ge, abs_of_pos hi] at he
    refine ⟨he, ?_⟩
    by_contra hn
    have hz := (hsmall _ (hDf q hq)).2.1.1
    rw [← hfP q hq hi.le hr.ge] at hz
    have h0' := hz (not_lt.1 hn) (by simp [he]) (by simp [he, hi.le])
    have hs : f q ∈ G.source := by
      rw [hfP q hq hi.le hr.ge]; exact hPt (P.map_source (hsmall _ (hDf q hq)).1.1.1)
    have hfq : f q = ((0 : ℂ), (f q).2) := Prod.ext h0' rfl
    rw [hfq, hG _ (hfq ▸ hs), Prod.mk.injEq] at he
    exact hi.ne' (by exact_mod_cast he.1.symm)
  have hfoldpos : ∀ q : ℂ × ℝ, q.1.re ≠ 0 → q.1.im ≠ 0 → 0 < (fold q).1.im := fun q h1 h2 =>
    lt_min (abs_pos.2 h1) (abs_pos.2 h2)
  have hoffP : ∀ q ∈ D, 0 < q.1.im → 0 < q.1.re → 0 < (f q).1.im ∧
      ¬ ((G (f q)).1.im = 0 ∧ 0 ≤ (G (f q)).1.re) := by
    intro q hq hi hr
    rw [hfP q hq hi.le hr.le]
    obtain ⟨⟨hs, -⟩, hu, -⟩ := (hsmall _ (hDf q hq)).1
    exact ⟨hu (hfoldpos q hr.ne' hi.ne'), (hPa _ (hPs ▸ hs) (hfoldpos q hr.ne' hi.ne').ne').2⟩
  have hoffQ : ∀ q ∈ D, 0 < q.1.im → q.1.re < 0 → 0 < (f q).1.im ∧
      ¬ ((G (f q)).1.im = 0 ∧ 0 ≤ (G (f q)).1.re) ∧ (P.symm (f q)).1.im < 0 := by
    intro q hq hi hr
    rw [hfQ q hq hi.le hr.le]
    obtain ⟨⟨-, hs⟩, -, hu⟩ := (hsmall _ (hDf q hq)).1
    refine ⟨by simpa [hT] using hu (hfoldpos q hr.ne hi.ne'), ?_,
      hside _ (hDf q hq) (hfoldpos q hr.ne hi.ne')⟩
    simpa [hG₂] using (hQa _ (hQs ▸ hs) (hfoldpos q hr.ne hi.ne').ne').2
  have hpos : ∀ q ∈ D, 0 < q.1.im → 0 < (f q).1.im := fun q hq hi => by
    rcases lt_trichotomy q.1.re 0 with h | h | h
    exacts [(hoffQ q hq hi h).1, (hon q hq hi h).2, (hoffP q hq hi h).1]
  have hinj : InjOn f D := by
    intro p hp q hq he
    rcases le_or_gt p.1.im 0 with hpi | hpi <;> rcases le_or_gt q.1.im 0 with hqi | hqi
    · rwa [hfA p hp hpi, hfA q hq hqi] at he
    · rw [hfA p hp hpi] at he; have := hpos q hq hqi; rw [← he] at this; linarith
    · rw [hfA q hq hqi] at he; have := hpos p hp hpi; rw [he] at this; linarith
    have hsgn : ∀ (g : ℂ × ℝ → ℂ × ℝ), g (fold p) = g (fold q) →
        InjOn g (fold '' D) → 0 ≤ p.1.re * q.1.re → p = q := by
      intro g hg hgi hre
      have h := hgi (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) hg
      simp only [fold, Prod.mk.injEq] at h
      obtain ⟨k1, k2⟩ := quadrantFold_abs h.1
      refine Prod.ext (Complex.ext ?_ ?_) h.2
      · rcases abs_eq_abs.1 k1 with h | h
        · exact h
        · rw [h] at hre ⊢
          have : q.1.re = 0 := by nlinarith
          simp [this]
      · rwa [abs_of_pos hpi, abs_of_pos hqi] at k2
    have hiP : InjOn P (fold '' D) := P.injOn.mono (by
      rintro _ ⟨z, hz, rfl⟩; exact (hsmall _ (hDf z hz)).1.1.1)
    rcases lt_trichotomy p.1.re 0 with hpr | hpr | hpr <;>
      rcases lt_trichotomy q.1.re 0 with hqr | hqr | hqr
    · rw [hfQ p hp hpi.le hpr.le, hfQ q hq hqi.le hqr.le] at he
      exact hsgn _ (mirrorRe.injective he) (Q.injOn.mono (by
        rintro _ ⟨z, hz, rfl⟩; exact (hsmall _ (hDf z hz)).1.1.2)) (by nlinarith)
    · refine absurd ?_ (hoffQ p hp hpi hpr).2.1
      rw [he, (hon q hq hqi hqr).1]; simp [hqi.le]
    · have := (hoffQ p hp hpi hpr).2.2
      rw [he, hfP q hq hqi.le hqr.le, P.left_inv (hsmall _ (hDf q hq)).1.1.1] at this
      linarith [hfoldpos q hqr.ne' hqi.ne']
    · refine absurd ?_ (hoffQ q hq hqi hqr).2.1
      rw [← he, (hon p hp hpi hpr).1]; simp [hpi.le]
    · have h := (hon p hp hpi hpr).1
      rw [he, (hon q hq hqi hqr).1, Prod.mk.injEq, Complex.ofReal_inj] at h
      exact Prod.ext (Complex.ext (by rw [hpr, hqr]) h.1.symm) h.2.symm
    · refine absurd ?_ (hoffP q hq hqi hqr).2
      rw [← he, (hon p hp hpi hpr).1]; simp [hpi.le]
    · have := (hoffQ q hq hqi hqr).2.2
      rw [← he, hfP p hp hpi.le hpr.le, P.left_inv (hsmall _ (hDf p hp)).1.1.1] at this
      linarith [hfoldpos p hpr.ne' hpi.ne']
    · refine absurd ?_ (hoffP p hp hpi hpr).2
      rw [he, (hon q hq hqi hqr).1]; simp [hqi.le]
    · rw [hfP p hp hpi.le hpr.le, hfP q hq hqi.le hqr.le] at he
      exact hsgn _ he hiP (by nlinarith)
  have hopen : IsOpenMap (D.domRestrict f) := fun U hU => by
    have himg : D.domRestrict f '' U = f '' (Subtype.val '' U) := by rw [image_image]; rfl
    rw [himg]
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hDo.isOpenMap_subtype_val U hU)
      (hcont.mono ?_) (hinj.mono ?_) <;> exact Subtype.coe_image_subset D U
  let Ψ := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f D)
    hcont hopen hDo
  have hfs : ∀ q ∈ D, f q ∈ G.source := fun q hq => by
    rcases le_total q.1.im 0 with h | h
    · rw [hfA q hq h]; exact (hsmall q (hDρ hq)).2.2.2.1
    · rcases le_total 0 q.1.re with h' | h'
      · rw [hfP q hq h h']; exact hPt (P.map_source (hsmall _ (hDf q hq)).1.1.1)
      · rw [hfQ q hq h h']
        exact (hs₂ _).1 (hQt (Q.map_source (hsmall _ (hDf q hq)).1.1.2))
  refine ⟨Ψ, hD0, ?_, fun q (hq : q ∈ D) => ⟨hfA q hq, hpos q hq, ?_⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hfs q hq
  show ((G (f q)).1.im = 0 ∧ 0 ≤ (G (f q)).1.re) ↔ _
  rcases le_or_gt q.1.im 0 with h | h
  · rw [hfA q hq h]
    constructor
    · intro hH
      have hz := (hsmall q (hDρ hq)).2.2.2.2 h hH.1 hH.2
      simp [hz]
    · intro hH
      have hz : q.1 = 0 := Complex.ext hH.1 (le_antisymm h hH.2)
      have hs := hfs q hq
      rw [hfA q hq h, ← Prod.mk.eta (p := q), hz] at hs
      rw [← Prod.mk.eta (p := q), hz, hG _ hs]
      simp
  · rcases lt_trichotomy q.1.re 0 with hr | hr | hr
    · exact iff_of_false (hoffQ q hq h hr).2.1 fun hc => hr.ne hc.1
    · rw [(hon q hq h hr).1]
      simp [hr, h.le]
    · exact iff_of_false (hoffP q hq h hr).2 fun hc => hr.ne' hc.1

end SkeinStructure
