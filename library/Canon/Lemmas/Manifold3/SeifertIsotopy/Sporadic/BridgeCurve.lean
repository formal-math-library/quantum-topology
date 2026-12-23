/-
Curves of the band along a returning arc, in coordinates of the arc.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BackwardsBand

/-!
# Bridge curves

A bridge curve follows an edge of the band, crosses along a returning arc in coordinates of the arc
and follows the edge again. Turning the strip over or changing the sign of the height gives bridge
curves again, so the steep curve at a low arc gives one which is steep at its finish and those at
high arcs.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsBridgeCurve`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSideArc.exists_bridgeCurve`
* `Manifold3.SeifertIsotopy.Thin.IsSideArc.exists_bridgeCurve_finish`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- A curve `C (y, τ)` in coordinates `C` along the arc `w` of the level `t` which runs on the edge
`x = e` outside `(p, q)` and crosses inside, `y` rising from `-1` to `1`. -/
structure IsBridgeCurve (g : ℝ × ℝ → ℝ) (t e lam μ : ℝ) (w : ℝ → ℝ × ℝ) (C : ℝ × ℝ → ℝ × ℝ)
    (δ : ℝ) (y τ : ℝ → ℝ) (p q η : ℝ) : Prop where
  chart : IsArcChart g t C δ
  arc : ∀ r, C (r, 0) = w r
  y_smooth : ContDiff ℝ ∞ y
  τ_smooth : ContDiff ℝ ∞ τ
  lt : p < q
  pos : 0 < η
  y_left : ∀ u ≤ p, y u = -1
  y_right : ∀ u, q ≤ u → y u = 1
  y_mono : StrictMonoOn y (Icc p q)
  y_deriv : ∀ u ∈ Ioo p q, 0 < deriv y u
  bound : ∀ u ∈ Ioo (p - η) (q + η), |τ u| ≤ δ
  edge : ∀ u ∈ Ioo (p - η) (q + η), u ∉ Ioo p q → C (y u, τ u) = (e, lam * u + μ)
  ends : deriv τ p ≠ 0 ∧ deriv τ q ≠ 0

variable {g : ℝ × ℝ → ℝ} {t e lam μ δ p q η : ℝ} {w : ℝ → ℝ × ℝ} {C : ℝ × ℝ → ℝ × ℝ}
  {y τ : ℝ → ℝ}

namespace IsBridgeCurve

variable (h : IsBridgeCurve g t e lam μ w C δ y τ p q η)
include h

/-- The curve is smooth. -/
theorem smooth : ContDiff ℝ ∞ fun u => C (y u, τ u) :=
  h.chart.smooth.comp (h.y_smooth.prodMk h.τ_smooth)

/-- The coordinate along the arc stays between `-1` and `1`. -/
theorem y_mem (u : ℝ) : y u ∈ Icc (-1 : ℝ) 1 := by
  rcases le_or_gt u p with h1 | h1
  · rw [h.y_left u h1]; norm_num
  rcases le_or_gt q u with h2 | h2
  · rw [h.y_right u h2]; norm_num
  · exact ⟨(h.y_left p le_rfl).ge.trans
      (h.y_mono (left_mem_Icc.2 h.lt.le) ⟨h1.le, h2.le⟩ h1).le,
      (h.y_mono ⟨h1.le, h2.le⟩ (right_mem_Icc.2 h.lt.le) h2).le.trans (h.y_right q le_rfl).le⟩

/-- Between the ends the curve is inside the band. -/
theorem inside {u : ℝ} (hu : u ∈ Ioo p q) : |(C (y u, τ u)).1| < 1 :=
  h.chart.inside _ ⟨(h.y_left p le_rfl).ge.trans_lt
    (h.y_mono (left_mem_Icc.2 h.lt.le) (Ioo_subset_Icc_self hu) hu.1),
    (h.y_mono (Ioo_subset_Icc_self hu) (right_mem_Icc.2 h.lt.le) hu.2).trans_le
      (h.y_right q le_rfl).le⟩ _

/-- Between the ends the curve is embedded in the band. -/
theorem injective {u r : ℝ} (hu : u ∈ Ioo p q) (hr : r ∈ Ioo p q) {k : ℤ}
    (he : C (y u, τ u) = C (y r, τ r) + (0, (k : ℝ))) : u = r := by
  have hsub : Ioo p q ⊆ Ioo (p - η) (q + η) :=
    Ioo_subset_Ioo (by linarith [h.pos]) (by linarith [h.pos])
  exact h.y_mono.injOn (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hr)
    (h.chart.injOn _ (h.y_mem u) _ (h.y_mem r) _ _ (h.bound u (hsub hu)) (h.bound r (hsub hr)) k he).1

/-- The curve is immersed. -/
theorem velocity (hlam : lam ≠ 0) {u : ℝ} (hu : u ∈ Ioo (p - η) (q + η)) :
    deriv (fun r => C (y r, τ r)) u ≠ 0 := by
  intro h0
  by_cases hI : u ∈ Icc p q
  · have hd := (h.chart.smooth.differentiable (by simp) (y u, τ u)).hasFDerivAt.comp_hasDerivAt u
      ((h.y_smooth.differentiable (by simp) u).hasDerivAt.prodMk
        (h.τ_smooth.differentiable (by simp) u).hasDerivAt)
    rw [show deriv (fun r => C (y r, τ r)) u = _ from hd.deriv] at h0
    have h1 := h.chart.immersed _ (h.y_mem u) _ (h.bound u hu) (h0.trans (map_zero _).symm)
    simp only [Prod.mk_eq_zero] at h1
    rcases hI.1.eq_or_lt with he | hp
    · exact h.ends.1 (he ▸ h1.2)
    rcases hI.2.eq_or_lt with he | hq
    · exact h.ends.2 (he ▸ h1.2)
    · exact (h.y_deriv u ⟨hp, hq⟩).ne' h1.1
  · have hev : (fun r => C (y r, τ r)) =ᶠ[𝓝 u] fun r => (e, lam * r + μ) :=
      eventually_of_mem (inter_mem (isOpen_Ioo.mem_nhds hu) (isClosed_Icc.isOpen_compl.mem_nhds hI))
        fun r hr => h.edge r hr.1 fun h' => hr.2 (Ioo_subset_Icc_self h')
    have hd : HasDerivAt (fun r : ℝ => ((e, lam * r + μ) : ℝ × ℝ)) (0, lam) u :=
      ((hasDerivAt_const u e).prodMk (((hasDerivAt_id u).const_mul lam).add_const μ)).congr_deriv
        (by simp)
    rw [hev.deriv_eq, hd.deriv] at h0
    exact hlam (Prod.ext_iff.1 h0).2

/-- Its height is that of the coordinate. -/
theorem height {u : ℝ} (hu : u ∈ Ioo (p - η) (q + η)) : g (C (y u, τ u)) = t + τ u :=
  h.chart.height _ (h.y_mem u) _ (h.bound u hu)

/-- A bridge curve turned over. -/
theorem flip : IsBridgeCurve (g ∘ stripFlip) t e lam (-μ) (fun r => stripFlip (w (-r)))
    (fun z => stripFlip (C (-z.1, z.2))) δ (fun u => -y (-u)) (fun u => τ (-u)) (-q) (-p) η where
  chart := h.chart.flip
  arc r := congrArg stripFlip (h.arc (-r))
  y_smooth := (h.y_smooth.comp contDiff_neg).neg
  τ_smooth := h.τ_smooth.comp contDiff_neg
  lt := neg_lt_neg h.lt
  pos := h.pos
  y_left u hu := by simp [h.y_right (-u) (by linarith)]
  y_right u hu := by simp [h.y_left (-u) (by linarith)]
  y_mono u hu v hv huv := neg_lt_neg (h.y_mono ⟨by linarith [hv.2], by linarith [hv.1]⟩
    ⟨by linarith [hu.2], by linarith [hu.1]⟩ (neg_lt_neg huv))
  y_deriv u hu := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact h.y_deriv (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  bound u hu := h.bound (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  edge u hu hu' := by
    show stripFlip (C (-(-y (-u)), τ (-u))) = _
    rw [neg_neg, h.edge (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      fun h' => hu' ⟨by linarith [h'.2], by linarith [h'.1]⟩]
    simp only [stripFlip, Prod.mk.injEq, true_and]
    ring
  ends := by
    simp only [deriv_comp_neg, neg_neg, ne_eq, neg_eq_zero]
    exact ⟨h.ends.2, h.ends.1⟩

/-- A bridge curve for the opposite height. -/
theorem neg : IsBridgeCurve (fun z => -g z) (-t) e lam μ w (fun z => C (z.1, -z.2)) δ y
    (fun u => -τ u) p q η where
  chart := h.chart.neg
  arc r := by simpa using h.arc r
  y_smooth := h.y_smooth
  τ_smooth := h.τ_smooth.neg
  lt := h.lt
  pos := h.pos
  y_left := h.y_left
  y_right := h.y_right
  y_mono := h.y_mono
  y_deriv := h.y_deriv
  bound u hu := by simpa using h.bound u hu
  edge u hu hu' := by simpa using h.edge u hu hu'
  ends := by
    simp only [deriv.fun_neg, ne_eq, neg_eq_zero]
    exact h.ends

end IsBridgeCurve

variable {A B ρ ζ : ℝ}

/-- **The steep bridge curve of a low arc in given coordinates** along it. -/
theorem IsSideArc.exists_bridgeCurve_of_chart {C : ℝ × ℝ → ℝ × ℝ} {δ : ℝ}
    (hC : IsArcChart g t C δ) (hC0 : ∀ r, C (r, 0) = w r)
    (hg : IsRegularLevel g t) (hlam : 0 < lam)
    (hlow : IsSideArc g t e (lam * A + μ) (lam * B + μ) w) (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∃ (y τ : ℝ → ℝ) (p q η m a₁ : ℝ),
      IsBridgeCurve g t e lam μ w C δ y τ p q η ∧ A - ρ < p ∧ p < A ∧ B < q ∧ q < B + ρ ∧ η ≤ ρ ∧
      m ∈ Ioo p q ∧ a₁ ∈ Ioo m q ∧ (∀ u ∈ Icc p q, 0 < τ u ∧ τ u ≤ ρ) ∧
      (∀ u ∈ Ico p m, deriv τ u < 0) ∧ (∀ u ∈ Ioc m q, 0 < deriv τ u) ∧
      τ a₁ = τ p ∧ ∀ u ∈ Icc p a₁, y u ≤ -1 + ζ := by
  obtain ⟨hAB, hdA, hdB⟩ := hlow.edge_slopes hg hlam rfl rfl
  obtain ⟨c, p, q, η, m, hp, hpA, hBq, hq, hη, hm, hc, hfix, -, -, -, hrange, hdown, hup,
    y, τ, a₁, hy, hτ, ha₁, hcC, hymono, hyp, hyq, hyd, hτδ, hτb, hτa₁, hyζ⟩ :=
    exists_steepReturnCurve hζ hg.smooth hC hlam.ne' hAB hρ (by rw [hC0, hlow.left])
      (by rw [hC0, hlow.right]) hdA hdB
  have hpq : p < q := hm.1.trans hm.2
  have hd : ∀ u ∈ Icc p q, deriv (fun r => g (c r)) u = deriv τ u := fun u hu =>
    (uniqueDiffOn_Icc hpq u hu).eq_deriv _
      (((hg.smooth.comp hc).differentiable (by simp) u).hasDerivAt.hasDerivWithinAt (s := Icc p q))
      (((hτ.differentiable (by simp) u).hasDerivAt.const_add t).hasDerivWithinAt.congr
        (fun r hr => (hτb r hr).2.2) (hτb u hu).2.2)
  have hdown' : ∀ u ∈ Ico p m, deriv τ u < 0 := fun u hu =>
    hd u ⟨hu.1, hu.2.le.trans hm.2.le⟩ ▸ hdown u hu
  have hup' : ∀ u ∈ Ioc m q, 0 < deriv τ u := fun u hu =>
    hd u ⟨hm.1.le.trans hu.1.le, hu.2⟩ ▸ hup u hu
  have hsub : Ioo (p - min η ρ) (q + min η ρ) ⊆ Ioo (p - η) (q + η) :=
    Ioo_subset_Ioo (by linarith [min_le_left η ρ]) (by linarith [min_le_left η ρ])
  refine ⟨y, τ, p, q, min η ρ, m, a₁, ⟨hC, hC0, hy, hτ, hpq, lt_min hη hρ, hyp, hyq, hymono,
    hyd, fun u hu => hτδ u (hsub hu), fun u hu hu' => ?_, (hdown' p ⟨le_rfl, hm.1⟩).ne,
    (hup' q ⟨hm.2, le_rfl⟩).ne'⟩, hp, hpA, hBq, hq, min_le_right _ _, hm, ha₁, fun u hu => ?_,
    hdown', hup', hτa₁, hyζ⟩
  · rw [← hcC]
    exact hfix u (hsub hu) hu'
  · have h5 := (hrange u hu).2
    rw [(hτb u hu).2.2] at h5
    exact ⟨(hτb u hu).1, by linarith⟩

/-- **The steep bridge curve of a low arc.** Its height above the level falls from the departure
`p` to `m` and rises; until it is back, at `a₁`, the coordinate along the arc is within `ζ` of its
start. -/
theorem IsSideArc.exists_bridgeCurve (hg : IsRegularLevel g t) (hlam : 0 < lam)
    (hlow : IsSideArc g t e (lam * A + μ) (lam * B + μ) w) (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∃ (C : ℝ × ℝ → ℝ × ℝ) (δ : ℝ) (y τ : ℝ → ℝ) (p q η m a₁ : ℝ),
      IsBridgeCurve g t e lam μ w C δ y τ p q η ∧ A - ρ < p ∧ p < A ∧ B < q ∧ q < B + ρ ∧ η ≤ ρ ∧
      m ∈ Ioo p q ∧ a₁ ∈ Ioo m q ∧ (∀ u ∈ Icc p q, 0 < τ u ∧ τ u ≤ ρ) ∧
      (∀ u ∈ Ico p m, deriv τ u < 0) ∧ (∀ u ∈ Ioc m q, 0 < deriv τ u) ∧
      τ a₁ = τ p ∧ ∀ u ∈ Icc p a₁, y u ≤ -1 + ζ := by
  obtain ⟨C, δ, hC, hC0⟩ := exists_isArcChart hg hlow.arc
  exact ⟨C, δ, hlow.exists_bridgeCurve_of_chart hC hC0 hg hlam hρ hζ⟩

/-- **The bridge curve steep at its finish.** From the time `b₁` at which its height is that of
its return to the edge on, the coordinate along the arc is within `ζ` of its end. -/
theorem IsSideArc.exists_bridgeCurve_finish (hg : IsRegularLevel g t) (hlam : 0 < lam)
    (hlow : IsSideArc g t e (lam * A + μ) (lam * B + μ) w) (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∃ (C : ℝ × ℝ → ℝ × ℝ) (δ : ℝ) (y τ : ℝ → ℝ) (p q η m b₁ : ℝ),
      IsBridgeCurve g t e lam μ w C δ y τ p q η ∧ A - ρ < p ∧ p < A ∧ B < q ∧ q < B + ρ ∧ η ≤ ρ ∧
      m ∈ Ioo p q ∧ b₁ ∈ Ioo p m ∧ (∀ u ∈ Icc p q, 0 < τ u ∧ τ u ≤ ρ) ∧
      (∀ u ∈ Ico p m, deriv τ u < 0) ∧ (∀ u ∈ Ioc m q, 0 < deriv τ u) ∧
      τ b₁ = τ q ∧ ∀ u ∈ Icc b₁ q, 1 - ζ ≤ y u := by
  have hlow' : IsSideArc (g ∘ stripFlip) t e (lam * -B + -μ) (lam * -A + -μ)
      fun r => stripFlip (w (-r)) := by
    rw [show lam * -B + -μ = -(lam * B + μ) by ring, show lam * -A + -μ = -(lam * A + μ) by ring]
    exact hlow.flip
  obtain ⟨C, δ, y, τ, p, q, η, m, a₁, hcur, hp, hpA, hBq, hq, hη, hm, ha₁, hτb, hdown, hup, hτa,
    hyζ⟩ := hlow'.exists_bridgeCurve hg.flip hlam hρ hζ
  have hcur' := hcur.flip
  simp only [comp_def, stripFlip_stripFlip, neg_neg] at hcur'
  refine ⟨_, δ, _, _, -q, -p, η, -m, -a₁, hcur', by linarith, by linarith, by linarith,
    by linarith, hη, ⟨by linarith [hm.2], by linarith [hm.1]⟩,
    ⟨by linarith [ha₁.2], by linarith [ha₁.1]⟩,
    fun u hu => hτb (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩, fun u hu => ?_, fun u hu => ?_,
    by simp [hτa], fun u hu => ?_⟩
  · rw [deriv_comp_neg]
    exact neg_neg_of_pos (hup (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  · rw [deriv_comp_neg]
    exact neg_pos.2 (hdown (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  · linarith [hyζ (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]

end Manifold3.SeifertIsotopy.Thin
