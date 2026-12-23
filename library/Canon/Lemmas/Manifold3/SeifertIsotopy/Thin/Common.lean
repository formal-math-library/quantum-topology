/-
A low and a high segment with a common end at one level improve a knot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Chain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sheet.Replace
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Bypass

/-!
# Low and high segments with a common end

At one level let a low arc and a high arc of the band cut off stretches of the knot with a common
end. The two stretches go onto paths along the arcs. If they have one end in common, the new
stretch is pushed along a flow to one which falls all the way, so that a minimum and a maximum
disappear; if both, the knot goes into the level.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_pairWidth_lt_or_level`
* `Manifold3.SeifertIsotopy.Thin.isImprovable_of_common_end`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- Arcs of one regular level which meet have the same ends. -/
theorem IsBandArc.start_of_eq {g : ℝ × ℝ → ℝ} {t : ℝ} {w w' : ℝ → ℝ × ℝ}
    (hg : IsRegularLevel g t) (hw : IsBandArc g t w) (hw' : IsBandArc g t w') {y y' : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1) (he : w y = w' y') :
    w (-1) = w' (-1) ∨ w (-1) = w' 1 := by
  have hsub : w '' Icc (-1) 1 ⊆ w' '' Icc (-1) 1 := hw'.subset_image hg
    (isPreconnected_Icc.image _ hw.smooth.continuous.continuousOn) (by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨hw.abs_fst_le hr, hw.level r hr⟩)
    ⟨_, mem_image_of_mem w hy, he ▸ mem_image_of_mem w' hy'⟩
  exact hw'.eq_or_eq_of_edge (hsub (mem_image_of_mem w (by simp))) hw.start

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {t e e' μ μ' A B C : ℝ} {w w' : ℝ → ℝ × ℝ}

/-- Two arcs at one level whose segments follow one another along the knot do not meet, not even
at their common ends. -/
theorem IsBandArc.ne_of_adjacent (Bd : IsBandMap γ α a) (hreg : IsRegularLevel (h ∘ a) t)
    (hw : IsBandArc (h ∘ a) t w) (hw' : IsBandArc (h ∘ a) t w')
    (hμ : ∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) (hμ' : ∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u)
    (hwA : w (-1) = (e, (α : ℝ)⁻¹ * A + μ)) (hwB : w 1 = (e, (α : ℝ)⁻¹ * B + μ))
    (hwB' : w' (-1) = (e', (α : ℝ)⁻¹ * B + μ')) (hwC : w' 1 = (e', (α : ℝ)⁻¹ * C + μ'))
    (hAB : A < B) (hBC : B < C) (hB : B < A + 1) (hC : C < B + 1) {y y' : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1) (k : ℤ) :
    w y ≠ w' y' + (0, (k : ℝ)) := by
  intro he
  have hw'' := hw'.add_int hreg.period k
  have h1 := hw.start_of_eq hreg hw'' hy hy' he
  have h2 := hw.reverse.start_of_eq hreg hw'' (y := -y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    hy' (by simpa using he)
  simp only [neg_neg, hwA, hwB, hwB', hwC] at h1 h2
  have hpt : ∀ {e e' μ μ' x x' : ℝ}, (∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) →
      (∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u) →
      ((e, (α : ℝ)⁻¹ * x + μ) : ℝ × ℝ) = (e', (α : ℝ)⁻¹ * x' + μ') + (0, (k : ℝ)) →
      x - x' < 1 → x' - x < 1 → x = x' := by
    intro e e' μ μ' x x' hμ hμ' hp h3 h4
    have h5 := congrArg a hp
    rw [show a ((e', (α : ℝ)⁻¹ * x' + μ') + (0, (k : ℝ))) = a (e', (α : ℝ)⁻¹ * x' + μ') by
      simpa using Bd.period.zsmul k (e', (α : ℝ)⁻¹ * x' + μ'), hμ, hμ'] at h5
    obtain ⟨n, hn⟩ := Bd.knot_injective _ _ h5
    exact eq_of_eq_add_int hn h4 h3
  have e1 := h1.resolve_left fun hp => hAB.ne (hpt hμ hμ' hp (by linarith) (by linarith))
  have e2 := h2.resolve_right fun hp => hBC.ne (hpt hμ hμ' hp (by linarith) (by linarith))
  simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at e1 e2
  have hα : (0 : ℝ) < (α : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by have := Bd.two_le; omega))
  have : (α : ℝ)⁻¹ * A = (α : ℝ)⁻¹ * C := by linarith [e1.2, e2.2]
  linarith [mul_left_cancel₀ hα.ne' this]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The height along the knot at the ends of a segment below the level. -/
theorem IsSideArc.knot_slopes (hreg : IsRegularLevel (h ∘ a) t) (hα : 0 < α)
    (hμ : ∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u)
    (hw : IsSideArc (h ∘ a) t e ((α : ℝ)⁻¹ * A + μ) ((α : ℝ)⁻¹ * B + μ) w) :
    A < B ∧ h (γ A) = t ∧ h (γ B) = t ∧ (∀ u ∈ Ioo A B, h (γ u) < t) ∧
      deriv (h ∘ γ) A < 0 ∧ 0 < deriv (h ∘ γ) B := by
  set lam := (α : ℝ)⁻¹
  have hlam : 0 < lam := inv_pos.2 (Nat.cast_pos.2 hα)
  obtain ⟨hA, hB, hdA, hdB⟩ := hw.deriv_ends hreg
  have hd : ∀ u,
      deriv (h ∘ γ) u = deriv (fun θ => (h ∘ a) (e, θ)) (lam * u + μ) * lam := fun u => by
    rw [show h ∘ γ = fun r => (h ∘ a) (e, lam * r + μ) from funext fun r => congrArg h (hμ r).symm,
      (hasDerivAt_edge hreg.smooth e (lam * u + μ)).deriv]
    exact ((hasDerivAt_edge hreg.smooth e (lam * u + μ)).comp u
      ((((hasDerivAt_id u).const_mul lam).add_const μ).congr_deriv (mul_one lam))).deriv
  have hAB : A < B := lt_of_not_ge fun hle => by
    linarith [hw.lt, mul_le_mul_of_nonneg_left hle hlam.le]
  refine ⟨hAB, by rw [← hμ A]; exact hA, by rw [← hμ B]; exact hB, fun u hu => ?_,
    hd A ▸ mul_neg_of_neg_of_pos hdA hlam, hd B ▸ mul_pos hdB hlam⟩
  rw [← hμ u]
  exact hw.below _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]

/-- **A low segment followed at one level by a high one** makes the knot thinner, or puts it into
the level if they go round it. -/
theorem exists_pairWidth_lt_or_level (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Bd : IsBandMap γ α a) (hfin : HasFiniteExtrema (h ∘ γ))
    (hknot : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0)
    (hband : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → h (a z) = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0)
    (hreg : IsRegularLevel (h ∘ a) t) (hμ : ∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u)
    (hμ' : ∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u)
    (hlow : IsSideArc (h ∘ a) t e ((α : ℝ)⁻¹ * A + μ) ((α : ℝ)⁻¹ * B + μ) w)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t) e' ((α : ℝ)⁻¹ * B + μ') ((α : ℝ)⁻¹ * C + μ') w')
    (hB : B < A + 1) (hC : C < B + 1) :
    ∃ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ T.toHomeomorph 1 ∧
      ((HasFiniteExtrema (h ∘ T ∘ γ) ∧ pairWidth (h ∘ T ∘ γ) < pairWidth (h ∘ γ) ∧
          ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (T (γ s)) ≠ 0) ∨ ∀ u, h (T (γ u)) = t) := by
  have hα : 0 < α := by have := Bd.two_le; omega
  obtain ⟨hAB, hfA, -, hbelow, hdA, hdB⟩ := hlow.knot_slopes hreg hα hμ
  obtain ⟨hBC, -, hfC, habove, -, hdC⟩ := IsSideArc.knot_slopes (h := fun x => -h x)
    (a := a) (γ := γ) hreg.neg hα hμ' hhigh
  have hperf : Periodic (h ∘ γ) 1 := Bd.knot_period.comp h
  have hdC' : deriv (h ∘ γ) C < 0 := by
    rw [show (fun x => -h x) ∘ γ = fun r => -(h ∘ γ) r from rfl, deriv.fun_neg] at hdC
    linarith
  have hfC' : h (γ C) = t := neg_injective hfC
  have hCA : C ≤ A + 1 := not_lt.1 fun hlt => by
    obtain ⟨v, hv1, hv2⟩ := exists_between (show max B (A + 1) < min C (B + 1) from
      max_lt (lt_min hBC (by linarith)) (lt_min hlt (by linarith)))
    rw [max_lt_iff] at hv1
    rw [lt_min_iff] at hv2
    have h1 := habove v ⟨hv1.1, hv2.1⟩
    have h2 := hbelow (v - 1) ⟨by linarith [hv1.2], by linarith [hv2.2]⟩
    rw [Bd.knot_period.sub_eq] at h2
    linarith
  have hw'' : IsBandArc (h ∘ a) t w' :=
    hhigh.arc.congr fun y hy => neg_injective (hhigh.arc.level y hy)
  have hne := fun {y y' : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1) (k : ℤ) =>
    hlow.arc.ne_of_adjacent Bd hreg hw'' hμ hμ' hlow.left hlow.right hhigh.left hhigh.right hAB hBC
      hB hC hy hy' k
  set P : Bool → ℝ := fun b => if b then B else A
  set Q : Bool → ℝ := fun b => if b then C else B
  set W : Bool → ℝ → ℝ × ℝ := fun b => if b then w' else w
  have Ch : IsArcChain h γ α a t A P Q (fun b => if b then e' else e)
      (fun b => if b then μ' else μ) W := by
    refine ⟨fun b u => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b b' hbb => ?_, fun b b' hbb y hy y' hy' k he => ?_, fun b b' hk n he => ?_, fun b => ?_,
      fun b y hy => ?_⟩
    · cases b
      exacts [hμ u, hμ' u]
    · cases b
      exacts [hlow.arc, hw'']
    · cases b
      exacts [hlow.left, hhigh.left]
    · cases b
      exacts [hlow.right, hhigh.right]
    · cases b
      exacts [hAB, hBC]
    · cases b <;> simp only [P, Q] <;> constructor <;> simp <;> linarith
    · cases b <;> cases b' <;> simp [P, Q] at hbb ⊢
    · cases b <;> cases b' <;> simp only [ne_eq, not_true_eq_false] at hbb
      · exact hne (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hy') k he
      · exact hne (Ioo_subset_Icc_self hy') (Ioo_subset_Icc_self hy) (-k)
          (show w y' = w' y + _ by
            rw [show w' y = w y' + (0, (k : ℝ)) from he]
            simp [add_assoc, Prod.mk_zero_zero])
    · obtain ⟨k, hk⟩ := hk
      cases b <;> cases b'
      · have := eq_of_eq_add_int (show B = A + k from hk) (by linarith) (by linarith)
        linarith
      · exact hne (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num)) (-n)
          (show w 1 = w' (-1) + _ by
            rw [show w' (-1) = w 1 + (0, (n : ℝ)) from he]
            simp [add_assoc, Prod.mk_zero_zero])
      · exact hne (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) n he
      · have := eq_of_eq_add_int (show C = B + k from hk) (by linarith) (by linarith)
        linarith
    · cases b
      exacts [⟨hdA.ne, hdB.ne'⟩, ⟨hdB.ne', hdC'.ne⟩]
    · cases b
      exacts [hband _ (hlow.arc.abs_fst_le hy) (hlow.arc.level y hy),
        hband _ (hw''.abs_fst_le hy) (hw''.level y hy)]
  rcases hCA.eq_or_lt with rfl | hCA
  · -- the segments go round the knot
    obtain ⟨ρ, hρ, hT⟩ := Ch.exists_isotopic_into_level o hh Bd fun u => by
      set k : ℤ := -⌊u - A⌋
      have h1 : u + k = inWindow A u := by simp [k, inWindow, sub_eq_add_neg]
      have h2 := inWindow_mem A u
      rcases le_or_gt (inWindow A u) B with h3 | h3
      · exact ⟨false, k, h1 ▸ ⟨h2.1, h3⟩⟩
      · exact ⟨true, k, h1 ▸ ⟨h3.le, h2.2.le⟩⟩
    obtain ⟨T, hT, hTu⟩ := hT 0 (by simpa using hρ)
    exact ⟨T, hT, Or.inr fun u => (hTu u).trans (add_zero t)⟩
  obtain ⟨Θ, V, δ, SC⟩ := Ch.exists_isSheetChain Bd hh
  obtain ⟨η, σ, H⟩ := SC.exists_isSeparation
  set S : Bool → ℝ × ℝ → M := fun b => arcSheet a (α : ℝ)⁻¹ (W b)
  set σ' := min σ ((A + 1 - C) / 4)
  have hσ' : 0 < σ' := lt_min H.pos (by linarith)
  have hσ'σ : σ' ≤ σ := min_le_left _ _
  have hσ'4 : 4 * σ' ≤ A + 1 - C := by linarith [min_le_right σ ((A + 1 - C) / 4)]
  set R := γ '' Icc (C + σ') (A + 1 - σ')
  have hR : IsCompact R := isCompact_Icc.image Bd.knot_smooth.continuous
  have hfree : ∀ x, x = A ∨ x = B ∨ x = C → γ x ∉ R := by
    rintro x hx ⟨r, hr, he⟩
    obtain ⟨n, hn⟩ := Bd.knot_injective _ _ he
    have := eq_of_eq_add_int hn
      (by rcases hx with rfl | rfl | rfl <;> linarith [hr.1, hr.2])
      (by rcases hx with rfl | rfl | rfl <;> linarith [hr.1, hr.2])
    rcases hx with rfl | rfl | rfl <;> linarith [hr.1, hr.2]
  -- near the arcs orbits avoid the rest of the knot
  have hσ₂ : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 < s ∧ s ≤ σ') ∧
      ∀ b, ∀ p : (ℝ × ℝ) × ℝ, |p.1.1| ≤ 1 → |p.1.2| ≤ s → |p.2| ≤ s →
        flowSheet Θ (S b) p ∉ R := by
    refine Filter.Eventually.and (Ioc_mem_nhdsGT hσ') (eventually_all.2 fun b => ?_)
    refine eventually_box_subset (W := {p : (ℝ × ℝ) × ℝ | flowSheet Θ (S b) p ∉ R})
      (hR.isClosed.isOpen_compl.preimage
        (contMDiff_flowSheet SC.flow.smooth (SC.sheet b).smooth).continuous) fun y hy => ?_
    show Θ 0 (S b (y, 0)) ∉ R
    rw [SC.flow.map_zero]
    rcases hy.1.eq_or_lt with rfl | h1
    · rw [(SC.sheet b).left, add_zero]
      cases b <;> exact hfree _ (by simp [P])
    rcases hy.2.eq_or_lt with rfl | h2
    · rw [(SC.sheet b).right, add_zero]
      cases b <;> exact hfree _ (by simp [Q])
    · exact fun ⟨r, _, he⟩ => (SC.sheet b).off y ⟨h1, h2⟩ r he.symm
  obtain ⟨σ₂, ⟨hσ₂0, hσ₂σ'⟩, hσ₂R⟩ := hσ₂.exists
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 < ε ∧ ε ≤ σ₂) ∧
      ∀ b, ∀ p : (ℝ × ℝ) × ℝ, |p.1.1| ≤ 1 → |p.1.2| ≤ ε → |p.2| ≤ ε →
        |h (S b p.1) - t| < σ₂ / 2 := by
    refine Filter.Eventually.and (Ioc_mem_nhdsGT hσ₂0) (eventually_all.2 fun b => ?_)
    refine eventually_box_subset (W := {p : (ℝ × ℝ) × ℝ | |h (S b p.1) - t| < σ₂ / 2})
      (isOpen_lt (((hh.continuous.comp ((SC.sheet b).smooth.continuous.comp continuous_fst)).sub
        continuous_const).abs) continuous_const) fun y hy => ?_
    show |h (S b (y, 0)) - t| < σ₂ / 2
    rw [(SC.sheet b).level y hy]
    simpa using hσ₂0
  obtain ⟨ε, ⟨hε0, hεσ₂⟩, hεh⟩ := hε.exists
  choose c u₁ u₂ hc₀ using fun b => exists_sheetPath (Ch.lt b) H.width_mem (ε := ε) hε0
  have hc : ∀ b, IsSheetPath (P b) (Q b) η σ (c b) (u₁ b) (u₂ b) := fun b =>
    { hc₀ b with small := fun u hu => ((hc₀ b).small u hu).trans (by linarith) }
  obtain ⟨T₁, hT₁, PK⟩ := Ch.exists_isotopic_paths o hh Bd SC H hc
  set γ₁ := T₁ ∘ γ
  -- the falling profile
  set f₀ : ℝ → ℝ := fun u => h (γ u) - t
  have hf₀ : ContDiff ℝ ∞ f₀ := (hh.comp Bd.knot_smooth).contDiff.sub contDiff_const
  have hfd : ∀ u, deriv f₀ u = deriv (h ∘ γ) u := fun u => deriv_sub_const (f := h ∘ γ) t
  have hends : ∀ x, h (γ x) = t → deriv (h ∘ γ) x < 0 → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ u, |u - x| ≤ r → deriv f₀ u < 0 ∧ |f₀ u| < σ₂ / 2 := fun x hx hdx => by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      (((hf₀.continuous_deriv (by simp)).continuousAt.eventually
        (gt_mem_nhds (show deriv f₀ x < 0 by rwa [hfd]))).and
          (hf₀.continuous.abs.continuousAt.eventually
            (gt_mem_nhds (show |f₀ x| < σ₂ / 2 by simp [f₀, hx, hσ₂0]))))
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs u hu
    exact hball (by rw [Real.dist_eq]; linarith [hs.2])
  obtain ⟨σ₃, ⟨⟨hσ₃, hσ₃σ₂⟩, hnA⟩, hnC⟩ :=
    ((Filter.Eventually.and (Ioo_mem_nhdsGT hσ₂0) (hends A hfA hdA)).and
      (hends C hfC' hdC')).exists
  set v₁ := A - σ₃
  set v₂ := C + σ₃
  have hA' : ∀ u ∈ Icc v₁ A, deriv f₀ u < 0 ∧ |f₀ u| < σ₂ / 2 := fun u hu =>
    hnA u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hC' : ∀ u ∈ Icc C v₂, deriv f₀ u < 0 ∧ |f₀ u| < σ₂ / 2 := fun u hu =>
    hnC u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hantiA : StrictAntiOn f₀ (Icc v₁ A) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hf₀.continuous.continuousOn fun r hr => (hA' r (interior_subset hr)).1
  have hantiC : StrictAntiOn f₀ (Icc C v₂) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hf₀.continuous.continuousOn fun r hr => (hC' r (interior_subset hr)).1
  have hf₀A : f₀ A = 0 := by simp [f₀, hfA]
  have hf₀C : f₀ C = 0 := by simp [f₀, hfC']
  obtain ⟨T, hT, hTout, hTfall⟩ := exists_descent hf₀ (u₁ := v₁) (p := A - σ₃ / 2)
    (q := C + σ₃ / 2) (u₂ := v₂) (by linarith) (by linarith) (by linarith)
    (fun u hu => (hA' u ⟨hu.1, by linarith [hu.2]⟩).1)
    (fun u hu => (hC' u ⟨by linarith [hu.1], hu.2⟩).1)
    (hf₀A ▸ hantiA ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith)) (by linarith))
    (hf₀C ▸ hantiC (left_mem_Icc.2 (by linarith)) ⟨by linarith, by linarith⟩ (by linarith))
  have hTb : ∀ u ∈ Icc v₁ v₂, |T u| < σ₂ / 2 := fun u hu => by
    have hanti : AntitoneOn T (Icc v₁ v₂) := (strictAntiOn_of_deriv_neg (convex_Icc _ _)
      hT.continuous.continuousOn fun r hr => hTfall r (interior_subset hr)).antitoneOn
    have h1 := hanti (left_mem_Icc.2 (by linarith)) hu hu.1
    have h2 := hanti hu (right_mem_Icc.2 (by linarith)) hu.2
    rw [hTout _ (Or.inl le_rfl)] at h1
    rw [hTout _ (Or.inr le_rfl)] at h2
    have h3 := abs_lt.1 (hA' v₁ (left_mem_Icc.2 (by linarith))).2
    have h4 := abs_lt.1 (hC' v₂ (right_mem_Icc.2 (by linarith))).2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  set u₀ := A - σ'
  set O := Ioo u₀ (C + σ')
  -- beside the two stretches the new knot is a path
  have hgap : ∀ u : ℝ, u ∈ Ioo (C - 1) A ∨ u ∈ Ioo C (A + 1) →
      ∀ b, ∀ k : ℤ, u + k ∉ Icc (u₁ b) (u₂ b) := by
    intro u hu b k hm
    have h1 : u + k ∈ Ioo A C := by
      have := (hc b).left
      have := (hc b).right
      cases b <;> constructor <;> simp [P, Q] at * <;> linarith [hm.1, hm.2]
    rcases hu with hu | hu
    · have := eq_of_eq_add_int (k := k) (a := u) rfl (by linarith [h1.1, h1.2, hu.1, hu.2])
        (by linarith [h1.1, h1.2, hu.1, hu.2])
      linarith [h1.1, hu.2]
    · have := eq_of_eq_add_int (k := k) (a := u) rfl (by linarith [h1.1, h1.2, hu.1, hu.2])
        (by linarith [h1.1, h1.2, hu.1, hu.2])
      linarith [h1.2, hu.1]
  have hpath : ∀ u ∈ O, ∃ b, IsBeside P Q σ b u ∧ γ₁ =ᶠ[𝓝 u] (fun r => S b (c b r)) ∧
      (u ∈ Icc A C → |(c b u).2| ≤ ε) ∧ (u < A → |(c b u).2| ≤ A - u) ∧
      (C < u → |(c b u).2| ≤ u - C) := by
    intro u hu
    rcases lt_or_ge u A with h1 | h1
    · refine ⟨false, Or.inr (Or.inl ⟨⟨by simp only [P]; simp; linarith [hu.1], h1⟩,
        fun j k hk => ?_⟩), PK.eventuallyEq_of_off SC hc (hgap u (Or.inl ⟨by linarith [hu.1], h1⟩))
          (Or.inl (h1.trans (hc false).left)), fun h => absurd h.1 (not_le.2 h1), fun _ => ?_,
        fun h => absurd h (by linarith)⟩
      · have := eq_of_eq_add_int (show Q j = A + k from hk)
          (by cases j <;> simp [Q] <;> linarith) (by cases j <;> simp [Q] <;> linarith)
        cases j <;> simp [Q] at this <;> linarith
      · rw [(hc false).apply_of_le u (h1.trans (hc false).left).le]
        show |u - A| ≤ A - u
        rw [abs_of_neg (by linarith), neg_sub]
    rcases le_or_gt u B with h2 | h2
    · exact ⟨false, Or.inl ⟨h1, h2⟩, PK.eventuallyEq SC hc (i := false) ⟨h1, h2⟩,
        fun _ => (hc₀ false).small u ⟨h1, h2⟩, fun h => absurd h (not_lt.2 h1),
        fun h => absurd h (by linarith)⟩
    rcases le_or_gt u C with h3 | h3
    · exact ⟨true, Or.inl ⟨h2.le, h3⟩, PK.eventuallyEq SC hc (i := true) ⟨h2.le, h3⟩,
        fun _ => (hc₀ true).small u ⟨h2.le, h3⟩, fun h => absurd h (not_lt.2 h1),
        fun h => absurd h (not_lt.2 h3)⟩
    · refine ⟨true, Or.inr (Or.inr ⟨⟨h3, by simp only [Q]; simp; linarith [hu.2]⟩,
        fun j k hk => ?_⟩), PK.eventuallyEq_of_off SC hc (hgap u (Or.inr ⟨h3, by linarith [hu.2]⟩))
          (Or.inr ((hc true).right.trans h3)), fun h => absurd h.2 (not_le.2 h3),
        fun h => absurd h (by linarith), fun _ => ?_⟩
      · have := eq_of_eq_add_int (show C = P j + k from hk)
          (by cases j <;> simp [P] <;> linarith) (by cases j <;> simp [P] <;> linarith)
        cases j <;> simp [P] at this <;> linarith
      · rw [(hc true).apply_of_ge u ((hc true).right.trans h3).le]
        show |u - C| ≤ u - C
        rw [abs_of_pos (by linarith)]
  have houtO : ∀ u ∈ O, u ∉ Icc v₁ v₂ → γ₁ u = γ u ∧ T u = f₀ u := fun u hu hK => by
    rcases lt_or_ge u v₁ with h' | h'
    · exact ⟨PK.off u (hgap u (Or.inl ⟨by linarith [hu.1], by linarith⟩)), hTout u (Or.inl h'.le)⟩
    · have h'' : v₂ < u := not_le.1 fun hle => hK ⟨h', hle⟩
      exact ⟨PK.off u (hgap u (Or.inr ⟨by linarith, by linarith [hu.2]⟩)),
        hTout u (Or.inr h''.le)⟩
  set q : ℝ → ℝ := fun u => t + T u - h (γ₁ u)
  have hq0 : ∀ u ∈ O, u ∉ Icc v₁ v₂ → q u = 0 := fun u hu hK => by
    simp only [q, (houtO u hu hK).1, (houtO u hu hK).2, f₀]
    ring
  have hqb : ∀ u ∈ O, |q u| < σ₂ := fun u hu => by
    by_cases hK : u ∈ Icc v₁ v₂
    · suffices hh1 : |h (γ₁ u) - t| < σ₂ / 2 by
        have := abs_lt.1 hh1
        have := abs_lt.1 (hTb u hK)
        exact abs_lt.2 ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩
      rcases lt_or_ge u A with h1 | h1
      · rw [PK.off u (hgap u (Or.inl ⟨by linarith [hu.1], h1⟩))]
        exact (hA' u ⟨hK.1, h1.le⟩).2
      rcases le_or_gt u C with h2 | h2
      · obtain ⟨b, -, hb, hbε, -⟩ := hpath u hu
        rw [hb.self_of_nhds]
        exact hεh b (c b u, 0) ((hc b).abs_fst_le u) (hbε ⟨h1, h2⟩) (by simpa using hε0.le)
      · rw [PK.off u (hgap u (Or.inr ⟨h2, by linarith [hu.2]⟩))]
        exact (hC' u ⟨h2.le, hK.2⟩).2
    · rw [hq0 u hu hK, abs_zero]
      exact hσ₂0
  set N := {u | u ∈ O ∧ q u ≠ 0}
  have hNK : closure N ⊆ Icc v₁ v₂ := closure_minimal
    (fun u hu => by_contra fun hK => hu.2 (hq0 u hu.1 hK)) isClosed_Icc
  have hKO : Icc v₁ v₂ ⊆ O := Icc_subset_Ioo (by linarith) (by linarith)
  have hOw : O ⊆ Ioo u₀ (u₀ + 1) := Ioo_subset_Ioo le_rfl (by linarith)
  have hV : ∀ u ∈ O, γ₁ u ∈ V := fun u hu => by
    obtain ⟨b, hb, he, -⟩ := hpath u hu
    rw [he.self_of_nhds]
    exact H.mem b _ ((hc b).abs_fst_le u) (hb.path_spec hc).2
  obtain ⟨f, hf, hfO, hfout⟩ := exists_isotopic_shift o PK.smooth PK.period PK.injective PK.immersed
    SC.flow.smooth SC.flow.map_zero (σ := σ₂) (u₀ := u₀) (O := O) (N := N) isOpen_Ioo
    (isCompact_Icc.of_isClosed_subset isClosed_closure hNK) (hNK.trans hKO) hOw
    ((contDiff_const.add hT).sub (hh.comp PK.smooth).contDiff).contDiffOn hσ₂0 hqb
    (fun u hu hN => by_contra fun h0 => hN ⟨hu, h0⟩) (fun u hu => hu.2)
    (fun z hz z' hz' he => by
      obtain ⟨b, hb, hbe, -⟩ := hpath z.1 hz.1
      obtain ⟨b', hb', hbe', -⟩ := hpath z'.1 hz'.1
      simp only [sweepSheet] at he
      rw [hbe.self_of_nhds, hbe'.self_of_nhds] at he
      obtain ⟨h1, n, hn⟩ := H.eq_of_sweep_eq hc hb hb'
        ((abs_lt.2 hz.2).le.trans (by linarith)) ((abs_lt.2 hz'.2).le.trans (by linarith)) he
      exact Prod.ext (eq_of_eq_add_int hn (by linarith [(hOw hz.1).1, (hOw hz'.1).2])
        (by linarith [(hOw hz.1).2, (hOw hz'.1).1])) h1)
    (fun z hz => by
      obtain ⟨b, hb, hbe, -⟩ := hpath z.1 hz.1
      exact injective_mfderiv_sweep SC.flow.smooth SC.flow.map_zero SC.flow.map_add PK.smooth
        (PK.linearIndependent_sweep SC hc hh H (k := 0) (by simpa using hb) (by simpa using hbe))
        z.2)
    (fun s hs u hu r hr hrO he => by
      obtain ⟨b, -, hbe, hbε, hbA, hbC⟩ := hpath u hu.1
      have hK := hNK (subset_closure hu)
      have hτ : |(c b u).2| ≤ σ₂ := by
        rcases lt_or_ge u A with h1 | h1
        · linarith [hbA h1, hK.1]
        rcases le_or_gt u C with h2 | h2
        · linarith [hbε ⟨h1, h2⟩]
        · linarith [hbC h2, hK.2]
      refine hσ₂R b (c b u, s * q u) ((hc b).abs_fst_le u) hτ ?_ ?_
      · rw [abs_mul, abs_of_pos hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hqb u hu.1).le
      show Θ (s * q u) (S b (c b u)) ∈ R
      rw [show S b (c b u) = γ₁ u from hbe.self_of_nhds.symm,
        show s * q u = s * (t + T u - (h ∘ γ₁) u) from rfl, he]
      rcases lt_or_ge u₀ r with h1 | h1
      · have hCr : C + σ' ≤ r := not_lt.1 fun h' => hrO ⟨h1, h'⟩
        rw [PK.off r (hgap r (Or.inr ⟨by linarith, by linarith [hr.2]⟩))]
        exact ⟨r, ⟨hCr, by linarith [hr.2]⟩, rfl⟩
      · obtain rfl : r = u₀ := h1.antisymm hr.1
        rw [PK.off u₀ (hgap u₀ (Or.inl ⟨by linarith, by linarith⟩))]
        exact ⟨u₀ + 1, ⟨by linarith, by linarith⟩, Bd.knot_period u₀⟩)
  have hqδ : ∀ u ∈ O, |t + T u - (h ∘ γ₁) u| ≤ δ := fun u hu =>
    (hqb u hu).le.trans (by linarith [H.le])
  have hnew : ∀ u ∈ O, h (f (γ₁ u)) = t + T u := fun u hu => by
    rw [hfO u hu, SC.flow.height _ (hV u hu) _ (hqδ u hu), comp_apply]
    ring
  have hBf := Bd.comp_diffeomorph (T₁.trans f)
  have hsame : ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ O → f (γ₁ u) = γ u := fun u hu huO => by
    rw [hfout u hu huO]
    refine PK.off u (hgap u ?_)
    rcases lt_or_ge u₀ u with h1 | h1
    · exact Or.inr ⟨by linarith [not_lt.1 fun h' => huO ⟨h1, h'⟩], by linarith [hu.2]⟩
    · exact Or.inl ⟨by linarith [hu.1], by linarith⟩
  refine ⟨T₁.trans f, ?_, Or.inl ?_⟩
  · rw [show (T₁.trans f).toHomeomorph = f.toHomeomorph * T₁.toHomeomorph from
      Homeomorph.ext fun x => rfl]
    exact hf.mul_one hT₁
  have hgp : Periodic (h ∘ (T₁.trans f) ∘ γ) 1 := hBf.knot_period.comp h
  obtain ⟨x, hx, -, hxmin⟩ := hlow.exists_minimum hreg.smooth
    (inv_pos.2 (Nat.cast_pos.2 hα)) rfl rfl
  obtain ⟨y, hy, -, hymax⟩ := hhigh.exists_minimum hreg.smooth.neg
    (inv_pos.2 (Nat.cast_pos.2 hα)) rfl rfl
  simp only [comp_apply, hμ] at hxmin
  simp only [comp_apply, hμ'] at hymax
  have hymax' : IsLocalMax (h ∘ γ) y := by
    have h1 := hymax.neg
    simp only [neg_neg] at h1
    exact h1
  have hxy : h (γ x) ≤ h (γ y) := by
    have h2 : -h (γ y) < -t := habove y hy
    linarith [hbelow x hx]
  have hmono : ∀ u ∈ Icc v₁ v₂, deriv (h ∘ (T₁.trans f) ∘ γ) u < 0 := fun u hu => by
    have he : (h ∘ (T₁.trans f) ∘ γ) =ᶠ[𝓝 u] fun r => t + T r :=
      eventually_of_mem (isOpen_Ioo.mem_nhds (hKO hu)) fun r hr => hnew r hr
    rw [he.deriv_eq, deriv_const_add]
    exact hTfall u hu
  have hoff : ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ Icc v₁ v₂ → h (f (γ₁ u)) = h (γ u) := fun u hu hK => by
    by_cases hO : u ∈ O
    · rw [hnew u hO, (houtO u hO hK).2]
      simp only [f₀]
      ring
    · rw [hsame u hu hO]
  obtain ⟨hfin', hlt⟩ := pairWidth_lt_of_eq_off hfin hperf hgp isCompact_Icc
    ((hKO.trans hOw).trans Ioo_subset_Ico_self) (u₀ := u₀) hoff
    (show x ∈ Icc v₁ v₂ from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (show y ∈ Icc v₁ v₂ from ⟨by linarith [hy.1], by linarith [hy.2]⟩) hxmin hymax' hxy
    (m := x) (n := y) (fun u hu hl => absurd hl.deriv_eq_zero (hmono u hu).ne)
    (fun u hu hl => absurd hl.deriv_eq_zero (hmono u hu).ne)
    fun hl _ => absurd hl.deriv_eq_zero
      (hmono x ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne
  refine ⟨hfin', hlt, fun r => ?_⟩
  have h1 : (T₁.trans f) (γ r) = f (γ₁ (inWindow u₀ r)) :=
    (apply_inWindow hBf.knot_period u₀ r).symm
  rw [h1]
  by_cases hO : inWindow u₀ r ∈ O
  · rw [hfO _ hO]
    exact SC.flow.regular _ (hV _ hO) _ (hqδ _ hO)
  · rw [hsame _ (inWindow_mem u₀ r) hO]
    exact hknot _

/-- **A low and a high segment with a common end at one level improve the knot.** -/
theorem isImprovable_of_common_end (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Bd : IsBandMap γ α a) (hfin : HasFiniteExtrema (h ∘ γ))
    (hknot : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0) {U : Set ℝ} (ht : t ∈ U)
    (hband : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → h (a z) = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0)
    (hreg : IsRegularLevel (h ∘ a) t) {A' B' : ℝ}
    (hμ : ∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) (hμ' : ∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u)
    (hlow : IsSideArc (h ∘ a) t e ((α : ℝ)⁻¹ * A + μ) ((α : ℝ)⁻¹ * B + μ) w)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t) e' ((α : ℝ)⁻¹ * A' + μ') ((α : ℝ)⁻¹ * B' + μ') w')
    (hB : B < A + 1) (hB' : B' < A' + 1) {x y : ℝ} (hx : x ∈ Icc A B) (hy : y ∈ Icc A' B') {k : ℤ}
    (hk : x = y + k) : IsImprovable h γ U := by
  have hα : 0 < α := by have := Bd.two_le; omega
  obtain ⟨-, hfA, hfB, hbelow, hdA, hdB⟩ := hlow.knot_slopes hreg hα hμ
  obtain ⟨-, hfA', hfB', habove, hdA', hdB'⟩ := IsSideArc.knot_slopes (h := fun x => -h x)
    (a := a) (γ := γ) hreg.neg hα hμ' hhigh
  have hperf : Periodic (h ∘ γ) 1 := Bd.knot_period.comp h
  have hshift : ∀ v, h (γ (v + k)) = h (γ v) := fun v => by
    simpa using (hperf.int_mul k) v
  have hdshift : ∀ v, deriv (h ∘ γ) (v + k) = deriv (h ∘ γ) v := fun v => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · v) (funext fun r => hshift r)
  rw [show (fun x => -h x) ∘ γ = fun r => -(h ∘ γ) r from rfl, deriv.fun_neg] at hdA' hdB'
  have hval : h (γ x) = h (γ y) := by rw [hk, hshift]
  -- both points are ends
  have hxt : x ∈ Ioo A B → False := fun hxI => by
    have h1 := hbelow x hxI
    rcases hy.1.eq_or_lt with rfl | h2
    · linarith [neg_injective hfA']
    rcases hy.2.eq_or_lt with rfl | h3
    · linarith [neg_injective hfB']
    · have h4 : -h (γ y) < -t := habove y ⟨h2, h3⟩
      linarith
  have hxe : x = A ∨ x = B := by
    rcases hx.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (hx.2.antisymm (not_lt.1 fun h2 => hxt ⟨h1, h2⟩))
  have hye : y = A' ∨ y = B' := by
    rcases hy.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    refine Or.inr (hy.2.antisymm (not_lt.1 fun h2 => ?_))
    have h4 : -h (γ y) < -t := habove y ⟨h1, h2⟩
    rcases hxe with rfl | rfl <;> linarith
  have hμk : ∀ {e μ : ℝ}, (∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) →
      ∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + (μ - (α : ℝ)⁻¹ * k)) = γ u := fun {e μ} hμ u => by
    rw [show (α : ℝ)⁻¹ * u + (μ - (α : ℝ)⁻¹ * k) = (α : ℝ)⁻¹ * (u - k) + μ by ring, hμ]
    simpa using Bd.knot_period.sub_int_mul_eq k (x := u)
  have hk' : ∀ v : ℝ, (α : ℝ)⁻¹ * (v + k) + (μ' - (α : ℝ)⁻¹ * k) = (α : ℝ)⁻¹ * v + μ' :=
    fun v => by ring
  rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
  · subst hk
    rw [hdshift] at hdA
    linarith
  · subst hk
    have hneg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x = 0 ↔
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 := fun x => mfderiv_neg_eq_zero_iff x
    obtain ⟨T, hT, hres⟩ := exists_pairWidth_lt_or_level (h := fun x => -h x) o hh.neg Bd
      (A := A' + k) (B := y + k) (C := B) (μ := μ' - (α : ℝ)⁻¹ * k) (μ' := μ) (t := -t)
      hfin.neg (fun s => mt (hneg _).1 (hknot s))
      (fun z hz hzt => mt (hneg _).1 (hband z hz (neg_injective hzt))) hreg.neg (hμk hμ') hμ
      (by rw [hk', hk']; exact hhigh) (by simpa [Function.comp_def] using hlow)
      (by linarith) (by linarith)
    refine ⟨T, hT, ?_⟩
    rcases hres with ⟨hf, hlt, hnc⟩ | hlev
    · refine Or.inl ⟨by simpa [Function.comp_def] using hf.neg, ?_, fun s => mt (hneg _).2 (hnc s)⟩
      rw [← pairWidth_neg (h ∘ T ∘ γ), ← pairWidth_neg (h ∘ γ)]
      exact hlt
    · exact Or.inr ⟨t, ht, by rintro _ ⟨u, rfl⟩; exact neg_injective (hlev u)⟩
  · subst hk
    obtain ⟨T, hT, hres⟩ := exists_pairWidth_lt_or_level o hh Bd (A := A) (B := y + k)
      (C := B' + k) (μ' := μ' - (α : ℝ)⁻¹ * k) hfin hknot hband hreg hμ (hμk hμ') hlow
      (by rw [hk', hk']; exact hhigh) hB (by linarith)
    refine ⟨T, hT, ?_⟩
    rcases hres with h1 | hlev
    · exact Or.inl h1
    · exact Or.inr ⟨t, ht, by rintro _ ⟨u, rfl⟩; exact hlev u⟩
  · subst hk
    rw [hdshift] at hdB
    linarith

end Manifold3.SeifertIsotopy.Thin
