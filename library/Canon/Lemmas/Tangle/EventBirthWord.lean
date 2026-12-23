/-
The birth or death of a pair of critical points of the height in a family of tangle diagrams:
what a small window of the plane reads before and after the event.
-/
import Canon.Lemmas.Tangle.MorseTurnLayer
import Canon.Lemmas.Tangle.MorseEvents
import Canon.Lemmas.Tangle.HeightLevels

/-!
# The word of a window at a birth or death of critical points of the height

At a birth event of a family of tangles (`TangleB.IsBirthEvent`) the height along a component
has a critical point with vanishing second and nonvanishing third derivative. Near the time of
the event a small window of the plane round the point contains one piece of that component, and
at the times at which the family is in Morse position (`TangleB.IsMorseAt`) the piece either
crosses the window without critical point, or it makes a fold: a cup and a cap that share a
leg.

* `TangleB.exists_fold_window`, `TangleB.exists_level_of_fold`: the real functions behind the
  event, the derivative of the height near the birth and the levels of a folded function.
* `TangleB.exists_eventually_proj_jet_window`: near a point of the plane that lies under one
  point of the tangle only, the diagram consists of one piece of one component.
* `TangleB.IsWindowArc`: a window of the plane that meets one piece of one component, and the
  words of its levels.
* `TangleB.zigzagWord`: the word of a fold.
* `TangleB.IsBirthEvent.isWordPairAt`, `TangleB.IsBirthEvent.exists_isWordPairAt`: near a birth
  event every small window round the point reads the empty word or the word of the fold.
-/

open Set Filter Autonomous.WordCat Reidemeister.Smooth TangleB.EventBigon
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Real functions near a birth of critical points -/

section Real

/-- The levels of a function that increases up to `t₁`, decreases from `t₁` to `t₂` and
increases after `t₂`, between parameters `P` and `Q` whose values lie below the local minimum
and above the local maximum: the level of the local maximum is met once more, after `t₂`, and
the level of the local minimum once more, before `t₁`. -/
theorem exists_level_of_fold {g : ℝ → ℝ} {P t₁ t₂ Q : ℝ} (hg : ContinuousOn g (Icc P Q))
    (hP : P < t₁) (h12 : t₁ < t₂) (hQ : t₂ < Q) (hup₁ : StrictMonoOn g (Icc P t₁))
    (hdown : StrictAntiOn g (Icc t₁ t₂)) (hup₂ : StrictMonoOn g (Icc t₂ Q))
    (hlo : g P < g t₂) (hhi : g t₁ < g Q) :
    (∃ c ∈ Ioo t₂ Q, g c = g t₁ ∧ ∀ t ∈ Icc P Q, g t = g t₁ → t = t₁ ∨ t = c) ∧
      ∃ c ∈ Ioo P t₁, g c = g t₂ ∧ ∀ t ∈ Icc P Q, g t = g t₂ → t = t₂ ∨ t = c := by
  have h21 : g t₂ < g t₁ := hdown ⟨le_refl _, h12.le⟩ ⟨h12.le, le_refl _⟩ h12
  constructor
  · obtain ⟨c, hc, hgc⟩ := intermediate_value_Ioo hQ.le
      (hg.mono (Icc_subset_Icc (by linarith) (le_refl _))) (show g t₁ ∈ Ioo (g t₂) (g Q) from
        ⟨h21, hhi⟩)
    refine ⟨c, hc, hgc, fun t ht hgt => ?_⟩
    rcases lt_trichotomy t t₁ with h | h | h
    · exact absurd hgt (hup₁ ⟨ht.1, h.le⟩ ⟨hP.le, le_refl _⟩ h).ne
    · exact Or.inl h
    · rcases le_or_gt t t₂ with h' | h'
      · exact absurd hgt (hdown ⟨le_refl _, h12.le⟩ ⟨h.le, h'⟩ h).ne
      · exact Or.inr (hup₂.injOn ⟨h'.le, ht.2⟩ ⟨hc.1.le, hc.2.le⟩ (hgt.trans hgc.symm))
  · obtain ⟨c, hc, hgc⟩ := intermediate_value_Ioo hP.le
      (hg.mono (Icc_subset_Icc (le_refl _) (by linarith))) (show g t₂ ∈ Ioo (g P) (g t₁) from
        ⟨hlo, h21⟩)
    refine ⟨c, hc, hgc, fun t ht hgt => ?_⟩
    rcases lt_trichotomy t t₂ with h | h | h
    · rcases le_or_gt t t₁ with h' | h'
      · exact Or.inr (hup₁.injOn ⟨ht.1, h'⟩ ⟨hc.1.le, hc.2.le⟩ (hgt.trans hgc.symm))
      · exact absurd hgt (hdown ⟨h'.le, h.le⟩ ⟨h12.le, le_refl _⟩ h).ne'
    · exact Or.inl h
    · exact absurd hgt (hup₂ ⟨le_refl _, hQ.le⟩ ⟨h.le, ht.2⟩ h).ne'

/-- A function that is strictly monotone or antitone on each of three adjacent intervals takes
every value finitely often. -/
theorem finite_level_of_injOn {g : ℝ → ℝ} {P t₁ t₂ Q : ℝ} (h₁ : InjOn g (Icc P t₁))
    (h₂ : InjOn g (Icc t₁ t₂)) (h₃ : InjOn g (Icc t₂ Q)) (z : ℝ) :
    {t ∈ Icc P Q | g t = z}.Finite := by
  have hsub : ∀ {p q : ℝ}, InjOn g (Icc p q) → {t ∈ Icc p q | g t = z}.Subsingleton :=
    fun h t ht t' ht' => h ht.1 ht'.1 (ht.2.trans ht'.2.symm)
  refine (((hsub h₁).finite.union (hsub h₂).finite).union (hsub h₃).finite).subset ?_
  rintro t ⟨ht, hz⟩
  rcases le_or_gt t t₁ with h | h
  · exact Or.inl (Or.inl ⟨⟨ht.1, h⟩, hz⟩)
  · rcases le_or_gt t t₂ with h' | h'
    · exact Or.inl (Or.inr ⟨⟨h.le, h'⟩, hz⟩)
    · exact Or.inr ⟨⟨h'.le, ht.2⟩, hz⟩

/-- **The derivative of a family of functions near a birth of critical points.** Let the member
at `e` of a smooth family of real functions have at `t₀` vanishing first and second derivatives
and a third derivative of the sign of `D`. Then on every small window round `t₀` the derivative
of the member at `e` has the sign of `D` except at `t₀`, and for the times `u` close to `e` the
derivative of the member at `u` either has the sign of `D` on the whole window, or vanishes at a
point of the window together with the second derivative, or vanishes at exactly two points
`t₁ < t₂` of the window: it has the sign of `D` before `t₁` and after `t₂` and the opposite sign
between them, and the second derivative has the sign of `-D` at `t₁` and of `D` at `t₂`. -/
theorem exists_fold_window {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    {e t₀ D : ℝ} (h1 : deriv (F e) t₀ = 0) (h2 : deriv (deriv (F e)) t₀ = 0)
    (h3 : 0 < D * deriv (deriv (deriv (F e))) t₀) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ≠ t₀ → 0 < D * deriv (F e) t) ∧
      ∀ᶠ u in 𝓝 e,
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 < D * deriv (F u) t) ∨
        (∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), deriv (F u) t = 0 ∧ deriv (deriv (F u)) t = 0) ∨
        ∃ t₁ t₂, t₀ - δ < t₁ ∧ t₁ < t₂ ∧ t₂ < t₀ + δ ∧ deriv (F u) t₁ = 0 ∧
          deriv (F u) t₂ = 0 ∧ D * deriv (deriv (F u)) t₁ < 0 ∧
          0 < D * deriv (deriv (F u)) t₂ ∧ (∀ t ∈ Ico (t₀ - δ) t₁, 0 < D * deriv (F u) t) ∧
          (∀ t ∈ Ioo t₁ t₂, D * deriv (F u) t < 0) ∧
          ∀ t ∈ Ioc t₂ (t₀ + δ), 0 < D * deriv (F u) t := by
  have hD : D ≠ 0 := fun h => by simp [h] at h3
  have hF1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (F p.1) p.2 := contDiff_deriv_snd hF
  have hF2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (deriv (F p.1)) p.2 :=
    contDiff_deriv_snd (c := fun u => deriv (F u)) hF1
  have hdu : ∀ u, ContDiff ℝ ∞ (deriv (F u)) :=
    contDiff_family_apply (c := fun u => deriv (F u)) hF1
  have hddu : ∀ u, ContDiff ℝ ∞ (deriv (deriv (F u))) :=
    contDiff_family_apply (c := fun u => deriv (deriv (F u))) hF2
  -- the derivative, with the sign for which it has a maximum at `t₀`
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun u t => -(D * deriv (F u) t) := ⟨_, rfl⟩
  have hfa : ∀ u t, f u t = -(D * deriv (F u) t) := fun u t => by rw [hfdef]
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2 := by
    rw [hfdef]
    exact (contDiff_const.mul hF1).neg
  have hdf : ∀ u t, deriv (f u) t = -(D * deriv (deriv (F u)) t) := fun u t => by
    have : f u = fun t => -(D * deriv (F u) t) := funext (hfa u)
    rw [this, deriv.fun_neg, deriv_const_mul _ ((hdu u).differentiable (by simp) t)]
  have hddf : ∀ u t, deriv (deriv (f u)) t = -(D * deriv (deriv (deriv (F u))) t) := fun u t => by
    have : deriv (f u) = fun t => -(D * deriv (deriv (F u)) t) := funext (hdf u)
    rw [this, deriv.fun_neg, deriv_const_mul _ ((hddu u).differentiable (by simp) t)]
  have hfu : ∀ u, Continuous (f u) := fun u => (contDiff_family_apply hf u).continuous
  obtain ⟨δ₀, hδ₀, H⟩ := exists_turn_window hf (e := e) (t₀ := t₀)
    (by rw [hdf, h2, mul_zero, neg_zero]) (by rw [hddf]; linarith)
  refine ⟨δ₀, hδ₀, fun δ hδ hδle => ?_⟩
  have Hδ := H δ hδ hδle
  have hmem0 : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hfe0 : f e t₀ = 0 := by rw [hfa, h1, mul_zero, neg_zero]
  -- at the time `e` the maximum is at `t₀`
  have hE : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ≠ t₀ → f e t < 0 := by
    obtain ⟨τ, hτ, -, -, hmono, hanti, hpos, hneg⟩ := Hδ.self_of_nhds
    have hτ0 : τ = t₀ := by
      have hd0 : deriv (f e) t₀ = 0 := by rw [hdf, h2, mul_zero, neg_zero]
      rcases lt_trichotomy t₀ τ with h | h | h
      · exact absurd hd0 (hpos t₀ ⟨by linarith, h⟩).ne'
      · exact h.symm
      · exact absurd hd0 (hneg t₀ ⟨h, by linarith⟩).ne
    subst hτ0
    intro t ht hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono ⟨ht.1, h.le⟩ ⟨by linarith, le_refl _⟩ h
      rwa [hfe0] at this
    · have := hanti ⟨le_refl _, by linarith⟩ ⟨h.le, ht.2⟩ h
      rwa [hfe0] at this
  refine ⟨fun t ht hne => ?_, ?_⟩
  · have := hE t ht hne
    rw [hfa] at this
    linarith
  have hcL : Continuous fun u : ℝ => f u (t₀ - δ) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hcR : Continuous fun u : ℝ => f u (t₀ + δ) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hL : f e (t₀ - δ) < 0 := hE _ ⟨le_refl _, by linarith⟩ (by linarith)
  have hR : f e (t₀ + δ) < 0 := hE _ ⟨by linarith, le_refl _⟩ (by linarith)
  filter_upwards [Hδ, hcL.continuousAt.eventually_lt continuousAt_const hL,
    hcR.continuousAt.eventually_lt continuousAt_const hR] with u hu hLu hRu
  obtain ⟨τ, hτ, hτ0, -, hmono, hanti, hpos, hneg⟩ := hu
  have hτL : t₀ - δ ≤ τ := hτ.1.le
  have hτR : τ ≤ t₀ + δ := hτ.2.le
  rcases lt_trichotomy (f u τ) 0 with hlt | heq | hgt
  · left
    intro t ht
    have := (le_of_strictMonoOn_of_strictAntiOn hτL hτR hmono hanti ht).1
    rw [hfa u t] at this
    linarith
  · right; left
    refine ⟨τ, hτ, ?_, ?_⟩
    · rw [hfa, neg_eq_zero] at heq
      exact (mul_eq_zero.1 heq).resolve_left hD
    · rw [hdf, neg_eq_zero] at hτ0
      exact (mul_eq_zero.1 hτ0).resolve_left hD
  · right; right
    obtain ⟨t₁, ht₁, h₁⟩ := intermediate_value_Ioo hτL (hfu u).continuousOn
      (show (0 : ℝ) ∈ Ioo (f u (t₀ - δ)) (f u τ) from ⟨hLu, hgt⟩)
    obtain ⟨t₂, ht₂, h₂⟩ := intermediate_value_Ioo' hτR (hfu u).continuousOn
      (show (0 : ℝ) ∈ Ioo (f u (t₀ + δ)) (f u τ) from ⟨hRu, hgt⟩)
    refine ⟨t₁, t₂, ht₁.1, ht₁.2.trans ht₂.1, ht₂.2, ?_, ?_, ?_, ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_⟩
    · rw [hfa, neg_eq_zero] at h₁
      exact (mul_eq_zero.1 h₁).resolve_left hD
    · rw [hfa, neg_eq_zero] at h₂
      exact (mul_eq_zero.1 h₂).resolve_left hD
    · have := hpos t₁ ⟨ht₁.1.le, ht₁.2⟩
      rw [hdf] at this
      linarith
    · have := hneg t₂ ⟨ht₂.1, ht₂.2.le⟩
      rw [hdf] at this
      linarith
    · have := hmono ⟨ht.1, ht.2.le.trans ht₁.2.le⟩ ⟨ht₁.1.le, ht₁.2.le⟩ ht.2
      rw [h₁, hfa] at this
      linarith
    · have : 0 < f u t := by
        rcases le_or_gt t τ with h | h
        · have := hmono ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₁.1.le.trans ht.1.le, h⟩ ht.1
          rwa [h₁] at this
        · have := hanti ⟨h.le, ht.2.le.trans ht₂.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ ht.2
          rwa [h₂] at this
      rw [hfa] at this
      linarith
    · have := hanti ⟨ht₂.1.le, ht₂.2.le⟩ ⟨ht₂.1.le.trans ht.1.le, ht.2⟩ ht.1
      rw [h₂, hfa] at this
      linarith

end Real

/-! ### Localisation at a point of the plane -/

section Localisation

variable {G : ℝ → TangleB a c}

/-- Localisation at a point of the plane: if the parameters of the member at time `e` over the
point `q` of the plane lie in open sets `W k`, then for all times close to `e` the parameters
of the members over the points of a small disc round `q` lie in the sets `W k`. -/
theorem exists_eventually_mem_of_dist_proj_lt (hG : IsSmoothFamily G) {e : ℝ} {q : ℝ × ℝ}
    {W : Fin a ⊕ Fin c → Set ℝ} (hW : ∀ k, IsOpen (W k))
    (hover : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, projCurve G k e τ = q → τ ∈ W k) :
    ∃ r > 0, ∀ᶠ u in 𝓝 e, ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (projCurve G k u τ) q < r → τ ∈ W k := by
  have key : ∀ k, ∃ m > 0, ∀ τ ∈ Icc (0 : ℝ) 1 \ W k, m ≤ dist (projCurve G k e τ) q := by
    intro k
    have hK : IsCompact (Icc (0 : ℝ) 1 \ W k) := isCompact_Icc.diff (hW k)
    have hcont : Continuous fun τ : ℝ => dist (projCurve G k e τ) q :=
      (((hG.contDiff_projCurve k).continuous).comp
        (continuous_const.prodMk continuous_id)).dist continuous_const
    exact hK.exists_forall_le' hcont.continuousOn
      (fun τ hτ => dist_pos.2 fun h => hτ.2 (hover k τ hτ.1 h))
  choose m hm hle using key
  obtain ⟨r, hr, hrm⟩ : ∃ r > 0, ∀ k, 2 * r ≤ m k := by
    rcases isEmpty_or_nonempty (Fin a ⊕ Fin c) with h | h
    · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty m / 2, ?_, fun k => ?_⟩
      · exact half_pos ((Finset.lt_inf'_iff _).2 fun k _ => hm k)
      · have := Finset.inf'_le m (Finset.mem_univ k)
        linarith
  refine ⟨r, hr, ?_⟩
  have hcl : ∀ᶠ u in 𝓝 e, ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (projCurve G k u τ) (projCurve G k e τ) < r := by
    rw [Filter.eventually_all]
    intro k
    filter_upwards [eventually_dist_lt_of_isCompact hG k e isCompact_Icc hr] with u hu τ hτ
    exact (dist_proj_le _ _).trans_lt (hu τ hτ)
  filter_upwards [hcl] with u hu k τ hτ hd
  by_contra hnot
  have h1 := hle k τ ⟨hτ, hnot⟩
  have h2 := hu k τ hτ
  have h3 := dist_triangle (projCurve G k e τ) (projCurve G k u τ) q
  rw [dist_comm (projCurve G k e τ) (projCurve G k u τ)] at h3
  linarith [hrm k]

/-- The points of the members of a family over a small disc round a point of the plane, over
which the member at time `e` has only the point of the interior parameter `t₁` of the component
`κ`: for all times close to `e` they are the points of the component `κ` at the parameters of a
window round `t₁`, with their velocities. -/
theorem exists_eventually_proj_jet_window (hG : IsSmoothFamily G) (e : ℝ) {κ : Fin a ⊕ Fin c}
    {t₁ δ : ℝ} (hδ : 0 < δ) (ht₁ : t₁ ∈ familyDomain κ)
    (hwin : κ.isLeft = true → 0 < t₁ - δ ∧ t₁ + δ < 1)
    (halone : ∀ k' t', t' ∈ familyDomain k' → projCurve G k' e t' = projCurve G κ e t₁ →
      familyCurve G k' e t' = familyCurve G κ e t₁) :
    ∃ r > 0, ∀ᶠ u in 𝓝 e, ∀ j ∈ (G u).jets, dist (proj j.1) (projCurve G κ e t₁) < r →
      ∃ t ∈ Ioo (t₁ - δ) (t₁ + δ),
        j = (familyCurve G κ u t, deriv (familyCurve G κ u) t) := by
  have hopen : ∀ k : Fin a ⊕ Fin c, IsOpen {τ : ℝ | ∃ n : ℤ, k = κ ∧ |τ - n - t₁| < δ} := by
    intro k
    have hset : {τ : ℝ | ∃ n : ℤ, k = κ ∧ |τ - n - t₁| < δ} =
        ⋃ n : ℤ, {τ | k = κ ∧ |τ - n - t₁| < δ} := by
      ext τ
      simp
    rw [hset]
    exact isOpen_iUnion fun n => isOpen_const.and (isOpen_lt (by fun_prop) continuous_const)
  have hover : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, projCurve G k e τ = projCurve G κ e t₁ →
      τ ∈ {τ : ℝ | ∃ n : ℤ, k = κ ∧ |τ - n - t₁| < δ} := by
    intro k τ hτ hp
    obtain ⟨hk, n, hn⟩ := exists_int_of_familyCurve_eq G e (Icc_subset_familyDomain k hτ) ht₁
      (halone k τ (Icc_subset_familyDomain k hτ) hp)
    exact ⟨n, hk, by rw [hn, sub_self, abs_zero]; exact hδ⟩
  obtain ⟨r, hr, hev⟩ := exists_eventually_mem_of_dist_proj_lt hG hopen hover
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev] with u hu j hj hd
  obtain ⟨k, τ, hτ, rfl⟩ := (mem_jets_iff_comp (G u)).1 hj
  rw [comp_eq_familyCurve] at hd
  obtain ⟨n, rfl, hn⟩ := hu k τ hτ hd
  have hmem : τ - n ∈ Ioo (t₁ - δ) (t₁ + δ) := by
    rw [abs_lt] at hn
    exact ⟨by linarith, by linarith⟩
  have hn0 : k.isLeft = true → n = 0 := by
    intro hk
    obtain ⟨h1, h2⟩ := hwin hk
    have h3 : (n : ℝ) < 1 := by linarith [hmem.1, hτ.2]
    have h4 : (-1 : ℝ) < n := by linarith [hmem.2, hτ.1]
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  obtain ⟨hc1, hc2⟩ := comp_sub_int (G u) k τ hn0
  refine ⟨τ - n, hmem, ?_⟩
  rw [← comp_eq_familyCurve, hc1, hc2]

end Localisation

/-! ### A window of the plane that meets one piece of one component -/

/-- The part of the diagram of `T` in the window `[x₀, x₁] × [a', b']` of the plane lies on the
piece of the component `κ` with the parameters from `P` to `Q`: every point of the tangle over
the window is a point of the piece, and the points of the piece at the heights of the window
lie strictly between the sides of the window. -/
structure IsWindowArc (T : TangleB a c) (x₀ x₁ a' b' : ℝ) (κ : Fin a ⊕ Fin c) (P Q : ℝ) :
    Prop where
  /-- The window is not empty. -/
  fst_le : x₀ ≤ x₁
  /-- The parameters of the piece are parameters of the component. -/
  mem_familyDomain : ∀ t ∈ Icc P Q, t ∈ familyDomain (a := a) (c := c) κ
  /-- Every point of the tangle over the window is a point of the piece. -/
  exists_of_mem_jets : ∀ j ∈ T.jets, x₀ ≤ j.1.1 → j.1.1 ≤ x₁ → a' ≤ j.1.2.2 → j.1.2.2 ≤ b' →
    ∃ t ∈ Icc P Q, j = (T.comp κ t, deriv (T.comp κ) t)
  /-- The points of the piece at the heights of the window lie strictly between its sides. -/
  fst_mem : ∀ t ∈ Icc P Q, a' ≤ (T.comp κ t).2.2 → (T.comp κ t).2.2 ≤ b' →
    x₀ < (T.comp κ t).1 ∧ (T.comp κ t).1 < x₁

namespace IsWindowArc

variable {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {κ : Fin a ⊕ Fin c} {P Q : ℝ}

/-- No point of a level of the window lies over its sides. -/
theorem isClearLevel (h : T.IsWindowArc x₀ x₁ a' b' κ P Q) {z : ℝ} (hz : z ∈ Icc a' b') :
    T.IsClearLevel x₀ x₁ z := by
  intro j hj hjz
  have key : x₀ ≤ j.1.1 → j.1.1 ≤ x₁ → x₀ < j.1.1 ∧ j.1.1 < x₁ := by
    intro h0 h1
    obtain ⟨t, ht, rfl⟩ := h.exists_of_mem_jets j hj h0 h1 (by rw [hjz]; exact hz.1)
      (by rw [hjz]; exact hz.2)
    exact h.fst_mem t ht (by rw [hjz]; exact hz.1) (by rw [hjz]; exact hz.2)
  constructor
  · intro hx
    exact absurd hx (key hx.ge (hx.le.trans h.fst_le)).1.ne'
  · intro hx
    exact absurd hx (key (h.fst_le.trans hx.ge) hx.le).2.ne

/-- The points of a level of the window between two abscissas of the window are the points of
the piece at this height between the abscissas. -/
theorem mem_levelJets_iff (h : T.IsWindowArc x₀ x₁ a' b' κ P Q) {z : ℝ} (hz : z ∈ Icc a' b')
    {y₀ y₁ : ℝ} (hy₀ : x₀ ≤ y₀) (hy₁ : y₁ ≤ x₁) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ T.levelJets y₀ y₁ z ↔ ∃ t ∈ Icc P Q, (T.comp κ t).2.2 = z ∧ y₀ < (T.comp κ t).1 ∧
      (T.comp κ t).1 < y₁ ∧ j = (T.comp κ t, deriv (T.comp κ) t) := by
  constructor
  · rintro ⟨hj, hjz, h0, h1⟩
    obtain ⟨t, ht, rfl⟩ := h.exists_of_mem_jets j hj (hy₀.trans h0.le) (h1.le.trans hy₁)
      (by rw [hjz]; exact hz.1) (by rw [hjz]; exact hz.2)
    exact ⟨t, ht, hjz, h0, h1, rfl⟩
  · rintro ⟨t, ht, htz, h0, h1, rfl⟩
    exact ⟨T.comp_mem_jets κ (h.mem_familyDomain t ht), htz, h0, h1⟩

/-- A part of a level of the window has a word, when the level meets the piece finitely often,
the points of the piece in this part are regular points of the height, and different points of
the piece at this height have different abscissas. -/
theorem exists_isStrandWord (h : T.IsWindowArc x₀ x₁ a' b' κ P Q) {z : ℝ} (hz : z ∈ Icc a' b')
    {y₀ y₁ : ℝ} (hy₀ : x₀ ≤ y₀) (hy₁ : y₁ ≤ x₁)
    (hfin : {t ∈ Icc P Q | (T.comp κ t).2.2 = z}.Finite)
    (hreg : ∀ t ∈ Icc P Q, (T.comp κ t).2.2 = z → y₀ < (T.comp κ t).1 → (T.comp κ t).1 < y₁ →
      (deriv (T.comp κ) t).2.2 ≠ 0)
    (hinj : ∀ t ∈ Icc P Q, ∀ t' ∈ Icc P Q, (T.comp κ t).2.2 = z → (T.comp κ t').2.2 = z →
      (T.comp κ t).1 = (T.comp κ t').1 → t = t') : ∃ l, T.IsStrandWord y₀ y₁ z l := by
  refine T.exists_isStrandWord ?_ ?_ ?_
  · refine (hfin.image fun t => (T.comp κ t, deriv (T.comp κ) t)).subset fun j hj => ?_
    obtain ⟨t, ht, htz, -, -, rfl⟩ := (h.mem_levelJets_iff hz hy₀ hy₁).1 hj
    exact ⟨t, ⟨ht, htz⟩, rfl⟩
  · intro j hj
    obtain ⟨t, ht, htz, h0, h1, rfl⟩ := (h.mem_levelJets_iff hz hy₀ hy₁).1 hj
    exact hreg t ht htz h0 h1
  · intro j hj j' hj' hx
    obtain ⟨t, ht, htz, -, -, rfl⟩ := (h.mem_levelJets_iff hz hy₀ hy₁).1 hj
    obtain ⟨t', ht', htz', -, -, rfl⟩ := (h.mem_levelJets_iff hz hy₀ hy₁).1 hj'
    rw [hinj t ht t' ht' htz htz' hx]

/-- A level of the window is regular, when it meets the piece finitely often, in regular
points of the height with different abscissas. -/
theorem exists_isLevelWord (h : T.IsWindowArc x₀ x₁ a' b' κ P Q) {z : ℝ} (hz : z ∈ Icc a' b')
    (hfin : {t ∈ Icc P Q | (T.comp κ t).2.2 = z}.Finite)
    (hreg : ∀ t ∈ Icc P Q, (T.comp κ t).2.2 = z → (deriv (T.comp κ) t).2.2 ≠ 0)
    (hinj : ∀ t ∈ Icc P Q, ∀ t' ∈ Icc P Q, (T.comp κ t).2.2 = z → (T.comp κ t').2.2 = z →
      (T.comp κ t).1 = (T.comp κ t').1 → t = t') : ∃ l, T.IsLevelWord x₀ x₁ z l := by
  obtain ⟨l, hl⟩ := h.exists_isStrandWord hz le_rfl le_rfl hfin
    (fun t ht htz _ _ => hreg t ht htz) hinj
  exact ⟨l, h.isClearLevel hz, hl⟩

/-- A part of a level of the window without point of the piece reads as the empty word. -/
theorem isStrandWord_nil (h : T.IsWindowArc x₀ x₁ a' b' κ P Q) {z : ℝ} (hz : z ∈ Icc a' b')
    {y₀ y₁ : ℝ} (hy₀ : x₀ ≤ y₀) (hy₁ : y₁ ≤ x₁)
    (hnone : ∀ t ∈ Icc P Q, (T.comp κ t).2.2 = z → y₀ < (T.comp κ t).1 →
      (T.comp κ t).1 < y₁ → False) : T.IsStrandWord y₀ y₁ z [] := by
  refine ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun hj => ?_⟩, List.Pairwise.nil,
    fun j hj => absurd hj List.not_mem_nil, rfl⟩
  obtain ⟨t, ht, htz, h0, h1, rfl⟩ := (h.mem_levelJets_iff hz hy₀ hy₁).1 hj
  exact (hnone t ht htz h0 h1).elim

/-- A part of a level of the window with exactly one point of the piece, a regular point of
the height, reads as the direction of this point. -/
theorem isStrandWord_singleton (h : T.IsWindowArc x₀ x₁ a' b' κ P Q) {z : ℝ}
    (hz : z ∈ Icc a' b') {y₀ y₁ : ℝ} (hy₀ : x₀ ≤ y₀) (hy₁ : y₁ ≤ x₁) {s : ℝ} (hs : s ∈ Icc P Q)
    (hsz : (T.comp κ s).2.2 = z) (hs0 : y₀ < (T.comp κ s).1) (hs1 : (T.comp κ s).1 < y₁)
    (hreg : (deriv (T.comp κ) s).2.2 ≠ 0)
    (hone : ∀ t ∈ Icc P Q, (T.comp κ t).2.2 = z → y₀ < (T.comp κ t).1 →
      (T.comp κ t).1 < y₁ → t = s) :
    T.IsStrandWord y₀ y₁ z [decide ((deriv (T.comp κ) s).2.2 < 0)] := by
  refine ⟨[(T.comp κ s, deriv (T.comp κ) s)], fun j => ?_, List.pairwise_singleton _ _, ?_, rfl⟩
  · rw [List.mem_singleton, h.mem_levelJets_iff hz hy₀ hy₁]
    constructor
    · rintro rfl
      exact ⟨s, hs, hsz, hs0, hs1, rfl⟩
    · rintro ⟨t, ht, htz, h0, h1, rfl⟩
      rw [hone t ht htz h0 h1]
  · intro j hj
    rw [List.mem_singleton.1 hj]
    exact hreg

/-- A nondegenerate critical point of the height on the piece, at a height of the window and
with no other point of the piece over its point of the plane, is a turning point of the
diagram: a maximum when `top` holds and a minimum otherwise. -/
theorem isTurn (h : T.IsWindowArc x₀ x₁ a' b' κ P Q) {t : ℝ} (ht : t ∈ Icc P Q)
    (hz : (T.comp κ t).2.2 ∈ Icc a' b') (h0 : (deriv (T.comp κ) t).2.2 = 0) (top : Bool)
    (hdd : if top then iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t < 0
      else 0 < iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t)
    (hx : (deriv (T.comp κ) t).1 ≠ 0)
    (hone : ∀ t' ∈ Icc P Q, (T.comp κ t').2.2 = (T.comp κ t).2.2 →
      (T.comp κ t').1 = (T.comp κ t).1 → t' = t) :
    T.IsTurn (proj (T.comp κ t)) top (decide (0 < (deriv (T.comp κ) t).1)) := by
  refine ⟨κ, t, h.mem_familyDomain t ht, rfl, h0, hdd, hx, by simp, fun j hj hq => ?_⟩
  have hx' : j.1.1 = (T.comp κ t).1 := (Prod.ext_iff.1 hq).1
  have hz' : j.1.2.2 = (T.comp κ t).2.2 := (Prod.ext_iff.1 hq).2
  have hmem := h.fst_mem t ht hz.1 hz.2
  obtain ⟨t', ht', rfl⟩ := h.exists_of_mem_jets j hj (by rw [hx']; exact hmem.1.le)
    (by rw [hx']; exact hmem.2.le) (by rw [hz']; exact hz.1) (by rw [hz']; exact hz.2)
  rw [hone t' ht' hz' hx']

/-- A level of the window that meets the piece in a node at the parameter `t` and in one more
point, a regular point of the height on the left of the node, reads as the slab of the node with
one strand on its left. -/
theorem isLayerAt_of_lt (h : T.IsWindowArc x₀ x₁ a' b' κ P Q) {t s : ℝ} (ht : t ∈ Icc P Q)
    (hs : s ∈ Icc P Q) (hz : (T.comp κ t).2.2 ∈ Icc a' b')
    (hsz : (T.comp κ s).2.2 = (T.comp κ t).2.2)
    (hall : ∀ τ ∈ Icc P Q, (T.comp κ τ).2.2 = (T.comp κ t).2.2 → τ = t ∨ τ = s)
    (hreg : (deriv (T.comp κ) s).2.2 ≠ 0) {g : Gen RibbonCat.sig}
    (hg : T.IsNode (proj (T.comp κ t)) g) (hlt : (T.comp κ s).1 < (T.comp κ t).1) :
    T.IsLayerAt x₀ x₁ (T.comp κ t).2.2 ⟨[decide ((deriv (T.comp κ) s).2.2 < 0)], g, []⟩ := by
  have hmt := h.fst_mem t ht hz.1 hz.2
  have hms := h.fst_mem s hs (by rw [hsz]; exact hz.1) (by rw [hsz]; exact hz.2)
  refine ⟨h.isClearLevel hz, (T.comp κ t).1, hmt.1, hmt.2, hg, ?_, ?_⟩
  · refine h.isStrandWord_singleton hz le_rfl hmt.2.le hs hsz hms.1 hlt hreg
      fun τ hτ hτz _ h1 => (hall τ hτ hτz).resolve_left ?_
    rintro rfl
    exact lt_irrefl _ h1
  · refine h.isStrandWord_nil hz hmt.1.le le_rfl fun τ hτ hτz h0 _ => ?_
    rcases hall τ hτ hτz with rfl | rfl
    · exact lt_irrefl _ h0
    · exact lt_irrefl _ (hlt.trans h0)

/-- A level of the window that meets the piece in a node at the parameter `t` and in one more
point, a regular point of the height on the right of the node, reads as the slab of the node
with one strand on its right. -/
theorem isLayerAt_of_gt (h : T.IsWindowArc x₀ x₁ a' b' κ P Q) {t s : ℝ} (ht : t ∈ Icc P Q)
    (hs : s ∈ Icc P Q) (hz : (T.comp κ t).2.2 ∈ Icc a' b')
    (hsz : (T.comp κ s).2.2 = (T.comp κ t).2.2)
    (hall : ∀ τ ∈ Icc P Q, (T.comp κ τ).2.2 = (T.comp κ t).2.2 → τ = t ∨ τ = s)
    (hreg : (deriv (T.comp κ) s).2.2 ≠ 0) {g : Gen RibbonCat.sig}
    (hg : T.IsNode (proj (T.comp κ t)) g) (hgt : (T.comp κ t).1 < (T.comp κ s).1) :
    T.IsLayerAt x₀ x₁ (T.comp κ t).2.2 ⟨[], g, [decide ((deriv (T.comp κ) s).2.2 < 0)]⟩ := by
  have hmt := h.fst_mem t ht hz.1 hz.2
  have hms := h.fst_mem s hs (by rw [hsz]; exact hz.1) (by rw [hsz]; exact hz.2)
  refine ⟨h.isClearLevel hz, (T.comp κ t).1, hmt.1, hmt.2, hg, ?_, ?_⟩
  · refine h.isStrandWord_nil hz le_rfl hmt.2.le fun τ hτ hτz _ h1 => ?_
    rcases hall τ hτ hτz with rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ (hgt.trans h1)
  · refine h.isStrandWord_singleton hz hmt.1.le le_rfl hs hsz hgt hms.2 hreg
      fun τ hτ hτz h0 _ => (hall τ hτ hτz).resolve_left ?_
    rintro rfl
    exact lt_irrefl _ h0

end IsWindowArc

/-- A window with two layers, and regular levels otherwise, reads as the two slabs. -/
theorem isWordIn_pair {T : TangleB a c} {x₀ x₁ a' b' z z' : ℝ} {s s' : Slab RibbonCat.sig}
    (hz : a' < z) (hzz' : z < z') (hz' : z' < b') (hs : T.IsLayerAt x₀ x₁ z s)
    (hs' : T.IsLayerAt x₀ x₁ z' s')
    (hreg : ∀ y ∈ Icc a' b', y ≠ z → y ≠ z' → ∃ l, T.IsLevelWord x₀ x₁ y l) :
    T.IsWordIn x₀ x₁ a' b' [] [s, s'] := by
  refine ⟨[z, z'], [[s], [s']], ?_, ?_, ?_, rfl, fun y hy hny => ⟨?_, ?_⟩⟩
  · simp [hzz']
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨hz, hzz'.trans hz'⟩
    · rw [List.mem_singleton.1 hy]
      exact ⟨hz.trans hzz', hz'⟩
  · exact List.Forall₂.cons (isItemAt_nil_iff.2 ⟨s, hs, rfl⟩)
      (List.Forall₂.cons (isItemAt_nil_iff.2 ⟨s', hs', rfl⟩) List.Forall₂.nil)
  · exact hreg y hy (fun h => hny (by simp [h])) (fun h => hny (by simp [h]))
  · intro m hm
    exact absurd hm List.not_mem_nil

/-! ### The word of a window at a birth of critical points -/

/-- The word of a fold of a strand in a window: a cup and, above it, a cap that share a leg.
The strand is directed downwards when `s` holds, and it runs through the fold from left to
right when `d` holds. For `d = s` the cup lies on the left of the lower end of the strand and
the cap on the right of its upper end, and otherwise the cup lies on the right of the lower end
and the cap on the left of the upper end. -/
def zigzagWord (d s : Bool) : List (Slab RibbonCat.sig) :=
  if d = s then [⟨[], .cup d, [d]⟩, ⟨[d], .cap d, []⟩]
  else [⟨[!d], .cup d, []⟩, ⟨[], .cap d, [!d]⟩]

/-- A closed interval round a point of an open set of the line lies in the set. -/
private theorem exists_Icc_subset_of_isOpen {O : Set ℝ} (hO : IsOpen O) {t₀ : ℝ} (h : t₀ ∈ O)
    {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, η ≤ δ ∧ ∀ t ∈ Icc (t₀ - η) (t₀ + η), t ∈ O := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO t₀ h
  refine ⟨min δ (ρ / 2), lt_min hδ (half_pos hρ), min_le_left _ _, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have := min_le_right δ (ρ / 2)
  constructor <;> linarith [ht.1, ht.2]

/-- A condition that is open in the values of a jointly continuous function and holds at the
time `e` on a compact set of parameters holds on this set at all times close to `e`. -/
private theorem eventually_forall_mem_of_isCompact {α : Type*} [TopologicalSpace α]
    {φ : ℝ → ℝ → α} (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) {K : Set ℝ} (hK : IsCompact K)
    {O : Set α} (hO : IsOpen O) {e : ℝ} (h : ∀ t ∈ K, φ e t ∈ O) :
    ∀ᶠ u in 𝓝 e, ∀ t ∈ K, φ u t ∈ O :=
  hK.eventually_forall_of_forall_eventually fun t ht =>
    hφ.continuousAt.preimage_mem_nhds (hO.mem_nhds (h t ht))

/-- The parameters of a closed window inside the parameter interval of an arc, or of any window
of a closed curve, are parameters of the component. -/
private theorem mem_familyDomain_of_mem_window {κ : Fin a ⊕ Fin c} {t₁ δ t : ℝ}
    (hwin : κ.isLeft = true → 0 < t₁ - δ ∧ t₁ + δ < 1) (ht : t ∈ Icc (t₁ - δ) (t₁ + δ)) :
    t ∈ familyDomain κ := by
  cases κ with
  | inl i => exact ⟨by linarith [(hwin rfl).1, ht.1], by linarith [(hwin rfl).2, ht.2]⟩
  | inr j => exact mem_univ t

/-- **Birth and death of critical points of the height.** At a birth event of a family of
tangles, at an interior point of a component, all small windows round the point of the event
read, at the times close to the event at which the family is in Morse position, the empty word
or the word of a fold: of a cup and a cap with the sign of the horizontal velocity at the
event, on a strand that is directed downwards exactly when the third derivative of the height
at the event is negative. -/
theorem IsBirthEvent.isWordPairAt {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {k : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsBirthEvent G e k t₀)
    (hint : k.isLeft = true → 0 < t₀ ∧ t₀ < 1) :
    IsWordPairAt G e (projCurve G k e t₀) []
      (zigzagWord (decide (0 < (deriv (projCurve G k e) t₀).1))
        (decide ((iteratedDeriv 3 (projCurve G k e) t₀).2 < 0))) := by
  -- the abscissa and the height along the component
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ → ℝ, ∀ u t, X u t = ((G u).comp k t).1 :=
    ⟨fun u t => ((G u).comp k t).1, fun _ _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ → ℝ, ∀ u t, Z u t = ((G u).comp k t).2.2 :=
    ⟨fun u t => ((G u).comp k t).2.2, fun _ _ => rfl⟩
  have hXfun : ∀ u, X u = fun t => ((G u).comp k t).1 := fun u => funext (hX u)
  have hZfun : ∀ u, Z u = fun t => ((G u).comp k t).2.2 := fun u => funext (hZ u)
  have hXc : ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 p.2 := by
    have : (fun p : ℝ × ℝ => X p.1 p.2) = fun p => (familyCurve G k p.1 p.2).1 :=
      funext fun p => by rw [hX, comp_eq_familyCurve]
    rw [this]
    exact (hG.contDiff_familyCurve k).fst
  have hZc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 p.2 := by
    have : (fun p : ℝ × ℝ => Z p.1 p.2) = fun p => (familyCurve G k p.1 p.2).2.2 :=
      funext fun p => by rw [hZ, comp_eq_familyCurve]
    rw [this]
    exact (hG.contDiff_familyCurve k).snd.snd
  have hXd : ∀ u t, deriv (X u) t = (deriv ((G u).comp k) t).1 := fun u t => by
    rw [hXfun]
    exact ((G u).hasDerivAt_comp_fst k t).deriv
  have hZd : ∀ u t, deriv (Z u) t = (deriv ((G u).comp k) t).2.2 := fun u t => by
    rw [hZfun]
    exact (G u).deriv_comp_height k t
  have hZdd : ∀ u t, deriv (deriv (Z u)) t =
      iteratedDeriv 2 (fun τ => ((G u).comp k τ).2.2) t := fun u t => by
    rw [hZfun, iteratedDeriv_succ, iteratedDeriv_one]
  have hXcont : ∀ u, Continuous (X u) := fun u => (contDiff_family_apply hXc u).continuous
  have hZdiff : ∀ u, Differentiable ℝ (Z u) := fun u =>
    (contDiff_family_apply hZc u).differentiable (by simp)
  -- the data of the event
  obtain ⟨E, hEdef⟩ : ∃ E, E = (deriv (projCurve G k e) t₀).1 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = (iteratedDeriv 3 (projCurve G k e) t₀).2 := ⟨_, rfl⟩
  rw [← hEdef, ← hDdef]
  have hE : E ≠ 0 := by rw [hEdef]; exact h.deriv_fst_ne_zero
  have hD : D ≠ 0 := by rw [hDdef]; exact h.deriv3_ne_zero
  have hEX : deriv (X e) t₀ = E := by
    rw [hXd, hEdef, deriv_projCurve, ← comp_eq_familyCurve]
    rfl
  have h1 : deriv (Z e) t₀ = 0 := by
    rw [hZd, ← snd_deriv_projCurve]
    exact h.deriv_eq_zero
  have h2 : deriv (deriv (Z e)) t₀ = 0 := by
    rw [hZdd, ← snd_iteratedDeriv_projCurve]
    exact h.deriv2_eq_zero
  have h3 : deriv (deriv (deriv (Z e))) t₀ = D := by
    rw [hDdef, snd_iteratedDeriv_projCurve, hZfun, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hq1 : (projCurve G k e t₀).1 = X e t₀ := by
    rw [hX, comp_eq_familyCurve]
    rfl
  have hq2 : (projCurve G k e t₀).2 = Z e t₀ := by
    rw [hZ, comp_eq_familyCurve]
    rfl
  have hgcont : ∀ u, Continuous fun t => D * Z u t := fun u =>
    continuous_const.mul (hZdiff u).continuous
  have hderivg : ∀ u t, deriv (fun t => D * Z u t) t = D * deriv (Z u) t := fun u t =>
    deriv_const_mul _ (hZdiff u t)
  have hmono_of : ∀ u p q, (∀ t ∈ Ioo p q, 0 < D * deriv (Z u) t) →
      StrictMonoOn (fun t => D * Z u t) (Icc p q) := by
    intro u p q hpos
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hgcont u).continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [hderivg]
    exact hpos t ht
  have hanti_of : ∀ u p q, (∀ t ∈ Ioo p q, D * deriv (Z u) t < 0) →
      StrictAntiOn (fun t => D * Z u t) (Icc p q) := by
    intro u p q hneg
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hgcont u).continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [hderivg]
    exact hneg t ht
  have hcancel : ∀ u t t', D * Z u t = D * Z u t' ↔
      ((G u).comp k t).2.2 = ((G u).comp k t').2.2 := fun u t t' => by
    rw [hZ, hZ]
    exact mul_right_inj' hD
  have hinjZ : ∀ u p q, InjOn (fun t => D * Z u t) (Icc p q) →
      InjOn (fun t => ((G u).comp k t).2.2) (Icc p q) := by
    intro u p q hm t ht t' ht' htt'
    exact hm ht ht' ((hcancel u t t').2 htt')
  -- the window of parameters
  obtain ⟨δ₀, hδ₀, Hfold⟩ := exists_fold_window hZc h1 h2
    (by rw [h3]; exact mul_self_pos.2 hD : 0 < D * deriv (deriv (deriv (Z e))) t₀)
  obtain ⟨δw, hδw, hδw₀, hwinw⟩ := exists_window_radius hδ₀ hint
  obtain ⟨δ, hδ, hδle, hXmono, -⟩ := exists_monotone_window
    (F := fun p : ℝ × ℝ => X p.1 p.2) hXc (e := e) (t₀ := t₀)
    (by show deriv (X e) t₀ ≠ 0; rw [hEX]; exact hE) (O := univ) univ_mem hδw
  have hXm : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 < E * deriv (X u) t := by
    filter_upwards [hXmono] with u hu t ht
    have h' : 0 < deriv (X e) t₀ * deriv (X u) t := (hu t ht).2
    rwa [hEX] at h'
  have hwin : k.isLeft = true → 0 < t₀ - δ ∧ t₀ + δ < 1 := fun hk =>
    ⟨by linarith [(hwinw hk).1], by linarith [(hwinw hk).2]⟩
  have hdom : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ∈ familyDomain k := fun t ht =>
    mem_familyDomain_of_mem_window hwin ht
  obtain ⟨hEfold, hUfold⟩ := Hfold δ hδ (hδle.trans hδw₀.le)
  obtain ⟨r, hr, hloc⟩ := exists_eventually_proj_jet_window hG e hδ h.mem hwin h.alone
  -- at the time of the event the height is monotone on both sides of the point
  have hgL : StrictMonoOn (fun t => D * Z e t) (Icc (t₀ - δ) t₀) :=
    hmono_of e _ _ fun t ht => hEfold t ⟨ht.1.le, by linarith [ht.2]⟩ ht.2.ne
  have hgR : StrictMonoOn (fun t => D * Z e t) (Icc t₀ (t₀ + δ)) :=
    hmono_of e _ _ fun t ht => hEfold t ⟨by linarith [ht.1], ht.2.le⟩ ht.1.ne'
  refine ⟨r, hr, fun x₀ x₁ hx₀ hx₀' hx₁' hx₁ => ?_⟩
  rw [hq1] at hx₀ hx₀' hx₁' hx₁
  -- the parameters over the window
  obtain ⟨η, hη, hηδ, hηX⟩ := exists_Icc_subset_of_isOpen
    (O := {t : ℝ | x₀ < X e t ∧ X e t < x₁})
    ((isOpen_lt continuous_const (hXcont e)).inter (isOpen_lt (hXcont e) continuous_const))
    (t₀ := t₀) ⟨hx₀', hx₁'⟩ hδ
  have hgP' : D * Z e (t₀ - η) < D * Z e t₀ :=
    hgL ⟨by linarith, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
  have hgQ' : D * Z e t₀ < D * Z e (t₀ + η) :=
    hgR ⟨le_refl _, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨δ', hδ', hδ'r, hδ'Z⟩ := exists_Icc_subset_of_isOpen
    (O := {z : ℝ | D * Z e (t₀ - η) < D * z ∧ D * z < D * Z e (t₀ + η)})
    ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const))
    (t₀ := Z e t₀) ⟨hgP', hgQ'⟩ hr
  refine ⟨δ', hδ', fun a' b' ha' ha'' hb' hb'' => ?_⟩
  rw [hq2] at ha' ha'' hb' hb''
  have hDa := hδ'Z a' ⟨ha'.le, by linarith⟩
  have hDb := hδ'Z b' ⟨by linarith, hb''.le⟩
  have hmin : ∀ z ∈ Icc a' b', min (D * a') (D * b') ≤ D * z ∧
      D * z ≤ max (D * a') (D * b') := by
    intro z hz
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · have h1 : D * b' ≤ D * z := by nlinarith [hz.2]
      have h2 : D * z ≤ D * a' := by nlinarith [hz.1]
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
    · have h1 : D * a' ≤ D * z := by nlinarith [hz.1]
      have h2 : D * z ≤ D * b' := by nlinarith [hz.2]
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  -- the piece of the component outside the window
  have hoL : ∀ t ∈ Icc (t₀ - δ) (t₀ - η), D * Z e t < min (D * a') (D * b') := by
    intro t ht
    have : D * Z e t ≤ D * Z e (t₀ - η) :=
      hgL.monotoneOn ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩ ht.2
    exact lt_of_le_of_lt this (lt_min hDa.1 hDb.1)
  have hoR : ∀ t ∈ Icc (t₀ + η) (t₀ + δ), max (D * a') (D * b') < D * Z e t := by
    intro t ht
    have : D * Z e (t₀ + η) ≤ D * Z e t :=
      hgR.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1
    exact lt_of_lt_of_le (max_lt hDa.2 hDb.2) this
  have hgc2 : Continuous fun p : ℝ × ℝ => D * Z p.1 p.2 := continuous_const.mul hZc.continuous
  have E3 : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (t₀ - δ) (t₀ - η), D * Z u t < min (D * a') (D * b') :=
    eventually_forall_mem_of_isCompact (φ := fun u t => D * Z u t) hgc2 isCompact_Icc
      isOpen_Iio hoL
  have E4 : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (t₀ + η) (t₀ + δ), max (D * a') (D * b') < D * Z u t :=
    eventually_forall_mem_of_isCompact (φ := fun u t => D * Z u t) hgc2 isCompact_Icc
      isOpen_Ioi hoR
  have E5 : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (t₀ - η) (t₀ + η), x₀ < X u t ∧ X u t < x₁ :=
    eventually_forall_mem_of_isCompact (φ := X) hXc.continuous isCompact_Icc isOpen_Ioo hηX
  -- the window meets one piece of the component
  have hW : ∀ᶠ u in 𝓝 e, (G u).IsWindowArc x₀ x₁ a' b' k (t₀ - δ) (t₀ + δ) ∧
      InjOn (fun t => ((G u).comp k t).1) (Icc (t₀ - δ) (t₀ + δ)) := by
    filter_upwards [hloc, hXm, E3, E4, E5] with u hlocu hXu h3u h4u h5u
    refine ⟨⟨by linarith, hdom, fun j hj h0 h1 h2 h3 => ?_, fun t ht h2 h3 => ?_⟩, ?_⟩
    · have hd : dist (proj j.1) (projCurve G k e t₀) < r := by
        have hpq : projCurve G k e t₀ = (X e t₀, Z e t₀) := Prod.ext hq1 hq2
        rw [hpq]
        change dist ((j.1.1, j.1.2.2) : ℝ × ℝ) (X e t₀, Z e t₀) < r
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
        dsimp only
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨t, ht, rfl⟩ := hlocu j hj hd
      exact ⟨t, Ioo_subset_Icc_self ht, by rw [comp_eq_familyCurve]⟩
    · have hz := hmin ((G u).comp k t).2.2 ⟨h2, h3⟩
      rw [← hZ] at hz
      have hL : t₀ - η < t := by
        by_contra hcon
        exact absurd hz.1 (not_le.2 (h3u t ⟨ht.1, not_lt.1 hcon⟩))
      have hR : t < t₀ + η := by
        by_contra hcon
        exact absurd hz.2 (not_le.2 (h4u t ⟨not_lt.1 hcon, ht.2⟩))
      have := h5u t ⟨hL.le, hR.le⟩
      rw [hX] at this
      exact this
    · have : InjOn (X u) (Icc (t₀ - δ) (t₀ + δ)) := by
        rcases strictMonoOn_or_strictAntiOn_of_mul_deriv_pos (hXcont u) hXu with hm | ha
        · exact hm.injOn
        · exact ha.injOn
      rwa [hXfun] at this
  refine ⟨fun z hz hne => ?_, ?_⟩
  · -- the levels at the time of the event
    obtain ⟨We, hWe⟩ := hW.self_of_nhds
    refine We.exists_isLevelWord hz ?_ ?_ fun t ht t' ht' _ _ hx => hWe ht ht' hx
    · exact finite_level_of_injOn (t₁ := t₀) (t₂ := t₀) (hinjZ e _ _ hgL.injOn)
        (by rw [Icc_self]; exact injOn_singleton _ _) (hinjZ e _ _ hgR.injOn) z
    · intro t ht htz h0
      have hne' : t ≠ t₀ := by
        rintro rfl
        exact hne (by rw [hq2, hZ]; exact htz.symm)
      have := hEfold t ht hne'
      rw [hZd, h0, mul_zero] at this
      exact lt_irrefl _ this
  · -- the times near the event
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    obtain ⟨η₂, hη₂, hη₂δ, hη₂Z⟩ := exists_Icc_subset_of_isOpen
      (O := {t : ℝ | a' < Z e t ∧ Z e t < b'})
      ((isOpen_lt continuous_const (hZdiff e).continuous).inter
        (isOpen_lt (hZdiff e).continuous continuous_const)) (t₀ := t₀) ⟨ha'', hb'⟩ hδ
    have E7 : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (t₀ - η₂) (t₀ + η₂), a' < Z u t ∧ Z u t < b' :=
      eventually_forall_mem_of_isCompact (φ := Z) hZc.continuous isCompact_Icc isOpen_Ioo hη₂Z
    have E8 : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc (t₀ - δ) (t₀ - η₂) ∪ Icc (t₀ + η₂) (t₀ + δ),
        0 < D * deriv (Z u) t := by
      refine eventually_forall_mem_of_isCompact (φ := fun u t => D * deriv (Z u) t)
        (continuous_const.mul (contDiff_deriv_snd hZc).continuous)
        (isCompact_Icc.union isCompact_Icc) isOpen_Ioi fun t ht => ?_
      rcases ht with ht | ht
      · exact hEfold t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2])
      · exact hEfold t ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])
    filter_upwards [hW, hXm, hUfold, E3, E4, E7, E8] with u W' hXu hfold h3u h4u h7 h8 hmorse
    obtain ⟨W, hWinj⟩ := W'
    rcases hfold with hpos | ⟨t, ht, h0, h00⟩ |
      ⟨t₁, t₂, hPt₁, h12, ht₂Q, hd₁, hd₂, hdd₁, hdd₂, hposL, hnegM, hposR⟩
    · -- no critical point
      left
      have hm := hmono_of u _ _ fun t ht => hpos t (Ioo_subset_Icc_self ht)
      refine ⟨[], [], List.Pairwise.nil, fun z hz => absurd hz List.not_mem_nil,
        List.Forall₂.nil, rfl, fun z hz _ => ⟨?_, fun m hm => absurd hm List.not_mem_nil⟩⟩
      refine W.exists_isLevelWord hz ?_ ?_ fun t ht t' ht' _ _ hx => hWinj ht ht' hx
      · exact Set.Subsingleton.finite fun t ht t' ht' =>
          hinjZ u _ _ hm.injOn ht.1 ht'.1 (ht.2.trans ht'.2.symm)
      · intro t ht _ h0
        have := hpos t ht
        rw [hZd, h0, mul_zero] at this
        exact lt_irrefl _ this
    · -- a degenerate critical point: the family is not in Morse position
      exfalso
      refine hmorse.crit k t (hdom t (Ioo_subset_Icc_self ht)) ?_ ?_
      · rw [snd_deriv_projCurve, ← hZd]
        exact h0
      · rw [snd_iteratedDeriv_projCurve, ← hZdd]
        exact h00
    · -- two critical points: the fold
      right
      have ht₁I : t₁ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨hPt₁.le, by linarith⟩
      have ht₂I : t₂ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, ht₂Q.le⟩
      -- the critical points lie near `t₀`, at heights of the window
      have hnear : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), deriv (Z u) t = 0 →
          t ∈ Icc (t₀ - η₂) (t₀ + η₂) := by
        intro t ht h0
        by_contra hcon
        have hmem : t ∈ Icc (t₀ - δ) (t₀ - η₂) ∪ Icc (t₀ + η₂) (t₀ + δ) := by
          rcases lt_or_ge t (t₀ - η₂) with hlt | hge
          · exact Or.inl ⟨ht.1, hlt.le⟩
          · refine Or.inr ⟨?_, ht.2⟩
            by_contra hc
            exact hcon ⟨hge, (not_le.1 hc).le⟩
        have := h8 t hmem
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this
      have hz₁ := h7 t₁ (hnear t₁ ht₁I hd₁)
      have hz₂ := h7 t₂ (hnear t₂ ht₂I hd₂)
      -- the three monotone pieces of the height
      have hup₁ := hmono_of u (t₀ - δ) t₁ fun t ht => hposL t ⟨ht.1.le, ht.2⟩
      have hdown := hanti_of u t₁ t₂ hnegM
      have hup₂ := hmono_of u t₂ (t₀ + δ) fun t ht => hposR t ⟨ht.1, ht.2.le⟩
      have hlo : D * Z u (t₀ - δ) < D * Z u t₂ :=
        lt_of_lt_of_le (h3u _ ⟨le_refl _, by linarith⟩) (hmin _ ⟨hz₂.1.le, hz₂.2.le⟩).1
      have hhi : D * Z u t₁ < D * Z u (t₀ + δ) :=
        lt_of_le_of_lt (hmin _ ⟨hz₁.1.le, hz₁.2.le⟩).2 (h4u _ ⟨by linarith, le_refl _⟩)
      obtain ⟨⟨c₁, hc₁, hgc₁, hall₁⟩, c₂, hc₂, hgc₂, hall₂⟩ :=
        exists_level_of_fold (g := fun t => D * Z u t) (hgcont u).continuousOn hPt₁ h12 ht₂Q
          hup₁ hdown hup₂ hlo hhi
      have hc₁I : c₁ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith [hc₁.1], hc₁.2.le⟩
      have hc₂I : c₂ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨hc₂.1.le, by linarith [hc₂.2]⟩
      have hcz₁ : ((G u).comp k c₁).2.2 = ((G u).comp k t₁).2.2 := (hcancel u _ _).1 hgc₁
      have hcz₂ : ((G u).comp k c₂).2.2 = ((G u).comp k t₂).2.2 := (hcancel u _ _).1 hgc₂
      have hall₁' : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ),
          ((G u).comp k τ).2.2 = ((G u).comp k t₁).2.2 → τ = t₁ ∨ τ = c₁ :=
        fun τ hτ hτz => hall₁ τ hτ ((hcancel u _ _).2 hτz)
      have hall₂' : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ),
          ((G u).comp k τ).2.2 = ((G u).comp k t₂).2.2 → τ = t₂ ∨ τ = c₂ :=
        fun τ hτ hτz => hall₂ τ hτ ((hcancel u _ _).2 hτz)
      have hcd₁ : 0 < D * (deriv ((G u).comp k) c₁).2.2 := by
        rw [← hZd]
        exact hposR c₁ ⟨hc₁.1, hc₁.2.le⟩
      have hcd₂ : 0 < D * (deriv ((G u).comp k) c₂).2.2 := by
        rw [← hZd]
        exact hposL c₂ ⟨hc₂.1.le, hc₂.2⟩
      have hzI₁ : ((G u).comp k t₁).2.2 ∈ Icc a' b' := by
        rw [← hZ]
        exact ⟨hz₁.1.le, hz₁.2.le⟩
      have hzI₂ : ((G u).comp k t₂).2.2 ∈ Icc a' b' := by
        rw [← hZ]
        exact ⟨hz₂.1.le, hz₂.2.le⟩
      -- the other levels are regular
      have hregular : ∀ y ∈ Icc a' b', y ≠ ((G u).comp k t₁).2.2 → y ≠ ((G u).comp k t₂).2.2 →
          ∃ l, (G u).IsLevelWord x₀ x₁ y l := by
        intro y hy hy₁ hy₂
        refine W.exists_isLevelWord hy (finite_level_of_injOn (hinjZ u _ _ hup₁.injOn)
          (hinjZ u _ _ hdown.injOn) (hinjZ u _ _ hup₂.injOn) y) ?_
          fun t ht t' ht' _ _ hx => hWinj ht ht' hx
        intro t ht hty h0
        have ht₁ : t ≠ t₁ := by
          rintro rfl
          exact hy₁ hty.symm
        have ht₂ : t ≠ t₂ := by
          rintro rfl
          exact hy₂ hty.symm
        have hne0 : D * deriv (Z u) t ≠ 0 := by
          rcases lt_or_gt_of_ne ht₁ with hlt | hgt
          · exact (hposL t ⟨ht.1, hlt⟩).ne'
          · rcases lt_or_gt_of_ne ht₂ with hlt' | hgt'
            · exact (hnegM t ⟨hgt, hlt'⟩).ne
            · exact (hposR t ⟨hgt', ht.2⟩).ne'
        exact hne0 (by rw [hZd, h0, mul_zero])
      -- the velocities
      have hXt : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 < E * (deriv ((G u).comp k) t).1 :=
        fun t ht => by
          rw [← hXd]
          exact hXu t ht
      have hsx : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
          decide (0 < (deriv ((G u).comp k) t).1) = decide (0 < E) := fun t ht =>
        decide_eq_decide.2 (pos_iff_pos_of_mul_pos (hXt t ht)).symm
      have hsc₁ : decide ((deriv ((G u).comp k) c₁).2.2 < 0) = decide (D < 0) :=
        decide_eq_decide.2 (neg_iff_neg_of_mul_pos hcd₁).symm
      have hsc₂ : decide ((deriv ((G u).comp k) c₂).2.2 < 0) = decide (D < 0) :=
        decide_eq_decide.2 (neg_iff_neg_of_mul_pos hcd₂).symm
      have hreg₁ : (deriv ((G u).comp k) c₁).2.2 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hcd₁
        exact lt_irrefl _ hcd₁
      have hreg₂ : (deriv ((G u).comp k) c₂).2.2 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hcd₂
        exact lt_irrefl _ hcd₂
      -- the two critical points are nodes of the diagram
      have hnode : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ((G u).comp k t).2.2 ∈ Icc a' b' →
          deriv (Z u) t = 0 → ∀ top : Bool,
          (if top then deriv (deriv (Z u)) t < 0 else 0 < deriv (deriv (Z u)) t) →
          (G u).IsNode (proj ((G u).comp k t))
            (if top then .cap (decide (0 < E)) else .cup (decide (0 < E))) := by
        intro t ht hz h0 top hdd
        have hx : (deriv ((G u).comp k) t).1 ≠ 0 := fun hx0 => by
          have := hXt t ht
          rw [hx0, mul_zero] at this
          exact lt_irrefl _ this
        rw [hZdd] at hdd
        have := W.isTurn ht hz (by rw [← hZd]; exact h0) top hdd hx
          fun t' ht' _ hx' => hWinj ht' ht hx'
        rw [hsx t ht] at this
        cases top <;> exact this
      have hzlt : D * Z u t₂ < D * Z u t₁ :=
        hdown ⟨le_refl _, h12.le⟩ ⟨h12.le, le_refl _⟩ h12
      have hXlt : ∀ s t, s ∈ Icc (t₀ - δ) (t₀ + δ) → t ∈ Icc (t₀ - δ) (t₀ + δ) → s < t →
          (0 < E → ((G u).comp k s).1 < ((G u).comp k t).1) ∧
            (E < 0 → ((G u).comp k t).1 < ((G u).comp k s).1) := by
        intro s t hs ht hst
        rw [← hX, ← hX]
        constructor
        · intro hEpos
          have hm : StrictMonoOn (X u) (Icc (t₀ - δ) (t₀ + δ)) :=
            strictMonoOn_of_deriv_pos (convex_Icc _ _) (hXcont u).continuousOn fun τ hτ =>
              (pos_iff_pos_of_mul_pos (hXu τ (interior_subset hτ))).1 hEpos
          exact hm hs ht hst
        · intro hEneg
          have hm : StrictAntiOn (X u) (Icc (t₀ - δ) (t₀ + δ)) :=
            strictAntiOn_of_deriv_neg (convex_Icc _ _) (hXcont u).continuousOn fun τ hτ =>
              (neg_iff_neg_of_mul_pos (hXu τ (interior_subset hτ))).1 hEneg
          exact hm hs ht hst
      have h1c₁ : t₁ < c₁ := h12.trans hc₁.1
      have hc₂2 : c₂ < t₂ := hc₂.2.trans h12
      rcases lt_or_gt_of_ne hD with hDneg | hDpos
      · -- the strand is directed downwards: the cup lies at `t₁` and the cap at `t₂`
        have hg₁ : (G u).IsNode (proj ((G u).comp k t₁)) (.cup (decide (0 < E))) :=
          hnode t₁ ht₁I hzI₁ hd₁ false (pos_of_mul_neg_right hdd₁ hDneg.le)
        have hg₂ : (G u).IsNode (proj ((G u).comp k t₂)) (.cap (decide (0 < E))) :=
          hnode t₂ ht₂I hzI₂ hd₂ true ((neg_iff_neg_of_mul_pos hdd₂).1 hDneg)
        have hzz : ((G u).comp k t₁).2.2 < ((G u).comp k t₂).2.2 := by
          rw [← hZ, ← hZ]
          by_contra hcon
          have := mul_le_mul_of_nonpos_left (not_lt.1 hcon) hDneg.le
          linarith
        have hsD : decide (D < 0) = true := decide_eq_true hDneg
        rcases lt_or_gt_of_ne hE with hEneg | hEpos
        · have hsE : decide (0 < E) = false := decide_eq_false (not_lt.2 hEneg.le)
          have L₁ := W.isLayerAt_of_lt ht₁I hc₁I hzI₁ hcz₁ hall₁' hreg₁ hg₁
            ((hXlt t₁ c₁ ht₁I hc₁I h1c₁).2 hEneg)
          have L₂ := W.isLayerAt_of_gt ht₂I hc₂I hzI₂ hcz₂ hall₂' hreg₂ hg₂
            ((hXlt c₂ t₂ hc₂I ht₂I hc₂2).2 hEneg)
          rw [hsc₁, hsD, hsE] at L₁
          rw [hsc₂, hsD, hsE] at L₂
          rw [hsD, hsE]
          exact isWordIn_pair (by rw [← hZ]; exact hz₁.1) hzz (by rw [← hZ]; exact hz₂.2) L₁ L₂
            hregular
        · have hsE : decide (0 < E) = true := decide_eq_true hEpos
          have L₁ := W.isLayerAt_of_gt ht₁I hc₁I hzI₁ hcz₁ hall₁' hreg₁ hg₁
            ((hXlt t₁ c₁ ht₁I hc₁I h1c₁).1 hEpos)
          have L₂ := W.isLayerAt_of_lt ht₂I hc₂I hzI₂ hcz₂ hall₂' hreg₂ hg₂
            ((hXlt c₂ t₂ hc₂I ht₂I hc₂2).1 hEpos)
          rw [hsc₁, hsD, hsE] at L₁
          rw [hsc₂, hsD, hsE] at L₂
          rw [hsD, hsE]
          exact isWordIn_pair (by rw [← hZ]; exact hz₁.1) hzz (by rw [← hZ]; exact hz₂.2) L₁ L₂
            hregular
      · -- the strand is directed upwards: the cap lies at `t₁` and the cup at `t₂`
        have hg₁ : (G u).IsNode (proj ((G u).comp k t₁)) (.cap (decide (0 < E))) :=
          hnode t₁ ht₁I hzI₁ hd₁ true (neg_of_mul_neg_right hdd₁ hDpos.le)
        have hg₂ : (G u).IsNode (proj ((G u).comp k t₂)) (.cup (decide (0 < E))) :=
          hnode t₂ ht₂I hzI₂ hd₂ false ((pos_iff_pos_of_mul_pos hdd₂).1 hDpos)
        have hzz : ((G u).comp k t₂).2.2 < ((G u).comp k t₁).2.2 := by
          rw [← hZ, ← hZ]
          exact lt_of_mul_lt_mul_left hzlt hDpos.le
        have hsD : decide (D < 0) = false := decide_eq_false (not_lt.2 hDpos.le)
        have hregular' : ∀ y ∈ Icc a' b', y ≠ ((G u).comp k t₂).2.2 →
            y ≠ ((G u).comp k t₁).2.2 → ∃ l, (G u).IsLevelWord x₀ x₁ y l :=
          fun y hy h2 h1 => hregular y hy h1 h2
        rcases lt_or_gt_of_ne hE with hEneg | hEpos
        · have hsE : decide (0 < E) = false := decide_eq_false (not_lt.2 hEneg.le)
          have L₁ := W.isLayerAt_of_lt ht₁I hc₁I hzI₁ hcz₁ hall₁' hreg₁ hg₁
            ((hXlt t₁ c₁ ht₁I hc₁I h1c₁).2 hEneg)
          have L₂ := W.isLayerAt_of_gt ht₂I hc₂I hzI₂ hcz₂ hall₂' hreg₂ hg₂
            ((hXlt c₂ t₂ hc₂I ht₂I hc₂2).2 hEneg)
          rw [hsc₁, hsD, hsE] at L₁
          rw [hsc₂, hsD, hsE] at L₂
          rw [hsD, hsE]
          exact isWordIn_pair (by rw [← hZ]; exact hz₂.1) hzz (by rw [← hZ]; exact hz₁.2) L₂ L₁
            hregular'
        · have hsE : decide (0 < E) = true := decide_eq_true hEpos
          have L₁ := W.isLayerAt_of_gt ht₁I hc₁I hzI₁ hcz₁ hall₁' hreg₁ hg₁
            ((hXlt t₁ c₁ ht₁I hc₁I h1c₁).1 hEpos)
          have L₂ := W.isLayerAt_of_lt ht₂I hc₂I hzI₂ hcz₂ hall₂' hreg₂ hg₂
            ((hXlt c₂ t₂ hc₂I ht₂I hc₂2).1 hEpos)
          rw [hsc₁, hsD, hsE] at L₁
          rw [hsc₂, hsD, hsE] at L₂
          rw [hsD, hsE]
          exact isWordIn_pair (by rw [← hZ]; exact hz₂.1) hzz (by rw [← hZ]; exact hz₁.2) L₂ L₁
            hregular'

/-- A parameter of a component at which the point of the tangle lies strictly between the
faces of the box is an interior parameter. -/
private theorem mem_Ioo_of_height {G : ℝ → TangleB a c} {e : ℝ} {κ : Fin a ⊕ Fin c} {t₀ : ℝ}
    (ht : t₀ ∈ familyDomain κ)
    (hq : 0 < (projCurve G κ e t₀).2 ∧ (projCurve G κ e t₀).2 < (G e).height) :
    κ.isLeft = true → 0 < t₀ ∧ t₀ < 1 := by
  intro hk
  cases κ with
  | inl i =>
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl
      rcases ((G e).arc_zero_mem i).2.2.2 with h0 | h0
      · exact hq.1.ne' h0
      · exact hq.2.ne h0
    · rintro rfl
      rcases ((G e).arc_one_mem i).2.2.2 with h0 | h0
      · exact hq.1.ne' h0
      · exact hq.2.ne h0
  | inr j => exact absurd hk (by simp)

/-- **Birth and death of critical points of the height**, with the two zigzags: near a birth
event at a point strictly between the faces of the box, every small window round the point of
the event reads the empty word or a zigzag, the same of the two zigzags for all windows and all
times. -/
theorem IsBirthEvent.exists_isWordPairAt {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} {κ : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsBirthEvent G e κ t₀)
    (hq : 0 < (projCurve G κ e t₀).2 ∧ (projCurve G κ e t₀).2 < (G e).height) :
    ∃ x : Bool,
      IsWordPairAt G e (projCurve G κ e t₀) [] [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] ∨
      IsWordPairAt G e (projCurve G κ e t₀) [] [⟨[!x], .cup x, []⟩, ⟨[], .cap x, [!x]⟩] := by
  refine ⟨decide (0 < (deriv (projCurve G κ e) t₀).1), ?_⟩
  have key := h.isWordPairAt hG (mem_Ioo_of_height h.mem hq)
  unfold zigzagWord at key
  split_ifs at key with hds
  · exact Or.inl key
  · exact Or.inr key

end TangleB
