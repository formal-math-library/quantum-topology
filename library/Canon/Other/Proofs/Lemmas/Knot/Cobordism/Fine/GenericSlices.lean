import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieBetween
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RegularTimes

/-!
# Slices in general position

Where all pictures of the slices are in general position, any two drawings at the ends are joined
by relabellings along isotopies of the plane.

## Main results

* `LinkCobordism.IsSliceAt.isGeneric`;
* `LinkCobordism.exists_drawing_of_isGenericOver`;
* `LinkCobordism.MovieBetween.of_isGenericOver`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

open LinkHomology

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t : ℝ} {L : Link}

/-- A slice in general position as a picture is a link in general position. -/
theorem IsSliceAt.isGeneric (h : T.IsSliceAt t L) (hgen : T.IsGenericOver t univ) :
    L.IsGeneric := by
  obtain ⟨hone, htwo, hthree⟩ := hgen
  have hX : ∀ i s, ((L.curve i s, t) : SpaceTime) ∈
      {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ (univ : Set (ℝ × ℝ))} := fun i s =>
    ⟨h.1.ge (mem_iUnion.2 ⟨i, s, rfl⟩), rfl, mem_univ _⟩
  have htan : ∀ i s, ((deriv (L.curve i) s, (0 : ℝ)) : SpaceTime) ∈
      tangentSpan T.carrier (L.curve i s, t) := fun i s =>
    let ⟨_, _, hw⟩ := h.2 i s
    (mem_tangentSpan_of_isPositiveFrame T hw).2
  have hne : ∀ i s, ((deriv (L.curve i) s, (0 : ℝ)) : SpaceTime) ≠ 0 := fun i s h0 =>
    L.deriv_ne_zero i s (congrArg Prod.fst h0)
  have hds : ∀ i s, deriv (L.shadow i) s = shadowPoint (deriv (L.curve i) s, 0) := fun i s => by
    have hd := ((L.smooth i).differentiable (by simp) s).hasDerivAt
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)).deriv
  have hinj : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      ((L.curve p.1 p.2, t) : SpaceTime) = (L.curve q.1 q.2, t) → p = q := fun p q hp hq he => by
    obtain ⟨h₁, k, hk⟩ := L.eq_imp _ _ _ _ (congrArg Prod.fst he)
    obtain rfl : k = 0 := Link.sub_eq_zero_of_mem_Ico hp hq hk
    exact Prod.ext h₁ (by simpa using hk.symm)
  refine ⟨fun i s h0 => hne i s ((hone _ (hX i s)).2 _ (htan i s) rfl (hds i s ▸ h0)),
    fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hpq heq h0 => ?_⟩
  · rcases hthree _ (hX p.1 p.2) _ (hX q.1 q.2) _ (hX r.1 r.2) h₁ h₂ with e | e | e
    exacts [.inl (hinj p q hp hq e), .inr (.inl (hinj p r hp hr e)),
      .inr (.inr (hinj q r hq hr e))]
  · rw [hds, hds] at h0
    rcases htwo _ (hX p.1 p.2) _ (hX q.1 q.2) heq (fun e => hpq (hinj p q hp hq e)) _
      (htan p.1 p.2) _ (htan q.1 q.2) rfl rfl h0 with e | e
    exacts [hne _ _ e, hne _ _ e]

/-- At a time of general position inside the slab, the ends included, some code has a drawing on
the slice. -/
theorem exists_drawing_of_isGenericOver (ht : t ∈ Icc (0 : ℝ) 1) (hgen : T.IsGenericOver t univ) :
    ∃ (D : LinkDiagram) (L : Link), T.IsSliceAt t L ∧ Nonempty (D.Drawing L) := by
  have hreg : ∀ p ∈ T.carrier, p.2 = t → ¬ T.IsCriticalPoint p := fun p hp hpt =>
    (hgen.1 p ⟨hp, hpt, mem_univ _⟩).1
  obtain ⟨V, hV, hVs⟩ := T.exists_levelField_of_regular (I := {t}) isClosed_singleton
    (singleton_subset_iff.2 ht) hreg
  obtain ⟨L, hL⟩ := hV.exists_levelLink T.isCompact (mem_singleton t)
  have hs := hVs t L (mem_singleton t) hL
  have hg := hs.isGeneric hgen
  obtain ⟨C, _, P, hP⟩ := hg.exists_finite_crossingList
  obtain ⟨D, hD⟩ := LinkDiagram.exists_isProjectionOf hg hP
  exact ⟨D, L, hs, hD.nonempty_drawing⟩

/-- Through times of general position there is a movie of relabellings. -/
theorem MovieBetween.of_isGenericOver {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) : T.MovieBetween a b := by
  choose δ hδ hF using fun τ : Icc a b => T.exists_isSliceFamily_of_regular (hsub τ.2)
    fun p hp hpt => ((hgen τ τ.2).1 p ⟨hp, hpt, mem_univ _⟩).1
  obtain ⟨u, hu₀, hum, ⟨m, hm⟩, huc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab.le
    (c := fun τ : Icc a b => Subtype.val ⁻¹' Metric.ball (τ : ℝ) (δ τ))
    (fun τ => Metric.isOpen_ball.preimage continuous_subtype_val)
    fun τ _ => mem_iUnion.2 ⟨τ, Metric.mem_ball_self (hδ τ)⟩
  suffices ∀ n, (u n : ℝ) = a ∨ T.MovieBetween a (u n) from
    (this m).elim (fun h => absurd ((hm m le_rfl).symm.trans h) hab.ne') (hm m le_rfl ▸ ·)
  intro n
  induction n with
  | zero => exact .inl hu₀
  | succ n ih =>
    rcases eq_or_lt_of_le (Subtype.coe_le_coe.2 (hum n.le_succ)) with he | hlt
    · rwa [← he]
    obtain ⟨τ, hτ⟩ := huc n
    have hin : ∀ v ∈ Icc (u n : ℝ) (u (n + 1)), v ∈ Icc a b := fun v hv =>
      ⟨(u n).2.1.trans hv.1, hv.2.trans (u (n + 1)).2.2⟩
    obtain ⟨F, hFs⟩ := hF τ _ _ hlt fun v hv => by
      have hb : v ∈ Metric.ball (τ : ℝ) (δ τ) :=
        hτ (show (⟨v, hin v hv⟩ : Icc a b) ∈ Icc (u n) (u (n + 1)) from hv)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      exact ⟨⟨by linarith, by linarith⟩, hsub (hin v hv)⟩
    have hstep : T.MovieBetween (u n) (u (n + 1)) := .of_isSliceFamily hFs fun s hs =>
      (hFs.2 s hs).isGeneric (hgen _ (hin _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩))
    rcases ih with he | ih
    · rw [he] at hstep
      exact .inr hstep
    obtain ⟨D, L, hL, ⟨W⟩⟩ := T.exists_drawing_of_isGenericOver (hsub (u n).2)
      (hgen _ (u n).2)
    exact .inr (ih.trans hstep W hL)

end LinkCobordism

end Canon
