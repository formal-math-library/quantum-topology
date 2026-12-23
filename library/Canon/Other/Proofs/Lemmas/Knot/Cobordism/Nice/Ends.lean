import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Defs

/-!
# The pictures at the ends

A diffeomorphism of space-time that fixes an end of the slab pointwise and preserves the slab keeps
general position of the picture at that end. Niceness depends on the carrier only.

## Main results

* `LinkCobordism.IsGenericOver.map_end`;
* `LinkCobordism.IsNice.congr`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

namespace EndFixed

/-- At a fixed end the differential keeps horizontality. -/
theorem fderiv_snd_eq_zero_iff {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e.symm)
    (hslab : ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t = 0 ∨ t = 1)
    (hfix : ∀ y, e (y, t) = (y, t)) (x : EuclideanSpace ℝ (Fin 3)) (u : SpaceTime) :
    (fderiv ℝ e (x, t) u).2 = 0 ↔ u.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases lt_trichotomy u.2 0 with hu | hu | hu
    · have := fderiv_rising he he' hslab ht hfix x (u := -u) (by simpa using hu)
      simp [h] at this
    · exact hu
    · exact absurd h (fderiv_rising he he' hslab ht hfix x hu).ne'
  · rw [show u = (u.1, 0) from Prod.ext rfl h, fderiv_horizontal (he _) hfix]

end EndFixed

namespace LinkCobordism

variable {L₀ L₁ : Link} {S T : LinkCobordism L₀ L₁}

/-- General position at an end survives a diffeomorphism fixing that end. -/
theorem IsGenericOver.map_end {t : ℝ} (h : S.IsGenericOver t univ) (ht : t = 0 ∨ t = 1)
    {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e) (he' : Differentiable ℝ e.symm)
    (hslab : ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1)
    (hfix : ∀ y, e (y, t) = (y, t)) (hT : T.carrier = e '' S.carrier) :
    T.IsGenericOver t univ := by
  have hback : ∀ p : SpaceTime, p.2 = t → e.symm p = p := fun p hp => by
    rw [Equiv.symm_apply_eq, show p = (p.1, t) from Prod.ext rfl hp, hfix]
  have mem : ∀ p : SpaceTime, p.2 = t → (p ∈ T.carrier ↔ p ∈ S.carrier) := fun p hp => by
    rw [hT, mem_image_equiv, hback p hp]
  have span : ∀ p : SpaceTime, p.2 = t → ∀ v : SpaceTime,
      (v ∈ tangentSpan T.carrier p ∧ v.2 = 0 ↔ v ∈ tangentSpan S.carrier p ∧ v.2 = 0) := by
    intro p hp v
    rw [hT, mem_tangentSpan_image_iff he he', hback p hp]
    refine and_congr_left fun hv => ?_
    rw [show v = (v.1, 0) from Prod.ext rfl hv, show p = (p.1, t) from Prod.ext rfl hp,
      EndFixed.fderiv_horizontal (he' _) fun y => e.symm_apply_eq.2 (hfix y).symm]
  have crit : ∀ p : SpaceTime, p.2 = t → T.IsCriticalPoint p → S.IsCriticalPoint p := by
    rintro p hp ⟨hpT, hv⟩
    refine ⟨(mem p hp).1 hpT, fun v hvS => ?_⟩
    have hv' : fderiv ℝ e p v ∈ tangentSpan T.carrier p := by
      rw [hT, mem_tangentSpan_image_iff he he', hback p hp]
      have := EndFixed.fderiv_symm_fderiv he he' p v
      rw [show e p = p from (e.symm_apply_eq.1 (hback p hp)).symm] at this
      rwa [this]
    have h2 := hv _ hv'
    rw [show p = (p.1, t) from Prod.ext rfl hp] at h2
    exact (EndFixed.fderiv_snd_eq_zero_iff he he' hslab ht hfix p.1 v).1 h2
  obtain ⟨hreg, hcross, htriple⟩ := h
  refine ⟨fun p ⟨hp, hpt, _⟩ => ?_, fun p ⟨hp, hpt, _⟩ q ⟨hq, hqt, _⟩ hs hne => ?_,
    fun p ⟨hp, hpt, _⟩ q ⟨hq, hqt, _⟩ r ⟨hr, hrt, _⟩ =>
      htriple p ⟨(mem p hpt).1 hp, hpt, trivial⟩ q ⟨(mem q hqt).1 hq, hqt, trivial⟩
        r ⟨(mem r hrt).1 hr, hrt, trivial⟩⟩
  · obtain ⟨hc, hv⟩ := hreg p ⟨(mem p hpt).1 hp, hpt, trivial⟩
    exact ⟨fun h => hc (crit p hpt h),
      fun v hvT h2 h3 => hv v ((span p hpt v).1 ⟨hvT, h2⟩).1 h2 h3⟩
  · exact fun v hv w hw h1 h2 =>
      hcross p ⟨(mem p hpt).1 hp, hpt, trivial⟩ q ⟨(mem q hqt).1 hq, hqt, trivial⟩ hs hne v
        ((span p hpt v).1 ⟨hv, h1⟩).1 w ((span q hqt w).1 ⟨hw, h2⟩).1 h1 h2

/-- A diffeomorphism that fixes both ends and preserves the slab preserves inner times. -/
lemma snd_mem_Ioo_iff {e : SpaceTime ≃ SpaceTime}
    (hends : ∀ x, e (x, 0) = (x, 0) ∧ e (x, 1) = (x, 1))
    (hslab : ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) (p : SpaceTime) :
    (e p).2 ∈ Ioo (0 : ℝ) 1 ↔ p.2 ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ t, (∀ x, e (x, t) = (x, t)) → ((e p).2 = t ↔ p.2 = t) := fun t ht => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg Prod.snd (e.injective (show e p = e ((e p).1, t) by
        rw [ht]; exact Prod.ext rfl h))
    · rw [show p = (p.1, t) from Prod.ext rfl h, ht]
  rw [← Icc_sdiff_both, Set.mem_sdiff, Set.mem_sdiff, hslab, mem_insert_iff, mem_insert_iff,
    mem_singleton_iff, mem_singleton_iff, key 0 fun x => (hends x).1, key 1 fun x => (hends x).2]

/-- Niceness depends on the carrier only. -/
theorem IsNice.congr (h : S.IsNice) (hT : T.carrier = S.carrier) : T.IsNice := by
  obtain ⟨c, pos, h1, h2, h3, h4, h5⟩ := S
  obtain ⟨c', pos', g1, g2, g3, g4, g5⟩ := T
  dsimp only at hT
  subst c'
  have hp : ∀ p f, IsParamAt (LinkCobordism.mk c pos' g1 g2 g3 g4 g5) p f →
      IsParamAt (LinkCobordism.mk c pos h1 h2 h3 h4 h5) p f := fun p f h =>
    ⟨h.contDiffAt, h.apply_zero, h.injective, h.eventually_mem⟩
  have hl : ∀ p n f, IsLevelCurveAt (LinkCobordism.mk c pos' g1 g2 g3 g4 g5) p n f →
      IsLevelCurveAt (LinkCobordism.mk c pos h1 h2 h3 h4 h5) p n f := fun p n f h =>
    ⟨h.contDiffAt, h.apply_zero, h.deriv_ne, h.eventually_mem, h.time_eq⟩
  refine ⟨h.generic_zero, h.generic_one,
    fun p a f b => h.critical_cubic p a f (hp p f b), fun p a b => ?_,
    fun p a f b => h.cross_cap p a f (hp p f b),
    fun p a b => h.degenerate_critical p a b, fun p a q b c d e => h.over_critical p a q b c d e,
    fun p f a => h.cusp p f (hl p 2 f a),
    fun p q f g a b => h.contact p q f g (hl p 3 f a) (hl q 3 g b)⟩
  obtain ⟨u, v, w, x⟩ := h.vertical_critical p a b
  exact ⟨u, v, fun f hf => w f (hl p 1 f hf), x⟩

end LinkCobordism

end Canon
