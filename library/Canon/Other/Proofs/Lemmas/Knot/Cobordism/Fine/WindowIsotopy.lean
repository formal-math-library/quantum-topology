import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieBetween
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy

/-!
# Isotopies of windows and general position

An isotopy that keeps all times and rests outside a window inside the slab carries a cobordism to
one with the frames pushed forward. General position of a slice survives diffeomorphisms of
space-time that keep all times and move the points over one point of the plane as one.

## Main results

* `LinkCobordism.IsWindowIsotopy.trans`, `LinkCobordism.IsWindowIsotopy.exists_image`;
* `LinkCobordism.IsGenericOver.image`, `LinkCobordism.IsGenericOver.union`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {S T : LinkCobordism L₀ L₁}

namespace IsWindowIsotopy

variable {a b a' b' : ℝ} {F G : ℝ → SpaceTime ≃ SpaceTime}

/-- An isotopy of a window is one of every larger window. -/
theorem mono (h : IsWindowIsotopy a b F) (ha : a' ≤ a) (hb : b ≤ b') :
    IsWindowIsotopy a' b' F :=
  ⟨h.contDiff, h.contDiff_symm, h.map_zero, h.snd_eq,
    fun s p hp => h.eq_self s p fun hp' => hp ⟨ha.trans_lt hp'.1, hp'.2.trans_le hb⟩⟩

/-- Isotopies of one window compose. -/
theorem trans (h : IsWindowIsotopy a b F) (h' : IsWindowIsotopy a b G) :
    IsWindowIsotopy a b fun s => (F s).trans (G s) where
  contDiff := h'.contDiff.comp (contDiff_fst.prodMk h.contDiff)
  contDiff_symm := h.contDiff_symm.comp (contDiff_fst.prodMk h'.contDiff_symm)
  map_zero := by simp [h.map_zero, h'.map_zero]
  snd_eq s p := (h'.snd_eq s _).trans (h.snd_eq s p)
  eq_self s p hp := by simp [h.eq_self s p hp, h'.eq_self s p hp]

/-- Inside the slab the image of a cobordism under the end of such an isotopy is a cobordism with
the frames pushed forward. -/
theorem exists_image (h : IsWindowIsotopy a b F) (ha : 0 ≤ a) (hb : b ≤ 1)
    (T : LinkCobordism L₀ L₁) :
    ∃ T' : LinkCobordism L₀ L₁, T'.carrier = F 1 '' T.carrier ∧
      ∀ p u v, T.IsPositiveFrame p u v →
        T'.IsPositiveFrame (F 1 p) (fderiv ℝ (F 1) p u) (fderiv ℝ (F 1) p v) := by
  have hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1) := fun s x =>
    ⟨h.eq_self s _ fun h0 => ha.not_gt h0.1, h.eq_self s _ fun h1 => hb.not_gt h1.2⟩
  have hslab : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun s p => by
    rw [h.snd_eq]
  obtain ⟨-, -, -, -, -, -, -, hpos⟩ := isIsotopicRelBoundary_map T F h.contDiff h.contDiff_symm
    h.map_zero hends hslab
  exact ⟨T.map (F 1) (contDiff_apply_one h.contDiff) (contDiff_symm_apply_one h.contDiff_symm)
    (hends 1) (hslab 1), rfl, fun p u v hp => by
      simp only [map, pushforward, Equiv.symm_apply_apply, EndFixed.fderiv_symm_fderiv
        ((contDiff_apply_one h.contDiff).differentiable (by simp))
        ((contDiff_symm_apply_one h.contDiff_symm).differentiable (by simp))]
      exact hp⟩

end IsWindowIsotopy

namespace IsGenericOver

variable {τ : ℝ} {U W : Set (ℝ × ℝ)}

/-- General position is a condition on each point of the plane. -/
theorem union (h : T.IsGenericOver τ U) (h' : T.IsGenericOver τ W) :
    T.IsGenericOver τ (U ∪ W) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨fun p ⟨hp, hpt, hpU⟩ => hpU.elim (fun e => h1 p ⟨hp, hpt, e⟩)
      (fun e => h1' p ⟨hp, hpt, e⟩),
    fun p ⟨hp, hpt, hpU⟩ q ⟨hq, hqt, _⟩ hs hne => ?_,
    fun p ⟨hp, hpt, hpU⟩ q ⟨hq, hqt, _⟩ r ⟨hr, hrt, _⟩ hs hs' => ?_⟩
  · rcases hpU with e | e
    exacts [h2 p ⟨hp, hpt, e⟩ q ⟨hq, hqt, hs ▸ e⟩ hs hne,
      h2' p ⟨hp, hpt, e⟩ q ⟨hq, hqt, hs ▸ e⟩ hs hne]
  · rcases hpU with e | e
    exacts [h3 p ⟨hp, hpt, e⟩ q ⟨hq, hqt, hs ▸ e⟩ r ⟨hr, hrt, hs' ▸ e⟩ hs hs',
      h3' p ⟨hp, hpt, e⟩ q ⟨hq, hqt, hs ▸ e⟩ r ⟨hr, hrt, hs' ▸ e⟩ hs hs']

/-- General position over a set is general position over its subsets. -/
theorem mono (h : T.IsGenericOver τ U) (hW : W ⊆ U) : T.IsGenericOver τ W :=
  ⟨fun p ⟨hp, hpt, e⟩ => h.1 p ⟨hp, hpt, hW e⟩,
    fun p ⟨hp, hpt, e⟩ q ⟨hq, hqt, e'⟩ => h.2.1 p ⟨hp, hpt, hW e⟩ q ⟨hq, hqt, hW e'⟩,
    fun p ⟨hp, hpt, e⟩ q ⟨hq, hqt, e'⟩ r ⟨hr, hrt, e''⟩ =>
      h.2.2 p ⟨hp, hpt, hW e⟩ q ⟨hq, hqt, hW e'⟩ r ⟨hr, hrt, hW e''⟩⟩

/-- A diffeomorphism of space-time that keeps the times and moves the points over one point of the
plane at the time as one carries general position along. -/
theorem image (h : S.IsGenericOver τ U) {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e.symm) (htime : ∀ z, (e z).2 = z.2) {g : ℝ × ℝ ≃ ℝ × ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ g.symm)
    (hsh : ∀ z : SpaceTime, z.2 = τ → shadowPoint (e z) = g (shadowPoint z))
    (hT : T.carrier = e '' S.carrier) : T.IsGenericOver τ (g '' U) := by
  let π : SpaceTime →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)
  have htime' : ∀ z u, (fderiv ℝ e z u).2 = u.2 := fun z u => by
    have h1 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp z
      (he z).hasFDerivAt
    rw [show (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) ∘ e =
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ from funext htime] at h1
    exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L u)
      (h1.unique (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt)
  have hshadow : ∀ z u : SpaceTime, z.2 = τ → u.2 = 0 →
      shadowPoint (fderiv ℝ e z u) = fderiv ℝ g (shadowPoint z) (shadowPoint u) := fun z u hz hu => by
    have hline : HasDerivAt (fun r : ℝ => z + r • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
    have h1 := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((he z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
    have h2 := (hg (π z)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline) (by simp)
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
    exact hsh _ (by simp [hz, hu])
  have hback : ∀ p : SpaceTime, p ∈ T.carrier → p.2 = τ → shadowPoint p ∈ g '' U →
      e.symm p ∈ S.carrier ∧ (e.symm p).2 = τ ∧ shadowPoint (e.symm p) ∈ U := by
    rintro p hp hpt ⟨x, hx, hxp⟩
    obtain ⟨q, hq, rfl⟩ := hT ▸ hp
    rw [htime] at hpt
    rw [hsh q hpt] at hxp
    simpa [hq, hpt] using g.injective hxp ▸ hx
  have hspan : ∀ {p u : SpaceTime}, u ∈ tangentSpan T.carrier p →
      fderiv ℝ e.symm p u ∈ tangentSpan S.carrier (e.symm p) ∧
        (fderiv ℝ e.symm p u).2 = u.2 ∧
        fderiv ℝ e (e.symm p) (fderiv ℝ e.symm p u) = u := fun {p u} hu => by
    have hinv := EndFixed.fderiv_fderiv_symm he he' p u
    refine ⟨(mem_tangentSpan_image_iff he he').1 (hT ▸ hu), ?_, hinv⟩
    conv_rhs => rw [← hinv, htime']
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun p ⟨hp, hpt, hpU⟩ => ?_, fun p ⟨hp, hpt, hpU⟩ q ⟨hq, hqt, hqU⟩ hs hne => ?_,
    fun p ⟨hp, hpt, hpU⟩ q ⟨hq, hqt, hqU⟩ r ⟨hr, hrt, hrU⟩ hs hs' => ?_⟩
  · obtain ⟨hS, hSt, hSU⟩ := hback p hp hpt hpU
    obtain ⟨hreg, hvert⟩ := h1 _ ⟨hS, hSt, hSU⟩
    refine ⟨fun hc => hreg ⟨hS, fun w hw => ?_⟩, fun v hv hv2 hv0 => ?_⟩
    · rw [← htime' (e.symm p)]
      refine hc.2 _ ?_
      rw [hT, mem_tangentSpan_image_iff he he']
      have := EndFixed.fderiv_symm_fderiv he he' (e.symm p) w
      rw [Equiv.apply_symm_apply] at this
      rwa [this]
    · obtain ⟨hw, hw2, hinv⟩ := hspan hv
      have hd := hshadow _ _ hSt (hw2.trans hv2)
      rw [hinv, hv0] at hd
      have h0 := EndFixed.fderiv_symm_fderiv hg hg' (shadowPoint (e.symm p))
        (shadowPoint (fderiv ℝ e.symm p v))
      rw [← hd, map_zero] at h0
      rw [← hinv, hvert _ hw (hw2.trans hv2) h0.symm, map_zero]
  · obtain ⟨hS, hSt, hSU⟩ := hback p hp hpt hpU
    obtain ⟨hS', hSt', hSU'⟩ := hback q hq hqt hqU
    have hs₀ : shadowPoint (e.symm p) = shadowPoint (e.symm q) := g.injective <| by
      rw [← hsh _ hSt, ← hsh _ hSt', Equiv.apply_symm_apply, Equiv.apply_symm_apply, hs]
    intro v hv w hw hv2 hw2 hcr
    obtain ⟨hv', hv2', hvi⟩ := hspan hv
    obtain ⟨hw', hw2', hwi⟩ := hspan hw
    have dv := hshadow _ _ hSt (hv2'.trans hv2)
    have dw := hshadow _ _ hSt' (hw2'.trans hw2)
    rw [hvi] at dv
    rw [hwi, ← hs₀] at dw
    set L := fderiv ℝ g (shadowPoint (e.symm p))
    have hdet : ∀ a b : ℝ × ℝ, Link.planeCross (L a) (L b) =
        Link.planeCross (L (1, 0)) (L (0, 1)) * Link.planeCross a b := fun a b => by
      have ex : ∀ a : ℝ × ℝ, L a = a.1 • L (1, 0) + a.2 • L (0, 1) := fun a => by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [ex a, ex b]
      simp [Link.planeCross]
      ring
    have hne0 : Link.planeCross (L (1, 0)) (L (0, 1)) ≠ 0 := fun h0 => by
      obtain ⟨a, ha⟩ : ∃ a, L a = (1, 0) := ⟨_, EndFixed.fderiv_apply_fderiv_symm hg hg' _ _⟩
      obtain ⟨b, hb⟩ : ∃ b, L b = (0, 1) := ⟨_, EndFixed.fderiv_apply_fderiv_symm hg hg' _ _⟩
      have := hdet a b
      rw [ha, hb, h0, zero_mul] at this
      simp [Link.planeCross] at this
    rw [dv, dw, hdet, mul_eq_zero, or_iff_right hne0] at hcr
    exact (h2 _ ⟨hS, hSt, hSU⟩ _ ⟨hS', hSt', hSU'⟩ hs₀ (fun e' => hne (e.symm.injective e')) _ hv'
      _ hw' (hv2'.trans hv2) (hw2'.trans hw2) hcr).imp (fun h0 => by rw [← hvi, h0, map_zero])
      fun h0 => by rw [← hwi, h0, map_zero]
  · obtain ⟨hS, hSt, hSU⟩ := hback p hp hpt hpU
    obtain ⟨hS', hSt', hSU'⟩ := hback q hq hqt hqU
    obtain ⟨hS'', hSt'', hSU''⟩ := hback r hr hrt hrU
    have hcan : ∀ {y z : SpaceTime}, (e.symm y).2 = τ → (e.symm z).2 = τ →
        shadowPoint y = shadowPoint z → shadowPoint (e.symm y) = shadowPoint (e.symm z) :=
      fun hy hz hyz => g.injective <| by
        rw [← hsh _ hy, ← hsh _ hz, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hyz]
    simpa [e.symm.injective.eq_iff] using h3 _ ⟨hS, hSt, hSU⟩ _ ⟨hS', hSt', hSU'⟩ _
      ⟨hS'', hSt'', hSU''⟩ (hcan hSt hSt' hs) (hcan hSt hSt'' hs')

end IsGenericOver

end Canon.LinkCobordism
