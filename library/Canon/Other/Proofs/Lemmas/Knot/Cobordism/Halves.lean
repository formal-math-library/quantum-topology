import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarIsotopy

/-!
# Cobordisms made of two halves

A cobordism has two given cobordisms as halves when it is the first at double speed until one
half and the second from there on, orientations included. Neither need be collared. An isotopy
of a half that is fixed near its ends is one of the whole.

## Main definitions

* `LinkCobordism.HasHalves`: the lower and the upper half of a cobordism.

## Main results

* `LinkCobordism.hasHalves_stack`: a stack has the stacked cobordisms as halves;
* `LinkCobordism.HasHalves.exists_isotopic`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ L₂ : Link} {T : LinkCobordism L₀ L₂} {S S₂ : LinkCobordism L₀ L₁}
  {S' S₂' : LinkCobordism L₁ L₂}

/-- The cobordism `T` is `S` at double speed in the lower half of the slab and `S'` in the upper,
orientations included. -/
def HasHalves (T : LinkCobordism L₀ L₂) (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    Prop :=
  T.carrier = (fun p => (p.1, p.2 / 2)) '' S.carrier ∪
      (fun p => (p.1, (1 + p.2) / 2)) '' S'.carrier ∧
    (∀ p u v, S.IsPositiveFrame p u v →
      T.IsPositiveFrame (p.1, p.2 / 2) (u.1, u.2 / 2) (v.1, v.2 / 2)) ∧
    ∀ p u v, S'.IsPositiveFrame p u v →
      T.IsPositiveFrame (p.1, (1 + p.2) / 2) (u.1, u.2 / 2) (v.1, v.2 / 2)

/-- A stack has the stacked cobordisms as its halves. -/
theorem hasHalves_stack (hS : S.IsCollared) (hS' : S'.IsCollared) :
    (stack S S' hS hS').HasHalves S S' := by
  refine ⟨?_, fun p u v h => .inl ?_, fun p u v h => .inr ?_⟩
  · show stackCarrier S S' = _
    simp only [stackCarrier]
    congr 1 <;> refine image_congr fun p _ => ?_
    · show (p.1, (p.2 + 0) / 2) = _
      rw [add_zero]
    · show (p.1, (p.2 + 1) / 2) = _
      rw [add_comm]
  all_goals
    simp only [rescale_apply, stretch_apply]
    ring_nf
    exact h

/-- The image of a cobordism carries the images of its positive frames. -/
theorem isPositiveFrame_map_apply (T : LinkCobordism L₀ L₂) {e : SpaceTime ≃ SpaceTime}
    (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm)
    (hends : ∀ x, e (x, 0) = (x, 0) ∧ e (x, 1) = (x, 1))
    (hslab : ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) {p u v : SpaceTime}
    (h : T.IsPositiveFrame p u v) :
    (T.map e he he' hends hslab).IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v) := by
  simpa only [map, pushforward, Equiv.symm_apply_apply, EndFixed.fderiv_symm_fderiv
    (he.differentiable (by simp)) (he'.differentiable (by simp))] using h

/-- An isotopy run at double speed in one half, rescaling back. -/
theorem halved_apply (a : ℝ) (F : ℝ → SpaceTime ≃ SpaceTime) (p : SpaceTime) :
    halved a F 1 (p.1, (a + p.2) / 2) = ((F 1 p).1, (a + (F 1 p).2) / 2) := by
  refine (rescale a).injective ?_
  simp only [halved, Equiv.trans_apply, Equiv.apply_symm_apply, rescale_apply]
  rw [show 2 * ((a + p.2) / 2) - a = p.2 by ring]
  exact Prod.ext rfl (by ring)

/-- The differential of an isotopy run at double speed in one half. -/
theorem fderiv_halved_apply {a : ℝ} {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : Differentiable ℝ (F 1)) (p u : SpaceTime) :
    fderiv ℝ (halved a F 1) (p.1, (a + p.2) / 2) (u.1, u.2 / 2) =
      ((fderiv ℝ (F 1) p u).1, (fderiv ℝ (F 1) p u).2 / 2) := by
  have h := stretch_fderiv_halved (a := a) hF (p.1, (a + p.2) / 2) (u.1, u.2 / 2)
  rw [rescale_apply, stretch_apply, stretch_apply,
    show 2 * ((a + p.2) / 2) - a = p.2 by ring, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  exact Prod.ext (congrArg (fun q : SpaceTime => q.1) h :)
    (by linarith [(congrArg (fun q : SpaceTime => q.2) h :)])

/-- Isotopies of the two halves fixed near their ends make one of the whole. -/
theorem HasHalves.exists_isotopic (h : T.HasHalves S S') (hS : S.IsIsotopicRelCollars S₂)
    (hS' : S'.IsIsotopicRelCollars S₂') :
    ∃ T' : LinkCobordism L₀ L₂, T.IsIsotopicRelBoundary T' ∧ T'.HasHalves S₂ S₂' := by
  obtain ⟨F, hF, hG, h0, ⟨ε, hε, hfix⟩, himg, hpos⟩ := hS
  obtain ⟨F', hF', hG', h0', ⟨ε', hε', hfix'⟩, himg', hpos'⟩ := hS'
  obtain ⟨hcar, hlow, hup⟩ := h
  let H : ℝ → SpaceTime ≃ SpaceTime := fun s => (halved 0 F s).trans (halved 1 F' s)
  have hH : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => H q.1 q.2 :=
    (contDiff_halved hF').comp (contDiff_fst.prodMk (contDiff_halved hF))
  have hH' : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (H q.1).symm q.2 :=
    (contDiff_halved_symm hG).comp (contDiff_fst.prodMk (contDiff_halved_symm hG'))
  have hid : ∀ s p, p.2 ≤ 0 ∨ 1 / 2 ≤ p.2 → halved 0 F s p = p := fun s p hp =>
    halved_eq_self hfix fun hm => by rcases hp with hp | hp <;> linarith [hm.1, hm.2]
  have hid' : ∀ s p, p.2 ≤ 1 / 2 ∨ 1 ≤ p.2 → halved 1 F' s p = p := fun s p hp =>
    halved_eq_self hfix' fun hm => by rcases hp with hp | hp <;> linarith [hm.1, hm.2]
  have hends : ∀ s x, H s (x, 0) = (x, 0) ∧ H s (x, 1) = (x, 1) := fun s x => by
    simp [H, hid s (x, 0) (.inl le_rfl), hid' s (x, 0) (.inl (by norm_num)),
      hid s (x, 1) (.inr (by norm_num)), hid' s (x, 1) (.inr le_rfl)]
  have hslab : ∀ s p, (H s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := by
    have key : ∀ (e : SpaceTime ≃ SpaceTime), (∀ p : SpaceTime, p.2 ∉ Icc (0 : ℝ) 1 → e p = p) →
        ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun e he p => by
      by_cases hp : p.2 ∈ Icc (0 : ℝ) 1
      · refine iff_of_true (by_contra fun hq => ?_) hp
        rw [e.injective (he _ hq)] at hq
        exact hq hp
      · rw [he p hp]
    refine fun s => key (H s) fun p hp => ?_
    simp only [mem_Icc, not_and_or, not_le] at hp
    have h₀ : halved 0 F s p = p :=
      hid s p (hp.imp le_of_lt fun hh => by linarith)
    simp [H, h₀, hid' s p (hp.imp (fun hh => by linarith) le_of_lt)]
  refine ⟨_, isIsotopicRelBoundary_map T H hH hH' ?_ hends hslab, ?_⟩
  · ext p <;> simp [H, halved, h0, h0']
  have hdF := (contDiff_apply_one hF).differentiable (by simp)
  have hdF' := (contDiff_apply_one hF').differentiable (by simp)
  have hd : Differentiable ℝ (halved 0 F 1) :=
    (contDiff_apply_one (contDiff_halved hF)).differentiable (by simp)
  have hd' : Differentiable ℝ (halved 1 F' 1) :=
    (contDiff_apply_one (contDiff_halved hF')).differentiable (by simp)
  have hfst : ∀ p : SpaceTime, p ∈ S.carrier →
      H 1 (p.1, p.2 / 2) = ((F 1 p).1, (F 1 p).2 / 2) := fun p hp => by
    have e : halved 0 F 1 (p.1, p.2 / 2) = ((F 1 p).1, (F 1 p).2 / 2) := by
      simpa using halved_apply 0 F p
    have hm : F 1 p ∈ S₂.carrier := himg ▸ mem_image_of_mem _ hp
    rw [Equiv.trans_apply, e]
    exact hid' 1 _ (.inl (show (F 1 p).2 / 2 ≤ 1 / 2 by linarith [(S₂.mem_slab _ hm).2]))
  have hsnd : ∀ p : SpaceTime, p ∈ S'.carrier →
      H 1 (p.1, (1 + p.2) / 2) = ((F' 1 p).1, (1 + (F' 1 p).2) / 2) := fun p hp => by
    rw [Equiv.trans_apply, hid 1 (p.1, (1 + p.2) / 2)
      (.inr (show 1 / 2 ≤ (1 + p.2) / 2 by linarith [(S'.mem_slab _ hp).1])), halved_apply]
  refine ⟨?_, fun q u v hq => ?_, fun q u v hq => ?_⟩
  · show H 1 '' T.carrier = _
    rw [hcar, image_union, ← himg, ← himg', ← image_comp, ← image_comp, ← image_comp,
      ← image_comp]
    exact congrArg₂ (· ∪ ·) (image_congr hfst) (image_congr hsnd)
  · have hs := isPositiveFrame_symm hdF ((contDiff_symm_apply_one hG).differentiable (by simp))
      himg hpos hq
    have hp := mem_carrier_of_isPositiveFrame S hs
    obtain ⟨p, rfl⟩ := (F 1).surjective q
    rw [Equiv.symm_apply_apply] at hs hp
    have key : ∀ w : SpaceTime, fderiv ℝ (H 1) (p.1, p.2 / 2)
        ((fderiv ℝ (F 1).symm (F 1 p) w).1, (fderiv ℝ (F 1).symm (F 1 p) w).2 / 2) =
          (w.1, w.2 / 2) := fun w => by
      have hev : (halved 1 F' 1 : SpaceTime → SpaceTime) =ᶠ[𝓝 (halved 0 F 1 (p.1, p.2 / 2))]
          id := by
        refine eventually_of_mem ((isOpen_lt continuous_snd continuous_const).mem_nhds
          (show (halved 0 F 1 (p.1, p.2 / 2)).2 < (1 + ε') / 2 from ?_))
          fun r hr => halved_eq_self hfix' fun hm => ?_
        · have e : halved 0 F 1 (p.1, p.2 / 2) = ((F 1 p).1, (F 1 p).2 / 2) := by
            simpa using halved_apply 0 F p
          rw [e]
          linarith [(S₂.mem_slab _ (mem_carrier_of_isPositiveFrame S₂ hq)).2]
        · have : r.2 < (1 + ε') / 2 := hr
          linarith [hm.1]
      rw [show (H 1 : SpaceTime → SpaceTime) = halved 1 F' 1 ∘ halved 0 F 1 from rfl,
        fderiv_comp _ (hd' _) (hd _), hev.fderiv_eq, fderiv_id]
      have := fderiv_halved_apply (a := 0) hdF p (fderiv ℝ (F 1).symm (F 1 p) w)
      rw [EndFixed.fderiv_apply_fderiv_symm hdF
        ((contDiff_symm_apply_one hG).differentiable (by simp))] at this
      simpa using this
    have := (isPositiveFrame_map_apply T (e := H 1) (contDiff_apply_one hH)
      (contDiff_symm_apply_one hH') (hends 1) (hslab 1) (hlow _ _ _ hs))
    rwa [key, key, hfst p hp] at this
  · have hs := isPositiveFrame_symm hdF' ((contDiff_symm_apply_one hG').differentiable (by simp))
      himg' hpos' hq
    have hp := mem_carrier_of_isPositiveFrame S' hs
    obtain ⟨p, rfl⟩ := (F' 1).surjective q
    rw [Equiv.symm_apply_apply] at hs hp
    have key : ∀ w : SpaceTime, fderiv ℝ (H 1) (p.1, (1 + p.2) / 2)
        ((fderiv ℝ (F' 1).symm (F' 1 p) w).1, (fderiv ℝ (F' 1).symm (F' 1 p) w).2 / 2) =
          (w.1, w.2 / 2) := fun w => by
      have hev : (halved 0 F 1 : SpaceTime → SpaceTime) =ᶠ[𝓝 (p.1, (1 + p.2) / 2)] id :=
        eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (1 - ε) / 2 < (1 + p.2) / 2 by linarith [(S'.mem_slab _ hp).1]))
          fun r (hr : (1 - ε) / 2 < r.2) => halved_eq_self hfix fun hm => by linarith [hm.2]
      rw [show (H 1 : SpaceTime → SpaceTime) = halved 1 F' 1 ∘ halved 0 F 1 from rfl,
        fderiv_comp _ (hd' _) (hd _), hev.fderiv_eq, hev.self_of_nhds, fderiv_id]
      have := fderiv_halved_apply (a := 1) hdF' p (fderiv ℝ (F' 1).symm (F' 1 p) w)
      rw [EndFixed.fderiv_apply_fderiv_symm hdF'
        ((contDiff_symm_apply_one hG').differentiable (by simp))] at this
      simpa using this
    have := (isPositiveFrame_map_apply T (e := H 1) (contDiff_apply_one hH)
      (contDiff_symm_apply_one hH') (hends 1) (hslab 1) (hup _ _ _ hs))
    rwa [key, key, hsnd p hp] at this

end Canon.LinkCobordism

end
