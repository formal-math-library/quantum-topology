import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CriticalTransport
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieBetween
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie

/-!
# Cobordisms that agree during a stretch of time

Cobordisms with the same positive frames at all points of a stretch of time have the same slices,
pieces and movies there.

## Main results

* `LinkCobordism.mem_carrier_iff_exists_frame`;
* `LinkHomology.Movie.nonempty_congr`, `LinkCobordism.MovieBetween.congr`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology

namespace LinkCobordism

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}

/-- The points of a cobordism are those with a positive frame. -/
theorem mem_carrier_iff_exists_frame {p : SpaceTime} :
    p ∈ T.carrier ↔ ∃ u v, T.IsPositiveFrame p u v := by
  refine ⟨fun hp => ?_, fun ⟨_, _, h⟩ => mem_carrier_of_isPositiveFrame T h⟩
  obtain ⟨v₀, v₁, hli, hspan, -⟩ := T.exists_curves hp
  have hv : v₀ ∈ tangentSpan T.carrier p ∧ v₁ ∈ tangentSpan T.carrier p := by
    rw [hspan]
    exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
  exact (T.isPositiveFrame_or_swap hp hv.1 hv.2 hli).elim (⟨_, _, ·⟩) (⟨_, _, ·⟩)

variable {a b : ℝ}
  (h : ∀ p u v, p.2 ∈ Icc a b → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v))
include h

theorem mem_carrier_congr {p : SpaceTime} (hp : p.2 ∈ Icc a b) :
    p ∈ T.carrier ↔ p ∈ T'.carrier := by
  simp [mem_carrier_iff_exists_frame, h p _ _ hp]

theorem isSliceAt_congr {t : ℝ} (ht : t ∈ Icc a b) {L : Link} :
    T.IsSliceAt t L ↔ T'.IsSliceAt t L := by
  have hset : {x | (x, t) ∈ T.carrier} = {x | (x, t) ∈ T'.carrier} :=
    Set.ext fun x => mem_carrier_congr h (p := (x, t)) ht
  exact and_congr (by rw [hset])
    (forall₂_congr fun i s => exists_congr fun w => and_congr_right fun _ => h _ _ _ ht)

variable {D D' : LinkDiagram} {L L' : Link}

/-- The sweeps of a stretch of time. -/
def sweepCongr (γ : T.Sweep a b L L') : T'.Sweep a b L L' where
  le := γ.le
  link := γ.link
  component := γ.component
  final := γ.final
  start_eq := γ.start_eq
  final_eq := γ.final_eq
  continuousOn := γ.continuousOn
  continuousOn_deriv := γ.continuousOn_deriv
  isSliceAt τ hτ := (isSliceAt_congr h hτ).1 (γ.isSliceAt τ hτ)

/-- The single critical point of a stretch between slices. -/
theorem hasOneCriticalPointOver_congr {centre : ℝ × ℝ} {radius : ℝ} (hab : a ≤ b)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hp : T.HasOneCriticalPointOver a b centre radius) :
    T'.HasOneCriticalPointOver a b centre radius := by
  simpa using hp.retime (α := 1) (β := 0) one_pos
    (fun x t ht => by simpa using (mem_carrier_congr h (p := (x, t)) ht).symm) hL hL'
    (by simpa using (isSliceAt_congr h (left_mem_Icc.2 hab)).1 hL)
    (by simpa using (isSliceAt_congr h (right_mem_Icc.2 hab)).1 hL')

theorem IsHandlePiece.congr {centre : ℝ × ℝ} {radius : ℝ}
    (hab : a ≤ b) {La Lb : Link} (hsa : T.IsSliceAt a La) (hsb : T.IsSliceAt b Lb)
    (hp : T.IsHandlePiece a b L centre radius) : T'.IsHandlePiece a b L centre radius := by
  obtain ⟨hr, hout, hheight, hball, hone⟩ := hp
  have hpiece : {q ∈ T'.carrier | q.1 ∈ cylinderOver (roundDisc centre radius) ∧ q.2 ∈ Icc a b} =
      {q ∈ T.carrier | q.1 ∈ cylinderOver (roundDisc centre radius) ∧ q.2 ∈ Icc a b} :=
    Set.ext fun q => and_congr_left fun hq => (mem_carrier_congr h hq.2).symm
  refine ⟨hr, fun τ hτ => ?_, by rwa [hpiece], by rwa [hpiece],
    hasOneCriticalPointOver_congr h hab hsa hsb hone⟩
  rw [← hout τ hτ]
  exact congrArg (· \ _) (Set.ext fun x => (mem_carrier_congr h (p := (x, τ)) hτ).symm)

theorem IsCirclePiece.congr (hab : a ≤ b) {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    (hp : T.IsCirclePiece a b V V') : T'.IsCirclePiece a b V V' := by
  obtain ⟨hs, centre, radius, hhandle, hrest⟩ := hp
  refine ⟨hs.imp (And.imp (isSliceAt_congr h (left_mem_Icc.2 hab)).1
      (isSliceAt_congr h (right_mem_Icc.2 hab)).1)
    (And.imp (isSliceAt_congr h (left_mem_Icc.2 hab)).1
      (isSliceAt_congr h (right_mem_Icc.2 hab)).1), centre, radius, ?_, hrest⟩
  rcases hs with hs | hs
  exacts [hhandle.congr h hab hs.1 hs.2, hhandle.congr h hab hs.1 hs.2]

theorem _root_.Canon.LinkHomology.MovieStep.IsSweptOut.congr (hab : a ≤ b)
    {step : MovieStep D D'} {V : D.Drawing L} {V' : D'.Drawing L'}
    (hs : step.IsSweptOut T a b V V') : step.IsSweptOut T' a b V V' := by
  have hL := (isSliceAt_congr h (left_mem_Icc.2 hab) (L := L)).1
  have hL' := (isSliceAt_congr h (right_mem_Icc.2 hab) (L := L')).1
  cases step with
  | relabel M =>
    obtain ⟨γ, W, hW⟩ := hs
    exact ⟨sweepCongr h γ, W, hW⟩
  | move m =>
    obtain ⟨c, r, ⟨hout, γ, hγ⟩, hd⟩ := hs
    exact ⟨c, r, ⟨hout, sweepCongr h γ, hγ⟩, hd⟩
  | unmove m =>
    obtain ⟨c, r, ⟨hout, γ, hγ⟩, hd⟩ := hs
    exact ⟨c, r, ⟨hout, sweepCongr h γ, hγ⟩, hd⟩
  | birth => exact ⟨⟨hL hs.1.1, hL' hs.1.2⟩, hs.2.congr h hab⟩
  | death => exact ⟨⟨hL hs.1.1, hL' hs.1.2⟩, hs.2.congr h hab⟩
  | saddle =>
    obtain ⟨⟨h₀, h₁⟩, c, r, hhandle, hno, hag, hold, hnew, hext⟩ := hs
    refine ⟨⟨hL h₀, hL' h₁⟩, c, r, hhandle.congr h hab h₀ h₁, hno, hag, hold, hnew,
      fun p hp hd ht => ?_⟩
    have hmem : ∀ x, ∀ t ∈ Icc a b, (x, 1 * t + 0) ∈ T'.carrier ↔ (x, t) ∈ T.carrier :=
      fun x t ht => by simpa using (mem_carrier_congr h (p := (x, t)) ht).symm
    have ht' : p.2 ∈ Ioo a b :=
      ⟨ht.1.lt_of_ne fun e => (e ▸ hL h₀).not_isCriticalPoint hp,
        ht.2.lt_of_ne fun e => (e.symm ▸ hL' h₁).not_isCriticalPoint hp⟩
    simpa using not_isLocalExtrOn_retime one_pos hmem ht' (hext p
      ((isCriticalPoint_retime_iff one_pos hmem ht').1 (by simpa using hp)) hd ht)

omit h

/-- A movie in a stretch of time where two cobordisms agree is a movie of both. -/
theorem _root_.Canon.LinkHomology.Movie.nonempty_congr {V : D.Drawing L} {V' : D'.Drawing L'}
    (J : Movie T a V b V')
    (h : ∀ p u v, p.2 ∈ Icc a b → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)) :
    Nonempty (Movie T' a V b V') := by
  induction J with
  | nil _ => exact ⟨.nil _⟩
  | cons init step lt hs hsw ih =>
    obtain ⟨K⟩ := ih fun p u v hp => h p u v ⟨hp.1, hp.2.trans lt.le⟩
    have hle := init.le
    exact ⟨K.cons step lt ((isSliceAt_congr h ⟨hle.trans lt.le, le_rfl⟩).1 hs)
      (hsw.congr (fun p u v hp => h p u v ⟨hle.trans hp.1, hp.2⟩) lt.le)⟩

/-- Stretches with a movie depend on the surface during them only. -/
theorem MovieBetween.congr (hm : T.MovieBetween a b) (hab : a ≤ b)
    (h : ∀ p u v, p.2 ∈ Icc a b → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)) :
    T'.MovieBetween a b := fun _ _ V _ _ V' ha hb =>
  let ⟨J⟩ := hm _ _ V _ _ V' ((isSliceAt_congr h (left_mem_Icc.2 hab)).2 ha)
    ((isSliceAt_congr h (right_mem_Icc.2 hab)).2 hb)
  J.nonempty_congr h

end LinkCobordism

end Canon
