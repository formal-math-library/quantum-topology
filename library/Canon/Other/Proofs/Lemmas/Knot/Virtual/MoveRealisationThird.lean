import Canon.Other.Proofs.Lemmas.Knot.Virtual.CellularUnique
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MoveRealisationSecond
import Canon.Other.Proofs.Lemmas.Knot.Virtual.TrianglePush
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Gauss

/-!
# A third move made by an isotopy

A third move on the Gauss diagram of a cellular link is made by an isotopy: its three crossings
bound a triangle of the projection, whose side on the top strand slides across it to beyond the
opposite crossing, where it crosses the other two strands in the other order.

## Main results

* `Canon.GaussDiagram.FollowsParameters.slide`: places may slide in disjoint windows;
* `Canon.GaussDiagram.IsGaussDiagramOf.exists_isotopic_of_thirdMove`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- Two numbers with no integer between them have one floor. -/
theorem floor_eq_of_forall_segment_ne_int {d d' : ℝ}
    (h : ∀ l ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, (1 - l) * d + l * d' ≠ k) : ⌊d⌋ = ⌊d'⌋ := by
  have key : ∀ {a b : ℝ}, (∀ z ∈ Icc a b, ∀ k : ℤ, z ≠ k) → a ≤ b → ⌊a⌋ = ⌊b⌋ := fun {a b} h hab =>
    (Int.floor_le_floor hab).eq_of_not_lt fun hlt => by
      refine h ⌊b⌋ ⟨?_, Int.floor_le b⟩ ⌊b⌋ rfl
      have h1 : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ (⌊b⌋ : ℝ) := Int.cast_le.2 hlt
      push_cast at h1
      linarith [Int.lt_floor_add_one a]
  have hseg : ∀ z ∈ uIcc d d', ∀ k : ℤ, z ≠ k := fun z hz k e => by
    rw [← segment_eq_uIcc, segment_eq_image] at hz
    obtain ⟨l, hl, hlz⟩ := hz
    exact h l hl k (by simpa [← e] using hlz)
  rcases le_total d d' with hle | hle
  · exact key (uIcc_of_le hle ▸ hseg) hle
  · exact (key (uIcc_of_ge hle ▸ hseg) hle).symm

namespace GaussDiagram

variable {G : GaussDiagram} {n : ℕ} {u w : Fin G.numArrows × Bool → Fin n × ℝ}

/-- Places at the same parameters are followed as well. -/
theorem FollowsParameters.congr_sameParam (hu : G.FollowsParameters u)
    (h : ∀ x, SameParam (u x) (w x)) : G.FollowsParameters w := by
  have hgap : ∀ x y, circleGap (w x).2 (w y).2 = circleGap (u x).2 (u y).2 := fun x y => by
    obtain ⟨-, k, hk⟩ := h x
    obtain ⟨-, l, hl⟩ := h y
    rw [hk, hl, circleGap_add_int_left, circleGap_add_int_right]
  refine ⟨fun x y e => hu.eq_of_sameParam _ _ ((h x).trans (e.trans (h y).symm)),
    fun x => by rw [← (h _).1, ← (h _).1, hu.next_component], fun x z hz => ?_, ?_⟩
  · rw [hgap, hgap]
    exact hu.next_le x z (by rwa [← (h _).1, ← (h _).1] at hz)
  · rw [hu.numEmptyCircles_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i => by simp only [← (h _).1])

/-- Places that slide in disjoint windows shorter than a turn, keeping their order in each, are
followed as well. -/
theorem FollowsParameters.slide {ι : Type*} (hu : G.FollowsParameters u) (p : ι → Fin n × ℝ)
    (δ ℓ : ι → ℝ) {ρ : ℝ} (hδ : ∀ c, δ c = 1 ∨ δ c = -1) (hℓ : ∀ c, ℓ c + 2 * ρ < 1)
    (hdisj : ∀ c c', c ≠ c' → ∀ s ∈ Icc (-ρ) (ℓ c + ρ), ∀ s' ∈ Icc (-ρ) (ℓ c' + ρ),
      ¬SameParam ((p c).1, (p c).2 + δ c * s) ((p c').1, (p c').2 + δ c' * s'))
    (φ : ι → ℝ → ℝ) (hφ : ∀ c, StrictMono (φ c))
    (hw : ∀ x, (w x = u x ∧
        ∀ c, ∀ s ∈ Icc (-ρ) (ℓ c + ρ), ¬SameParam (u x) ((p c).1, (p c).2 + δ c * s)) ∨
      ∃ c, ∃ s ∈ Icc (-ρ) (ℓ c + ρ), φ c s ∈ Icc (-ρ) (ℓ c + ρ) ∧
        u x = ((p c).1, (p c).2 + δ c * s) ∧ w x = ((p c).1, (p c).2 + δ c * φ c s)) :
    G.FollowsParameters w := by
  have hcomp : ∀ x, (w x).1 = (u x).1 := fun x => by
    rcases hw x with ⟨e, -⟩ | ⟨c, s, -, -, e, e'⟩
    · rw [e]
    · rw [e, e']
  have hmix : ∀ {c : ι} {s s' l : ℝ}, s ∈ Icc (-ρ) (ℓ c + ρ) → s' ∈ Icc (-ρ) (ℓ c + ρ) →
      l ∈ Icc (0 : ℝ) 1 → (1 - l) * s + l * s' ∈ Icc (-ρ) (ℓ c + ρ) := fun hs hs' hl =>
    convex_Icc _ _ hs hs' (by linarith [hl.2]) hl.1 (sub_add_cancel _ _)
  have hwin : ∀ {c : ι} {s s' : ℝ}, s ∈ Icc (-ρ) (ℓ c + ρ) → s' ∈ Icc (-ρ) (ℓ c + ρ) →
      SameParam ((p c).1, (p c).2 + δ c * s) ((p c).1, (p c).2 + δ c * s') → s = s' := by
    rintro c s s' hs hs' ⟨-, k, hk⟩
    simp only at hk
    have hk' : (k : ℝ) = δ c * (s' - s) := by linarith
    have habs : |s' - s| < 1 := abs_lt.2
      ⟨by linarith [hs.2, hs'.1, hℓ c], by linarith [hs'.2, hs.1, hℓ c]⟩
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (Int.cast_lt.1 (show ((|k| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) by
      rw [Int.cast_abs, hk', Int.cast_one]
      rcases hδ c with e | e <;> rw [e] <;> simpa [abs_sub_comm] using habs))
    rw [hk0, Int.cast_zero] at hk'
    rcases hδ c with e | e <;> rw [e] at hk' <;> linarith
  refine hu.congr_floor (fun x y h => ?_) hcomp fun x y hc hne => ?_
  · rcases hw x with ⟨e, hx⟩ | ⟨c, s, hs, ht, e, e'⟩ <;>
      rcases hw y with ⟨f, hy⟩ | ⟨c', s', hs', ht', f, f'⟩
    · rw [e, f] at h
      exact hu.eq_of_sameParam _ _ h
    · rw [e, f'] at h
      exact absurd h (hx c' _ ht')
    · rw [e', f] at h
      exact absurd h.symm (hy c _ ht)
    · rw [e', f'] at h
      obtain rfl : c = c' := by_contra fun hcc => hdisj c c' hcc _ ht _ ht' h
      obtain rfl := (hφ c).injective (hwin ht ht' h)
      exact hu.eq_of_sameParam _ _ (by rw [e, f]; exact ⟨rfl, 0, by simp⟩)
  rcases hw x with ⟨e, hx⟩ | ⟨c, s, hs, ht, e, e'⟩ <;>
    rcases hw y with ⟨f, hy⟩ | ⟨c', s', hs', ht', f, f'⟩
  · rw [e, f]
  · refine floor_eq_of_forall_segment_ne_int fun l hl k hk => hx c' _ (hmix hs' ht' hl) ⟨?_, k, ?_⟩
    · simp only [hc, f]
    · simp only [e, f, f'] at hk ⊢
      linarith
  · refine floor_eq_of_forall_segment_ne_int fun l hl k hk =>
      hy c _ (hmix hs ht hl) ⟨?_, -k, ?_⟩
    · simp only [← hc, e]
    · simp only [e, e', f] at hk ⊢
      push_cast
      linarith
  · rcases eq_or_ne c c' with rfl | hcc
    · rw [e, f, e', f']
      have hss : s ≠ s' := fun h => hne (hu.eq_of_sameParam _ _ (by
        rw [e, f, h]; exact ⟨rfl, 0, by simp⟩))
      refine floor_eq_of_forall_segment_ne_int fun l hl k hk => ?_
      simp only at hk
      have hz := hwin (hmix hs ht hl) (hmix hs' ht' hl) ⟨rfl, k, by simp only; linarith⟩
      have hl' : 0 < 1 - l ∨ 0 < l := by
        rcases hl.1.eq_or_lt with h | h
        exacts [.inl (by linarith), .inr h]
      rcases hss.lt_or_gt with h | h <;> rcases hl' with h' | h' <;>
        nlinarith [hφ c h, hl.1, hl.2]
    · refine floor_eq_of_forall_segment_ne_int fun l hl k hk =>
        hdisj c c' hcc _ (hmix hs ht hl) _ (hmix hs' ht' hl) ⟨?_, k, ?_⟩
      · rw [e, f] at hc
        exact hc
      · simp only [e, e', f, f'] at hk ⊢
        linarith

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}
  {v : Fin G.numArrows × Bool → Fin L.numComponents × ℝ}

/-- An edge that leaves the place of an end towards a neighbour, in either direction. -/
theorem FollowsParameters.exists_edge_dir (hF : G.FollowsParameters v)
    (hdouble : ∀ p, L.IsDoublePoint p ↔ ∃ x, SameParam (v x) p) {x y : Fin G.numArrows × Bool}
    (d : Bool) (hxy : if d then G.next x = y else G.next y = x) (hne : x ≠ y) :
    ∃ ℓ, 0 < ℓ ∧ ℓ < 1 ∧ SameParam (v y) ((v x).1, (v x).2 + (if d then 1 else -1) * ℓ) ∧
      ∀ u ∈ Ioo 0 ℓ, ¬L.IsDoublePoint ((v x).1, (v x).2 + (if d then 1 else -1) * u) := by
  cases d
  · simp only [Bool.false_eq_true, if_false] at hxy ⊢
    obtain ⟨ℓ, hℓ, hℓ1, ⟨hj, k, hk⟩, hno⟩ := hF.exists_edge hdouble hxy hne.symm
    simp only at hj hk
    refine ⟨ℓ, hℓ, hℓ1, ⟨hj.symm, -k, by push_cast; linarith⟩, fun u hu hd => ?_⟩
    refine hno (ℓ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (L.isDoublePoint_congr
      (p := ((v x).1, (v x).2 + -1 * u)) ⟨hj, k, ?_⟩ hd)
    simp only
    linarith
  · simp only [if_true] at hxy ⊢
    obtain ⟨ℓ, hℓ, hℓ1, hs, hno⟩ := hF.exists_edge hdouble hxy hne
    exact ⟨ℓ, hℓ, hℓ1, by rwa [one_mul], fun u hu => by rw [one_mul]; exact hno u hu⟩

/-- At the crossing of an arrow there are coordinates with either strand first; their sign is
that of the arrow with the upper strand first. -/
theorem exists_crossingMap_arrow (hL : L.IsGeneric) (hF : G.FollowsParameters v)
    (harr : ∀ c, L.shadow (v (c, true)).1 (v (c, true)).2 =
        L.shadow (v (c, false)).1 (v (c, false)).2 ∧
      L.height (v (c, false)).1 (v (c, false)).2 < L.height (v (c, true)).1 (v (c, true)).2 ∧
      (G.isPositive c = true ↔ IsPositiveFrame
        (S.orientation.orient (L.shadow (v (c, true)).1 (v (c, true)).2))
        (planeFrame (L.shadowVelocity (v (c, true)).1 (v (c, true)).2)
          (L.shadowVelocity (v (c, false)).1 (v (c, false)).2))))
    (c : Fin G.numArrows) (β : Bool) {p q : Fin L.numComponents × ℝ}
    (hp : SameParam (v (c, β)) p) (hq : SameParam (v (c, !β)) q) :
    ∃ ψ R, L.IsCrossingMap p q ψ R ∧ (IsPositiveMapAt ψ 0 ↔ G.isPositive c = β) := by
  have key : ∀ {p q : Fin L.numComponents × ℝ}, SameParam (v (c, true)) p →
      SameParam (v (c, false)) q →
      ∃ ψ R, L.IsCrossingMap p q ψ R ∧ (IsPositiveMapAt ψ 0 ↔ G.isPositive c = true) := by
    intro p q hp hq
    obtain ⟨ψ, R, hψ⟩ := hL.exists_isCrossingMap
      ((L.shadow_eq_of_sameParam hp).symm.trans ((harr c).1.trans (L.shadow_eq_of_sameParam hq)))
      fun h => by simpa using hF.eq_of_sameParam _ _ (hp.trans (h.trans hq.symm))
    refine ⟨ψ, R, hψ, ?_⟩
    rw [hψ.isPositiveMapAt_iff, ← L.shadow_eq_of_sameParam hp,
      ← L.shadowVelocity_eq_of_sameParam hp, ← L.shadowVelocity_eq_of_sameParam hq]
    exact (harr c).2.2.symm
  cases β
  · obtain ⟨ψ, R, hψ, hsign⟩ := key hq hp
    refine ⟨ψ ∘ Prod.swap, R, hψ.swap, ?_⟩
    have := hψ.isPositiveMapAt_swap
    rw [hsign] at this
    revert this
    cases G.isPositive c <;> simp
  · exact key hp hq

/-- The two conditions of a third move give the directions of the lower sides from the signs. -/
theorem thirdMove_turns : ∀ o₁ o₂ o₃ a b c : Bool, (o₂ = o₃ ↔ a = b) → (o₁ = o₂ ↔ b = c) →
    if o₁ then (o₂ = true ↔ ((b = true) ↔ c = o₁)) ∧ (o₃ = true ↔ ((a = true) ↔ c = o₁))
    else (o₃ = true ↔ ((a = true) ↔ c = o₁)) ∧ (o₂ = true ↔ ((b = true) ↔ c = o₁)) := by
  intro o₁ o₂ o₃ a b c
  cases o₁ <;> cases o₂ <;> cases o₃ <;> cases a <;> cases b <;> cases c <;> simp

/-- The values of the swap of a third move. -/
theorem triangleSwap_apply (G : GaussDiagram) {a b c : Fin G.numArrows} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    G.triangleSwap a b c (a, true) = (b, true) ∧ G.triangleSwap a b c (b, true) = (a, true) ∧
      G.triangleSwap a b c (a, false) = (c, true) ∧ G.triangleSwap a b c (c, true) = (a, false) ∧
      G.triangleSwap a b c (b, false) = (c, false) ∧ G.triangleSwap a b c (c, false) = (b, false) ∧
      ∀ e : Fin G.numArrows × Bool, e.1 ≠ a → e.1 ≠ b → e.1 ≠ c → G.triangleSwap a b c e = e := by
  have := LinkDiagram.triangleVisits_apply hab hbc hac
  unfold LinkDiagram.triangleVisits at this
  unfold triangleSwap
  exact this

/-- A third move read from the arrow met first on the top strand: the three neighbourhoods and
the directions, which the signs determine. -/
theorem IsThirdMove.exists_normal {H : GaussDiagram} (h : G.IsThirdMove H) :
    ∃ (x y z : Fin G.numArrows) (o d₁ d₂ : Bool) (σ : Equiv.Perm (Fin G.numArrows × Bool)),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.next (x, true) = (y, true) ∧
      (if d₁ then G.next (x, false) = (z, o) else G.next (z, o) = (x, false)) ∧
      (if d₂ then G.next (y, false) = (z, !o) else G.next (z, !o) = (y, false)) ∧
      (d₁ = true ↔ ((G.isPositive y = true) ↔ G.isPositive z = o)) ∧
      (d₂ = true ↔ ((G.isPositive x = true) ↔ G.isPositive z = o)) ∧
      σ (x, true) = (y, true) ∧ σ (y, true) = (x, true) ∧
      σ (x, false) = (z, o) ∧ σ (z, o) = (x, false) ∧
      σ (y, false) = (z, !o) ∧ σ (z, !o) = (y, false) ∧
      (∀ e, e.1 ≠ x → e.1 ≠ y → e.1 ≠ z → σ e = e) ∧ σ * σ = 1 ∧
      IsIso { G with next := σ * G.next * σ } H := by
  obtain ⟨tm, tb, mb, h₁, h₂, h₃, oT, oM, oB, hT, hM, hB, hs₁, hs₂, hiso⟩ := h
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, hval⟩ := G.triangleSwap_apply h₁ h₂ h₃
  have hσσ : G.triangleSwap tm tb mb * G.triangleSwap tm tb mb = 1 :=
    Equiv.ext fun e => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      exact G.triangleSwap_involutive h₁ h₂ h₃ e
  have hd := thirdMove_turns oT oM oB _ _ _ hs₁ hs₂
  cases oT
  · simp only [Bool.false_eq_true, if_false] at hd hT
    exact ⟨tb, tm, mb, false, oB, oM, _, h₁.symm, h₂, h₃, hT, hB, by simpa using hM, hd.1, hd.2,
      e₂, e₁, e₅, e₆, by simpa using e₃, by simpa using e₄, fun e a b c => hval e b a c, hσσ, hiso⟩
  · simp only [if_true] at hd hT
    exact ⟨tm, tb, mb, true, oM, oB, _, h₁, h₃, h₂, hT, hM, by simpa using hB, hd.1, hd.2,
      e₁, e₂, e₃, e₄, by simpa using e₅, by simpa using e₆, hval, hσσ, hiso⟩

/-- Six ends sent to six places, the others as before. -/
def movedPlaces {α β : Type*} [DecidableEq α] (v : α × Bool → β) (x y z : α) (o : Bool)
    (tX tY pX pY qX qY : β) : α × Bool → β :=
  update (update (update (update (update (update v (x, true) tX) (y, true) tY) (x, false) pX)
    (y, false) pY) (z, o) qX) (z, !o) qY

/-- The values of the moved places. -/
theorem movedPlaces_apply {α β : Type*} [DecidableEq α] (v : α × Bool → β) {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (o : Bool) (tX tY pX pY qX qY : β) :
    let w := movedPlaces v x y z o tX tY pX pY qX qY
    w (x, true) = tX ∧ w (y, true) = tY ∧ w (x, false) = pX ∧ w (y, false) = pY ∧
      w (z, o) = qX ∧ w (z, !o) = qY ∧
      ∀ e, e.1 ≠ x → e.1 ≠ y → e.1 ≠ z → w e = v e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun e a b c => ?_⟩ <;>
    cases o <;> simp [movedPlaces, Prod.ext_iff, hxy.symm, *]

/-- An end of three given arrows, or another. -/
theorem triangleEnd_cases {α : Type*} (x y z : α) (o : Bool) (e : α × Bool) :
    e = (x, true) ∨ e = (x, false) ∨ e = (y, true) ∨ e = (y, false) ∨ e = (z, o) ∨ e = (z, !o) ∨
      e.1 ≠ x ∧ e.1 ≠ y ∧ e.1 ≠ z := by
  obtain ⟨a, β⟩ := e
  cases β <;> cases o <;> simp [Prod.ext_iff] <;> tauto

end GaussDiagram

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

/-- Of two numbers `±1` with one sign both are the same. -/
theorem eq_of_unit_sign {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (h : 0 < a ↔ 0 < b) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | norm_num at h

/-- Two stretches whose only double points are their ends, four different places, are apart, and
so are their small neighbourhoods when these hold no other double point. -/
theorem not_sameParam_stretches {p p' : Fin L.numComponents × ℝ} {δ δ' ℓ ℓ' ρ : ℝ}
    (hδ : δ = 1 ∨ δ = -1) (hδ' : δ' = 1 ∨ δ' = -1) (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hclear : ∀ s ∈ Icc (-(3 * ρ)) (ℓ + 3 * ρ),
      L.IsDoublePoint (p.1, p.2 + δ * s) → s = 0 ∨ s = ℓ)
    (hclear' : ∀ s ∈ Icc (-(3 * ρ)) (ℓ' + 3 * ρ),
      L.IsDoublePoint (p'.1, p'.2 + δ' * s) → s = 0 ∨ s = ℓ')
    (hend : ∀ a, a = 0 ∨ a = ℓ → L.IsDoublePoint (p.1, p.2 + δ * a))
    (hend' : ∀ a, a = 0 ∨ a = ℓ' → L.IsDoublePoint (p'.1, p'.2 + δ' * a))
    (hne : ∀ a b, (a = 0 ∨ a = ℓ) → (b = 0 ∨ b = ℓ') →
      ¬SameParam (p.1, p.2 + δ * a) (p'.1, p'.2 + δ' * b)) {s s' : ℝ}
    (hs : s ∈ Icc (-ρ) (ℓ + ρ)) (hs' : s' ∈ Icc (-ρ) (ℓ' + ρ)) :
    ¬SameParam (p.1, p.2 + δ * s) (p'.1, p'.2 + δ' * s') := by
  rintro ⟨hc, k, hk⟩
  simp only at hc hk
  have hδδ : δ * δ = 1 ∧ δ' * δ' = 1 := by
    rcases hδ with rfl | rfl <;> rcases hδ' with rfl | rfl <;> norm_num
  -- an end of the second stretch in the neighbourhood of the first, and conversely
  have h₁ : ∀ a, a = 0 ∨ a = ℓ' → s + δ * δ' * (a - s') ∉ Icc (-(3 * ρ)) (ℓ + 3 * ρ) := by
    intro a ha hmem
    have hsame : SameParam (p.1, p.2 + δ * (s + δ * δ' * (a - s'))) (p'.1, p'.2 + δ' * a) :=
      ⟨hc, k, by simp only; linear_combination hk - δ' * (a - s') * hδδ.1⟩
    exact hne _ a (hclear _ hmem (L.isDoublePoint_congr hsame.symm (hend' a ha))) ha hsame
  have h₂ : ∀ a, a = 0 ∨ a = ℓ → s' + δ' * δ * (a - s) ∉ Icc (-(3 * ρ)) (ℓ' + 3 * ρ) := by
    intro a ha hmem
    have hsame : SameParam (p.1, p.2 + δ * a) (p'.1, p'.2 + δ' * (s' + δ' * δ * (a - s))) :=
      ⟨hc, k, by simp only; linear_combination hk + δ * (a - s) * hδδ.2⟩
    exact hne a _ ha (hclear' _ hmem (L.isDoublePoint_congr hsame (hend a ha))) hsame
  have a₁ := h₁ 0 (.inl rfl)
  have a₂ := h₁ ℓ' (.inr rfl)
  have a₃ := h₂ 0 (.inl rfl)
  simp only [mem_Icc, not_and_or, not_le] at a₁ a₂ a₃
  rcases hδ with rfl | rfl <;> rcases hδ' with rfl | rfl <;> norm_num at a₁ a₂ a₃ <;>
    rcases a₁ with a₁ | a₁ <;> rcases a₂ with a₂ | a₂ <;> rcases a₃ with a₃ | a₃ <;>
      linarith [hs.1, hs.2, hs'.1, hs'.2]

/-- Between the coordinates at its ends and beside them an edge has double points only at its
ends. -/
theorem IsCrossingMap.clear_edge {p q q₁ : Fin L.numComponents × ℝ} {δ ℓ r : ℝ}
    {ψ₀ ψ₁ : ℝ × ℝ → S.carrier} (hδ : δ = 1 ∨ δ = -1) (h₀ : L.IsCrossingMap p q ψ₀ r)
    (h₁ : L.IsCrossingMap (p.1, p.2 + δ * ℓ) q₁ ψ₁ r)
    (hno : ∀ u ∈ Ioo 0 ℓ, ¬L.IsDoublePoint (p.1, p.2 + δ * u)) {ρ : ℝ} (hρr : ρ < r) :
    ∀ s ∈ Icc (-ρ) (ℓ + ρ), L.IsDoublePoint (p.1, p.2 + δ * s) → s = 0 ∨ s = ℓ := by
  intro s hs hd
  have hδ0 : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  by_contra! hne
  rcases lt_or_ge 0 s with h | h
  · rcases lt_or_ge s ℓ with h' | h'
    · exact hno s ⟨h, h'⟩ hd
    · refine h₁.not_isDoublePoint_left (u := δ * (s - ℓ)) ?_
        (mul_ne_zero hδ0 (sub_ne_zero.2 hne.2)) (by simpa [mul_sub, add_assoc] using hd)
      rcases hδ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [hs.1, hs.2]
  · refine h₀.not_isDoublePoint_left (u := δ * s) ?_ (mul_ne_zero hδ0 hne.1) hd
    rcases hδ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [hs.1, hs.2]

/-- A side of a triangle with its ramps cut off stays clear of the strips of the other two sides:
the projection of a point in either strip is not that of a ramp. -/
theorem IsEdgeStrip.not_ramp {i : Fin L.numComponents} {p q q₁ q₂ : Fin L.numComponents × ℝ}
    {δ ℓ ε₀ ε₁ r ρ : ℝ} {ψ ψ₁ c : ℝ × ℝ → S.carrier} {t₀ t₁ u : ℝ}
    (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ (ψ ∘ Prod.swap) ψ₁ c r) (hψ : L.IsCrossingMap q p ψ r)
    (hψ₁ : L.IsCrossingMap q₁ q₂ ψ₁ r) (hε₀ : ε₀ = 1 ∨ ε₀ = -1) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hρr : ρ < r) (hu : ¬L.IsDoublePoint (i, u))
    (hp : ∀ s ∈ Icc (-ρ) (ℓ + ρ), ¬SameParam (i, u) (p.1, p.2 + δ * s))
    (hq : q.1 = i) (hq₀ : t₀ ≤ q.2) (hq₁ : q.2 ≤ t₁)
    (hT : ∀ t ∈ Icc (t₀ - ρ) (t₁ + ρ), ¬SameParam (i, u) (i, t))
    (hfin : ∀ y, |y| ≤ ρ → ¬SameParam (i, u) (q₂.1, q₂.2 + ε₁ * y)) {z : ℝ × ℝ}
    (hz : z ∈ Icc 0 (ℓ + ρ) ×ˢ Icc (-ρ) ρ) : L.shadow i u ≠ c z := by
  intro he
  obtain ⟨⟨hx₀, hx₁⟩, hy⟩ := hz
  have hρ : 0 ≤ ρ := by linarith [hy.1, hy.2]
  have hy' : |z.2| ≤ ρ := abs_le.2 hy
  have hmem : z ∈ edgeRect ℓ r := mem_edgeRect.2
    ⟨⟨by linarith [h.pos], by linarith⟩, by linarith [hy.1], by linarith [hy.2]⟩
  -- whatever is seen at the point is the ramp or crosses it
  have hone : ∀ w : Fin L.numComponents × ℝ, L.shadow w.1 w.2 = c z → SameParam (i, u) w :=
    fun w hw => by_contra fun hne => hu
      (L.isDoublePoint_of_shadow_eq (hw.trans he.symm) fun h' => hne (SameParam.symm h'))
  rcases h.eq_shadow z hmem (i, u) he with ⟨-, h'⟩ | e | e
  · exact hp z.1 ⟨by linarith, hx₁⟩ h'
  · have hz' : z = (0, z.2) := Prod.ext e rfl
    rw [hz', h.apply_zero_start hψ hε₀ (hy'.trans_lt hρr)] at he hone
    refine hT (q.2 + ε₀ * z.2) ?_ (hq ▸ hone (q.1, q.2 + ε₀ * z.2) rfl)
    rcases hε₀ with rfl | rfl <;> constructor <;> linarith [hy.1, hy.2]
  · have hf := h.finish (0, z.2) (mem_ball_zero_prod.2 ⟨by simpa using h.pos, hy'.trans_lt hρr⟩)
    rw [add_zero, mul_zero, ← show z = (ℓ, z.2) from Prod.ext e rfl,
      hψ₁.right (ε₁ * z.2) (by rcases hε₁ with rfl | rfl <;> simpa using hy'.trans_lt hρr)] at hf
    exact hfin z.2 hy' (hone (q₂.1, q₂.2 + ε₁ * z.2) hf.symm)

/-- Edges of a triangle have strips that turn as its signs require. -/
theorem IsGeneric.exists_triangleStrips (hL : L.IsGeneric) {i : Fin L.numComponents}
    {p₁ p₂ : Fin L.numComponents × ℝ} {t₀ g δ₁ δ₂ ℓ₁ ℓ₂ RX RY Rz : ℝ}
    {ψX ψY ψz : ℝ × ℝ → S.carrier} (hδ₁ : δ₁ = 1 ∨ δ₁ = -1) (hδ₂ : δ₂ = 1 ∨ δ₂ = -1)
    (hg : g ∈ Ioo (0 : ℝ) 1) (hℓ₁ : ℓ₁ ∈ Ioo (0 : ℝ) 1) (hℓ₂ : ℓ₂ ∈ Ioo (0 : ℝ) 1)
    (hX : L.IsCrossingMap (i, t₀) p₁ ψX RX) (hY : L.IsCrossingMap (i, t₀ + g) p₂ ψY RY)
    (hz : L.IsCrossingMap (p₁.1, p₁.2 + δ₁ * ℓ₁) (p₂.1, p₂.2 + δ₂ * ℓ₂) ψz Rz)
    (hnoT : ∀ u ∈ Ioo 0 g, ¬L.IsDoublePoint (i, t₀ + u))
    (hno₁ : ∀ u ∈ Ioo 0 ℓ₁, ¬L.IsDoublePoint (p₁.1, p₁.2 + δ₁ * u))
    (hno₂ : ∀ u ∈ Ioo 0 ℓ₂, ¬L.IsDoublePoint (p₂.1, p₂.2 + δ₂ * u))
    (hne₁ : L.shadow p₁.1 p₁.2 ≠ L.shadow p₁.1 (p₁.2 + δ₁ * ℓ₁))
    (hne₂ : L.shadow p₂.1 p₂.2 ≠ L.shadow p₂.1 (p₂.2 + δ₂ * ℓ₂))
    (hsignY : 0 < δ₁ ↔ (IsPositiveMapAt ψY 0 ↔ IsPositiveMapAt ψz 0))
    (hsignX : 0 < δ₂ ↔ (IsPositiveMapAt ψX 0 ↔ IsPositiveMapAt ψz 0)) :
    ∃ c₀ c₁ c₂ r, L.IsCrossingMap (i, t₀) p₁ ψX r ∧ L.IsCrossingMap (i, t₀ + g) p₂ ψY r ∧
      L.IsCrossingMap (p₁.1, p₁.2 + δ₁ * ℓ₁) (p₂.1, p₂.2 + δ₂ * ℓ₂) ψz r ∧
      L.IsEdgeStrip (i, t₀) 1 g δ₁ δ₂ ψX ψY c₀ r ∧
      L.IsEdgeStrip p₁ δ₁ ℓ₁ 1 (-δ₂) (ψX ∘ Prod.swap) ψz c₁ r ∧
      L.IsEdgeStrip p₂ δ₂ ℓ₂ (-1) (-δ₁) (ψY ∘ Prod.swap) (ψz ∘ Prod.swap) c₂ r ∧
      InjOn c₁ (edgeRect ℓ₁ r) ∧ InjOn c₂ (edgeRect ℓ₂ r) := by
  have hunit : ∀ {a : ℝ}, (a = 1 ∨ a = -1) → (-a = 1 ∨ -a = -1) ∧ (0 < -a ↔ ¬0 < a) := fun h => by
    rcases h with rfl | rfl <;> norm_num
  obtain ⟨c₀, r₀, ε, hr₀X, hr₀Y, hε, hεr, h₀, -⟩ :=
    hL.exists_isEdgeStrip (δ := 1) (ℓ := g) (ε₀ := δ₁) (.inl rfl) hδ₁ hg.1 hg.2.le hX
      (q₁ := p₂) (r₁ := RY) (by simpa using hY) fun u hu => by simpa using hnoT u hu
  obtain rfl : δ₂ = ε := eq_of_unit_sign hδ₂ hε <| by
    have hiff : (0 < ε ↔ 0 < δ₁) ↔ ε = δ₁ :=
      ⟨eq_of_unit_sign hε hδ₁, fun e => by rw [e]⟩
    have key : ∀ {X Y Z d₁ d₂ e : Prop}, (d₁ ↔ (Y ↔ Z)) → (d₂ ↔ (X ↔ Z)) →
        ((e ↔ d₁) ↔ (X ↔ Y)) → (d₂ ↔ e) := fun {X Y Z d₁ d₂ e} h₁ h₂ h₃ => by
      by_cases X <;> by_cases Y <;> by_cases Z <;> by_cases e <;> simp_all
    exact key hsignY hsignX (hiff.trans hεr)
  obtain ⟨c₁, r₁, ε', hr₁X, hr₁z, hε', hεr', h₁, hinj₁⟩ :=
    hL.exists_isEdgeStrip (ε₀ := (1 : ℝ)) hδ₁ (.inl rfl) hℓ₁.1 hℓ₁.2.le hX.swap hz hno₁
  obtain rfl : ε' = -δ₂ := eq_of_unit_sign hε' (hunit hδ₂).1 <| by
    have hiff : 0 < ε' ↔ ε' = 1 := by rcases hε' with rfl | rfl <;> norm_num
    have key : ∀ {A B Z d : Prop}, ¬(A ↔ B) → (d ↔ (A ↔ Z)) → ((B ↔ Z) ↔ ¬d) :=
      fun {A B Z d} h₁ h₂ => by by_cases A <;> by_cases B <;> by_cases Z <;> simp_all
    rw [hiff, hεr', (hunit hδ₂).2]
    exact key hX.isPositiveMapAt_swap hsignX
  obtain ⟨c₂, r₂, ε'', hr₂Y, hr₂z, hε'', hεr'', h₂, hinj₂⟩ :=
    hL.exists_isEdgeStrip (ε₀ := (-1 : ℝ)) hδ₂ (.inr rfl) hℓ₂.1 hℓ₂.2.le hY.swap hz.swap hno₂
  obtain rfl : ε'' = -δ₁ := eq_of_unit_sign hε'' (hunit hδ₁).1 <| by
    have hiff : 0 < ε'' ↔ ¬ε'' = -1 := by rcases hε'' with rfl | rfl <;> norm_num
    have key : ∀ {A B C D d : Prop}, ¬(A ↔ B) → ¬(C ↔ D) → (d ↔ (A ↔ C)) → ((B ↔ D) ↔ d) :=
      fun {A B C D d} h₁ h₂ h₃ => by
        by_cases A <;> by_cases B <;> by_cases C <;> by_cases D <;> simp_all
    rw [hiff, hεr'', (hunit hδ₁).2, key hY.isPositiveMapAt_swap hz.isPositiveMapAt_swap hsignY]
  set r := min r₀ (min r₁ r₂)
  have hr : 0 < r := lt_min h₀.pos (lt_min h₁.pos h₂.pos)
  have hle₀ : r ≤ r₀ := min_le_left _ _
  have hle₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨c₀, c₁, c₂, r, hX.mono hr (hle₀.trans hr₀X), hY.mono hr (hle₀.trans hr₀Y),
    hz.mono hr (hle₁.trans hr₁z), h₀.mono hr hle₀, h₁.mono hr hle₁, h₂.mono hr hle₂,
    (hinj₁ hne₁).mono (edgeRect_mono hle₁), (hinj₂ hne₂).mono (edgeRect_mono hle₂)⟩

/-- The side, its arms and the strips of the other two sides avoid the ramps beyond the arms. -/
theorem triangle_avoids_ramps {i : Fin L.numComponents} {p₁ p₂ : Fin L.numComponents × ℝ}
    {t₀ g δ₁ δ₂ ℓ₁ ℓ₂ r ρ : ℝ} {ψX ψY ψz c₁ c₂ : ℝ × ℝ → S.carrier}
    (hX : L.IsCrossingMap (i, t₀) p₁ ψX r) (hY : L.IsCrossingMap (i, t₀ + g) p₂ ψY r)
    (hz : L.IsCrossingMap (p₁.1, p₁.2 + δ₁ * ℓ₁) (p₂.1, p₂.2 + δ₂ * ℓ₂) ψz r)
    (h₁ : L.IsEdgeStrip p₁ δ₁ ℓ₁ 1 (-δ₂) (ψX ∘ Prod.swap) ψz c₁ r)
    (h₂ : L.IsEdgeStrip p₂ δ₂ ℓ₂ (-1) (-δ₁) (ψY ∘ Prod.swap) (ψz ∘ Prod.swap) c₂ r)
    (hδ₁ : δ₁ = 1 ∨ δ₁ = -1) (hδ₂ : δ₂ = 1 ∨ δ₂ = -1) (hρ : 0 < ρ) (hρr : ρ < r) (hg : 0 < g)
    (hTwin : ∀ {s t : ℝ}, s ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ) →
      t ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ) → SameParam (i, s) (i, t) → s = t)
    (hTdp : ∀ t ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ), L.IsDoublePoint (i, t) →
      t = t₀ ∨ t = t₀ + g)
    (hsep₁ : ∀ u ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ), ∀ s ∈ Icc (-(3 * ρ)) (ℓ₁ + 3 * ρ),
      ¬SameParam (i, u) (p₁.1, p₁.2 + δ₁ * s))
    (hsep₂ : ∀ u ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ), ∀ s ∈ Icc (-(3 * ρ)) (ℓ₂ + 3 * ρ),
      ¬SameParam (i, u) (p₂.1, p₂.2 + δ₂ * s)) :
    let W : Set S.carrier := {w | ∀ u ∈ Icc (t₀ - 3 * ρ) (t₀ - 2 * ρ) ∪
      Icc (t₀ + g + 2 * ρ) (t₀ + g + 3 * ρ), L.shadow i u ≠ w}
    L.shadowImageᶜ ⊆ W ∧ (∀ t ∈ Icc (t₀ - ρ) (t₀ + g + ρ), L.shadow i t ∈ W) ∧
      MapsTo c₁ (Icc 0 (ℓ₁ + ρ) ×ˢ Icc (-ρ) ρ) W ∧ MapsTo c₂ (Icc 0 (ℓ₂ + ρ) ×ˢ Icc (-ρ) ρ) W := by
  have hramp : ∀ u ∈ Icc (t₀ - 3 * ρ) (t₀ - 2 * ρ) ∪ Icc (t₀ + g + 2 * ρ) (t₀ + g + 3 * ρ),
      u ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ) ∧ ¬L.IsDoublePoint (i, u) ∧
        ∀ t ∈ Icc (t₀ - ρ) (t₀ + g + ρ), ¬SameParam (i, u) (i, t) := fun u hu => by
    have hu' : u ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ) := by
      rcases hu with h | h <;> constructor <;> linarith [h.1, h.2]
    refine ⟨hu', fun hd => ?_, fun t ht he => ?_⟩
    · rcases hTdp u hu' hd with e | e <;> rcases hu with h | h <;> linarith [h.1, h.2]
    · have := hTwin hu' ⟨by linarith [ht.1], by linarith [ht.2]⟩ he
      rcases hu with h | h <;> linarith [h.1, h.2, ht.1, ht.2]
  have hneg : ∀ {a : ℝ}, (a = 1 ∨ a = -1) → (-a = 1 ∨ -a = -1) := fun h => by
    rcases h with rfl | rfl <;> norm_num
  refine ⟨fun w hw u _ he => hw (he ▸ mem_iUnion.2 ⟨i, u, rfl⟩), fun t ht u hu he =>
    (hramp u hu).2.1 (L.isDoublePoint_of_shadow_eq (q := (i, t)) he.symm fun h =>
      (hramp u hu).2.2 t ht h.symm), fun w hw u hu => ?_, fun w hw u hu => ?_⟩
  · refine h₁.not_ramp hX hz (.inl rfl) (hneg hδ₂) hρr (hramp u hu).2.1
      (fun s hs => hsep₁ u (hramp u hu).1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rfl le_rfl (by linarith) (hramp u hu).2.2 (fun s hs h => ?_) hw
    refine hsep₂ u (hramp u hu).1 (ℓ₂ - s) ⟨by linarith [(abs_le.1 hs).2, h₂.pos, h₂.two_mul_lt],
      by linarith [(abs_le.1 hs).1]⟩ ?_
    rwa [show p₂.2 + δ₂ * (ℓ₂ - s) = p₂.2 + δ₂ * ℓ₂ + -δ₂ * s by ring]
  · refine h₂.not_ramp hY hz.swap (.inr rfl) (hneg hδ₁) hρr (hramp u hu).2.1
      (fun s hs => hsep₂ u (hramp u hu).1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rfl (by simp only; linarith) le_rfl (hramp u hu).2.2 (fun s hs h => ?_) hw
    refine hsep₁ u (hramp u hu).1 (ℓ₁ - s) ⟨by linarith [(abs_le.1 hs).2, h₁.pos, h₁.two_mul_lt],
      by linarith [(abs_le.1 hs).1]⟩ ?_
    rwa [show p₁.2 + δ₁ * (ℓ₁ - s) = p₁.2 + δ₁ * ℓ₁ + -δ₁ * s by ring]

end SurfaceLink

namespace GaussDiagram

section

variable {G : GaussDiagram} {S : ClosedOrientedManifold 2} {L : SurfaceLink S}
  {v : Fin G.numArrows × Bool → Fin L.numComponents × ℝ}

/-- Visits of different arrows lie over different points. -/
theorem shadow_ne_of_ne (hL : L.IsGeneric) (hF : G.FollowsParameters v)
    (harr : ∀ c, L.shadow (v (c, true)).1 (v (c, true)).2 =
        L.shadow (v (c, false)).1 (v (c, false)).2 ∧
      L.height (v (c, false)).1 (v (c, false)).2 < L.height (v (c, true)).1 (v (c, true)).2 ∧
      (G.isPositive c = true ↔ IsPositiveFrame
        (S.orientation.orient (L.shadow (v (c, true)).1 (v (c, true)).2))
        (planeFrame (L.shadowVelocity (v (c, true)).1 (v (c, true)).2)
          (L.shadowVelocity (v (c, false)).1 (v (c, false)).2))))
    {a b : Fin G.numArrows} {β γ : Bool} {p q : Fin L.numComponents × ℝ} (hab : a ≠ b)
    (hp : SameParam (v (a, β)) p) (hq : SameParam (v (b, γ)) q) :
    L.shadow p.1 p.2 ≠ L.shadow q.1 q.2 := by
  intro he
  have hne : ¬SameParam (v (a, β)) (v (a, !β)) := fun h => by simpa using hF.eq_of_sameParam _ _ h
  have hsh : L.shadow (v (a, β)).1 (v (a, β)).2 = L.shadow (v (a, !β)).1 (v (a, !β)).2 := by
    cases β <;> [exact (harr a).1.symm; exact (harr a).1]
  rcases hL.sameParam_or_of_shadow_eq hsh hne (x := q)
    (he.symm.trans (L.shadow_eq_of_sameParam hp).symm) with h | h
  all_goals exact hab (congrArg Prod.fst (hF.eq_of_sameParam _ _ (hq.trans h))).symm

/-- A stretch with the tails of two arrows as its double points is above what it meets and does
not meet itself. -/
theorem above_of_tails (hL : L.IsGeneric) (hF : G.FollowsParameters v)
    (harr : ∀ c, L.shadow (v (c, true)).1 (v (c, true)).2 =
        L.shadow (v (c, false)).1 (v (c, false)).2 ∧
      L.height (v (c, false)).1 (v (c, false)).2 < L.height (v (c, true)).1 (v (c, true)).2 ∧
      (G.isPositive c = true ↔ IsPositiveFrame
        (S.orientation.orient (L.shadow (v (c, true)).1 (v (c, true)).2))
        (planeFrame (L.shadowVelocity (v (c, true)).1 (v (c, true)).2)
          (L.shadowVelocity (v (c, false)).1 (v (c, false)).2))))
    {i : Fin L.numComponents} {A B t₀ t₁ : ℝ} {x y : Fin G.numArrows} (hxy : x ≠ y)
    (hx : SameParam (v (x, true)) (i, t₀)) (hy : SameParam (v (y, true)) (i, t₁)) (hlen : B < A + 1)
    (hdp : ∀ t ∈ Icc A B, L.IsDoublePoint (i, t) → t = t₀ ∨ t = t₁) :
    (∀ t ∈ Icc A B, ∀ q : Fin L.numComponents × ℝ, L.shadow i t = L.shadow q.1 q.2 →
      (q.1 = i → ∀ k : ℤ, q.2 + k ∉ Icc A B) → L.height q.1 q.2 < L.height i t) ∧
    ∀ s ∈ Icc A B, ∀ t ∈ Icc A B, s < t → L.shadow i s ≠ L.shadow i t := by
  refine ⟨fun t ht q he hout' => ?_, fun s hs t ht hst he => ?_⟩
  · have hnot : ¬SameParam q (i, t) := fun ⟨h₁, k, hk⟩ => hout' h₁ k (hk ▸ ht)
    have hheight : ∀ {p p' : Fin L.numComponents × ℝ}, SameParam p p' →
        L.height p.1 p.2 = L.height p'.1 p'.2 := fun {p p'} h => by
      obtain ⟨h₁, k, hk⟩ := h
      rw [hk, ← h₁, L.height_add_int]
    have key : ∀ a, SameParam (v (a, true)) (i, t) → L.height q.1 q.2 < L.height i t :=
      fun a ha => by
      rcases hL.sameParam_or_of_shadow_eq (p := v (a, true)) (q := v (a, false)) (harr a).1
          (fun h => by simpa using hF.eq_of_sameParam _ _ h) (x := q)
          (he.symm.trans (L.shadow_eq_of_sameParam ha).symm) with h | h
      · exact absurd (h.trans ha) hnot
      · rw [hheight h, ← hheight ha]
        exact (harr a).2.1
    rcases hdp t ht (L.isDoublePoint_of_shadow_eq he.symm hnot) with rfl | rfl
    exacts [key x hx, key y hy]
  · have hns : ¬SameParam (i, s) (i, t) := by
      rintro ⟨-, k, hk⟩
      simp only at hk
      have h0 : (0 : ℝ) < k := by linarith
      have h1 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
      norm_cast at h0 h1
      omega
    rcases hdp s hs (L.isDoublePoint_of_shadow_eq he.symm fun h => hns h.symm) with rfl | rfl <;>
      rcases hdp t ht (L.isDoublePoint_of_shadow_eq he hns) with rfl | rfl
    exacts [hst.false, shadow_ne_of_ne hL hF harr hxy hx hy he,
      shadow_ne_of_ne hL hF harr hxy hx hy he.symm, hst.false]

/-- Stretches between the places of different ends that hold no other place are apart. -/
theorem FollowsParameters.disjoint_stretches (hF : G.FollowsParameters v)
    (hdouble : ∀ p, L.IsDoublePoint p ↔ ∃ x, SameParam (v x) p) {ι : Type*}
    {p : ι → Fin L.numComponents × ℝ} {δ ℓ : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hδ : ∀ c, δ c = 1 ∨ δ c = -1) (hℓ : ∀ c, 0 < ℓ c) (first last : ι → Fin G.numArrows × Bool)
    (hfirst : ∀ c, SameParam (v (first c)) ((p c).1, (p c).2 + δ c * 0))
    (hlast : ∀ c, SameParam (v (last c)) ((p c).1, (p c).2 + δ c * ℓ c))
    (hfl : ∀ c c', c ≠ c' → first c ≠ first c' ∧ first c ≠ last c' ∧ last c ≠ last c')
    (hcl : ∀ c, ∀ s ∈ Icc (-(3 * ρ)) (ℓ c + 3 * ρ),
      L.IsDoublePoint ((p c).1, (p c).2 + δ c * s) → s = 0 ∨ s = ℓ c) :
    ∀ c c', c ≠ c' → ∀ s ∈ Icc (-ρ) (ℓ c + ρ), ∀ s' ∈ Icc (-ρ) (ℓ c' + ρ),
      ¬SameParam ((p c).1, (p c).2 + δ c * s) ((p c').1, (p c').2 + δ c' * s') := by
  intro c c' hcc s hs s' hs'
  have hend : ∀ c a, a = 0 ∨ a = ℓ c → L.IsDoublePoint ((p c).1, (p c).2 + δ c * a) := by
    rintro c a (rfl | rfl)
    exacts [(hdouble _).2 ⟨_, hfirst c⟩, (hdouble _).2 ⟨_, hlast c⟩]
  refine SurfaceLink.not_sameParam_stretches (hδ c) (hδ c') hρ (hℓ c) (hℓ c') (hcl c) (hcl c')
    (hend c) (hend c') ?_ hs hs'
  obtain ⟨n₁, n₂, n₃⟩ := hfl c c' hcc
  rintro a b (rfl | rfl) (rfl | rfl) h
  exacts [n₁ (hF.eq_of_sameParam _ _ ((hfirst c).trans (h.trans (hfirst c').symm))),
    n₂ (hF.eq_of_sameParam _ _ ((hfirst c).trans (h.trans (hlast c').symm))),
    (hfl c' c hcc.symm).2.1
      (hF.eq_of_sameParam _ _ ((hlast c).trans (h.trans (hfirst c').symm))).symm,
    n₃ (hF.eq_of_sameParam _ _ ((hlast c).trans (h.trans (hlast c').symm)))]

end

variable {G : GaussDiagram}

/-- The places of the six ends of a triangle may slide in their windows from the corners to where
the moved side crosses the other strands. -/
theorem FollowsParameters.slide_triangle {n : ℕ} {v : Fin G.numArrows × Bool → Fin n × ℝ}
    {x y z : Fin G.numArrows} {o : Bool} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {i : Fin n}
    {p₁ p₂ : Fin n × ℝ} {t₀ g δ₁ δ₂ ℓ₁ ℓ₂ η τX τY ρ : ℝ} (hδ₁ : δ₁ = 1 ∨ δ₁ = -1)
    (hδ₂ : δ₂ = 1 ∨ δ₂ = -1) (hg : 0 < g) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hη : 0 < η) (hηρ : η ≤ ρ)
    (hlen : g + 2 * ρ < 1 ∧ ℓ₁ + 2 * ρ < 1 ∧ ℓ₂ + 2 * ρ < 1)
    (hτY : t₀ - η ≤ τY) (hτ : τY < τX) (hτX : τX ≤ t₀ + g + η)
    (hdisj : ∀ c c' : Fin 3, c ≠ c' → ∀ s ∈ Icc (-ρ) (![g, ℓ₁, ℓ₂] c + ρ),
      ∀ s' ∈ Icc (-ρ) (![g, ℓ₁, ℓ₂] c' + ρ),
      ¬SameParam ((![(i, t₀), p₁, p₂] c).1, (![(i, t₀), p₁, p₂] c).2 + ![1, δ₁, δ₂] c * s)
        ((![(i, t₀), p₁, p₂] c').1, (![(i, t₀), p₁, p₂] c').2 + ![1, δ₁, δ₂] c' * s'))
    (hother : ∀ e : Fin G.numArrows × Bool, e.1 ≠ x → e.1 ≠ y → e.1 ≠ z → ∀ c : Fin 3,
      ∀ s ∈ Icc (-ρ) (![g, ℓ₁, ℓ₂] c + ρ),
      ¬SameParam (v e) ((![(i, t₀), p₁, p₂] c).1, (![(i, t₀), p₁, p₂] c).2 + ![1, δ₁, δ₂] c * s))
    (hu : G.FollowsParameters (movedPlaces v x y z o (i, t₀ + g) (i, t₀)
      (p₁.1, p₁.2 + δ₁ * ℓ₁) (p₂.1, p₂.2 + δ₂ * ℓ₂) p₁ p₂)) :
    G.FollowsParameters (movedPlaces v x y z o (i, τX) (i, τY) (p₁.1, p₁.2 + δ₁ * (ℓ₁ + η / 4))
      (p₂.1, p₂.2 + δ₂ * (ℓ₂ + η / 4)) (p₁.1, p₁.2 + δ₁ * ℓ₁) (p₂.1, p₂.2 + δ₂ * ℓ₂)) := by
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇⟩ := movedPlaces_apply v hxy hxz hyz o (i, t₀ + g) (i, t₀)
    (p₁.1, p₁.2 + δ₁ * ℓ₁) (p₂.1, p₂.2 + δ₂ * ℓ₂) p₁ p₂
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇⟩ := movedPlaces_apply v hxy hxz hyz o (i, τX) (i, τY)
    (p₁.1, p₁.2 + δ₁ * (ℓ₁ + η / 4)) (p₂.1, p₂.2 + δ₂ * (ℓ₂ + η / 4)) (p₁.1, p₁.2 + δ₁ * ℓ₁)
    (p₂.1, p₂.2 + δ₂ * ℓ₂)
  obtain ⟨hlg, hl₁, hl₂⟩ := hlen
  refine hu.slide ![(i, t₀), p₁, p₂] ![1, δ₁, δ₂] ![g, ℓ₁, ℓ₂] (fun c => ?_) (fun c => ?_) hdisj
    ![fun s => τY - t₀ + s * ((τX - τY) / g), fun s => ℓ₁ + s * (η / 4 / ℓ₁),
      fun s => ℓ₂ + s * (η / 4 / ℓ₂)] (fun c => ?_) fun e => ?_
  · fin_cases c <;> simp [hδ₁, hδ₂]
  · fin_cases c <;> simp <;> linarith
  · fin_cases c <;> intro s t hst <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_lt_add_iff_left] <;>
      apply mul_lt_mul_of_pos_right hst <;> apply div_pos <;> linarith
  rcases triangleEnd_cases x y z o e with rfl | rfl | rfl | rfl | rfl | rfl | ⟨a, b, c'⟩
  · refine .inr ⟨0, g, ?_, ?_, ?_, ?_⟩
    · simp; constructor <;> linarith
    · simp [mul_div_cancel₀ _ hg.ne']; constructor <;> linarith
    · rw [u₁]; simp
    · rw [w₁]; simp [mul_div_cancel₀ _ hg.ne']
  · refine .inr ⟨1, ℓ₁, ?_, ?_, ?_, ?_⟩
    · simp; constructor <;> linarith
    · simp [mul_div_cancel₀ _ hℓ₁.ne']; constructor <;> linarith
    · rw [u₃]; simp
    · rw [w₃]; simp [mul_div_cancel₀ _ hℓ₁.ne']
  · refine .inr ⟨0, 0, ?_, ?_, ?_, ?_⟩
    · simp; constructor <;> linarith
    · simp; constructor <;> linarith
    · rw [u₂]; simp
    · rw [w₂]; simp
  · refine .inr ⟨2, ℓ₂, ?_, ?_, ?_, ?_⟩
    · simp; constructor <;> linarith
    · simp [mul_div_cancel₀ _ hℓ₂.ne']; constructor <;> linarith
    · rw [u₄]; simp
    · rw [w₄]; simp [mul_div_cancel₀ _ hℓ₂.ne']
  · refine .inr ⟨1, 0, ?_, ?_, ?_, ?_⟩
    · simp; constructor <;> linarith
    · simp; constructor <;> linarith
    · rw [u₅]; simp
    · rw [w₅]; simp
  · refine .inr ⟨2, 0, ?_, ?_, ?_, ?_⟩
    · simp; constructor <;> linarith
    · simp; constructor <;> linarith
    · rw [u₆]; simp
    · rw [w₆]; simp
  · exact .inl ⟨(w₇ e a b c').trans (u₇ e a b c').symm,
      fun c s hs => by rw [u₇ e a b c']; exact hother e a b c' c s hs⟩

/-- After the swap of the move each end of the triangle has the place of its neighbour. -/
theorem FollowsParameters.swapped {n : ℕ} {v : Fin G.numArrows × Bool → Fin n × ℝ}
    (hF : G.FollowsParameters v) {x y z : Fin G.numArrows} {o : Bool} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {σ : Equiv.Perm (Fin G.numArrows × Bool)} (hσσ : σ * σ = 1)
    (eσ₁ : σ (x, true) = (y, true)) (eσ₂ : σ (y, true) = (x, true))
    (eσ₃ : σ (x, false) = (z, o)) (eσ₄ : σ (z, o) = (x, false))
    (eσ₅ : σ (y, false) = (z, !o)) (eσ₆ : σ (z, !o) = (y, false))
    (eσ : ∀ e, e.1 ≠ x → e.1 ≠ y → e.1 ≠ z → σ e = e) {tX tY pX pY : Fin n × ℝ}
    (hX : SameParam (v (y, true)) tX) (hY : SameParam (v (x, true)) tY)
    (hpX : SameParam (v (z, o)) pX) (hpY : SameParam (v (z, !o)) pY) :
    ({ G with next := σ * G.next * σ } : GaussDiagram).FollowsParameters
      (movedPlaces v x y z o tX tY pX pY (v (x, false)) (v (y, false))) := by
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇⟩ := movedPlaces_apply v hxy hxz hyz o tX tY pX pY
    (v (x, false)) (v (y, false))
  refine (FollowsParameters.conj (H := { G with next := σ * G.next * σ }) hF σ (fun e => ?_)
    rfl).congr_sameParam fun e => ?_
  · exact (DFunLike.congr_fun hσσ _).symm
  simp only [comp_apply]
  rcases triangleEnd_cases x y z o e with rfl | rfl | rfl | rfl | rfl | rfl | ⟨a, b, c⟩
  · rw [eσ₁, u₁]; exact hX
  · rw [eσ₃, u₃]; exact hpX
  · rw [eσ₂, u₂]; exact hY
  · rw [eσ₅, u₄]; exact hpY
  · rw [eσ₄, u₅]; exact ⟨rfl, 0, by simp⟩
  · rw [eσ₆, u₆]; exact ⟨rfl, 0, by simp⟩
  · rw [eσ e a b c, u₇ e a b c]; exact ⟨rfl, 0, by simp⟩

/-- An end of another arrow is none of the ends of a triangle. -/
theorem triangle_end_ne {x y z : Fin G.numArrows} {o : Bool} {e : Fin G.numArrows × Bool}
    (hx : e.1 ≠ x) (hy : e.1 ≠ y) (hz : e.1 ≠ z) (c : Fin 3) :
    e ≠ ![(x, true), (x, false), (y, false)] c ∧ e ≠ ![(y, true), (z, o), (z, !o)] c := by
  fin_cases c <;> constructor <;> intro h <;> subst h <;> simp at hx hy hz

/-- A third move on the diagram of a cellular link is an isotopy of the link. -/
theorem IsGaussDiagramOf.exists_isotopic_of_thirdMove {H : GaussDiagram}
    {S : ClosedOrientedManifold 2} {M : SurfaceLink S} (hG : G.IsGaussDiagramOf M)
    (hc : M.IsCellular) (h : G.IsThirdMove H) :
    ∃ M', M.IsIsotopic M' ∧ H.IsGaussDiagramOf M' := by
  obtain ⟨hL, v, hF, hdouble, harr⟩ := isGaussDiagramOf_iff_followsParameters.1 hG
  obtain ⟨x, y, z, o, d₁, d₂, σ, hxy, hxz, hyz, hT, hNX, hNY, hd₁, hd₂, eσ₁, eσ₂, eσ₃, eσ₄, eσ₅,
    eσ₆, eσ, hσσ, hiso⟩ := h.exists_normal
  set i := (v (x, true)).1
  set t₀ := (v (x, true)).2
  set p₁ := v (x, false)
  set p₂ := v (y, false)
  set δ₁ : ℝ := if d₁ then 1 else -1 with hδ₁def
  set δ₂ : ℝ := if d₂ then 1 else -1 with hδ₂def
  have hδ₁ : δ₁ = 1 ∨ δ₁ = -1 := by cases d₁ <;> simp [hδ₁def]
  have hδ₂ : δ₂ = 1 ∨ δ₂ = -1 := by cases d₂ <;> simp [hδ₂def]
  obtain ⟨g, hg, hg1, hYT, hnoT⟩ := hF.exists_edge hdouble hT (by simp [hxy])
  obtain ⟨ℓ₁, hℓ₁, hℓ₁1, hZX, hno₁⟩ := hF.exists_edge_dir hdouble d₁ hNX (by simp [hxz])
  obtain ⟨ℓ₂, hℓ₂, hℓ₂1, hZY, hno₂⟩ := hF.exists_edge_dir hdouble d₂ hNY (by simp [hyz])
  have hXT : SameParam (v (x, true)) (i, t₀) := ⟨rfl, 0, by simp [t₀]⟩
  have hpX : SameParam (v (x, false)) p₁ := ⟨rfl, 0, by simp [p₁]⟩
  have hpY : SameParam (v (y, false)) p₂ := ⟨rfl, 0, by simp [p₂]⟩
  obtain ⟨ψX, RX, hX, hsX⟩ := exists_crossingMap_arrow hL hF harr x true hXT hpX
  obtain ⟨ψY, RY, hY, hsY⟩ := exists_crossingMap_arrow hL hF harr y true hYT hpY
  obtain ⟨ψz, Rz, hz, hsz⟩ := exists_crossingMap_arrow hL hF harr z o hZX hZY
  have hne₁ := shadow_ne_of_ne hL hF harr hxz hpX hZX
  have hne₂ := shadow_ne_of_ne hL hF harr hyz hpY hZY
  have hsignY : 0 < δ₁ ↔ (IsPositiveMapAt ψY 0 ↔ IsPositiveMapAt ψz 0) := by
    rw [hsY, hsz, ← hd₁]; cases d₁ <;> simp [hδ₁def]
  have hsignX : 0 < δ₂ ↔ (IsPositiveMapAt ψX 0 ↔ IsPositiveMapAt ψz 0) := by
    rw [hsX, hsz, ← hd₂]; cases d₂ <;> simp [hδ₂def]
  obtain ⟨c₀, c₁, c₂, r, hX', hY', hz', h₀, h₁, h₂, hinj₁, hinj₂⟩ :=
    hL.exists_triangleStrips hδ₁ hδ₂ ⟨hg, hg1⟩ ⟨hℓ₁, hℓ₁1⟩ ⟨hℓ₂, hℓ₂1⟩ hX hY hz hnoT hno₁ hno₂
      hne₁ hne₂ hsignY hsignX
  -- windows about the three sides
  obtain ⟨ρ, hρ, hρr, hρg, hρ₁, hρ₂⟩ : ∃ ρ, 0 < ρ ∧ 10 * ρ < r ∧ g + 20 * ρ < 1 ∧
      ℓ₁ + 20 * ρ < 1 ∧ ℓ₂ + 20 * ρ < 1 := by
    set m := min (min r (1 - g)) (min (1 - ℓ₁) (1 - ℓ₂))
    have hm : 0 < m := lt_min (lt_min hX'.pos (by linarith)) (lt_min (by linarith) (by linarith))
    refine ⟨m / 25, by linarith, ?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min r (1 - g)) (min (1 - ℓ₁) (1 - ℓ₂)),
        min_le_right (min r (1 - g)) (min (1 - ℓ₁) (1 - ℓ₂)), min_le_left r (1 - g),
        min_le_right r (1 - g), min_le_left (1 - ℓ₁) (1 - ℓ₂), min_le_right (1 - ℓ₁) (1 - ℓ₂)]
  have hclT := hX'.clear_edge (δ := 1) (ℓ := g) (.inl rfl) (q₁ := p₂) (ψ₁ := ψY)
    (by simpa using hY') (fun u hu => by simpa using hnoT u hu) (show 9 * ρ < r by linarith)
  have hcl₁ := hX'.swap.clear_edge hδ₁ hz' hno₁ (show 9 * ρ < r by linarith)
  have hcl₂ := hY'.swap.clear_edge hδ₂ hz'.swap hno₂ (show 9 * ρ < r by linarith)
  set P : Fin 3 → Fin M.numComponents × ℝ := ![(i, t₀), p₁, p₂]
  set D : Fin 3 → ℝ := ![1, δ₁, δ₂]
  set Λ : Fin 3 → ℝ := ![g, ℓ₁, ℓ₂]
  have hcl : ∀ c, ∀ s ∈ Icc (-(9 * ρ)) (Λ c + 9 * ρ),
      M.IsDoublePoint ((P c).1, (P c).2 + D c * s) → s = 0 ∨ s = Λ c := by
    intro c
    fin_cases c
    exacts [hclT, hcl₁, hcl₂]
  let first : Fin 3 → Fin G.numArrows × Bool := ![(x, true), (x, false), (y, false)]
  let last : Fin 3 → Fin G.numArrows × Bool := ![(y, true), (z, o), (z, !o)]
  have hfirst : ∀ c, SameParam (v (first c)) ((P c).1, (P c).2 + D c * 0) := fun c => by
    fin_cases c <;> exact ⟨rfl, 0, by simp [first, P, D, t₀, p₁, p₂]⟩
  have hlast : ∀ c, SameParam (v (last c)) ((P c).1, (P c).2 + D c * Λ c) := fun c => by
    fin_cases c
    · simpa [last, P, D, Λ] using hYT
    · exact hZX
    · exact hZY
  have hdisj := hF.disjoint_stretches hdouble (p := P) (δ := D) (ℓ := Λ)
    (show 0 < 3 * ρ by linarith)
    (fun c => by fin_cases c <;> simp [D, hδ₁, hδ₂])
    (fun c => by fin_cases c <;> simp [Λ, hg, hℓ₁, hℓ₂]) first last hfirst hlast
    (fun c c' hcc => by
      fin_cases c <;> fin_cases c' <;> simp [first, last, hxy, hxz, hyz, hxy.symm,
        hyz.symm] at hcc ⊢)
    fun c s hs => hcl c s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hTdp : ∀ t ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ), M.IsDoublePoint (i, t) →
      t = t₀ ∨ t = t₀ + g := fun t ht hd => by
    rcases hclT (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by simpa using hd) with e | e
    exacts [.inl (by linarith), .inr (by linarith)]
  have hsepT : ∀ c, c ≠ 0 → ∀ u ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ),
      ∀ s ∈ Icc (-(3 * ρ)) (Λ c + 3 * ρ), ¬SameParam (i, u) ((P c).1, (P c).2 + D c * s) := by
    intro c hc0 u hu s hs
    simpa [P, D] using hdisj 0 c hc0.symm (u - t₀)
      ⟨by linarith [hu.1], by simp [Λ]; linarith [hu.2]⟩ s hs
  have hTwin : ∀ {s t : ℝ}, s ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ) →
      t ∈ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ) → SameParam (i, s) (i, t) → s = t := by
    rintro s t hs ht ⟨-, k, hk⟩
    simp only at hk
    have h0 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
    have h1 : (-1 : ℝ) < k := by linarith [hs.2, ht.1]
    norm_cast at h0 h1
    obtain rfl : k = 0 := by omega
    simpa using hk.symm
  obtain ⟨hWc, hWT, hW₁, hW₂⟩ := SurfaceLink.triangle_avoids_ramps hX' hY' hz' h₁ h₂ hδ₁ hδ₂ hρ
    (by linarith) hg hTwin hTdp (hsepT 1 (by decide)) (hsepT 2 (by decide))
  have hmeet : ∀ u ∈ Icc 0 (ℓ₁ + ρ), ∀ u' ∈ Icc 0 (ℓ₂ + ρ),
      M.shadow p₁.1 (p₁.2 + δ₁ * u) = M.shadow p₂.1 (p₂.2 + δ₂ * u') → u = ℓ₁ ∧ u' = ℓ₂ := by
    intro u hu u' hu' he
    have hne : ¬SameParam (p₁.1, p₁.2 + δ₁ * u) (p₂.1, p₂.2 + δ₂ * u') :=
      hdisj 1 2 (by decide) u ⟨by linarith [hu.1], show u ≤ ℓ₁ + 3 * ρ by linarith [hu.2]⟩ u'
        ⟨by linarith [hu'.1], show u' ≤ ℓ₂ + 3 * ρ by linarith [hu'.2]⟩
    have e₁ := hcl₁ u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      (M.isDoublePoint_of_shadow_eq he.symm fun h => hne (SameParam.symm h))
    have e₂ := hcl₂ u' ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      (M.isDoublePoint_of_shadow_eq he hne)
    rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl
    exacts [absurd he (shadow_ne_of_ne hL hF harr hxy (hfirst 1) (hfirst 2)),
      absurd he (shadow_ne_of_ne hL hF harr hxz (hfirst 1) hZY),
      absurd he (shadow_ne_of_ne hL hF harr hyz.symm hZX (hfirst 2)), ⟨rfl, rfl⟩]
  obtain ⟨η, τY, τX, P', hη, hηρ, hτY, hτ, hτX, hP', hper, hout, himm, hnewY, hnewX, hnew,
    K, hK, hKW, hK01, hKe⟩ := hc.exists_trianglePiece hδ₁ hδ₂ hX' hY' hz' h₀ h₁ h₂ hinj₁ hinj₂
      hsignY hsignX hρ (by linarith) (by linarith) hWc hWT hW₁ hW₂ hmeet
  -- the places after the move
  have hFw := FollowsParameters.slide_triangle (G := { G with next := σ * G.next * σ }) (v := v)
    (o := o) hxy hxz hyz hδ₁ hδ₂ hg hℓ₁ hℓ₂ hη (show η ≤ 3 * ρ by linarith)
    ⟨by linarith, by linarith, by linarith⟩ hτY hτ hτX hdisj (fun e a b c' c s hs h => by
      rcases hcl c s ⟨by linarith [hs.1], by linarith [hs.2]⟩ ((hdouble _).2 ⟨e, h⟩) with rfl | rfl
      · exact (triangle_end_ne (o := o) a b c' c).1
          (hF.eq_of_sameParam _ _ (h.trans (hfirst c).symm))
      · exact (triangle_end_ne (o := o) a b c' c).2
          (hF.eq_of_sameParam _ _ (h.trans (hlast c).symm)))
    (hF.swapped hxy hxz hyz hσσ eσ₁ eσ₂ eσ₃ eσ₄ eσ₅ eσ₆ eσ hYT hXT hZX hZY)
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇⟩ := movedPlaces_apply v hxy hxz hyz o (i, τX) (i, τY)
    (p₁.1, p₁.2 + δ₁ * (ℓ₁ + η / 4)) (p₂.1, p₂.2 + δ₂ * (ℓ₂ + η / 4)) (p₁.1, p₁.2 + δ₁ * ℓ₁)
    (p₂.1, p₂.2 + δ₂ * ℓ₂)
  have hkept : ∀ c, c ≠ x → c ≠ y → ∀ β, SameParam
      (movedPlaces v x y z o (i, τX) (i, τY) (p₁.1, p₁.2 + δ₁ * (ℓ₁ + η / 4))
        (p₂.1, p₂.2 + δ₂ * (ℓ₂ + η / 4)) (p₁.1, p₁.2 + δ₁ * ℓ₁) (p₂.1, p₂.2 + δ₂ * ℓ₂) (c, β))
      (v (c, β)) := fun c hcx hcy β => by
    rcases triangleEnd_cases x y z o (c, β) with e | e | e | e | e | e | ⟨a, b, c'⟩
    · exact absurd (congrArg Prod.fst e) hcx
    · exact absurd (congrArg Prod.fst e) hcx
    · exact absurd (congrArg Prod.fst e) hcy
    · exact absurd (congrArg Prod.fst e) hcy
    · rw [e, w₅]; exact hZX.symm
    · rw [e, w₆]; exact hZY.symm
    · rw [w₇ _ a b c']; exact ⟨rfl, 0, by simp⟩
  have hinAB : Icc (t₀ - η) (t₀ + g + η) ⊆ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hin : ∀ e : Fin G.numArrows × Bool, e ≠ (x, true) → e ≠ (y, true) → (v e).1 = i →
      ∀ k : ℤ, (v e).2 + k ∉ Icc (t₀ - η) (t₀ + g + η) := by
    intro e ex ey hi k hk
    have hs : SameParam (v e) (i, (v e).2 + k) := ⟨hi, k, rfl⟩
    rcases hTdp _ (hinAB hk) ((hdouble _).2 ⟨e, hs⟩) with q | q <;> rw [q] at hs
    · exact ex (hF.eq_of_sameParam _ _ (hs.trans hXT.symm))
    · exact ey (hF.eq_of_sameParam _ _ (hs.trans hYT.symm))
  have hfar : ∀ {c : Fin 3} {s : ℝ}, c ≠ 0 → s ∈ Icc (-(3 * ρ)) (Λ c + 3 * ρ) →
      (P c).1 = i → ∀ k : ℤ,
        (P c).2 + D c * s + k ∉ Icc (t₀ - 3 * ρ) (t₀ + g + 3 * ρ) := fun {c s} hc0 hs hi k hk =>
    hsepT c hc0 _ hk s hs ⟨hi.symm, -k, by push_cast; ring⟩
  obtain ⟨habove, hnoself⟩ := above_of_tails hL hF harr hxy hXT hYT
    (show t₀ + g + 3 * ρ < t₀ - 3 * ρ + 1 by linarith) hTdp
  obtain ⟨M', hiso', hM'⟩ := exists_isotopic_of_crossingPiece
    (H := { G with next := σ * G.next * σ }) hL hF hdouble harr i
    (A := t₀ - 3 * ρ) (a' := t₀ - 2 * ρ) (a := t₀ - η) (b := t₀ + g + η)
    (b' := t₀ + g + 2 * ρ) (B := t₀ + g + 3 * ρ) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) true
    (fun t ht hd => by rcases hTdp t ht hd with rfl | rfl <;> constructor <;> linarith)
    (fun t ht => habove t (hinAB ht))
    (fun s hs t ht hst he => absurd he (hnoself s (hinAB hs) t (hinAB ht) hst))
    hP' hper hout himm hFw
    (fun c => by
      by_cases hcx : c = x
      · subst hcx
        refine .inr ⟨τX, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
        · rw [w₁]; exact ⟨rfl, 0, by simp⟩
        · rw [w₃]
          exact fun hi k => hfar (c := 1) (s := ℓ₁ + η / 4) (by decide)
            ⟨by linarith, show ℓ₁ + η / 4 ≤ ℓ₁ + 3 * ρ by linarith⟩ hi k
        · rw [w₃]; exact hnewX.1
        · rw [w₃]; exact hnewX.2.1
        · rw [w₃]; exact hsX.symm.trans hnewX.2.2.symm
      by_cases hcy : c = y
      · subst hcy
        refine .inr ⟨τY, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
        · rw [w₂]; exact ⟨rfl, 0, by simp⟩
        · rw [w₄]
          exact fun hi k => hfar (c := 2) (s := ℓ₂ + η / 4) (by decide)
            ⟨by linarith, show ℓ₂ + η / 4 ≤ ℓ₂ + 3 * ρ by linarith⟩ hi k
        · rw [w₄]; exact hnewY.1
        · rw [w₄]; exact hnewY.2.1
        · rw [w₄]; exact hsY.symm.trans hnewY.2.2.symm
      exact .inl ⟨c, rfl, fun β =>
        ⟨hkept c hcx hcy β, hin (c, β) (by simp [hcx]) (by simp [hcy])⟩⟩)
    (fun c hc' => ⟨c, hkept c
      (fun e => hc' true (e ▸ rfl) 0 (by
        subst e; simp only [Int.cast_zero, add_zero]; constructor <;> linarith))
      (fun e => by
        subst e
        obtain ⟨hi, k, hk⟩ := hYT
        exact hc' true hi k (by rw [← show t₀ + g = _ from hk]; constructor <;> linarith))⟩)
    (fun t ht q hq => by
      rcases hnew t ht q hq with e | ⟨rfl, e'⟩ | ⟨rfl, e'⟩
      · exact .inl e
      · exact .inr ⟨y, by rw [w₂]; exact ⟨rfl, 0, by simp⟩, by rw [w₄]; exact e'.symm⟩
      · exact .inr ⟨x, by rw [w₁]; exact ⟨rfl, 0, by simp⟩, by rw [w₃]; exact e'.symm⟩)
    K hK (fun p hp u hu => hKW hp u hu) (fun t ht => (hK01 t ht).1) (fun t ht => (hK01 t ht).2)
    (fun s hs => (hKe s hs).1) fun s hs => (hKe s hs).2
  exact ⟨M', hiso', hM'.of_isIso hiso.symm⟩

end GaussDiagram

end Canon

end
