import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Mathlib.Data.Fintype.Sum

/-!
# Projections of links that lie apart

If the shadows of two links do not meet, the split union of their diagrams is the projection of
the link that they form. Translating a link does not change its diagrams.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram

variable {D D' : LinkDiagram} {L L' U : Link}

/-- Links with shadows apart project to the split union of their diagrams. -/
theorem IsProjectionOf.disjointUnion (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    (e : Fin L.numComponents ⊕ Fin L'.numComponents ≃ Fin U.numComponents)
    (hl : ∀ i, U.curve (e (.inl i)) = L.curve i) (hr : ∀ j, U.curve (e (.inr j)) = L'.curve j)
    (hsep : ∀ i j s t, L.shadow i s ≠ L'.shadow j t) :
    (D.disjointUnion D').IsProjectionOf U := by
  obtain ⟨hg, f, hf, hrange, hcross, hedge, hfree⟩ := hD
  obtain ⟨hg', f', hf', hrange', hcross', hedge', hfree'⟩ := hD'
  have sl : ∀ i, U.shadow (e (.inl i)) = L.shadow i := fun i => by
    funext t; simp [Link.shadow, hl]
  have sr : ∀ j, U.shadow (e (.inr j)) = L'.shadow j := fun j => by
    funext t; simp [Link.shadow, hr]
  have hll : ∀ (i : Fin L.numComponents × ℝ) q, U.shadow (q : Fin U.numComponents × ℝ).1 q.2 = L.shadow i.1 i.2 →
      ∃ k, q.1 = e (.inl k) ∧ L.shadow k q.2 = L.shadow i.1 i.2 := fun i q h => by
    obtain ⟨k | k, hk⟩ := e.surjective q.1 <;> rw [← hk] at h
    · exact ⟨k, hk.symm, by rwa [sl] at h⟩
    · rw [sr] at h; exact absurd h.symm (hsep _ _ _ _)
  have hrr : ∀ (i : Fin L'.numComponents × ℝ) q, U.shadow (q : Fin U.numComponents × ℝ).1 q.2 = L'.shadow i.1 i.2 →
      ∃ k, q.1 = e (.inr k) ∧ L'.shadow k q.2 = L'.shadow i.1 i.2 := fun i q h => by
    obtain ⟨k | k, hk⟩ := e.surjective q.1 <;> rw [← hk] at h
    · rw [sl] at h; exact absurd h (hsep _ _ _ _)
    · exact ⟨k, hk.symm, by rwa [sr] at h⟩
  have dl : ∀ i t, U.IsDoublePoint (e (.inl i), t) ↔ L.IsDoublePoint (i, t) := fun i t => by
    constructor
    · rintro ⟨q, hq, hne, h⟩
      obtain ⟨k, hk, h'⟩ := hll (i, t) q (by simpa [sl] using h)
      exact ⟨(k, q.2), hq, fun hh => hne ⟨by obtain ⟨rfl : k = i, -⟩ := hh; exact hk, hh.2⟩, h'⟩
    · rintro ⟨q, hq, hne, h⟩
      exact ⟨(e (.inl q.1), q.2), hq, fun hh => hne ⟨by simpa using hh.1, hh.2⟩, by simpa [sl]⟩
  have dr : ∀ i t, U.IsDoublePoint (e (.inr i), t) ↔ L'.IsDoublePoint (i, t) := fun i t => by
    constructor
    · rintro ⟨q, hq, hne, h⟩
      obtain ⟨k, hk, h'⟩ := hrr (i, t) q (by simpa [sr] using h)
      exact ⟨(k, q.2), hq, fun hh => hne ⟨by obtain ⟨rfl : k = i, -⟩ := hh; exact hk, hh.2⟩, h'⟩
    · rintro ⟨q, hq, hne, h⟩
      exact ⟨(e (.inr q.1), q.2), hq, fun hh => hne ⟨by simpa using hh.1, hh.2⟩, by simpa [sr]⟩
  refine ⟨⟨fun i t => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne h => ?_⟩, ?_⟩
  · obtain ⟨k | k, rfl⟩ := e.surjective i
    · simpa [sl] using hg.immersed k t
    · simpa [sr] using hg'.immersed k t
  · obtain ⟨a, s⟩ := p
    obtain ⟨k | k, rfl⟩ := e.surjective a
    · rw [sl] at h₁ h₂
      obtain ⟨b, hb, hb'⟩ := hll (k, s) q h₁.symm
      obtain ⟨c, hc, hc'⟩ := hll (k, s) r h₂.symm
      have := hg.double (k, s) (b, q.2) (c, r.2) hp hq hr hb'.symm hc'.symm
      simpa [Prod.ext_iff, hb, hc] using this
    · rw [sr] at h₁ h₂
      obtain ⟨b, hb, hb'⟩ := hrr (k, s) q h₁.symm
      obtain ⟨c, hc, hc'⟩ := hrr (k, s) r h₂.symm
      have := hg'.double (k, s) (b, q.2) (c, r.2) hp hq hr hb'.symm hc'.symm
      simpa [Prod.ext_iff, hb, hc] using this
  · obtain ⟨a, s⟩ := p
    obtain ⟨k | k, rfl⟩ := e.surjective a
    · rw [sl] at h ⊢
      obtain ⟨b, hb, hb'⟩ := hll (k, s) q h.symm
      have := hg.transverse (k, s) (b, q.2) hp hq
        (fun hh => hne (by simp [Prod.ext_iff] at hh ⊢; simp [hb, hh])) hb'.symm
      simpa [hb, sl] using this
    · rw [sr] at h ⊢
      obtain ⟨b, hb, hb'⟩ := hrr (k, s) q h.symm
      have := hg'.transverse (k, s) (b, q.2) hp hq
        (fun hh => hne (by simp [Prod.ext_iff] at hh ⊢; simp [hb, hh])) hb'.symm
      simpa [hb, sr] using this
  let g : Fin D.numCrossings ⊕ Fin D'.numCrossings → Bool → Fin U.numComponents × ℝ :=
    fun c b => c.elim (fun c => (e (.inl (f (c, b)).1), (f (c, b)).2))
      fun c => (e (.inr (f' (c, b)).1), (f' (c, b)).2)
  let F : Fin (D.numCrossings + D'.numCrossings) × Bool → Fin U.numComponents × ℝ :=
    fun v => g (finSumFinEquiv.symm v.1) v.2
  have Fl : ∀ c b, F (Fin.castAdd _ c, b) = (e (.inl (f (c, b)).1), (f (c, b)).2) :=
    fun c b => by simp [F, g]
  have Fr : ∀ c b, F (Fin.natAdd _ c, b) = (e (.inr (f' (c, b)).1), (f' (c, b)).2) :=
    fun c b => by simp [F, g]
  have hF : Function.Injective F := fun v w h => by
    obtain ⟨c, b⟩ := v
    obtain ⟨c', b'⟩ := w
    induction c using Fin.addCases <;> induction c' using Fin.addCases <;> simp [Fl, Fr] at h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hf (Prod.ext h.1 h.2)); rfl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hf' (Prod.ext h.1 h.2)); rfl
  have hmem : ∀ v, (F v).2 ∈ Ico (0 : ℝ) 1 ∧ U.IsDoublePoint (F v) := fun v => by
    obtain ⟨c, b⟩ := v
    induction c using Fin.addCases with
    | left c => simp only [Fl, dl]; exact (hrange _).1 ⟨(c, b), rfl⟩
    | right c => simp only [Fr, dr]; exact (hrange' _).1 ⟨(c, b), rfl⟩
  have hsgn : ∀ c, U.shadow (F (c, true)).1 (F (c, true)).2 =
        U.shadow (F (c, false)).1 (F (c, false)).2 ∧
      U.curve (F (c, false)).1 (F (c, false)).2 2 < U.curve (F (c, true)).1 (F (c, true)).2 2 ∧
      (Sum.elim D.isPositive D'.isPositive (finSumFinEquiv.symm c) = true ↔
        0 < Link.planeCross (deriv (U.shadow (F (c, true)).1) (F (c, true)).2)
          (deriv (U.shadow (F (c, false)).1) (F (c, false)).2)) := fun c => by
    induction c using Fin.addCases with
    | left c => simpa [Fl, sl, hl] using hcross c
    | right c => simpa [Fr, sr, hr] using hcross' c
  have hnext : ∀ (c : Fin (D.numCrossings + D'.numCrossings)) b, ∃ c' b',
      D.sumSlots D'.toUnorientedDiagram (Sum.map D.edge D'.edge ((D.sumSlots
        D'.toUnorientedDiagram).symm (c, (D.disjointUnion D').outSlot c b))) =
          (c', (D.disjointUnion D').inSlot c' b') ∧
      (F (c', b')).1 = (F (c, b)).1 ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        (∃ k : ℤ, (F (c, b)).2 + δ = (F (c', b')).2 + k) ∧
        ∀ u ∈ Ioo (F (c, b)).2 ((F (c, b)).2 + δ), ¬ U.IsDoublePoint ((F (c, b)).1, u) := by
    intro c b
    induction c using Fin.addCases with
    | left c =>
      obtain ⟨c', b', he, hc, δ, hδ, hδ1, hk, hu⟩ := hedge c b
      refine ⟨Fin.castAdd _ c', b', ?_, by simp [Fl, hc], δ, hδ, hδ1, by simpa [Fl] using hk,
        fun u hu' => by simpa [Fl, dl] using hu u (by simpa [Fl] using hu')⟩
      simp [LinkDiagram.disjointUnion, UnorientedDiagram.sumSlots, outSlot, inSlot] at he ⊢
      simp [he]; rfl
    | right c =>
      obtain ⟨c', b', he, hc, δ, hδ, hδ1, hk, hu⟩ := hedge' c b
      refine ⟨Fin.natAdd _ c', b', ?_, by simp [Fr, hc], δ, hδ, hδ1, by simpa [Fr] using hk,
        fun u hu' => by simpa [Fr, dr] using hu u (by simpa [Fr] using hu')⟩
      simp [LinkDiagram.disjointUnion, UnorientedDiagram.sumSlots, outSlot, inSlot] at he ⊢
      simp [he]; rfl
  refine ⟨F, hF, fun p => ⟨?_, fun ⟨hp, hd⟩ => ?_⟩, hsgn, hnext, ?_⟩
  · rintro ⟨v, rfl⟩
    exact hmem v
  · obtain ⟨a, s⟩ := p
    obtain ⟨k | k, rfl⟩ := e.surjective a
    · obtain ⟨⟨c, b⟩, h⟩ := (hrange (k, s)).2 ⟨hp, (dl k s).1 hd⟩
      exact ⟨(Fin.castAdd D'.numCrossings c, b), (Fl c b).trans (by rw [h])⟩
    · obtain ⟨⟨c, b⟩, h⟩ := (hrange' (k, s)).2 ⟨hp, (dr k s).1 hd⟩
      exact ⟨(Fin.natAdd D.numCrossings c, b), (Fr c b).trans (by rw [h])⟩
  · show D.numFreeCircles + D'.numFreeCircles = _
    rw [hfree, hfree', ← Nat.card_sum]
    refine Nat.card_congr ((Equiv.subtypeSum.symm).trans
      (e.subtypeEquiv (p := Sum.elim (fun i => ∀ x, (f x).1 ≠ i) fun j => ∀ x, (f' x).1 ≠ j)
        fun a => ?_))
    suffices key : (∀ v : Fin (D.numCrossings + D'.numCrossings) × Bool, (F v).1 ≠ e a) ↔
        Sum.elim (fun i => ∀ x, (f x).1 ≠ i) (fun j => ∀ x, (f' x).1 ≠ j) a from key.symm
    rcases a with a | a <;> simp [Prod.forall, Fin.forall_fin_add, Fl, Fr]

/-- A translated link has the same diagrams. -/
theorem IsProjectionOf.of_curve_eq_add (hD : D.IsProjectionOf L)
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (v : EuclideanSpace ℝ (Fin 3))
    (he : ∀ i t, L'.curve (e i) t = v + L.curve i t) : D.IsProjectionOf L' := by
  obtain ⟨hg, f, hf, hrange, hcross, hedge, hfree⟩ := hD
  have hs : ∀ i, L'.shadow (e i) = fun t => (v 0, v 1) + L.shadow i t := fun i => by
    funext t; simp [Link.shadow, he]
  have hd : ∀ i t, deriv (L'.shadow (e i)) t = deriv (L.shadow i) t := fun i t => by
    rw [hs, deriv_const_add]
  have hdp : ∀ i t, L'.IsDoublePoint (e i, t) ↔ L.IsDoublePoint (i, t) := fun i t => by
    constructor
    · rintro ⟨⟨j, u⟩, hq, hne, h⟩
      obtain ⟨k, rfl⟩ := e.surjective j
      exact ⟨(k, u), hq, fun hh => hne ⟨congrArg e hh.1, hh.2⟩, by simpa [hs] using h⟩
    · rintro ⟨q, hq, hne, h⟩
      exact ⟨(e q.1, q.2), hq, fun hh => hne ⟨e.injective hh.1, hh.2⟩, by simpa [hs] using h⟩
  refine ⟨⟨fun i t => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne h => ?_⟩,
    fun x => (e (f x).1, (f x).2), fun x y h => hf ?_, fun p => ?_, fun c => ?_, fun c b => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := e.surjective i
    rw [hd]; exact hg.immersed k t
  · obtain ⟨a, s⟩ := p
    obtain ⟨b, t⟩ := q
    obtain ⟨c, u⟩ := r
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨c, rfl⟩ := e.surjective c
    simpa [Prod.ext_iff] using hg.double (a, s) (b, t) (c, u) hp hq hr
      (by simpa [hs] using h₁) (by simpa [hs] using h₂)
  · obtain ⟨a, s⟩ := p
    obtain ⟨b, t⟩ := q
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [hd, hd]
    exact hg.transverse (a, s) (b, t) hp hq (fun hh => hne (by simpa [Prod.ext_iff] using hh))
      (by simpa [hs] using h)
  · simpa [Prod.ext_iff] using h
  · obtain ⟨a, s⟩ := p
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [hdp, show (e a, s).2 = (a, s).2 from rfl, ← hrange]
    simp [Prod.ext_iff]
  · simpa [hs, hd, he] using hcross c
  · obtain ⟨c', b', h1, h2, δ, hδ, hδ1, hk, hu⟩ := hedge c b
    exact ⟨c', b', h1, congrArg e h2, δ, hδ, hδ1, hk, fun u hu' => by
      simpa [hdp] using hu u hu'⟩
  · rw [hfree]
    exact Nat.card_congr (e.subtypeEquiv fun i => by simp)

end Canon.LinkDiagram

end
