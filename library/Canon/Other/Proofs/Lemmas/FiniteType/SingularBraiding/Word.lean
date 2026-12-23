import Canon.Other.Proofs.Lemmas.Braid.Braiding.Marked
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Braid.Closure.Switch
import Canon.Other.Proofs.Lemmas.Knot.CircleParameters
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Visits
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SwitchProjection
import Canon.Other.Proofs.Knot.KnotType

/-!
# One braid word for all switchings of marked crossings

A centred knot in general position is given with some crossings at which both strands turn
anticlockwise about the origin. The marked braiding of the knot shows that all knots got by
switching these crossings are braided alike: the closure of one braid word has one positive
crossing for each marked one, at nearly the same parameters, and switching these gives the
closures that project to all the knots.

## Main results

* `Canon.SingularBraiding.exists_markedWord_of_marking`
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon.SingularBraiding

open Braiding CircleParam

/-- The parameters within `δ` of `b` round the circle. -/
def circleWindow (b δ : ℝ) : Set ℝ := {t | ∃ k : ℤ, |t - b - k| < δ}

/-- Every marked crossing is a positive crossing of one closed braid, visited at nearly the same
parameters, and switching these crossings gives the knots in which the marked ones are switched. -/
theorem exists_markedWord_of_marking {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Link)
    (hL : L.IsGeneric) (hc : L.IsCentred) (z : Fin L.numComponents) (hz : ∀ i, i = z)
    (a b : ι → ℝ)
    (hab : ∀ p, L.shadow z (a p) = L.shadow z (b p) ∧ 0 < L.turn z (a p) ∧ 0 < L.turn z (b p) ∧
      L.curve z (b p) 2 < L.curve z (a p) 2)
    (hpos : ∀ p, 0 < Link.planeCross (deriv (L.shadow z) (a p)) (deriv (L.shadow z) (b p)))
    (hinj : ∀ p q, L.shadow z (a p) = L.shadow z (a q) → p = q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (w : BraidWord n) (v : Fin w.length × Bool → Fin L.numComponents × ℝ)
      (c : ι → Fin w.length),
      w.closureDiagram.FollowsOrder v ∧ Nonempty (Fin n) ∧
      (∀ i j, (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle i j) ∧ Injective c ∧
      (∀ p, (w.get (c p)).2 = true) ∧
      (∀ p β, (v (c p, β)).2 ∈ circleWindow (if β then a p else b p) δ) ∧
      ∀ U : Finset ι, ∃ (f : Fin L.numComponents → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
        (hp : ∀ i, Periodic (f i) 1) (hsep : L.SeparatesDoublePoints f) (K : Knot),
        (∀ p, f z (b p) < f z (a p) ↔ p ∉ U) ∧
        (∀ s t, L.shadow z s = L.shadow z t → (s : UnitAddCircle) ≠ t →
          (∀ p, L.shadow z s ≠ L.shadow z (a p)) →
            (f z t < f z s ↔ L.curve z t 2 < L.curve z s 2)) ∧
        K.1.IsIsotopic (L.withHeight hL f hf hp hsep) ∧
        (BraidGroup.ofWord (w.flipAt (U.image c))).IsClosure K.1 := by
  classical
  obtain ⟨M, hM, e, D, strand, cr, hb, hs, hcr, hnear, hsign, -, hU⟩ :=
    exists_markedBraiding L hL hc (fun p => (z, a p)) (fun p => (z, b p))
      ⟨fun p => (hab p).1, fun p => (hab p).2.1, fun p => (hab p).2.2.1,
        fun p => (hab p).2.2.2, fun p => (hpos p).ne', hinj⟩ hδ one_pos one_pos
  have hV := hs.isVisitPlacement
  set w := hb.braidWord hV
  set E := hb.letterEquiv hV
  have hEpos : ∀ c, w.closureDiagram.isPositive (E c) = D.isPositive c := fun c =>
    (hb.get_letterEquiv hV c).2
  have hw : w.closureDiagram.IsProjectionVia M fun x => strand (E.symm x.1, x.2) :=
    hs.reindex (D' := w.closureDiagram) (hs.2.2.2.2.trans (hb.card_untouched hV hM).symm) E hEpos
      (hb.map_edge_letterEquiv hM hs)
  have : Subsingleton (Fin L.numComponents) := ⟨fun i j => (hz i).trans (hz j).symm⟩
  have hnum : M.numComponents = 1 := by
    have h : Nat.card (Fin M.numComponents) = 1 := (Nat.card_congr e.symm).trans
      (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨z⟩⟩)
    simpa using h
  obtain ⟨hcycle, hn⟩ : (∀ i j, (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle i j) ∧
      Nonempty (Fin (Fintype.card hb.Sheet)) := by
    have hrep : w.closureDiagram.Represents M := ⟨M, M.isIsotopic_refl, hM, _, hw⟩
    have h1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
        (BraidGroup.toPerm (BraidGroup.ofWord w)))) = 1 := by
      rw [← BraidWord.numComponents_closureDiagram, hrep.numComponents_eq]
      exact hnum
    obtain ⟨hsub, ⟨q⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
    exact ⟨fun i j =>
      Quotient.exact (s := Equiv.Perm.SameCycle.setoid _) (Subsingleton.elim _ _),
      ⟨q.exists_rep.choose⟩⟩
  refine ⟨_, w, fun x => (e.symm (strand (E.symm x.1, x.2)).1, (strand (E.symm x.1, x.2)).2),
    fun p => E (cr p), ?_, hn, hcycle, E.injective.comp hcr,
    fun p => (hEpos (cr p)).trans ((hsign p).2 (hpos p)), fun p β => ?_, fun U => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hw.followsOrder
    refine ⟨fun x y h h' => h₁ x y (e.symm.injective h) h', fun x => ?_⟩
    obtain ⟨y, hy, hy', hgap⟩ := h₂ x
    exact ⟨y, hy, congrArg e.symm hy', fun u hu => hgap u (e.symm.injective hu)⟩
  · obtain ⟨-, k, hk⟩ := hnear p β
    refine ⟨k, ?_⟩
    simp only [Equiv.symm_apply_apply]
    cases β <;> simpa using hk
  obtain ⟨f, hf, hp, hsep, f', hf', hp', hsep', hmarked, hother, hiso, hswitch⟩ := hU U
  refine ⟨f, hf, hp, hsep, ⟨M.withHeight hM f' hf' hp' hsep', hnum⟩, hmarked,
    fun s t h hne hnm => hother (z, s) (z, t) h (fun h' => hne ?_) hnm,
    hiso.isIsotopic.symm, w.flipAt (U.image fun p => E (cr p)), rfl, _,
    Link.isIsotopic_refl _, LinkDiagram.IsProjectionOf.of_isIso ?_
      (w.isIso_closureDiagram_flipAt _)⟩
  · rw [← coe_fract s, ← coe_fract t, show Int.fract s = Int.fract t from congrArg Prod.snd h']
  obtain ⟨hinj', hrange, hcross, hedge, hfree⟩ := hw
  refine LinkDiagram.isProjectionOf_withHeight (hf := hf') (hp := hp') (hsep := hsep') hM hinj'
    hrange hcross hedge hfree _ fun (x : Fin w.length) => ?_
  have hmem : x ∈ U.image (fun p => E (cr p)) ↔ E.symm x ∈ U.image cr := by
    simp only [Finset.mem_image, Equiv.eq_symm_apply]
  have hne : f' (strand (E.symm x, false)).1 (strand (E.symm x, false)).2 ≠
      f' (strand (E.symm x, true)).1 (strand (E.symm x, true)).2 := fun e'' => by
    have := hsep' _ _ (hV.mem_Ico _) (hV.mem_Ico _) (hV.shadow_eq _).symm e''
    simpa using congrArg Prod.snd (hV.injective this)
  simp only [LinkDiagram.switchVisits]
  split_ifs with hx
  · simp only [Bool.not_true, Bool.not_false]
    exact lt_of_le_of_ne (not_lt.1 fun h' => (hswitch _).1 h' (hmem.1 hx)) hne.symm
  · exact (hswitch _).2 fun h' => hx (hmem.2 h')

end Canon.SingularBraiding

end
