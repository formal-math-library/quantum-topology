import Canon.GaussDiagram.Formula.LongGaussDiagram
import Canon.Lemmas.SharedLemmas.Switch.LongKnot.Closure
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Virtual.GaussDiagramOf

/-!
# The Gauss diagram of a regular long knot

A Gauss diagram of the closure of a regular long knot, cut open at the point at infinity, is a
Gauss diagram of the long knot. There is no other, since the ends of a Gauss diagram of a long knot
are the parameters over its double points.

## Main results

* `SharedLemmas.LongKnot.exists_hasGaussDiagram_of_closedDiagram`: cutting the closure open.
* `SharedLemmas.LongKnot.existsUnique_hasGaussDiagram`: a regular long knot has exactly one Gauss
  diagram.
-/

open Set Real
open Knot Diagram

namespace SharedLemmas.LongKnot

variable {K : LongKnot}

/-- **Cutting the closure open.** A Gauss diagram of the closure of a regular long knot, cut open
at the point at infinity, is a Gauss diagram of the long knot. -/
theorem exists_hasGaussDiagram_of_closedDiagram (hK : K.IsRegular) {h : ℝ} (hh : 0 < h)
    (h0 : ∀ r, longCurve K h r ≠ 0) {G : GaussDiagramB 1}
    (hG : (closedDiagram hK hh h0).HasGaussDiagram G) : ∃ B, K.HasGaussDiagram B := by
  obtain ⟨ends, θ, hc, hsort, hθ, harrow, hall⟩ := hG
  have hmem (x : Fin G.arrows × Bool) : x ∈ ends 0 := by
    obtain ⟨i, hi⟩ := G.mem_iff x
    exact Cycle.mem_coe_iff.1 (hc 0 ▸ (hi 0).2 (Subsingleton.elim _ _))
  -- the crossing of the long knot at an arrow
  let q (x : Fin G.arrows × Bool) : ℝ := unroll h (θ x)
  have key (a : Fin G.arrows) : (∀ b, 0 < θ (a, b)) ∧ K.proj (q (a, false)) = K.proj (q (a, true)) ∧
      K (q (a, true)) 2 < K (q (a, false)) 2 ∧ (G.sign a = 1 ↔
        0 < planeDet (deriv K.proj (q (a, false))) (deriv K.proj (q (a, true)))) := by
    obtain ⟨⟨h1, ho, hu⟩, hs⟩ := harrow a 0 0 (hmem _) (hmem _)
    have hne := (closedDiagram hK hh h0).not_sameParam_of_over ho hu
    obtain ⟨h2, h3, h4, h5⟩ := unroll_of_closeUp_eq hh h0 (toPlane.injective h1) hne
    obtain ⟨c, hc, h6⟩ : ∃ c, 0 < c ∧ planeDet (deriv (closedDiagram hK hh h0 0) (θ (a, false)))
      (deriv (closedDiagram hK hh h0 0) (θ (a, true))) = c * _ :=
        exists_planeDet_deriv hh h0 h2 h3 h4
    refine ⟨fun b => (hθ (a, b)).1.lt_of_ne fun h7 => ?_, longCurve_eq_iff.1 h4,
      (exists_lt_iff hK h5 (longCurve_eq_iff.1 h4)).1 ho.2,
      (hs.trans ?_).trans (mul_pos_iff_of_pos_left hc)⟩
    · cases b
      exacts [h2 (by rw [← h7]; simp), h3 (by rw [← h7]; simp)]
    · beta_reduce
      rw [(closedDiagram hK hh h0).localWrithe_of_over h1 hne ho, h6]
      split_ifs with h8
      exacts [iff_of_true rfl h8, iff_of_false (by decide) h8]
  -- every crossing of the long knot is the crossing at an arrow
  have hcross {s t : ℝ} (hst : K.proj s = K.proj t) (hlt : K t 2 < K s 2) :
      ∃ a, q (a, false) = s ∧ q (a, true) = t := by
    obtain ⟨s, hs, rfl⟩ := exists_unroll_eq hh s
    obtain ⟨t, ht, rfl⟩ := exists_unroll_eq hh t
    have hs' := (sin_half_pos hs).ne'
    have ht' := (sin_half_pos ht).ne'
    obtain ⟨a, -, -, rfl, rfl⟩ := hall 0 s 0 t hs.1.le hs.2 ht.1.le ht.2
      ⟨congrArg toPlane (by simp only [closeUp, if_neg hs', if_neg ht', longCurve_eq_iff.2 hst]),
        ⟨hs', _, hst, hlt⟩, fun ⟨_, hu⟩ => hlt.not_gt
          ((exists_lt_iff hK (fun h1 => hlt.ne (by rw [h1])) hst.symm).1 hu)⟩
    exact ⟨a, rfl, rfl⟩
  -- the arrow ends in the order of their angles
  let f := List.Nodup.getEquivOfForallMemList (ends 0)
    ((hsort 0).imp fun h => ne_of_apply_ne θ h.ne) hmem
  have hlen : (ends 0).length = 2 * G.arrows := by simpa [mul_comm] using Fintype.card_congr f
  let e : Fin (2 * G.arrows) ≃ Fin G.arrows × Bool := (finCongr hlen.symm).trans f
  let B : BasedGaussDiagram :=
    { arrows := G.arrows
      partner := fun i => e.symm ((e i).1, !(e i).2)
      isHead := fun i => (e i).2
      sign := fun i => G.sign (e i).1
      partner_partner := fun i => by simp
      isHead_partner := fun i => by simp
      sign_partner := fun i => by simp }
  have hB (i : Fin (2 * G.arrows)) : e (B.partner i) = ((e i).1, !(e i).2) := e.apply_symm_apply _
  refine ⟨B, hK, fun i => q (e i), fun i j hij => unroll_lt_unroll hh ((key _).1 _)
    (List.pairwise_iff_getElem.1 (hsort 0) i j _ _ hij) (hθ _).2, fun i => ?_, fun i hi => ?_,
    fun s t hst h => ?_⟩
  · change K.proj (q (e i)) = K.proj (q (e (B.partner i))) ∧
      ((e i).2 = true ↔ K (q (e i)) 2 < K (q (e (B.partner i))) 2)
    rw [hB]
    rcases e i with ⟨a, b⟩
    obtain ⟨-, h1, h2, -⟩ := key a
    cases b
    exacts [⟨h1, by simpa using h2.le⟩, ⟨h1.symm, by simpa using h2⟩]
  · change G.sign (e i).1 = 1 ↔
      0 < planeDet (deriv K.proj (q (e (B.partner i)))) (deriv K.proj (q (e i)))
    rw [hB, show e i = ((e i).1, true) from Prod.ext rfl hi]
    exact (key (e i).1).2.2.2
  · rcases lt_trichotomy (K t 2) (K s 2) with h1 | h1 | h1
    · obtain ⟨a, ha, -⟩ := hcross h h1
      exact ⟨e.symm (a, false), by simpa using ha⟩
    · exact absurd (K.injective' (eq_of_vertProj_eq_of_apply_two_eq h h1.symm)) hst
    · obtain ⟨a, -, ha⟩ := hcross h.symm h1
      exact ⟨e.symm (a, true), by simpa using ha⟩

/-- A long knot has at most one Gauss diagram: its ends are the parameters over double points, in
their order on the line. -/
theorem hasGaussDiagram_unique {G G' : BasedGaussDiagram} (h : K.HasGaussDiagram G)
    (h' : K.HasGaussDiagram G') : G = G' := by
  obtain ⟨hK, θ, hmono, hpair, hsign, hall⟩ := h
  obtain ⟨-, θ', hmono', hpair', hsign', hall'⟩ := h'
  have hne (G : BasedGaussDiagram) (i : Fin (2 * G.arrows)) : i ≠ G.partner i := fun h => by
    simpa [← h] using G.isHead_partner i
  have hrange : range θ = range θ' := by
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨i, rfl⟩
    exacts [hall' _ _ (hmono.injective.ne (hne G i)) (hpair i).1,
      hall _ _ (hmono'.injective.ne (hne G' i)) (hpair' i).1]
  have hm : 2 * G.arrows = 2 * G'.arrows := Fin.equiv_iff_eq.1
    ⟨(Equiv.ofInjective θ hmono.injective).trans ((Equiv.setCongr hrange).trans
      (Equiv.ofInjective θ' hmono'.injective).symm)⟩
  obtain ⟨m, p, hd, s, hpp, hdp, hsp⟩ := G
  obtain ⟨m', p', hd', s', hpp', hdp', hsp'⟩ := G'
  obtain rfl : m = m' := Nat.eq_of_mul_eq_mul_left two_pos hm
  obtain rfl : θ = θ' := (hmono.range_inj hmono').1 hrange
  obtain rfl : p = p' := funext fun i => hmono.injective <| by
    rcases hK.2.2 _ _ _ (hpair i).1.symm (hpair' i).1 with h | h | h
    exacts [absurd (hmono.injective h).symm (hne ⟨m, p, hd, s, hpp, hdp, hsp⟩ i),
      absurd (hmono.injective h) (hne ⟨m, p', hd', s', hpp', hdp', hsp'⟩ i), h]
  obtain rfl : hd = hd' := funext fun i => Bool.eq_iff_iff.2 ((hpair i).2.trans (hpair' i).2.symm)
  have hs (i : Fin (2 * m)) (hi : hd i = true) : s i = s' i := by
    have := (hsign i hi).trans (hsign' i hi).symm
    dsimp only at this
    rcases Int.units_eq_one_or (s i) with h | h <;>
      rcases Int.units_eq_one_or (s' i) with h' | h' <;>
      rw [h, h'] at this ⊢ <;> revert this <;> decide
  obtain rfl : s = s' := funext fun i => by
    cases hi : hd i
    exacts [hsp i ▸ hsp' i ▸ hs (p i) (by simp [hdp, hi]), hs i hi]
  rfl

/-- **A regular long knot has exactly one Gauss diagram**, the one of its closure cut open. -/
theorem existsUnique_hasGaussDiagram (hK : K.IsRegular) : ∃! G, K.HasGaussDiagram G := by
  obtain ⟨h, hh, h0⟩ := exists_longCurve_ne_zero K
  let D := closedDiagram hK hh h0
  obtain ⟨G, hG⟩ := D.exists_gaussDiagram fun i s _ _ => D.localWrithe (D i s) = 1
  obtain ⟨B, hB⟩ := exists_hasGaussDiagram_of_closedDiagram hK hh h0 (G := G) hG
  exact ⟨B, hB, fun _ hB' => hasGaussDiagram_unique hB' hB⟩

end SharedLemmas.LongKnot
