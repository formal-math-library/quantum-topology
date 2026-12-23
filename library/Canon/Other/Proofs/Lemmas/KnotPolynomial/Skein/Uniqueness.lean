import Canon.Other.Proofs.KnotPolynomial.Homfly
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Switch
import Canon.Other.Proofs.Lemmas.Knot.UnlinkOrientation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketRecursion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LinkTypes
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.UnlinkTriple
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Value
import Mathlib.Algebra.Module.Equiv.Defs

/-!
# The skein relation determines an invariant by its values on trivial links

Switching the crossings of a diagram at which a traversal does not ascend leads to a trivial link,
and each switch costs a link with one crossing less. So an isotopy invariant with values in a
module that obeys the skein relation and vanishes on all trivial links vanishes everywhere.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

/-- Switching a crossing twice gives the code back. -/
lemma isIso_switchCrossing_switchCrossing (D : LinkDiagram) (c : Fin D.numCrossings) :
    D.IsIso ((D.switchCrossing c).switchCrossing c) := by
  let k : Fin D.numCrossings → Fin 4 :=
    fun d => if d = c then (if D.isPositive c then 3 else 1) else 0
  let k' : Fin D.numCrossings → Fin 4 :=
    fun d => if d = c then (if !D.isPositive c then 3 else 1) else 0
  have hk : ∀ x, D.rotateSlots k (D.rotateSlots k' x) = x := by
    rintro ⟨d, s⟩
    by_cases hd : d = c
    · subst hd
      cases h : D.isPositive d <;> simp [k, k', UnorientedDiagram.rotateSlots, h] <;>
        (revert s; decide)
    · simp [k, k', UnorientedDiagram.rotateSlots, hd]
  have hk' : ∀ x, (D.rotateSlots k').symm ((D.rotateSlots k).symm x) = x := fun x => by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, hk]
  refine ⟨rfl, Equiv.refl _, fun (d : Fin D.numCrossings) => ?_, fun x => ?_⟩
  · show (if d = c then !(if d = c then !D.isPositive d else D.isPositive d)
      else (if d = c then !D.isPositive d else D.isPositive d)) = D.isPositive d
    split_ifs <;> simp
  · show D.edge x = ((D.switchCrossing c).switchCrossing c).edge x
    simp only [switchCrossing, UnorientedDiagram.rotate, ↓reduceIte]
    exact ((hk' _).trans (congrArg D.edge (hk x))).symm

/-- At a crossing of a projection, the smoothed diagram has a component. -/
lemma numComponents_smooth_ne_zero (D : LinkDiagram) (c : Fin D.numCrossings) :
    (D.smooth c).numComponents ≠ 0 :=
  (UnorientedDiagram.numComponents_ne_zero_iff _).2
    (D.toUnorientedDiagram.smooth_numCrossings_ne_zero_or c _)

end LinkDiagram

section Module

open SkeinState LinkDiagram

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : Rˣ} {z : R}

/-- An isotopy invariant that obeys the skein relation and vanishes on trivial links vanishes. -/
theorem eq_zero_of_skein (f : Link → M) (hiso : ∀ L L', L.IsIsotopic L' → f L = f L')
    (hskein : ∀ Lp Lm L₀ : Link, Lp.IsSkeinTriple Lm L₀ →
      (↑v⁻¹ : R) • f Lp - (v : R) • f Lm = z • f L₀)
    (hunlink : ∀ L : Link, L.IsUnlink → f L = 0) (L : Link) : f L = 0 := by
  suffices key : ∀ (n : ℕ) (E : LinkDiagram) (L : Link), E.numCrossings = n →
      E.IsProjectionOf L → f L = 0 by
    obtain ⟨E, L', hL, hE⟩ := L.exists_represents
    exact (hiso L L' hL).trans (key _ E L' rfl hE)
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  suffices inner : ∀ (k : ℕ) (E : LinkDiagram) (L : Link) (ts : List (List _)),
      E.numCrossings = n → E.IsProjectionOf L → IsTraversal E.visitPerm ts →
      (Finset.univ.filter fun c => E.upperVisit c ≠ ascendingPattern ts.flatten c).card = k →
      f L = 0 by
    intro E L hn hE
    obtain ⟨ts, hts⟩ := exists_isTraversal E.visitPerm
    exact inner _ E L ts hn hE hts rfl
  intro k
  induction k with
  | zero =>
    intro E L ts _ hE hts hk
    have heq : ∀ c, E.upperVisit c = ascendingPattern ts.flatten c := fun c => by
      by_contra h
      exact Finset.notMem_empty c (Finset.card_eq_zero.1 hk ▸
        Finset.mem_filter.2 ⟨Finset.mem_univ c, h⟩)
    exact hunlink L (hE.isUnlink_of_isAscending hts
      ((isAscending_ascendingPattern _ hts.nodup).congr fun c _ => heq c))
  | succ k ihk =>
    intro E L ts hn hE hts hk
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.zero_lt_succ k |>.trans_eq hk.symm)
    have hc' := (Finset.mem_filter.1 hc).2
    obtain ⟨L', hE'⟩ := hE.exists_switchCrossing c
    have hcount : (Finset.univ.filter fun d =>
        switchAt E.upperVisit c d ≠ ascendingPattern ts.flatten d).card = k := by
      have herase : (Finset.univ.filter fun d =>
          switchAt E.upperVisit c d ≠ ascendingPattern ts.flatten d) =
          (Finset.univ.filter fun d => E.upperVisit d ≠ ascendingPattern ts.flatten d).erase c := by
        ext d
        by_cases hd : d = c
        · subst hd
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
            switchAt_apply_self, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
          revert hc'
          cases E.upperVisit d <;> cases ascendingPattern ts.flatten d <;> simp
        · simp [switchAt_apply_of_ne hd, hd]
      rw [herase, Finset.card_erase_of_mem hc, hk, Nat.add_sub_cancel]
    have hswitch : f L' = 0 := by
      refine ihk (E.switchCrossing c) L' ts hn hE'
        ((E.visitPerm_switchCrossing c).symm ▸ hts) ?_
      exact (congrArg (fun o : Fin E.numCrossings → Bool => (Finset.univ.filter fun d =>
        o d ≠ ascendingPattern ts.flatten d).card) (E.upperVisit_switchCrossing c)).trans hcount
    have hlt : E.numCrossings - 1 < n := by have := c.isLt; omega
    cases hp : E.isPositive c with
    | true =>
      obtain ⟨L₀, hE₀⟩ := hE.exists_smooth c
      have h := hskein L L' L₀ ⟨E, E.switchCrossing c, E.smooth c,
        ⟨c, hp, isIso_refl _, isIso_refl _⟩, hE.represents, hE'.represents, hE₀.represents⟩
      rw [hswitch, ih _ hlt _ L₀ rfl hE₀, smul_zero, smul_zero, sub_zero] at h
      exact (v⁻¹).isUnit.smul_eq_zero.1 h
    | false =>
      obtain ⟨L₀, hE₀⟩ := hE'.exists_smooth c
      have h := hskein L' L L₀ ⟨E.switchCrossing c, E, (E.switchCrossing c).smooth c,
        ⟨c, by simp [switchCrossing, hp], isIso_switchCrossing_switchCrossing E c, isIso_refl _⟩,
        hE'.represents, hE.represents, hE₀.represents⟩
      rw [hswitch, ih _ hlt _ L₀ rfl hE₀, smul_zero, smul_zero, zero_sub, neg_eq_zero] at h
      exact v.isUnit.smul_eq_zero.1 h

end Module

/-- The links of a skein triple have components. -/
lemma Link.IsSkeinTriple.numComponents_ne_zero {Lp Lm L₀ : Link} (h : Lp.IsSkeinTriple Lm L₀) :
    Lp.numComponents ≠ 0 ∧ Lm.numComponents ≠ 0 ∧ L₀.numComponents ≠ 0 := by
  obtain ⟨Dp, Dm, D₀, ⟨c, -, hm, h₀⟩, rp, rm, r₀⟩ := h
  have hc : ∀ D : UnorientedDiagram, Fin D.numCrossings → D.numComponents ≠ 0 := fun D d =>
    D.numComponents_ne_zero_iff.2 (Or.inl (Fin.pos d).ne')
  refine ⟨rp.numComponents_eq ▸ hc _ c, ?_, ?_⟩
  · obtain ⟨-, e, -⟩ := hm
    exact rm.numComponents_eq ▸ hc _ (e.symm c)
  · rw [← r₀.numComponents_eq, (LinkDiagram.IsIso.toUnoriented h₀).numComponents_eq]
    exact Dp.numComponents_smooth_ne_zero c

section Homfly

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R}

/-- If `z` is not a zero divisor, there is at most one HOMFLY-PT invariant. -/
theorem IsHomflyInvariant.unique (hz : IsLeftRegular z) {P P' : NonemptyLinkType → R}
    (hP : IsHomflyInvariant v z P) (hP' : IsHomflyInvariant v z P') : P = P' := by
  let f : Link → R := fun L =>
    if h : L.numComponents ≠ 0 then P (.of L h) - P' (.of L h) else 0
  have hiso : ∀ L L', L.IsIsotopic L' → f L = f L' := fun L L' hL => by
    have hn : L.numComponents = L'.numComponents :=
      Fin.equiv_iff_eq.mp (hL.elim fun e _ => ⟨e⟩)
    by_cases h : L.numComponents ≠ 0
    · simp only [f, dif_pos h, dif_pos (hn ▸ h : L'.numComponents ≠ 0)]
      rw [NonemptyLinkType.of_eq_of_isIsotopic (h' := hn ▸ h) hL]
    · simp only [f, dif_neg h, dif_neg (hn ▸ h : ¬ L'.numComponents ≠ 0)]
  have hskein : ∀ Lp Lm L₀ : Link, Lp.IsSkeinTriple Lm L₀ →
      (↑v⁻¹ : R) • f Lp - (v : R) • f Lm = z • f L₀ := fun Lp Lm L₀ ht => by
    obtain ⟨hp, hm, h₀⟩ := ht.numComponents_ne_zero
    have e := hP.skein _ _ _ hp hm h₀ ht
    have e' := hP'.skein _ _ _ hp hm h₀ ht
    simp only [f, dif_pos hp, dif_pos hm, dif_pos h₀, smul_eq_mul]
    linear_combination e - e'
  have hval : ∀ n, f (Link.unlink n) = 0 := by
    intro n
    induction n with
    | zero => exact dif_neg (by simp [Link.unlink])
    | succ n ih =>
      cases n with
      | zero =>
        have hu : (Link.unlink 1).IsUnknot := Link.isIsotopicUnoriented_refl _
        have h1 : (Link.unlink 1).numComponents ≠ 0 := one_ne_zero
        simp only [f, Nat.zero_add, dif_pos h1, hP.unknot _ _ hu, hP'.unknot _ _ hu, sub_self]
      | succ n =>
        have h := hskein _ _ _ (Link.isSkeinTriple_unlink n)
        rw [ih, smul_zero, smul_zero, sub_zero, smul_eq_mul] at h
        exact hz (by simpa using h.symm)
  have h0 : ∀ L, f L = 0 := eq_zero_of_skein f hiso hskein fun L hL =>
    (hiso _ _ hL.isIsotopic_unlink).trans (hval _)
  funext ⟨T, hT⟩
  induction T using Quotient.inductionOn with | h L => ?_
  have hL : L.numComponents ≠ 0 := hT
  have := h0 L
  simp only [f, dif_pos hL] at this
  exact sub_eq_zero.1 this

/-- If `z` is invertible there is exactly one HOMFLY-PT invariant. -/
theorem existsUnique_isHomflyInvariant_of_isUnit (hz : IsUnit z) :
    ∃! P, IsHomflyInvariant v z P := by
  obtain ⟨P, hP⟩ := exists_isHomflyInvariant (μ := (↑hz.unit⁻¹ : R) * ((↑v⁻¹ : R) - v))
    (show z * _ = _ by rw [← mul_assoc, hz.mul_val_inv, one_mul])
  exact ⟨P, hP, fun P' h => h.unique hz.isRegular.left hP⟩

/-- If `z` is not a zero divisor, a HOMFLY-PT invariant is the skein value of any diagram. -/
theorem IsHomflyInvariant.eq_skeinValue (hz : IsLeftRegular z) {P : NonemptyLinkType → R}
    (hP : IsHomflyInvariant v z P) {g : ℕ → R}
    (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c) (h1 : g 1 = 1) {L : Link}
    (h : L.numComponents ≠ 0) {D : LinkDiagram} (hD : D.Represents L) :
    P (.of L h) = D.skeinValue hg := by
  obtain ⟨P', hP', hval⟩ := exists_isHomflyInvariant_skeinValue hg h1
  rw [hP.unique hz hP', hval L h D hD]

end Homfly

end Canon
