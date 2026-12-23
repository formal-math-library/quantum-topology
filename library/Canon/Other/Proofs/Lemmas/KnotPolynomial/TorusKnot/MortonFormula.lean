import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.TorusLinkSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.ClosureTrace

/-!
# Morton's formula for the coloured Jones polynomials of torus knots

Every diagram of a torus knot of type `(p, q)` has `A² - A⁻²` times its coloured Jones polynomials
equal to Morton's sums: for positive `p` and `q` by the closed torus braid, otherwise by the
symmetries of the torus knot and its mirror image.

## Main results

* `Canon.TorusKnotJones.coloredJones_eq_mortonSum`
* `Canon.TorusKnotJones.exists_coloredJones_eq_mortonSum`
-/

noncomputable section

open LaurentPolynomial

namespace Canon.TorusKnotJones

/-- The mirror image of a torus knot is the torus knot with one parameter negated. -/
theorem torusLink_mirror_isIsotopic {p q : ℤ} (h : IsCoprime p q) :
    (Link.torusLink p q).mirror.IsIsotopic (Link.torusLink p (-q)) := by
  have hd : Int.gcd p q = 1 := Int.isCoprime_iff_gcd_eq_one.1 h
  have hd' : Int.gcd p (-q) = 1 := by rw [Int.gcd_neg]; exact hd
  refine ⟨finCongr (hd.trans hd'.symm), .refl, fun _ => .id, ?_⟩
  show ∀ (i : Fin (Int.gcd p q)) (t : ℝ),
    Link.zReflection (Link.torusCurve p q i t) = Link.torusCurve p (-q) i t
  intro i t
  obtain ⟨_ | j, hj⟩ := i
  swap
  · omega
  ext k
  fin_cases k <;> simp [Link.zReflection, Link.torusCurve, torusPoint, hd, hd', Real.sin_neg]

/-- A knot isotopic to a torus knot up to direction is isotopic to it. -/
theorem isIsotopic_torusLink_of_isIsotopicUnoriented {L : Link} {p q : ℤ} (hpq : IsCoprime p q)
    (h : L.IsIsotopicUnoriented (Link.torusLink p q)) : L.IsIsotopic (Link.torusLink p q) := by
  have h1 : L.numComponents = 1 :=
    h.numComponents_eq.trans (Int.isCoprime_iff_gcd_eq_one.1 hpq)
  obtain ⟨r, hr⟩ := h
  have hi : Subsingleton (Fin L.numComponents) := by rw [h1]; infer_instance
  obtain ⟨b, rfl⟩ : ∃ b, r = fun _ => b :=
    ⟨r ⟨0, by omega⟩, funext fun i => congrArg r (Subsingleton.elim _ _)⟩
  cases b
  · rwa [Link.reverseComponents_false] at hr
  · have h2 := Link.IsIsotopic.reverse (L := L.reverse) hr
    rw [Link.reverse_reverse] at h2
    exact h2.trans (Link.torusLink_isIsotopic_reverse p q).symm

/-- `A² - A⁻²` times the quantum integer. -/
theorem sub_mul_bracketQInt (n : ℕ) :
    (T 2 - T (-2)) * bracketQInt (n : ℤ) =
      (T (2 * (n : ℤ)) - T (-(2 * (n : ℤ))) : ℤ[T;T⁻¹]) := by
  have hu : (isUnit_T (R := ℤ) 2).unit = laurentVariable ^ (2 : ℤ) :=
    Units.ext (QHolonomicity.val_laurentVariable_zpow 2).symm
  have h := sub_inv_mul_qNat (laurentVariable ^ (2 : ℤ)) n
  rw [← zpow_mul, ← zpow_mul, ← zpow_neg] at h
  simp only [QHolonomicity.val_laurentVariable_zpow] at h
  rw [bracketQInt, qInt_natCast, hu]
  convert h using 3; ring_nf

/-- Morton's formula for the closed ascending torus braid on any number of strands. -/
theorem coloredJones_torusWord_closure (N : ℕ) {n q : ℕ} (hq : Nat.Coprime q (n + 1)) :
    (T 2 - T (-2)) * (torusWord n q).closureDiagram.coloredJones N =
      mortonSum ((n + 1 : ℕ) : ℤ) q N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hw : torusWord 0 q = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    have hiso : (LinkDiagram.circles 1).IsIso
        (BraidWord.closureDiagram ([] : BraidWord (0 + 1))) :=
      ⟨by decide, Equiv.refl _, by decide, by decide⟩
    rw [hw, ← hiso.coloredJones_eq, show ((0 + 1 : ℕ) : ℤ) = 1 from rfl, mortonSum_comm,
      mortonSum_one, ← sub_mul_bracketQInt N]
    cases N with
    | zero =>
      rw [LinkDiagram.coloredJones]
      simp [LinkDiagram.coloredBracket_circle, bracketQInt, qInt, qNat]
    | succ m => rw [LinkDiagram.coloredJones_circle]
  · exact coloredJones_torusWord N hn hq

/-- Morton's formula for every diagram of a torus knot of type `(p, q)` with positive `p`. -/
theorem coloredJones_eq_mortonSum_of_pos {D : LinkDiagram} {p q : ℤ} (hp : 0 < p)
    (hpq : IsCoprime p q) (hD : D.Represents (Link.torusLink p q)) (n : ℕ) :
    (T 2 - T (-2)) * D.coloredJones n = mortonSum p q n := by
  suffices main : ∀ {E : LinkDiagram} {q : ℕ}, IsCoprime p (q : ℤ) →
      E.Represents (Link.torusLink p q) → (T 2 - T (-2)) * E.coloredJones n = mortonSum p q n by
    rcases le_or_gt 0 q with hq | hq
    · lift q to ℕ using hq
      exact main hpq hD
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = -(k : ℤ) := ⟨q.natAbs, by omega⟩
    have hpk : IsCoprime p (k : ℤ) := by simpa using hpq.neg_right
    obtain ⟨L', hiso, hproj⟩ := hD
    have hm := (torusLink_mirror_isIsotopic hpk).symm
    have hD' : D.mirror.Represents (Link.torusLink p k) := by
      refine ⟨L'.mirror, ?_, hproj.mirror⟩
      have h := hm.mirror
      rw [Link.mirror_mirror] at h
      exact h.symm.trans hiso.mirror
    have h := congrArg invert (main hpk hD')
    rw [map_mul, map_sub, invert_T, invert_T, neg_neg, LinkDiagram.coloredJones_mirror,
      LaurentPolynomial.involutive_invert] at h
    rw [mortonSum_neg_right, ← h, ← neg_mul, neg_sub]
  intro E q hpq hE
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = ((m + 1 : ℕ) : ℤ) := ⟨(p - 1).natAbs, by omega⟩
  have hq : Nat.Coprime q (m + 1) := by
    have h1 := Int.isCoprime_iff_gcd_eq_one.1 hpq
    rw [Int.gcd_natCast_natCast] at h1
    exact Nat.Coprime.symm h1
  rw [LinkDiagram.coloredJones_eq_of_isIsotopic hE (represents_torusWord m q)
    (Link.isIsotopic_refl _) (hE.isKnotDiagram_iff.2 (Int.isCoprime_iff_gcd_eq_one.1 hpq)) n]
  exact coloredJones_torusWord_closure n hq

/-- Morton's formula for every diagram of a torus knot of type `(p, q)` with `p ≠ 0`. -/
theorem coloredJones_eq_mortonSum {D : LinkDiagram} {p q : ℤ} (hp : p ≠ 0)
    (hpq : IsCoprime p q) (hD : D.Represents (Link.torusLink p q)) (n : ℕ) :
    (T 2 - T (-2)) * D.coloredJones n = mortonSum p q n := by
  rcases lt_or_gt_of_ne hp with h | h
  · obtain ⟨L', hiso, hproj⟩ := hD
    rw [← mortonSum_neg_neg]
    exact coloredJones_eq_mortonSum_of_pos (by omega) hpq.neg_neg
      ⟨L', (Link.torusLink_isIsotopic_neg p q).symm.trans hiso, hproj⟩ n
  · exact coloredJones_eq_mortonSum_of_pos h hpq hD n

/-- The coloured Jones polynomials of every diagram of a torus knot are given by Morton's
formula for some coprime pair. -/
theorem exists_coloredJones_eq_mortonSum {D : LinkDiagram} {L : Link} (hT : L.IsTorusKnot)
    (hD : D.Represents L) :
    ∃ p q : ℤ, IsCoprime p q ∧
      ∀ n : ℕ, (T 2 - T (-2)) * D.coloredJones n = mortonSum p q n := by
  obtain ⟨p, q, hpq, h⟩ := hT
  obtain ⟨p', q', hp', hpq', h'⟩ : ∃ p' q' : ℤ, p' ≠ 0 ∧ IsCoprime p' q' ∧
      L.IsIsotopicUnoriented (Link.torusLink p' q') := by
    rcases eq_or_ne p 0 with rfl | hp
    · refine ⟨1, 0, one_ne_zero, isCoprime_one_left, h.trans ?_⟩
      have hu : (Link.torusLink 0 1).IsIsotopicUnoriented (Link.torusLink 1 0) :=
        Link.torusLink_zero_one_isUnknot.trans Link.torusLink_one_zero_isUnknot.symm
      rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 hpq) with rfl | rfl
      · exact hu
      · have hn := (Link.torusLink_isIsotopic_neg 0 1).symm
        simp only [neg_zero] at hn
        exact hn.isIsotopicUnoriented.trans hu
    · exact ⟨p, q, hp, hpq, h⟩
  obtain ⟨L', hiso, hproj⟩ := hD
  exact ⟨p', q', hpq', coloredJones_eq_mortonSum hp' hpq'
    ⟨L', (isIsotopic_torusLink_of_isIsotopicUnoriented hpq' h').symm.trans hiso, hproj⟩⟩

end Canon.TorusKnotJones

end
