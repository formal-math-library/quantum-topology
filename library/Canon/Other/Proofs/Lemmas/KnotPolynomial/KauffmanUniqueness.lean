import Canon.Other.Proofs.Lemmas.Knot.UnlinkOrientation
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.UnorientedSkeinInduction
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanCircles

/-!
# Kauffman's invariant is unique on diagrams of links

If `z` is not a zero divisor, a curl beside circles gives the value on circles, the Reidemeister
theorem that on every diagram of a trivial link, and the skein relation that on all diagrams of
links.
-/

noncomputable section

namespace Canon

open UnorientedDiagram (circles)

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R}

/-- Two invariants `Λ` with the same parameters have the same value on circles. -/
theorem IsKauffmanLambda.apply_circles_eq (hz : IsLeftRegular z) {Φ Ψ : UnorientedDiagram → R}
    (hΦ : IsKauffmanLambda a z Φ) (hΨ : IsKauffmanLambda a z Ψ) (n : ℕ) :
    Φ (circles (n + 1)) = Ψ (circles (n + 1)) := by
  induction n with
  | zero => rw [hΦ.circle, hΨ.circle]
  | succ n ih =>
    refine hz ?_
    show z * Φ (circles (n + 2)) = z * Ψ (circles (n + 2))
    linear_combination ((a : R) + ↑a⁻¹ - z) * ih - hΦ.add_inv_mul_apply_circles n +
      hΨ.add_inv_mul_apply_circles n

/-- If `z` is not a zero divisor, `Λ` is unique on the diagrams of links. -/
theorem IsKauffmanLambda.eq_of_represents (hz : IsLeftRegular z) {Φ Ψ : UnorientedDiagram → R}
    (hΦ : IsKauffmanLambda a z Φ) (hΨ : IsKauffmanLambda a z Ψ) {D : UnorientedDiagram} {L : Link}
    (hD : D.Represents L) : Φ D = Ψ D := by
  refine hD.skein_induction (P := fun D => Φ D = Ψ D) (fun D D' h e => ?_) (fun D L hD hL => ?_)
    fun D L c hD hswitch hA hB => ?_
  · rwa [← hΦ.eq_of_isIso h, ← hΨ.eq_of_isIso h]
  · by_cases hn : D.numComponents = 0
    · rw [hΦ.eq_zero D fun h => h.2 hn, hΨ.eq_zero D fun h => h.2 hn]
    obtain ⟨E, hE, r, hEL⟩ := hD
    have hu : (L.reverseComponents r).IsUnlink :=
      (Link.IsIsotopicUnoriented.symm ⟨r, Link.isIsotopic_refl _⟩).trans hL
    obtain ⟨m, hm⟩ : ∃ m, (L.reverseComponents r).numComponents = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun e => hn
        ((hE.numComponents_eq.symm.trans hEL.numComponents_eq).trans e)
    have hiso := hu.isIsotopic_unlink
    rw [hm] at hiso
    have hR := hEL.reidemeisterEquiv
      (KnotExample.circles_isProjectionOf_unlink (m + 1)).represents hiso
    have h₁ := hΦ.zpow_neg_writhe_mul_eq hR
    have h₂ := hΨ.zpow_neg_writhe_mul_eq hR
    rw [show (LinkDiagram.circles (m + 1)).toUnorientedDiagram = circles (m + 1) from rfl] at h₁ h₂
    rw [hΦ.apply_circles_eq hz hΨ m] at h₁
    rw [← hΦ.eq_of_isIso hE, ← hΨ.eq_of_isIso hE]
    exact (a ^ (-E.writhe)).isUnit.mul_left_cancel (h₁.trans h₂.symm)
  · have h₁ := hΦ.skein D hD.isPlanar c
    have h₂ := hΨ.skein D hD.isPlanar c
    rw [hswitch, hA, hB] at h₁
    linear_combination h₁ - h₂

/-- If `z` is not a zero divisor, there is at most one Kauffman polynomial. -/
theorem IsKauffmanPolynomial.unique (hz : IsLeftRegular z) {F G : NonemptyLinkType → R}
    (hF : IsKauffmanPolynomial a z F) (hG : IsKauffmanPolynomial a z G) : F = G := by
  obtain ⟨Φ, hΦ, hF⟩ := hF
  obtain ⟨Ψ, hΨ, hG⟩ := hG
  funext ⟨T, hT⟩
  induction T using Quotient.inductionOn with | h L => ?_
  obtain ⟨D, hD⟩ := L.exists_represents
  show F (.of L hT) = G (.of L hT)
  rw [hF L hT D hD, hG L hT D hD, hΦ.eq_of_represents hz hΨ
    (.of_linkDiagram hD (UnorientedDiagram.isIso_refl _) : D.toUnorientedDiagram.Represents L)]

end Canon
