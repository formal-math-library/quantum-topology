import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.Braid.Closure.Writhe
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.DubrovnikTrace

/-!
# Dubrovnik polynomials on the diagrams of one link

A closed-up word and any other diagram of the same framed link have the same Dubrovnik polynomial,
and of the same link the same writhe-corrected one. The number of strands of a closed-up word has
the parity of the components and the crossings of every diagram of the framed link together.
-/

noncomputable section

namespace Canon

open BraidGroup

variable {K : Type*} [Field K] {a : Kˣ} {z : K}

/-- `-1` to the writhe is `-1` to the number of crossings. -/
theorem LinkDiagram.neg_one_zpow_writhe (D : LinkDiagram) :
    (-1 : K) ^ D.writhe = (-1) ^ D.numCrossings := by
  rw [writhe_eq_sub, zpow_sub₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast, zpow_natCast,
    ← numPositive_add_numNegative, pow_add, div_eq_mul_inv, ← inv_pow, inv_neg_one]

/-- A closed-up word with a component has a strand. -/
theorem BraidWord.pos_of_numComponents_closureDiagram_ne_zero {n : ℕ} (w : BraidWord n)
    (h : w.closureDiagram.numComponents ≠ 0) : 0 < n := by
  rw [UnorientedDiagram.numComponents_ne_zero_iff] at h
  rcases h with h | h
  · have : 0 < w.length := Nat.pos_of_ne_zero h
    have := (w.get ⟨0, this⟩).1.pos
    omega
  · change (Finset.univ.filter fun p : Fin n => ∀ c, ¬ w.Touches c p).card ≠ 0 at h
    obtain ⟨p, -⟩ := Finset.card_ne_zero.1 h
    exact Fin.pos p

/-- The number of strands of a closed-up word has the parity of its components and crossings. -/
theorem neg_one_pow_strands {n : ℕ} (w : BraidWord (n + 1)) :
    (-1 : K) ^ (n + 1) =
      (-1) ^ (w.closureDiagram.numComponents + w.closureDiagram.numCrossings) := by
  have h := dubrovnikSign_closureDiagram w
  rw [LinkDiagram.dubrovnikSign_eq_I_zpow_mul (BraidWord.isPlanar_closureDiagram w), traceSign,
    Algebra.algebraMap_self, RingHom.id_apply, ← BraidWord.writhe_closureDiagram,
    ← neg_one_mul Complex.I, mul_zpow, mul_comm (Complex.I ^ _), ← mul_assoc] at h
  have h' := mul_right_cancel₀ (zpow_ne_zero _ Complex.I_ne_zero) h
  rw [LinkDiagram.neg_one_zpow_writhe, ← pow_add] at h'
  have hp : Even (w.closureDiagram.numComponents + 1 + (n + w.closureDiagram.numCrossings)) :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).1 (by
      rw [pow_add, h', ← mul_pow]; norm_num)
  obtain ⟨k, hk⟩ := hp
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := _ + _)]
  congr 1
  omega

/-- A nonempty framed link has diagrams and is a closure; all closed-up words of it have strands,
of the parity of the components and crossings of any diagram of it, and the Dubrovnik polynomial
of any diagram of it. -/
theorem SpatialFramedLink.closureDiagram_dubrovnik (F : SpatialFramedLink)
    (hF : F.numComponents ≠ 0) :
    (∃ d : UnorientedDiagram, d.RepresentsFramed F) ∧
      (∃ (n : ℕ) (β : BraidGroup n), β.IsFramedClosure F) ∧
      ∀ (n : ℕ) (w : BraidWord n), w.closureDiagram.RepresentsFramed F → 0 < n ∧
        ∀ d : UnorientedDiagram, d.RepresentsFramed F →
          (-1 : K) ^ n = (-1) ^ (d.numComponents + d.numCrossings) ∧
          ∀ Φ, IsDubrovnikPolynomial a z Φ → Φ w.closureDiagram.toUnorientedDiagram = Φ d := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  refine ⟨⟨_, .of_linkDiagram hD (UnorientedDiagram.isIso_refl _)⟩,
    F.exists_framedClosure, fun n w hw => ?_⟩
  have hn : 0 < n := w.pos_of_numComponents_closureDiagram_ne_zero
    (hw.represents.numComponents_eq ▸ hF)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨hn, fun d hd => ?_⟩
  obtain ⟨E, hE, hEF⟩ := hd.exists_linkDiagram fun _ => false
  rw [SpatialFramedLink.reverseComponents_false] at hEF
  have hwr : w.closureDiagram.writhe = E.writhe := hw.writhe_eq.trans hEF.writhe_eq.symm
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · rw [neg_one_pow_strands, ← hE.numComponents_eq, hw.represents.numComponents_eq,
      hEF.represents.numComponents_eq]
    rw [pow_add, pow_add]
    congr 1
    obtain ⟨-, e, -⟩ := hE
    rw [← w.closureDiagram.neg_one_zpow_writhe, hwr, E.neg_one_zpow_writhe,
      show E.numCrossings = d.numCrossings from Fin.equiv_iff_eq.mp ⟨e⟩]
  · rw [← hΦ.toIsRegularInvariant.eq_of_isIso hE]
    have h := hΦ.toIsRegularInvariant.zpow_neg_writhe_mul_eq
      (hw.represents.reidemeisterEquiv hEF.represents (Link.isIsotopic_refl _))
    rw [hwr] at h
    exact (Units.isUnit _).mul_left_cancel h

/-- A nonempty link has diagrams and is a closure; all closed-up words of it have strands and the
writhe-corrected Dubrovnik polynomial of any diagram of it. -/
theorem Link.closureDiagram_dubrovnik (L : Link) (h : L.numComponents ≠ 0) :
    (∃ d : LinkDiagram, d.Represents L) ∧ (∃ (n : ℕ) (β : BraidGroup n), β.IsClosure L) ∧
      ∀ (n : ℕ) (w : BraidWord n), w.closureDiagram.Represents L → 0 < n ∧
        ∀ d : LinkDiagram, d.Represents L → ∀ Φ, IsDubrovnikPolynomial a z Φ →
          (↑(a ^ (-(exponentSum (ofWord w)).toAdd)) : K) * Φ w.closureDiagram.toUnorientedDiagram =
            ↑(a ^ (-d.writhe)) * Φ d.toUnorientedDiagram := by
  refine ⟨L.exists_represents, L.exists_closure, fun n w hw =>
    ⟨w.pos_of_numComponents_closureDiagram_ne_zero (hw.numComponents_eq ▸ h), fun d hd Φ hΦ => ?_⟩⟩
  rw [← BraidWord.writhe_closureDiagram]
  exact hΦ.toIsRegularInvariant.zpow_neg_writhe_mul_eq
    (hw.reidemeisterEquiv hd (Link.isIsotopic_refl _))

end Canon

end
