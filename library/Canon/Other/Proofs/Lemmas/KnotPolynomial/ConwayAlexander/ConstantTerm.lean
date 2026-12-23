import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Diagram

/-!
# The constant term of the Conway polynomial

The constant term of the Conway polynomial does not change at a crossing change, so it is `1` for
knots and `0` for links of more components. In particular the Alexander polynomial in Conway's
normalisation has value `1` at `T = 1` on a knot, and is not zero.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.IsConwayInvariant

variable {C : NonemptyLinkType → Polynomial ℤ} (hC : IsConwayInvariant C)
include hC

/-- The constant term of the Conway polynomial is `1` for knots and `0` for other links. -/
theorem coeff_zero (L : Link) (h : L.numComponents ≠ 0) :
    (C (.of L h)).coeff 0 = if L.numComponents = 1 then 1 else 0 := by
  let f : Link → ℤ := fun L => if h : L.numComponents ≠ 0 then
    (C (.of L h)).coeff 0 - (if L.numComponents = 1 then 1 else 0) else 0
  have hiso : ∀ L L', L.IsIsotopic L' → f L = f L' := fun L L' hL => by
    have hn : L.numComponents = L'.numComponents :=
      Fin.equiv_iff_eq.mp (hL.elim fun e _ => ⟨e⟩)
    by_cases h : L.numComponents ≠ 0
    · simp only [f, dif_pos h, dif_pos (hn ▸ h : L'.numComponents ≠ 0)]
      rw [NonemptyLinkType.of_eq_of_isIsotopic (h' := hn ▸ h) hL]
      simp only [hn]
    · simp only [f, dif_neg h, dif_neg (hn ▸ h : ¬ L'.numComponents ≠ 0)]
  have hskein : ∀ Lp Lm L₀ : Link, Lp.IsSkeinTriple Lm L₀ →
      (↑(1 : ℤˣ)⁻¹ : ℤ) • f Lp - ((1 : ℤˣ) : ℤ) • f Lm = (0 : ℤ) • f L₀ := fun Lp Lm L₀ ht => by
    obtain ⟨hp, hm, h₀⟩ := ht.numComponents_ne_zero
    obtain ⟨Dp, Dm, D₀, ⟨c, -, hsw, -⟩, rp, rm, -⟩ := id ht
    have hn : Lp.numComponents = Lm.numComponents := by
      rw [← rp.numComponents_eq, ← rm.numComponents_eq,
        (LinkDiagram.IsIso.toUnoriented hsw).numComponents_eq]
      exact (UnorientedDiagram.numComponents_rotate _ _).symm
    have e := congrArg (Polynomial.coeff · 0) (hC.skein _ _ _ hp hm h₀ ht)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero] at e
    simp only [f, dif_pos hp, dif_pos hm, hn, inv_one, Units.val_one, one_smul, zero_smul]
    linear_combination e
  have hval : ∀ n, f (Link.unlink n) = 0 := by
    intro n
    match n with
    | 0 => exact dif_neg (by simp [Link.unlink])
    | 1 =>
      have h1 : (Link.unlink 1).numComponents ≠ 0 := one_ne_zero
      have hu : (Link.unlink 1).IsUnknot := Link.isIsotopicUnoriented_refl _
      simp only [f, dif_pos h1, hC.unknot _ h1 hu, if_pos (show (Link.unlink 1).numComponents = 1
        from rfl), Polynomial.coeff_one_zero, sub_self]
    | n + 2 =>
      have h := hC.skein _ _ _ (Nat.succ_ne_zero n) (Nat.succ_ne_zero n) (Nat.succ_ne_zero (n + 1))
        (Link.isSkeinTriple_unlink n)
      rw [sub_self] at h
      have h2 : (Link.unlink (n + 2)).numComponents ≠ 0 := Nat.succ_ne_zero _
      simp only [f, dif_pos h2, (mul_eq_zero.mp h.symm).resolve_left Polynomial.X_ne_zero]
      simp [Link.unlink]
  have := eq_zero_of_skein f hiso hskein
    (fun L hL => (hiso _ _ hL.isIsotopic_unlink).trans (hval _)) L
  simp only [f, dif_pos h] at this
  exact sub_eq_zero.1 this

/-- The Alexander polynomial of a knot in Conway's normalisation is `1` at `T = 1`. -/
theorem eval₂_one_conwayToAlexander (K : Knot) (hK : K.1.numComponents ≠ 0) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (conwayToAlexander (C (.of K.1 hK))) = 1 := by
  have hconst : (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1).comp conwayToAlexander.toRingHom =
      Polynomial.evalRingHom 0 := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;>
      simp [conwayToAlexander, LaurentPolynomial.eval₂_T]
  have h0 := RingHom.congr_fun hconst (C (.of K.1 hK))
  rw [RingHom.comp_apply, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
    hC.coeff_zero, if_pos (show K.1.numComponents = 1 from K.2)] at h0
  exact h0

/-- For a knot the Conway polynomial has a nonzero image in the Laurent polynomials. -/
theorem conwayToAlexander_ne_zero (K : Knot) (hK : K.1.numComponents ≠ 0) :
    conwayToAlexander (C (.of K.1 hK)) ≠ 0 := fun h =>
  zero_ne_one <| (map_zero _).symm.trans <| (congrArg _ h.symm).trans
    (hC.eval₂_one_conwayToAlexander K hK)

end Canon.IsConwayInvariant

end
