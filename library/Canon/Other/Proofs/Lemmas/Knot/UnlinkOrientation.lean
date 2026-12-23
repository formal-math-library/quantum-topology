import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy

/-!
# Orientations of trivial links

A half turn of one standard circle about a diameter, supported away from the others, reverses it.
So every trivial link is isotopic to the standard one with its standard orientation.
-/

noncomputable section

namespace Canon.Link

/-- Each orientation of a trivial link is isotopic to every other. -/
theorem unlink_reverseComponents (n : ℕ) (r : Fin (unlink n).numComponents → Bool) :
    ((unlink n).reverseComponents r).IsIsotopic (unlink n) := by
  have key : ∀ S : Finset (Fin n), ∃ ψ : AmbientIsotopy, ∀ (i : Fin n) (t : ℝ),
      ψ.toFun 1 (unitCircleAt (i : ℝ) t) = unitCircleAt (i : ℝ) (if i ∈ S then -t else t) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨.refl, fun i t => by simp [AmbientIsotopy.refl]⟩
    | @insert a S ha ih =>
      obtain ⟨ψ, hψ⟩ := ih
      refine ⟨ψ.trans (.twist !₂[3 * ((a : ℕ) : ℝ), 0, 0] halfTurnProfile
        contDiff_halfTurnProfile), fun i t => ?_⟩
      show twistMap _ _ 1 (ψ.toFun 1 _) = _
      rw [hψ]
      have hnorm : ∀ u : ℝ, ‖unitCircleAt (i : ℝ) u - !₂[3 * ((a : ℕ) : ℝ), 0, 0]‖ ^ 2 =
          9 * ((i : ℝ) - (a : ℕ)) ^ 2 + 6 * ((i : ℝ) - (a : ℕ)) * Real.cos (2 * Real.pi * u)
            + 1 := by
        intro u
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, unitCircleAt]
        linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * u)
      by_cases hia : i = a
      · subst hia
        have h1 : halfTurnProfile 1 = Real.pi := by
          norm_num [halfTurnProfile, Real.smoothTransition.one_of_one_le]
        have hn1 : ∀ u : ℝ, ‖unitCircleAt (i : ℝ) u - !₂[3 * ((i : ℕ) : ℝ), 0, 0]‖ ^ 2 = 1 :=
          fun u => by rw [hnorm]; ring
        rw [twistMap, hn1, one_mul, h1]
        ext k
        fin_cases k <;> simp [ha, rotateFirstAxis, unitCircleAt, mul_neg]
      · have hge : 3 ≤ 9 * ((i : ℝ) - (a : ℕ)) ^ 2 +
            6 * ((i : ℝ) - (a : ℕ)) * Real.cos (2 * Real.pi * (if i ∈ S then -t else t)) + 1 := by
          have b := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * (if i ∈ S then -t else t)))
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hia) with h | h
          · have : ((i : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast h
            nlinarith
          · have : ((a : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
            nlinarith
        have h3 : ∀ x : ℝ, 3 ≤ x → halfTurnProfile x = 0 := fun x hx => by
          simp [halfTurnProfile, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - x ≤ 0)]
        have hmem : (i ∈ insert a S ↔ i ∈ S) := by simp [hia]
        simp only [hmem]
        rw [twistMap, hnorm, h3 _ hge, mul_zero]
        ext k
        fin_cases k <;> simp [rotateFirstAxis]
  let r' : Fin n → Bool := r
  obtain ⟨ψ, hψ⟩ := key (Finset.univ.filter fun i : Fin n => r' i = true)
  refine ⟨Equiv.refl _, ψ, fun _ => .id, ?_⟩
  show ∀ (i : Fin n) (t : ℝ),
    ψ.toFun 1 (if r' i then unitCircleAt (i : ℝ) (-t) else unitCircleAt (i : ℝ) t) =
      unitCircleAt (i : ℝ) t
  intro i t
  cases h : r' i
  · simpa [h] using hψ i t
  · simpa [h] using hψ i (-t)

/-- A trivial link is isotopic, orientations included, to the standard one. -/
theorem IsUnlink.isIsotopic_unlink {L : Link} (h : L.IsUnlink) :
    L.IsIsotopic (unlink L.numComponents) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨e, he⟩ := hr.symm.reverseComponents_comp
  have h1 := he r
  rw [reverseComponents_reverseComponents] at h1
  simp only [Bool.xor_self] at h1
  rw [reverseComponents_false] at h1
  exact h1.symm.trans (unlink_reverseComponents _ _)

end Canon.Link
