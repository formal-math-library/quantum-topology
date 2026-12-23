import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.HalfTurnTransport

/-!
# A half-turn applied to a collapsed solution

If a solution collapses at a pair to a limit commuting with the chord of the pair and with an
involution exchanging its strands, then transport along the half-turn of the pair followed by the
involution acts on its value at the base configuration by right multiplication with the involution
times `exp (π i C)`.
-/

noncomputable section

open Set Filter Topology NormedSpace
open Complex (I)

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_mem merge_of_ne)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {T : Fin (n + 1) → Fin (n + 1) → 𝔸}

omit [NormedAlgebra ℂ 𝔸] in
/-- An involution exchanging the strands of a pair commutes with the family merged at the pair. -/
theorem commute_exchange_merge (i : Fin n) {e : 𝔸} (he1 : e * e = 1)
    (he : ∀ a b, e * T a b * e = T (pairSwap i a) (pairSwap i b)) (a b : Fin n) :
    Commute e (merge i.predAbove T a b) := by
  have key : e * merge i.predAbove T a b * e = merge i.predAbove T a b := by
    rcases eq_or_ne a b with rfl | hab
    · simp [merge]
    rw [merge_of_ne _ _ hab]
    simp only [Finset.mul_sum, Finset.sum_mul, he]
    refine Finset.sum_equiv (pairSwap i) (fun k => by simp [predAbove_pairSwap]) fun k _ => ?_
    exact Finset.sum_equiv (pairSwap i) (fun l => by simp [predAbove_pairSwap]) fun l _ => rfl
  have := congrArg (e * ·) key
  simp only [← mul_assoc, he1, one_mul] at this
  exact this.symm

/-- An element commuting with the family commutes with the form. -/
theorem commute_configForm_of_commute {k : ℕ} {S : Fin k → Fin k → 𝔸} {x : 𝔸}
    (hx : ∀ a b, Commute x (S a b)) (p v : Fin k → ℝ) : Commute x (configForm S p v) := by
  rw [configForm_apply]
  exact Commute.smul_right (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    Commute.smul_right (hx a b) _) _

/-- The configuration of unit spacing about the closed pair stays in the cluster domain up to
distance three halves. -/
theorem splitPair_halfTurnCentre_mem (i : Fin n) {w : ℝ} (hw : w ∈ Ico (0 : ℝ) (3 / 2)) :
    splitPair i (halfTurnCentre i) w ∈ clusterDomain i.predAbove := by
  intro a b hab
  have hlt : halfTurnCentre i (i.predAbove a) < halfTurnCentre i (i.predAbove b) :=
    halfTurnCentre_mem i hab
  simp only [splitPair, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hd : splitDir i a = splitDir i b
  · rw [hd]; linarith
  obtain ⟨h₁, h₂⟩ := le_abs_centre_sub i hab.ne hd
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at h₂
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2⁻¹)).1 h₁ with h | h <;>
    linarith [congrArg (w * ·) h, hw.1, hw.2, mul_sub w (splitDir i a) (splitDir i b)]

variable [CompleteSpace 𝔸] {J : Submodule ℂ 𝔸} {N : ℕ}
  {G : (Fin (n + 1) → ℝ) → 𝔸} {G' : (Fin n → ℝ) → 𝔸}

/-- An element commuting with the family and with the limit commutes with the collapsing
solution. -/
theorem IsCollapse.commute {i : Fin n} (hN : IsNilpotentSpace J N)
    (hT : IsInfinitesimalBraidFamily T) (hJ : ∀ a b, T a b ∈ J)
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1))) (h : IsCollapse i T G G')
    {x : 𝔸} (hx : ∀ a b, Commute x (T a b)) (hx' : ∀ p ∈ orderedConfigs n, Commute x (G' p))
    {q : Fin (n + 1) → ℝ} (hq : q ∈ orderedConfigs (n + 1)) : Commute x (G q) := by
  have hl : IsJointSolutionOn (configForm T) (fun y => x * G y) (orderedConfigs (n + 1)) :=
    fun y hy => ((hG y hy).const_mul x).congr_fderiv (by
      ext v
      simp [← mul_assoc, (commute_configForm_of_commute hx y v).eq])
  have hr : IsJointSolutionOn (configForm T) (fun y => G y * x) (orderedConfigs (n + 1)) :=
    fun y hy => ((hG y hy).mul_const' x).congr_fderiv (by
      ext v
      simp [mul_assoc])
  have cl : IsCollapse i T (fun y => x * G y) fun p => G' p * x := fun p hp => by
    have := (h p hp).const_mul x
    rw [(hx' p hp).eq] at this
    refine this.congr fun w => ?_
    rw [← mul_assoc, show Commute x (logExp (-pairChord i T) w) from
      ((hx _ _).neg_right.smul_right _).exp_right, mul_assoc]
  exact cl.eqOn i hN hT hJ hl hr (h.mul_const i x) (halfTurnCentre_mem i) hq

/-- The half-turn, exchanged, acts on a collapsed solution from the right. -/
theorem crossing (hN : IsNilpotentSpace J N) (hT : IsInfinitesimalBraidFamily T)
    (hJ : ∀ a b, T a b ∈ J) {i : Fin n} {e : 𝔸} (he1 : e * e = 1)
    (he : ∀ a b, e * T a b * e = T (pairSwap i a) (pairSwap i b))
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1))) (h : IsCollapse i T G G')
    (hG'e : Commute e (G' (halfTurnCentre i)))
    (hG'C : Commute (pairChord i T) (G' (halfTurnCentre i))) {P : ℝ → 𝔸} (hP0 : P 0 = 1)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P (halfTurnRate T i s * P s) (Icc 0 1) s) :
    e * P 1 * G (fun k => ((k : ℕ) : ℝ)) =
      G (fun k => ((k : ℕ) : ℝ)) * (e * exp ((Real.pi * I : ℂ) • pairChord i T)) := by
  have hmem : ∀ w ∈ Ico (0 : ℝ) (3 / 2),
      splitPair i (halfTurnCentre i) w ∈ clusterDomain i.predAbove :=
    fun w hw => splitPair_halfTurnCentre_mem i hw
  obtain ⟨g, hg⟩ := exists_isTangentialSolution hN (by norm_num : (0 : ℝ) < 3 / 2)
    (C := pairChord i T) (hJ _ _) (continuousOn_pairRegular (T := T) i _ hmem)
    fun w _ => pairRegular_mem i hJ _ w
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) (3 / 2) := by norm_num
  have hGx : G (fun k => ((k : ℕ) : ℝ)) = g 1 * G' (halfTurnCentre i) := by
    rw [← splitPair_halfTurnCentre i]
    exact h.eq_mul_of_isTangentialSolution i hN hT hJ hG (halfTurnCentre_mem i)
      (fun w hw => splitPair_mem_orderedConfigs i (hmem w (Ioo_subset_Ico_self hw)) hw.1) hg h1
  have hu : IsUnit (g 1) := hg.isUnit hN (hJ _ _) (continuousOn_pairRegular i _ hmem)
    (fun w _ => pairRegular_mem i hJ _ w) h1
  rw [transport_halfTurn hN hT hJ i he1 he hg hP0 hP, hGx,
    mul_assoc (g 1) (G' (halfTurnCentre i)),
    ← (hG'e.mul_left ((hG'C.smul_left _).exp_left)).eq]
  simp only [mul_assoc]
  rw [← mul_assoc (Ring.inverse (g 1)), Ring.inverse_mul_cancel _ hu, one_mul]

end Canon.NilpotentODE
