import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.EvenCriticalPoints
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.CriticalCount

/-!
# The number of critical points on each component

It is constant along a Morse deformation, two more after two critical points are put into a
monotone window, and at least two.
-/

noncomputable section

open scoped ContDiff
open Set Filter Function

namespace Canon.Kontsevich

variable {n : ℕ} {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The number of critical points of the height on one component in one turn. -/
def criticalCount (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) : ℕ :=
  {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ γ i) s = 0}.ncard

/-- A Morse deformation keeps the number of critical points on each component. -/
theorem MorseDeformation.criticalCount_eq (h : MorseDeformation γ γ') (i : Fin n) :
    criticalCount γ i = criticalCount γ' i :=
  h.ncard_critical_eq i

variable {i : Fin n} {a b : ℝ} {J : Set ℝ} {G : ℝ → ℝ}

/-- Two critical points put into a monotone window are two more on that component. -/
theorem IsWindow.criticalCount_replaceHeight (hW : IsWindow γ i a b J) (hγ : IsMorseCurves γ)
    (hmono : ∀ s ∈ Icc a b, deriv (height ∘ γ i) s ≠ 0) (hG : IsWindowHeight γ i a b J G)
    (hM : IsMorseCurves (Kontsevich.replaceHeight γ i G))
    (h2 : {s ∈ Icc a b | deriv G s = 0}.ncard = 2) (j : Fin n) :
    criticalCount (Kontsevich.replaceHeight γ i G) j =
      criticalCount γ j + if j = i then 2 else 0 := by
  rcases eq_or_ne j i with rfl | hj
  · rw [if_pos rfl]
    exact ncard_critical_zigzag hγ hW hmono hG hM h2
  · simp [criticalCount, replaceHeight_of_ne γ hj, hj]

/-- Each component of a Morse link has at least two critical points. -/
theorem IsMorseCurves.two_le_criticalCount (hγ : IsMorseCurves γ) (i : Fin n) :
    2 ≤ criticalCount γ i := by
  have hsm : ContDiff ℝ ∞ (height ∘ γ i) := contDiff_euclidean.1 (hγ.smooth i) 2
  have hd : Differentiable ℝ (deriv (height ∘ γ i)) :=
    (contDiff_infty_iff_deriv.1 hsm).2.differentiable (by simp)
  have hp : Periodic (height ∘ γ i) 1 := fun s => congrArg height (hγ.periodic i s)
  have hfin : {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ γ i) s = 0}.Finite :=
    (finite_zeros hd fun s _ => hγ.morse i s).subset
      fun s hs => ⟨Ico_subset_Icc_self hs.1, hs.2⟩
  have hdp : Periodic (deriv (height ∘ γ i)) 1 := fun t => by
    rw [← deriv_comp_add_const, funext hp]
  obtain ⟨m, hm⟩ := even_ncard_zeros hd (hdp) (hγ.morse i) hfin
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hsm.continuous.continuousOn
  obtain ⟨x', hx', he⟩ := hp.exists_mem_Ico₀ one_pos x
  have h0 : deriv (height ∘ γ i) x' = 0 :=
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => by
      obtain ⟨s', hs', hs⟩ := hp.exists_mem_Ico₀ one_pos s
      exact hs ▸ he ▸ hx (Ico_subset_Icc_self hs'))
  have : 0 < criticalCount γ i := (ncard_pos hfin).2 ⟨x', hx', h0⟩
  unfold criticalCount at *
  omega

end Canon.Kontsevich

end
