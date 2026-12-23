import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist

/-!
# The generators of the later handles off the first handle

The standard generators of the later handles of the standard surface come from loops along the rim
and along parallels to the second axis beyond the first hole. These miss the circle of the upper
sheet about the first hole and the curve across it on the positive side.

## Main results

* `Canon.StandardSurface.exists_loop_offFirstHandle`
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic.Quotient (mk)
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

variable (g) in
/-- The points of the horizontal plane or beyond the first hole, off the vertical strip about its
centre on the positive side. -/
def offFirstHandle : Set (Surface g) :=
  {p | (incl p 2 = 0 ∨ holeAbscissa 0 + 2 ≤ incl p 0) ∧
    (incl p 1 ≤ 0 ∨ 1 / 4 ≤ |incl p 0 - holeAbscissa 0|)}

/-- A point in quarters above and below is in the horizontal plane. -/
theorem incl_two_eq_zero {s s' : Bool} {p : Surface g} (h : p ∈ quarter g (s, true))
    (h' : p ∈ quarter g (s', false)) : incl p 2 = 0 := by
  have h₁ := h.2
  have h₂ := h'.2
  simp [sign] at h₁ h₂
  linarith

/-- On the negative side every right end after the first hole is joined to the base point off the
first handle. -/
theorem joinedIn_offFirstHandle_neg (τ : Bool) {l : ℕ} (hl : 1 ≤ l) (hlg : l ≤ g) :
    JoinedIn (quarter g (false, τ) ∩ offFirstHandle g) (base g) (rightEnd g l) := by
  have hlg' : (l : ℝ) ≤ g := by exact_mod_cast hlg
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hneg : ∀ {p : Surface g}, p ∈ quarter g (false, τ) → incl p 1 ≤ 0 := fun {p} hp => by
    have := hp.1
    simp [sign] at this
    linarith
  rw [← lift_rim_base false]
  refine ((joinedIn_rim_segment (x₁ := 3 * (l : ℝ) + 2) ?_ ?_ false τ (!τ)).mono
    (V := quarter g (false, τ) ∩ offFirstHandle g) fun p hp =>
      ⟨hp.1.1, Or.inl ?_, Or.inl (hneg hp.1.1)⟩).trans
    ((joinedIn_vertical hlg false τ).mono fun p hp => ⟨hp.1, Or.inr ?_, Or.inl (hneg hp.1)⟩)
  · rw [abs_neg, abs_of_nonneg (by positivity)]
  · rw [abs_of_nonneg (by positivity)]; linarith
  · cases τ
    · exact incl_two_eq_zero hp.1.2 hp.1.1
    · exact incl_two_eq_zero hp.1.1 hp.1.2
  · rw [show incl p 0 = 3 * (l : ℝ) + 2 from hp.2, holeAbscissa]
    push_cast; linarith

/-- On the positive side every right end after the first hole is joined off the first handle to
the point of the rim a quarter to the right of the centre of the hole. -/
theorem joinedIn_offFirstHandle_pos (τ : Bool) {l : ℕ} (hl : 1 ≤ l) (hlg : l ≤ g) :
    JoinedIn (quarter g (true, τ) ∩ offFirstHandle g)
      (lift g true (holeAbscissa 0 + 1 / 4, sign true * rim g (holeAbscissa 0 + 1 / 4)))
      (rightEnd g l) := by
  have hlg' : (l : ℝ) ≤ g := by exact_mod_cast hlg
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hc : holeAbscissa 0 = 3 := by simp [holeAbscissa]
  refine ((joinedIn_rim_segment (x₁ := 3 * (l : ℝ) + 2) ?_ ?_ true τ (!τ)).mono
    (V := quarter g (true, τ) ∩ offFirstHandle g) fun p hp =>
      ⟨hp.1.1, Or.inl ?_, Or.inr ?_⟩).trans
    ((joinedIn_vertical hlg true τ).mono fun p hp => ⟨hp.1, Or.inr ?_, Or.inr ?_⟩)
  · rw [hc, abs_of_nonneg (by norm_num)]; linarith
  · rw [abs_of_nonneg (by positivity)]; linarith
  · cases τ
    · exact incl_two_eq_zero hp.1.2 hp.1.1
    · exact incl_two_eq_zero hp.1.1 hp.1.2
  · have h2 := hp.2.1
    rw [hc] at h2 ⊢
    rw [min_eq_left (by linarith)] at h2
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [show incl p 0 = 3 * (l : ℝ) + 2 from hp.2, hc]; linarith
  · rw [show incl p 0 = 3 * (l : ℝ) + 2 from hp.2, hc, abs_of_nonneg (by linarith)]; linarith

/-- Two crossings to the positive side compose to a loop off the first handle. -/
theorem exists_loop_crossing_mul {a b τ τ' : Bool} {l m : ℕ} (hl : 1 ≤ l) (hlg : l ≤ g)
    (hm : 1 ≤ m) (hmg : m ≤ g) :
    ∃ γ : Path (base g) (base g), (∀ t, γ t ∈ offFirstHandle g) ∧
      FundamentalGroup.fromPath (mk γ) =
        crossing g (false, b) (true, τ') m * crossing g (true, τ) (false, a) l := by
  have hA := joinedIn_offFirstHandle_neg (g := g) a hl hlg
  have hB := joinedIn_offFirstHandle_neg (g := g) b hm hmg
  have hR := joinedIn_offFirstHandle_pos (g := g) τ hl hlg
  have hR' := joinedIn_offFirstHandle_pos (g := g) τ' hm hmg
  have hL : JoinedIn (quarter g (true, true) ∩ quarter g (true, false)) (base g)
      (lift g true (holeAbscissa 0 + 1 / 4, sign true * rim g (holeAbscissa 0 + 1 / 4))) := by
    have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hl.trans hlg
    rw [← lift_rim_base true]
    refine (joinedIn_rim_segment ?_ ?_ true true false).mono inter_subset_left
    · rw [abs_neg, abs_of_nonneg (by positivity)]
    · rw [holeAbscissa, abs_of_nonneg (by positivity)]; push_cast; linarith
  have hray : ∀ (c : Bool) (n : ℕ)
      (δ : Path (lift g true (holeAbscissa 0 + 1 / 4, sign true * rim g (holeAbscissa 0 + 1 / 4)))
        (rightEnd g n)) (_ : range δ ⊆ quarter g (true, c)),
      ray (rightEnd_mem n (true, c)) = (mk hL.somePath).trans (mk δ) := fun c n δ hδ => by
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine (mk_eq_ray (rightEnd_mem n (true, c)) ?_).symm
    simp only [Path.trans_range, union_subset_iff]
    refine ⟨range_subset_iff.2 fun t => ?_, hδ⟩
    cases c
    · exact (hL.somePath_mem t).2
    · exact (hL.somePath_mem t).1
  refine ⟨((hA.somePath.trans hR.somePath.symm).trans hR'.somePath).trans hB.somePath.symm,
    fun t => ?_, ?_⟩
  · simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact (hA.somePath_mem _).2
    · exact (hR.somePath_mem _).2
    · exact (hR'.somePath_mem _).2
    · exact (hB.somePath_mem _).2
  · simp only [crossing, switch,
      hray τ l hR.somePath (range_subset_iff.2 fun t => (hR.somePath_mem t).1),
      hray τ' m hR'.somePath (range_subset_iff.2 fun t => (hR'.somePath_mem t).1),
      FundamentalGroup.mul_def, FundamentalGroup.fromPath,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, symm_trans,
      Path.Homotopic.Quotient.trans_assoc,
      ← mk_eq_ray (rightEnd_mem l (false, a)) (range_subset_iff.2 fun t => (hA.somePath_mem t).1),
      ← mk_eq_ray (rightEnd_mem m (false, b)) (range_subset_iff.2 fun t => (hB.somePath_mem t).1)]
    rw [← Path.Homotopic.Quotient.trans_assoc (mk hL.somePath).symm]
    simp

/-- The standard generators of the handles after the first come from loops off the first
handle. -/
theorem exists_loop_offFirstHandle (l : Fin g) (hl : (l : ℕ) ≠ 0) (j : Fin 2) :
    ∃ γ : Path (base g) (base g), (∀ t, γ t ∈ offFirstHandle g) ∧
      FundamentalGroup.fromPath (mk γ) = (loops g).standard g (l, j) := by
  have hl1 : 1 ≤ (l : ℕ) := Nat.one_le_iff_ne_zero.2 hl
  have hP : prefixProd (loops g).x (l : ℕ) = crossing g (false, true) (true, true) l := by
    rw [prefixProd_upperLoop, inv_eq_iff_mul_eq_one, crossing_mul]
    exact switch_self _
  have hPinv : (prefixProd (loops g).x (l : ℕ))⁻¹ = crossing g (true, true) (false, true) l := by
    rw [prefixProd_upperLoop, inv_inv]
  fin_cases j
  · have hs : (loops g).s l = crossing g (true, false) (true, true) l := by
      show (crossing g (true, true) (true, false) l)⁻¹ = _
      rw [inv_eq_iff_mul_eq_one, crossing_mul]
      exact switch_self _
    obtain ⟨γ, h, e⟩ := exists_loop_crossing_mul (g := g) (a := true) (b := true) (τ := false)
      (τ' := true) hl1 l.2.le hl1 l.2.le
    refine ⟨γ, h, e.trans ?_⟩
    simp only [Tuple.standard, Fin.zero_eta, Fin.isValue, if_true]
    rw [hPinv, hP, hs, mul_assoc, crossing_mul]
  · obtain ⟨γ, h, e⟩ := exists_loop_crossing_mul (g := g) (a := true) (b := true) (τ := true)
      (τ' := true) hl1 l.2.le (m := l + 1) (by omega) l.2
    refine ⟨γ, h, e.trans ?_⟩
    simp only [Tuple.standard, Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
    rw [hPinv, ← prefixProd_succ, prefixProd_upperLoop]
    congr 1
    rw [eq_inv_iff_mul_eq_one, crossing_mul]
    exact switch_self _

end Canon.StandardSurface

end
