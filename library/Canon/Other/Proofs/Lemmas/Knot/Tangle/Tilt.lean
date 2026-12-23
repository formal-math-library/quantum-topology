import Canon.Other.Proofs.Lemmas.Knot.Tangle.Generic

/-!
# The tilted stalled strand

The stalled strand tilted out of the plane of sight has a generic, injective projection.
-/

noncomputable section

open scoped ContDiff

namespace Canon

namespace Tangle

lemma ofArc_meets_of_height {T : Tangle 1 1} (hc : T.numCircles = 0) (ha : T.numArcs = 1)
    (hz : ∀ i, Function.Injective fun t => T.arc i t 2) {p q : T.Component × ℝ}
    (h : T.Meets p q) : p = q := by
  obtain ⟨a | a, u⟩ := p
  · obtain ⟨b | b, v⟩ := q
    · obtain rfl : a = b := Fin.ext (by omega)
      exact Prod.ext rfl (hz a (congrArg Prod.snd h))
    · exact (Fin.cast hc b).elim0
  · exact (Fin.cast hc a).elim0

/-- The stalled strand with its middle tilted out of the plane of sight. -/
def tiltCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 + tangleBump (stallCurve t 2 - 1 / 2) * stallCurve t 1, stallCurve t 1, stallCurve t 2]

lemma contDiff_tiltCurve : ContDiff ℝ ∞ tiltCurve := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun t => stallCurve t j :=
    contDiff_euclidean.1 contDiff_stallCurve
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact contDiff_const.add ((contDiff_tangleBump.comp ((hc 2).sub contDiff_const)).mul (hc 1))
  · exact hc 1
  · exact hc 2

lemma tiltCurve_height (t : ℝ) : tiltCurve t 2 = stallCurve t 2 := by simp [tiltCurve]

lemma tiltCurve_shadow_immersed (t : ℝ) :
    deriv (fun u => tiltCurve u 0) t ≠ 0 ∨ deriv (fun u => tiltCurve u 2) t ≠ 0 := by
  simp only [tiltCurve, Matrix.cons_val]
  rcases ne_or_eq (t - 1 / 2) 0 with h | h
  · right
    rw [deriv_stallCurve_z]
    exact (stallHeight_deriv_pos h).ne'
  · left
    obtain rfl : t = 1 / 2 := by linarith
    have hb : HasDerivAt tangleBump 0 (0 : ℝ) := by
      simpa using hasDerivAt_tangleBump (u := 0) (by norm_num)
    have hy : HasDerivAt (fun u => stallCurve u 1) 1 (1 / 2) := by
      have h1 : HasDerivAt (fun u => tangleBump (u - 1 / 2) * (u - 1 / 2))
          (0 * (1 / 2 - 1 / 2) + tangleBump (1 / 2 - 1 / 2) * 1) (1 / 2) :=
        ((show HasDerivAt tangleBump 0 ((1 : ℝ) / 2 - 1 / 2) by simpa using hb).comp_sub_const
          _ _).fun_mul ((hasDerivAt_id' _).sub_const _)
      simpa [stallCurve] using h1
    have hz : HasDerivAt (fun u => tangleBump (stallCurve u 2 - 1 / 2)) 0 (1 / 2) := by
      have h2 := ((contDiff_euclidean.1 contDiff_stallCurve 2).differentiable (by simp)
        (1 / 2 : ℝ)).hasDerivAt.sub_const (1 / 2)
      have hb' : HasDerivAt tangleBump 0
          ((fun u => stallCurve u 2 - 1 / 2) (1 / 2)) := by
        simpa [stallCurve] using hb
      have h3 := HasDerivAt.comp (h := fun u => stallCurve u 2 - 1 / 2) (1 / 2 : ℝ) hb' h2
      simpa [Function.comp_def] using h3
    rw [((hz.fun_mul hy).const_add 1).deriv]
    simp [stallCurve]

/-- The tilted stalled strand. -/
def tiltedStall : Tangle 1 1 :=
  ofArc tiltCurve contDiff_tiltCurve
    (fun t _ => by
      have hd := contDiff_tiltCurve.differentiable (by simp) t
      rcases tiltCurve_shadow_immersed t with h | h
      · exact deriv_ne_zero_of_coord hd h
      · exact deriv_ne_zero_of_coord hd h)
    (fun a ha b hb h => stall.injOn (x₁ := (Sum.inl (0 : Fin 1), a))
      (x₂ := (Sum.inl (0 : Fin 1), b)) ha hb (by
        show stallCurve a = stallCurve b
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
        have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
        ext j
        fin_cases j
        · simp [stallCurve]
        · simpa [tiltCurve] using h1
        · simpa [tiltCurve] using h2) |> fun e => (Prod.ext_iff.1 e).2)
    (fun t ht => by rw [tiltCurve_height]; exact stall.arc_mem_slab (0 : Fin 1) t ht)
    (by simp [tiltCurve, stallCurve, tangleBump_eq_zero (u := -2⁻¹) (by norm_num [abs_of_nonneg])])
    (by simp [tiltCurve, stallCurve,
      tangleBump_eq_zero (u := 1 - 2⁻¹) (by norm_num [abs_of_nonneg])])
    (fun t ht => by
      have : (1 : ℝ) / 4 ≤ |t - 1 / 2| := by
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      refine ⟨?_, ?_⟩ <;> simp only [tiltCurve, stallCurve, Matrix.cons_val] <;>
        rw [tangleBump_eq_zero this] <;> ring)

lemma tiltedStall_height_injective (i : Fin tiltedStall.numArcs) :
    Function.Injective fun t => tiltedStall.arc i t 2 := fun a b h => by
  change tiltCurve a 2 = tiltCurve b 2 at h
  simp only [tiltCurve_height, stallCurve, Matrix.cons_val, add_right_inj] at h
  linarith [strictMono_stallHeight.injective h]

theorem tiltedStall_isGeneric : tiltedStall.IsGeneric := by
  refine ⟨fun c t _ => ?_,
    fun p q r _ _ _ h _ => Or.inl (ofArc_meets_of_height rfl rfl tiltedStall_height_injective h),
    fun p q _ _ hne h => absurd (ofArc_meets_of_height rfl rfl tiltedStall_height_injective h) hne⟩
  rcases c with i | i
  · intro h0
    rw [deriv_shadow] at h0
    have hd := contDiff_tiltCurve.differentiable (by simp) t
    change (deriv tiltCurve t 0, deriv tiltCurve t 2) = 0 at h0
    rw [← deriv_coord hd, ← deriv_coord hd, Prod.mk_eq_zero] at h0
    rcases tiltCurve_shadow_immersed t with h | h
    · exact h h0.1
    · exact h h0.2
  · exact i.elim0

end Tangle

end Canon
