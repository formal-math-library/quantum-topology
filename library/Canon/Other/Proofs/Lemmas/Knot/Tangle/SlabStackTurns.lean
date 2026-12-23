import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabPieces
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStack

/-!
# Turns of bands cut at the middle level

When a straight band consists of the framed points of one band in the lower half of the slab and
of another in the upper half, the fields pushed forward, its turns are the sum of theirs.

## Main definitions

* `Canon.slabHalfPoint`: the maps onto the halves on framed points.

## Main results

* `Canon.hasTurns_of_halves`
-/

noncomputable section

open scoped ContDiff Real ComplexConjugate Topology
open Set Filter Complex Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The differential of the maps onto the halves. -/
def slabHalfLinear : E →L[ℝ] E :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight !₂[(1 : ℝ), 0, 0] +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight !₂[(0 : ℝ), 1, 0] +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight !₂[(0 : ℝ), 0, 1 / 2]

/-- The maps onto the halves on points with fields, the fields pushed forward. -/
def slabHalfPoint (i : Fin 2) (x : E × E) : E × E := (slabHalf i x.1, slabHalfLinear x.2)

@[simp] lemma slabHalfLinear_apply (v : E) : slabHalfLinear v = !₂[v 0, v 1, v 2 / 2] := by
  ext j
  fin_cases j <;> simp [slabHalfLinear, div_eq_mul_inv]

lemma hasFDerivAt_slabHalf (i : Fin 2) (x : E) : HasFDerivAt (slabHalf i) slabHalfLinear x := by
  have e : slabHalf i = fun y => slabHalfLinear y + !₂[0, 0, ((i : ℕ) : ℝ) / 2] :=
      funext fun y => by
    ext j
    fin_cases j <;> simp [slabHalf]
    ring
  rw [e]
  exact slabHalfLinear.hasFDerivAt.add_const _

/-- Halving heights moves no normal coordinate onto a negative multiple of itself. -/
lemma frontNormalCoord_half_div_mem {v w : E} {r : ℝ} (hr : 0 < r) (hv : frontProjection v ≠ 0)
    (hw : ∀ c : ℝ, w ≠ c • v) :
    frontNormalCoord (r • slabHalfLinear v) (slabHalfLinear w) / frontNormalCoord v w ∈
      slitPlane := by
  have hz := frontNormalCoord_ne_zero hv hw
  have hP : 0 < v 0 ^ 2 + v 2 ^ 2 := by
    by_contra hc
    refine hv (Prod.ext ?_ ?_) <;> simp [frontProjection_apply] <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  have hP' : 0 < v 0 ^ 2 + (v 2 / 2) ^ 2 := by nlinarith
  set z := frontNormalCoord v w
  set z' := frontNormalCoord (r • slabHalfLinear v) (slabHalfLinear w)
  have hre : z'.re = (v 0 ^ 2 + v 2 ^ 2) / (2 * r * (v 0 ^ 2 + (v 2 / 2) ^ 2)) * z.re := by
    simp [z, z', frontNormalCoord, div_ofReal_re, -ofReal_pow, -ofReal_add]
    field_simp
  set p := (v 0 ^ 2 + v 2 ^ 2) / (2 * r * (v 0 ^ 2 + (v 2 / 2) ^ 2))
  have hp : 0 < p := by positivity
  by_cases h0 : z.re = 0
  · have him : z'.im = z.im := by
      simp [z, frontNormalCoord, div_ofReal_re, -ofReal_pow, -ofReal_add, hP.ne'] at h0
      have e : (v 0 * w 0 + v 2 / 2 * (w 2 / 2)) / (v 0 ^ 2 + (v 2 / 2) ^ 2) =
          (v 0 * w 0 + v 2 * w 2) / (v 0 ^ 2 + v 2 ^ 2) := by
        rw [div_eq_div_iff hP'.ne' hP.ne']
        linear_combination (-3 / 4 * v 0 * v 2) * h0
      have e' : z'.im = -w 1 + v 1 * ((v 0 * w 0 + v 2 / 2 * (w 2 / 2)) /
          (v 0 ^ 2 + (v 2 / 2) ^ 2)) := by
        have hA : v 0 ^ 2 * 4 + v 2 ^ 2 ≠ 0 := by nlinarith
        simp [z', frontNormalCoord, div_ofReal_im, -ofReal_pow, -ofReal_add]
        field_simp
        ring_nf
        linear_combination (-w 1) * mul_inv_cancel₀ hA
      rw [e', e]
      simp [z, frontNormalCoord, div_ofReal_im, -ofReal_pow, -ofReal_add]
      field_simp
    have e : z' = z := Complex.ext (by rw [hre, h0, mul_zero]) him
    rw [e, div_self hz]
    exact one_mem_slitPlane
  · by_cases hi : (z' / z).im = 0
    · refine .inl ?_
      simp only [div_im, ← sub_div, div_eq_zero_iff, normSq_eq_zero, hz, or_false] at hi
      have e : z'.im = p * z.im := by
        rw [hre] at hi
        exact mul_right_cancel₀ h0 (by linear_combination hi)
      have e' : z' = (p : ℂ) * z := Complex.ext (by simp [hre]) (by simp [e])
      rw [e', mul_div_assoc, div_self hz, mul_one, ofReal_re]
      exact hp
    · exact .inr hi

variable {n m k a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- **Turns of a cut band.** If a straight band consists of the framed points of two bands pushed
into the halves of the slab, its turns are the sum of theirs. -/
theorem hasTurns_of_halves {a₀ l₀ a₁ l₁ : ℕ} {e₀ : Fin a₀ × Fin 2 ≃ Fin n ⊕ Fin m}
    {γ₀ W₀ : Fin a₀ ⊕ Fin l₀ → ℝ → E} {e₁ : Fin a₁ × Fin 2 ≃ Fin m ⊕ Fin k}
    {γ₁ W₁ : Fin a₁ ⊕ Fin l₁ → ℝ → E} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin k}
    {γ W : Fin a ⊕ Fin l → ℝ → E} (h₀ : IsStraightBand e₀ γ₀ W₀) (h₁ : IsStraightBand e₁ γ₁ W₁)
    (h : IsStraightBand e γ W) (hg₀ : h₀.tangle.IsGeneric) (hg₁ : h₁.tangle.IsGeneric)
    (hg : h.tangle.IsGeneric) (hpts : slabFramedPoints γ W =
      slabHalfPoint 0 '' slabFramedPoints γ₀ W₀ ∪ slabHalfPoint 1 '' slabFramedPoints γ₁ W₁)
    {F₀ F₁ : ℤ} (hF₀ : Tangle.HasTurns (T := h₀.tangle) γ₀ W₀ F₀)
    (hF₁ : Tangle.HasTurns (T := h₁.tangle) γ₁ W₁ F₁) :
    Tangle.HasTurns (T := h.tangle) γ W (F₀ + F₁) := by
  classical
  obtain ⟨η₀, f₀, hs₀, hη₀⟩ := h₀.exists_lifts hF₀
  obtain ⟨η₁, f₁, hs₁, hη₁⟩ := h₁.exists_lifts hF₁
  obtain ⟨F, hF⟩ : ∃ F, Tangle.HasTurns (T := h.tangle) γ W F := by
    obtain ⟨ε, hε, hW⟩ := h.exists_isEndFramed
    have hc : h.tangle.curve = γ := funext fun c => by cases c <;> rfl
    have hA := h.tangle.admits_curve
    rw [hc] at hA
    exact hW.exists_hasTurns hε hA fun c t ht =>
      h.frontProjection_deriv_ne_zero hg c (Icc_subset_slabTimes c ht)
  suffices F = F₀ + F₁ from this ▸ hF
  -- the pieces
  let ι := (Fin a₀ ⊕ Fin l₀) ⊕ (Fin a₁ ⊕ Fin l₁)
  let side : ι → Fin 2 := Sum.elim (fun _ => 0) fun _ => 1
  let curve : ι → ℝ → E := Sum.elim γ₀ γ₁
  let field : ι → ℝ → E := Sum.elim W₀ W₁
  let η : ι → ℝ → ℂ := Sum.elim η₀ η₁
  let β : ι → ℝ → E := fun x s => slabHalf (side x) (curve x s)
  let U : ι → ℝ → E := fun x s => slabHalfLinear (field x s)
  let closed : ι → Bool := fun x => !(Sum.elim Sum.isLeft Sum.isLeft x)
  have hdiff : ∀ x, Differentiable ℝ (curve x) := by
    rintro (c | c)
    exacts [(h₀.contDiff c).differentiable (by simp), (h₁.contDiff c).differentiable (by simp)]
  have hη : ∀ x, Continuous (η x) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      exp (η x s) = frontNormalCoord (deriv (curve x) s) (field x s) := by
    rintro (c | c)
    exacts [⟨(hη₀ c).1, fun s hs => (hη₀ c).2.1 s (Icc_subset_slabTimes c hs)⟩,
      ⟨(hη₁ c).1, fun s hs => (hη₁ c).2.1 s (Icc_subset_slabTimes c hs)⟩]
  have hfront : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, frontProjection (deriv (curve x) s) ≠ 0 ∧
      ∀ c : ℝ, field x s ≠ c • deriv (curve x) s := by
    rintro (c | c) s hs
    · refine ⟨h₀.frontProjection_deriv_ne_zero hg₀ c (Icc_subset_slabTimes c hs), fun r => ?_⟩
      have := h₀.ne_smul c (Icc_subset_slabTimes c hs) r
      rwa [h₀.derivWithin_eq c (Icc_subset_slabTimes c hs)] at this
    · refine ⟨h₁.frontProjection_deriv_ne_zero hg₁ c (Icc_subset_slabTimes c hs), fun r => ?_⟩
      have := h₁.ne_smul c (Icc_subset_slabTimes c hs) r
      rwa [h₁.derivWithin_eq c (Icc_subset_slabTimes c hs)] at this
  have hd : ∀ x s, deriv (β x) s = slabHalfLinear (deriv (curve x) s) := fun x s =>
    ((hasFDerivAt_slabHalf _ _).comp_hasDerivAt s (hdiff x s).hasDerivAt).deriv
  have H : IsFramedTiling γ W β U η closed := by
    refine
    { differentiable := fun x s =>
        ((hasFDerivAt_slabHalf _ _).comp_hasDerivAt s (hdiff x s).hasDerivAt).differentiableAt
      front_ne := fun x s hs e0 => (hfront x s hs).1 ?_
      mem := ?_
      cover := ?_
      eq_or_ends := fun x y s hs t ht he => ?_
      continuous_log := fun x => (hη x).1.continuousOn
      log_rep := fun x s hs r hr => ?_
      open_end := ?_
      closed_end := ?_ }
    · rw [hd] at e0
      simp [frontProjection_apply] at e0
      simpa [frontProjection_apply] using e0
    · rintro (c | c) s hs <;> rw [hpts]
      exacts [.inl ⟨_, mem_iUnion.2 ⟨c, s, Icc_subset_slabTimes c hs, rfl⟩, rfl⟩,
        .inr ⟨_, mem_iUnion.2 ⟨c, s, Icc_subset_slabTimes c hs, rfl⟩, rfl⟩]
    · intro q hq
      rw [hpts] at hq
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · obtain ⟨c, s, hs, rfl⟩ := h₀.exists_mem_Icc hp
        exact ⟨.inl c, s, hs, rfl⟩
      · obtain ⟨c, s, hs, rfl⟩ := h₁.exists_mem_Icc hp
        exact ⟨.inr c, s, hs, rfl⟩
    · have e0 := congrArg (fun z : E => z 0) he
      have e1 := congrArg (fun z : E => z 1) he
      have e2 := congrArg (fun z : E => z 2) he
      simp [β, slabHalf] at e0 e1 e2
      rcases x with c | c <;> rcases y with d | d <;> simp [side, curve] at e0 e1 e2
      · have heq : γ₀ c s = γ₀ d t := by ext j; fin_cases j; exacts [e0, e1, e2]
        obtain ⟨rfl, h' | ⟨-, h'⟩⟩ := h₀.eq_or_ends hs ht heq
        exacts [.inl ⟨rfl, h'⟩, .inr h']
      · obtain ⟨l1, k1⟩ := h₀.level c hs
        obtain ⟨l2, k2⟩ := h₁.level d ht
        exact .inr ⟨(k1 (.inr (by linarith [l1.2, l2.1]))).2,
          (k2 (.inl (by linarith [l1.2, l2.1]))).2⟩
      · obtain ⟨l1, k1⟩ := h₁.level c hs
        obtain ⟨l2, k2⟩ := h₀.level d ht
        exact .inr ⟨(k1 (.inl (by linarith [l1.1, l2.2]))).2,
          (k2 (.inr (by linarith [l1.1, l2.2]))).2⟩
      · have heq : γ₁ c s = γ₁ d t := by ext j; fin_cases j; exacts [e0, e1, e2]
        obtain ⟨rfl, h' | ⟨-, h'⟩⟩ := h₁.eq_or_ends hs ht heq
        exacts [.inl ⟨rfl, h'⟩, .inr h']
    · rw [hd, (hη x).2 s hs]
      exact frontNormalCoord_half_div_mem hr (hfront x s hs).1 (hfront x s hs).2
    · have hI : ∀ x (b : Fin 2), deriv (curve x) ((b : ℕ) : ℝ) 0 = 0 →
          deriv (curve x) ((b : ℕ) : ℝ) 2 ≠ 0 → field x ((b : ℕ) : ℝ) = sightVector →
          (∃ t : ℝ, 0 < t ∧ U x ((b : ℕ) : ℝ) = t • sightVector) ∧
            exp (η x ((b : ℕ) : ℝ)) = I := fun x b g1 g2 g3 => by
        refine ⟨⟨1, one_pos, ?_⟩, ?_⟩
        · ext j
          fin_cases j <;> simp [U, g3, sightVector]
        · rw [(hη x).2 _ (by fin_cases b <;> simp), g3, frontNormalCoord_sightVector g1 g2]
      rintro ((i | i) | (i | i)) hx b
      · obtain ⟨g1, g2, g3⟩ := h₀.end_vertical i b
        exact hI _ b g1 g2 g3
      · simp [closed] at hx
      · obtain ⟨g1, g2, g3⟩ := h₁.end_vertical i b
        exact hI _ b g1 g2 g3
      · simp [closed] at hx
    · rintro ((i | i) | (i | i)) hx
      · simp [closed] at hx
      · refine ⟨congrArg (slabHalf 0) (show γ₀ (.inr i) 1 = γ₀ (.inr i) 0 by
          simpa using h₀.periodic i 0), ?_⟩
        show exp (η₀ (.inr i) 1) = exp (η₀ (.inr i) 0)
        rw [(hη₀ (.inr i)).2.2.1, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      · simp [closed] at hx
      · refine ⟨congrArg (slabHalf 1) (show γ₁ (.inr i) 1 = γ₁ (.inr i) 0 by
          simpa using h₁.periodic i 0), ?_⟩
        show exp (η₁ (.inr i) 1) = exp (η₁ (.inr i) 0)
        rw [(hη₁ (.inr i)).2.2.1, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have e := H.turns_eq h hg hF
  rw [Fintype.sum_sum_type] at e
  simp only [η, Sum.elim_inl, Sum.elim_inr, (hη₀ _).2.2.1, (hη₁ _).2.2.1,
    add_sub_cancel_left] at e
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul] at e
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have := mul_right_cancel₀ h2 e
  rw [← hs₀, ← hs₁]
  exact_mod_cast this

end Canon
