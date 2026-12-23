/-
The crossings of the braid pictures of permutations.
-/
import Canon.Skein.SLn.Relations
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# The crossings of the braid of a permutation

Every crossing of `Skein.WebPicture.braid σ` has the sign of the positive crossing, and there are
as many of them as `σ` has inversions, the fewest possible.

## Main results

* `Skein.WebPicture.positiveCrossings_braid`, `Skein.WebPicture.positiveCrossings_crossing`.
* `Skein.WebPicture.ncard_crossingPairs_braid`.
-/

noncomputable section

namespace Skein.WebPicture

open Set Real
open scoped Manifold ContDiff

/-- The direction at a point of a picture of `ℝ³`, as a vector of `ℝ³`. -/
def vec (z : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3) := z.2.1

/-- A picture has *positive crossings only*: where one of its points lies straight above another,
the direction of the lower strand is counterclockwise from that of the upper one. -/
def PositiveCrossings (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) : Prop :=
  ∀ z ∈ A, ∀ z' ∈ A, z.1 0 = z'.1 0 → z.1 1 = z'.1 1 → z'.1 2 < z.1 2 →
    0 < vec z 0 * vec z' 1 -
      vec z 1 * vec z' 0

/-- The profile of a strand. -/
def prof (t : ℝ) : ℝ := smoothTransition ((t + 1) / 2)

theorem deriv_prof_pos {t : ℝ} (h : t ∈ Ioo (-1 : ℝ) 1) : 0 < deriv prof t := by
  have h0 : 0 < (t + 1) / 2 := by linarith [h.1]
  have h1 : (t + 1) / 2 < 1 := by linarith [h.2]
  have hd : HasDerivAt prof (deriv smoothTransition ((t + 1) / 2) * (1 / 2)) t :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      (((hasDerivAt_id' t).add_const 1).div_const 2)
  rw [hd.deriv]
  exact mul_pos (deriv_smoothTransition_pos h0 h1) one_half_pos

/-- The points and directions of a strand. -/
theorem exists_of_mem_strand {a b h : ℝ} {z : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hz : z ∈ strand a b h) :
    ∃ t α : ℝ, 0 < α ∧ z.1 0 = t ∧ z.1 1 = a + (b - a) * prof t ∧ z.1 2 = h * hill t ∧
      vec z 0 = α ∧
      vec z 1 = α * ((b - a) * deriv prof t) := by
  obtain ⟨t, -, α, β, γ, hα, -, rfl⟩ := hz
  refine ⟨t, α, hα, by simp [spaceCurve], by simp [spaceCurve, prof], by simp [spaceCurve], ?_⟩
  set c : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => !₂[t, a + (b - a) * smoothTransition ((t + 1) / 2), h * hill t] with hc
  have hv : (curveVelocity (spaceCurve c) univ t : EuclideanSpace ℝ (Fin 3)) = deriv c t := by
    rw [← fderiv_apply_one_eq_deriv]
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) _ univ t (1 : ℝ) = _
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
    rfl
  have hp : DifferentiableAt ℝ prof t :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.comp t (by fun_prop)
  have hh : DifferentiableAt ℝ hill t :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.comp t (by fun_prop)
  have hd : DifferentiableAt ℝ c t := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · simp [hc]
    · simpa [hc, prof] using (hp.const_mul (b - a)).const_add a
    · simpa [hc] using hh.const_mul h
  have h0 : (deriv c t) 0 = 1 :=
    ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).unique
      ((hasDerivAt_id' t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [hc]))
  have h1 : (deriv c t) 1 = (b - a) * deriv prof t :=
    ((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).unique
      (((hp.hasDerivAt.const_mul (b - a)).const_add a).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => by simp [hc, prof]))
  refine ⟨?_, ?_⟩
  · show (@id (EuclideanSpace ℝ (Fin 3)) (α • curveVelocity (spaceCurve c) univ t)) 0 = α
    rw [hv]; show α * (deriv c t) 0 = α; rw [h0, mul_one]
  · show (@id (EuclideanSpace ℝ (Fin 3)) (α • curveVelocity (spaceCurve c) univ t)) 1 = _
    rw [hv]; show α * (deriv c t) 1 = _; rw [h1]

theorem strandPos_strictMono {n : ℕ} {i j : Fin n} (h : i < j) : strandPos n i < strandPos n j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have : (i : ℝ) < (j : ℝ) := by exact_mod_cast (show (i : ℕ) < j from h)
  simp only [strandPos]
  gcongr

theorem inj_strandPos {n : ℕ} {i j : Fin n} (h : strandPos n i = strandPos n j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h (strandPos_strictMono h').ne
  · exact h'
  · exact absurd h (strandPos_strictMono h').ne'

/-- Two strands with different ends are over one point only where both are between the ends. -/
theorem mem_Ioo_of_cross {t a b a' b' : ℝ} (ha : a ≠ a') (hb : b ≠ b')
    (h : a + (b - a) * prof t = a' + (b' - a') * prof t) : t ∈ Ioo (-1 : ℝ) 1 := by
  refine ⟨lt_of_not_ge fun ht => ha ?_, lt_of_not_ge fun ht => hb ?_⟩
  · rw [prof, smoothTransition.zero_of_nonpos (by linarith)] at h
    linarith
  · rw [prof, smoothTransition.one_of_one_le (by linarith)] at h
    linarith

theorem hill_pos {t : ℝ} (h : t ∈ Ioo (-1 : ℝ) 1) : 0 < hill t :=
  smoothTransition.pos_of_pos (by nlinarith [h.1, h.2])

/-- The braid of `σ` is positive: at each of its crossings it has the sign of the positive
crossing, and the negative crossing does not. -/
theorem positiveCrossings_braid {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PositiveCrossings (braid σ) := by
  intro z hz z' hz' e0 e1 hlt
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz'
  obtain ⟨t, α, hα, p0, p1, p2, d0, d1⟩ := exists_of_mem_strand hi
  obtain ⟨t', α', hα', q0, q1, q2, d0', d1'⟩ := exists_of_mem_strand hj
  obtain rfl : t = t' := p0.symm.trans (e0.trans q0)
  have hh : 0 ≤ hill t := smoothTransition.nonneg _
  have hij : j < i := by
    rcases lt_trichotomy i j with h | h | h
    · exfalso
      have : ((i : ℝ) + 1) / n ≤ ((j : ℝ) + 1) / n := by
        have : (i : ℝ) < (j : ℝ) := by exact_mod_cast (show (i : ℕ) < j from h)
        gcongr
      rw [p2, q2] at hlt
      nlinarith
    · subst h; rw [p2, q2] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
  rw [p1, q1] at e1
  have ht := mem_Ioo_of_cross (strandPos_strictMono hij).ne'
    (fun h => hij.ne' (σ.injective (inj_strandPos h))) e1
  have hp : 0 < prof t := smoothTransition.pos_of_pos (by linarith [ht.1])
  have hd : (strandPos n (σ i) - strandPos n i) < (strandPos n (σ j) - strandPos n j) := by
    have := strandPos_strictMono hij
    nlinarith
  rw [d0, d1, d0', d1']
  have := mul_pos (mul_pos hα hα') (mul_pos (sub_pos.2 hd) (deriv_prof_pos ht))
  linarith [this, mul_comm α α']

/-- The crossings are those of the relation. -/
theorem positiveCrossings_crossing :
    PositiveCrossings (crossing 1) ∧ ¬ PositiveCrossings (crossing (-1)) := by
  constructor
  · intro z hz z' hz' e0 e1 hlt
    rcases hz with hz | hz <;> rcases hz' with hz' | hz' <;>
      obtain ⟨t, α, hα, p0, p1, p2, d0, d1⟩ := exists_of_mem_strand hz <;>
      obtain ⟨t', α', hα', q0, q1, q2, d0', d1'⟩ := exists_of_mem_strand hz' <;>
      obtain rfl : t = t' := p0.symm.trans (e0.trans q0) <;>
      rw [p2, q2] at hlt <;> rw [p1, q1] at e1 <;> rw [d0, d1, d0', d1']
    · exact absurd hlt (lt_irrefl _)
    · have ht := mem_Ioo_of_cross (by norm_num) (by norm_num) e1
      have := mul_pos (mul_pos hα hα') (deriv_prof_pos ht)
      nlinarith
    · have := smoothTransition.nonneg (1 - t * t)
      simp only [hill] at hlt
      nlinarith
    · exact absurd hlt (lt_irrefl _)
  · intro h
    have hp : ∀ a b c : ℝ, ∃ z ∈ strand a b c, z.1 0 = 0 ∧
        z.1 1 = a + (b - a) * prof 0 ∧ z.1 2 = c := fun a b c =>
      ⟨_, ⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩, by simp [spaceCurve],
        by simp [spaceCurve, prof], by simp [spaceCurve, hill]⟩
    obtain ⟨z, hz, a0, a1, a2⟩ := hp (-1 / 2) (1 / 2) 1
    obtain ⟨z', hz', b0, b1, b2⟩ := hp (1 / 2) (-1 / 2) (-1)
    have hhalf : prof 0 = 1 / 2 := by
      rw [prof]; simp only [smoothTransition]; norm_num
      rw [← two_mul, div_mul_eq_div_div_swap, div_self (expNegInvGlue.pos_of_pos (by norm_num)).ne']
    have := h z (Or.inr (by simpa using hz)) z' (Or.inl hz') (a0.trans b0.symm)
      (by rw [a1, b1, hhalf]; norm_num) (by rw [a2, b2]; norm_num)
    obtain ⟨t, α, hα, p0, -, -, d0, d1⟩ := exists_of_mem_strand hz
    obtain ⟨t', α', hα', q0, -, -, d0', d1'⟩ := exists_of_mem_strand hz'
    obtain rfl : t = 0 := p0.symm.trans a0
    obtain rfl : t' = 0 := q0.symm.trans b0
    rw [d0, d1, d0', d1'] at this
    nlinarith [mul_pos (mul_pos hα hα') (deriv_prof_pos (t := 0) (by norm_num))]

/-- The crossings of a picture: the pairs of its points one straight above the other. -/
def crossingPairs (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {P | P.1 ∈ Sigma.fst '' A ∧ P.2 ∈ Sigma.fst '' A ∧ P.1 0 = P.2 0 ∧ P.1 1 = P.2 1 ∧
    P.2 2 < P.1 2}

/-- The braid of `σ` has the fewest crossings: as many as `σ` has inversions. -/
theorem ncard_crossingPairs_braid {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (crossingPairs (braid σ)).ncard = Garside.Perm.invCount σ := by
  classical
  set pos : Fin n → ℝ → ℝ := fun i t =>
    strandPos n i + (strandPos n (σ i) - strandPos n i) * prof t with hpos
  set ht : Fin n → ℝ := fun i => ((i : ℝ) + 1) / n with hht
  have hmem : ∀ p, p ∈ Sigma.fst '' braid σ ↔
      ∃ i t, p = (!₂[t, pos i t, ht i * hill t] : EuclideanSpace ℝ (Fin 3)) := by
    intro p
    constructor
    · rintro ⟨_, hz, rfl⟩
      obtain ⟨i, t, -, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hz
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, mem_iUnion.2 ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩
  have hmono : ∀ {i j : Fin n}, i < j → ht i < ht j := fun {i j} h => by
    have : (i : ℝ) < (j : ℝ) := by exact_mod_cast (show (i : ℕ) < j from h)
    have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
    simp only [hht]; gcongr
  have key : ∀ q ∈ Garside.Perm.inversions σ, ∃! t, pos q.2 t = pos q.1 t := by
    intro q hq
    obtain ⟨h1, h2⟩ := Garside.Perm.mem_inversions.1 hq
    have a := strandPos_strictMono h1
    have b := strandPos_strictMono h2
    set r := (strandPos n q.2 - strandPos n q.1) /
      ((strandPos n q.2 - strandPos n q.1) + (strandPos n (σ q.1) - strandPos n (σ q.2))) with hr
    have hden : 0 < (strandPos n q.2 - strandPos n q.1) +
        (strandPos n (σ q.1) - strandPos n (σ q.2)) := by linarith
    have hr0 : 0 < r := div_pos (by linarith) hden
    have hr1 : r < 1 := by rw [hr, div_lt_one hden]; linarith
    have hiff : ∀ t, pos q.2 t = pos q.1 t ↔ prof t = r := fun t => by
      rw [hr, eq_div_iff hden.ne']
      simp only [hpos]
      constructor <;> intro h <;> linarith
    obtain ⟨u, hu, hur⟩ := intermediate_value_Ioo (f := smoothTransition) zero_le_one
      smoothTransition.continuous.continuousOn
      (show r ∈ Ioo (smoothTransition 0) (smoothTransition 1) by
        rw [smoothTransition.zero, smoothTransition.one]; exact ⟨hr0, hr1⟩)
    refine ⟨2 * u - 1, (hiff _).2 (by rw [prof]; ring_nf; simpa [mul_comm] using hur), fun t h => ?_⟩
    replace h : prof t = r := (hiff t).1 h
    have hti : t ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_of_not_ge fun h' => ?_, lt_of_not_ge fun h' => ?_⟩
      · rw [prof, smoothTransition.zero_of_nonpos (by linarith)] at h; linarith
      · rw [prof, smoothTransition.one_of_one_le (by linarith)] at h; linarith
    have hst : StrictMonoOn smoothTransition (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1) smoothTransition.continuous.continuousOn
        fun x hx => by rw [interior_Icc] at hx; exact deriv_smoothTransition_pos hx.1 hx.2
    have := hst.injOn (x₁ := (t + 1) / 2) (x₂ := u)
      ⟨by linarith [hti.1], by linarith [hti.2]⟩ ⟨hu.1.le, hu.2.le⟩ (h.trans hur.symm)
    linarith
  choose! τ hτ hτu using key
  have hset : crossingPairs (braid σ) = (fun q => ((!₂[τ q, pos q.2 (τ q), ht q.2 * hill (τ q)] :
      EuclideanSpace ℝ (Fin 3)), (!₂[τ q, pos q.1 (τ q), ht q.1 * hill (τ q)] :
      EuclideanSpace ℝ (Fin 3)))) '' (Garside.Perm.inversions σ : Set (Fin n × Fin n)) := by
    ext ⟨P, Q⟩
    constructor
    · rintro ⟨hP, hQ, e0, e1, hlt⟩
      obtain ⟨i, t, rfl⟩ := (hmem P).1 hP
      obtain ⟨j, t', rfl⟩ := (hmem Q).1 hQ
      simp at e0 e1 hlt
      subst e0
      have hji : j < i := by
        rcases lt_trichotomy i j with h | h | h
        · exfalso; nlinarith [hmono h, smoothTransition.nonneg (1 - t * t), show hill t = smoothTransition (1 - t * t) from rfl]
        · subst h; exact absurd hlt (lt_irrefl _)
        · exact h
      have hti := mem_Ioo_of_cross (strandPos_strictMono hji).ne'
        (fun h => hji.ne' (σ.injective (inj_strandPos h))) e1
      have hinv : (j, i) ∈ Garside.Perm.inversions σ := by
        refine Garside.Perm.mem_inversions.2 ⟨hji, lt_of_not_ge fun h => ?_⟩
        have a := strandPos_strictMono hji
        have b := strandPos_strictMono (lt_of_le_of_ne h fun e => hji.ne (σ.injective e))
        have p0 : 0 < prof t := smoothTransition.pos_of_pos (by linarith [hti.1])
        have p1 : prof t < 1 := smoothTransition.lt_one_of_lt_one (by linarith [hti.2])
        simp only [hpos] at e1
        nlinarith
      obtain rfl : t = τ (j, i) := hτu (j, i) hinv t e1
      exact ⟨(j, i), hinv, rfl⟩
    · rintro ⟨q, hq, he⟩
      have hq' := Garside.Perm.mem_inversions.1 hq
      cases he
      have hti := mem_Ioo_of_cross (strandPos_strictMono hq'.1).ne' (strandPos_strictMono hq'.2).ne (hτ q hq)
      exact ⟨(hmem _).2 ⟨q.2, τ q, rfl⟩, (hmem _).2 ⟨q.1, τ q, rfl⟩, by simp,
        by simpa using hτ q hq, by simpa using mul_lt_mul_of_pos_right (hmono hq'.1) (hill_pos hti)⟩
  rw [hset, InjOn.ncard_image, ncard_coe_finset]
  · rfl
  · intro q hq q' hq' h
    have hti := mem_Ioo_of_cross (strandPos_strictMono (Garside.Perm.mem_inversions.1 hq).1).ne'
      (strandPos_strictMono (Garside.Perm.mem_inversions.1 hq).2).ne (hτ q hq)
    have e0 := congrArg (fun P : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => P.1 0) h
    have e1 := congrArg (fun P : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => P.1 2) h
    have e2 := congrArg (fun P : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => P.2 2) h
    simp at e0 e1 e2
    rw [← e0] at e1 e2
    have hp := (hill_pos hti).ne'
    have inj : Function.Injective ht := StrictMono.injective fun i j h => hmono h
    exact Prod.ext (inj (mul_right_cancel₀ hp (by simpa [hp] using e2)))
      (inj (mul_right_cancel₀ hp (by simpa [hp] using e1)))

end Skein.WebPicture
