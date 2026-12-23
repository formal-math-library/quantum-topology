import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A curl beside split circles

The first circle of the standard unlink is turned about the `y`-axis and sheared, so that it lies
over a figure-eight curve; the other circles lie in the plane `z = 0` and stay where they are.
The result projects to a curl with free circles.
-/

noncomputable section

open scoped ContDiff Real

namespace Canon.KnotExample

/-- The oriented code of a curl of negative sign beside `n` free circles. -/
def curlBesideCircles (n : ℕ) : LinkDiagram where
  numCrossings := LinkDiagram.curl.mirror.numCrossings
  numFreeCircles := n
  edge := LinkDiagram.curl.mirror.edge
  edge_edge := LinkDiagram.curl.mirror.edge_edge
  edge_ne := LinkDiagram.curl.mirror.edge_ne
  isPositive := LinkDiagram.curl.mirror.isPositive
  edge_outgoing := LinkDiagram.curl.mirror.edge_outgoing

lemma sin_lt_unitCircleAt {i : ℕ} (hi : i ≠ 0) (s t : ℝ) :
    Real.sin s < 3 * (i : ℝ) + Real.cos t := by
  have : (1 : ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero hi
  linarith [Real.sin_le_one s, Real.neg_one_le_cos t]

/-- The standard circles with the first one replaced by an unknot over a figure-eight curve. -/
def curlBesideUnlink (n : ℕ) : Link where
  numComponents := n + 1
  curve i := if (i : ℕ) = 0 then curlCurve else Link.unitCircleAt (i : ℕ)
  smooth i := by
    split
    · exact curlKnot.smooth ⟨0, Nat.zero_lt_one⟩
    · exact (Link.unlink (n + 1)).smooth i
  periodic i := by
    split
    · exact curlKnot.periodic ⟨0, Nat.zero_lt_one⟩
    · exact (Link.unlink (n + 1)).periodic i
  deriv_ne_zero i := by
    split
    · exact curlKnot.deriv_ne_zero ⟨0, Nat.zero_lt_one⟩
    · exact (Link.unlink (n + 1)).deriv_ne_zero i
  eq_imp i j s t h := by
    split_ifs at h with hi hj hj
    · exact ⟨Fin.ext (hi.trans hj.symm),
        (curlKnot.eq_imp ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ s t h).2⟩
    · have e := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      simp [curlCurve, Link.unitCircleAt] at e
      exact absurd e (sin_lt_unitCircleAt hj _ _).ne
    · have e := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      simp [curlCurve, Link.unitCircleAt] at e
      exact absurd e.symm (sin_lt_unitCircleAt hi _ _).ne
    · exact (Link.unlink (n + 1)).eq_imp i j s t h

variable {n : ℕ}

lemma curlBeside_shadow_zero {i : Fin (curlBesideUnlink n).numComponents} (hi : (i : ℕ) = 0) :
    (curlBesideUnlink n).shadow i = curlKnot.shadow ⟨0, Nat.zero_lt_one⟩ := by
  funext t; simp [Link.shadow, curlBesideUnlink, curlKnot, hi]

lemma curlBeside_shadow_succ {i : Fin (curlBesideUnlink n).numComponents} (hi : (i : ℕ) ≠ 0) :
    (curlBesideUnlink n).shadow i = (Link.unlink (n + 1)).shadow i := by
  funext t; simp [Link.shadow, curlBesideUnlink, Link.unlink, hi]

lemma curlBeside_shadow_eq {p q : Fin (curlBesideUnlink n).numComponents × ℝ}
    (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) (hq : q.2 ∈ Set.Ico (0 : ℝ) 1)
    (h : (curlBesideUnlink n).shadow p.1 p.2 = (curlBesideUnlink n).shadow q.1 q.2) :
    p = q ∨ ((p.1 : ℕ) = 0 ∧ (q.1 : ℕ) = 0) ∧
      (p.2 = 0 ∧ q.2 = 1 / 2 ∨ p.2 = 1 / 2 ∧ q.2 = 0) := by
  by_cases hi : (p.1 : ℕ) = 0 <;> by_cases hj : (q.1 : ℕ) = 0
  · rw [curlBeside_shadow_zero hi, curlBeside_shadow_zero hj] at h
    simp only [Link.shadow, curlKnot, curlCurve, Prod.mk.injEq] at h
    rcases curl_shadow_eq hp hq (by simpa using h.1) (by simpa using h.2) with e | e
    · exact Or.inl (Prod.ext (Fin.ext (hi.trans hj.symm)) e)
    · exact Or.inr ⟨⟨hi, hj⟩, e⟩
  · rw [curlBeside_shadow_zero hi, curlBeside_shadow_succ hj] at h
    have e := congrArg Prod.fst h
    simp [Link.shadow, curlKnot, curlCurve, Link.unlink, Link.unitCircleAt] at e
    exact absurd e (sin_lt_unitCircleAt hj _ _).ne
  · rw [curlBeside_shadow_succ hi, curlBeside_shadow_zero hj] at h
    have e := congrArg Prod.fst h
    simp [Link.shadow, curlKnot, curlCurve, Link.unlink, Link.unitCircleAt] at e
    exact absurd e.symm (sin_lt_unitCircleAt hi _ _).ne
  · rw [curlBeside_shadow_succ hi, curlBeside_shadow_succ hj] at h
    by_contra hne
    exact unlink_not_isDoublePoint (n + 1) p
      ⟨q, hq, fun ⟨e, k, hk⟩ => hne (Or.inl (Prod.ext e.symm (eq_of_eq_add_int hq hp hk))), h.symm⟩

lemma curlBeside_isDoublePoint {p : Fin (curlBesideUnlink n).numComponents × ℝ}
    (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) :
    (curlBesideUnlink n).IsDoublePoint p ↔ (p.1 : ℕ) = 0 ∧ (p.2 = 0 ∨ p.2 = 1 / 2) := by
  constructor
  · rintro ⟨q, hq, hne, h⟩
    rcases curlBeside_shadow_eq hp hq h.symm with e | ⟨⟨hi, -⟩, e⟩
    · exact absurd ⟨by rw [e], 0, by simp [e]⟩ hne
    · exact ⟨hi, e.imp And.left And.left⟩
  · rintro ⟨hi, hh⟩
    obtain ⟨q, hq, hne, h⟩ :=
      (curl_isDoublePoint (p := (⟨0, Nat.zero_lt_one⟩, p.2)) hp).2 hh
    refine ⟨(p.1, q.2), hq, fun ⟨_, hk⟩ => hne ⟨Fin.ext (Nat.lt_one_iff.1 q.1.2), hk⟩, ?_⟩
    rw [curlBeside_shadow_zero hi]
    have hq₁ : q.1 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 q.1.2)
    rwa [hq₁] at h

lemma curlBeside_isGeneric : (curlBesideUnlink n).IsGeneric := by
  refine ⟨fun i t => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne h => ?_⟩
  · by_cases hi : (i : ℕ) = 0
    · rw [curlBeside_shadow_zero hi]
      exact curlKnot_isGeneric.immersed _ _
    · rw [curlBeside_shadow_succ hi]
      exact (unlink_isGeneric (n + 1)).immersed _ _
  · rcases curlBeside_shadow_eq hp hq h₁ with e | ⟨⟨hi, hj⟩, e⟩
    · exact Or.inl e
    rcases curlBeside_shadow_eq hp hr h₂ with e' | ⟨⟨-, hk⟩, e'⟩
    · exact Or.inr (Or.inl e')
    refine Or.inr (Or.inr (Prod.ext (Fin.ext (hj.trans hk.symm)) ?_))
    rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases e' with ⟨a', b'⟩ | ⟨a', b'⟩ <;> linarith
  · rcases curlBeside_shadow_eq hp hq h with e | ⟨⟨hi, hj⟩, e⟩
    · exact absurd e hne
    rw [curlBeside_shadow_zero hi, curlBeside_shadow_zero hj] at h ⊢
    refine curlKnot_isGeneric.transverse (⟨0, Nat.zero_lt_one⟩, p.2) (⟨0, Nat.zero_lt_one⟩, q.2)
      hp hq (fun e' => hne ?_) h
    exact Prod.ext (Fin.ext (hi.trans hj.symm)) (congrArg Prod.snd e' :)

/-- The unknot over the figure-eight curve beside circles projects to the negative curl beside
free circles. -/
lemma curlBesideCircles_isProjectionOf (n : ℕ) :
    (curlBesideCircles n).IsProjectionOf (curlBesideUnlink n) := by
  refine ⟨curlBeside_isGeneric,
    fun x => (⟨0, Nat.succ_pos n⟩, if x.2 then 0 else 1 / 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := y
    have hc : c = c' := Fin.ext ((Nat.lt_one_iff.1 c.2).trans (Nat.lt_one_iff.1 c'.2).symm)
    cases b <;> cases b' <;> norm_num at h <;> simp [hc]
  · intro p
    constructor
    · rintro ⟨x, rfl⟩
      have hx : (if x.2 then (0 : ℝ) else 1 / 2) ∈ Set.Ico (0 : ℝ) 1 := by
        cases x.2 <;> norm_num
      exact ⟨hx, (curlBeside_isDoublePoint hx).2 ⟨rfl, by cases x.2 <;> simp⟩⟩
    · rintro ⟨hp, hd⟩
      obtain ⟨hi, e | e⟩ := (curlBeside_isDoublePoint hp).1 hd
      · exact ⟨(⟨0, Nat.zero_lt_one⟩, true), Prod.ext (Fin.ext hi.symm) (by simp [e])⟩
      · exact ⟨(⟨0, Nat.zero_lt_one⟩, false), Prod.ext (Fin.ext hi.symm) (by simp [e])⟩
  · intro c
    rw [show (curlBesideUnlink n).shadow ⟨0, Nat.succ_pos n⟩ = _ from curlBeside_shadow_zero rfl]
    refine ⟨?_, ?_, ?_⟩
    · simp [Link.shadow, curlKnot, curlCurve, two_pi_half]
    · simp [curlBesideUnlink, curlCurve, two_pi_half]
    · have e : ∀ t, deriv (curlKnot.shadow ⟨0, Nat.zero_lt_one⟩) t =
          (4 * π * Real.cos (2 * (2 * π * t)), 2 * π * Real.cos (2 * π * t)) :=
        fun t => deriv_curl_shadow t
      rw [show (curlBesideCircles n).isPositive c = false from rfl]
      simp [Link.planeCross, e, two_pi_half]
      nlinarith [mul_pos Real.pi_pos Real.pi_pos]
  · intro c b
    refine ⟨c, !b, ?_, rfl, 1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · change Fin 1 at c
      show LinkDiagram.curl.mirror.edge (c, LinkDiagram.curl.mirror.outSlot c b) =
        (c, LinkDiagram.curl.mirror.inSlot c !b)
      cases b <;> fin_cases c <;> rfl
    · exact ⟨if b then 0 else 1, by cases b <;> norm_num⟩
    · intro u hu hd
      have hu' : u ∈ Set.Ico (0 : ℝ) 1 := by
        cases b <;> norm_num at hu ⊢ <;> constructor <;> linarith [hu.1, hu.2]
      obtain ⟨-, e | e⟩ := (curlBeside_isDoublePoint
        (p := (⟨0, Nat.succ_pos n⟩, u)) hu').1 hd <;>
        cases b <;> norm_num at hu e <;> linarith [hu.1, hu.2]
  · show n = _
    let e : Fin n → {i : Fin (curlBesideUnlink n).numComponents //
        ∀ _ : Fin (curlBesideCircles n).numCrossings × Bool,
          (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ≠ i} := fun i =>
      ⟨i.succ, fun _ => (Fin.succ_ne_zero i).symm⟩
    have he : Function.Bijective e := by
      refine ⟨fun i j h => Fin.succ_injective _ (congrArg Subtype.val h), fun ⟨i, hi⟩ => ?_⟩
      change Fin (n + 1) at i
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2
        (fun h : i = 0 => hi (⟨0, Nat.zero_lt_one⟩, true) h.symm)
      exact ⟨k, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective e he)).symm.trans (by simp) |>.symm

/-- The standard unlink, turned and sheared near its first circle, is that circle over the
figure-eight curve beside the others. -/
lemma unlink_isIsotopic_curlBesideUnlink (n : ℕ) :
    (Link.unlink (n + 1)).IsIsotopic (curlBesideUnlink n) := by
  let θ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x =>
    π * t / 2 * Real.smoothTransition ((4 - (x 0 ^ 2 + x 2 ^ 2)) / 3)
  let θ' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x =>
    π * t / 2 * Real.smoothTransition ((4 - ((x 0 - 2 * t * x 1 * x 2) ^ 2 + x 2 ^ 2)) / 3)
  have hθ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => θ p.1 p.2 :=
    ((contDiff_const.mul contDiff_fst).div_const 2).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hθ' : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => θ' p.1 p.2 :=
    ((contDiff_const.mul contDiff_fst).div_const 2).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun t x =>
    !₂[x 0 * Real.cos (θ t x) - x 2 * Real.sin (θ t x)
        + 2 * t * x 1 * (x 0 * Real.sin (θ t x) + x 2 * Real.cos (θ t x)),
      x 1, x 0 * Real.sin (θ t x) + x 2 * Real.cos (θ t x)]
  refine ⟨Equiv.refl _,
    { toFun := F
      invFun := fun t x =>
        !₂[(x 0 - 2 * t * x 1 * x 2) * Real.cos (θ' t x) + x 2 * Real.sin (θ' t x), x 1,
          -((x 0 - 2 * t * x 1 * x 2) * Real.sin (θ' t x)) + x 2 * Real.cos (θ' t x)]
      smooth := contDiff_euclidean.2 fun j => by
        have hs := hθ.sin
        have hc := hθ.cos
        fin_cases j <;> simp [F, Function.uncurry_def] <;> fun_prop
      smooth_inv := contDiff_euclidean.2 fun j => by
        have hs := hθ'.sin
        have hc := hθ'.cos
        fin_cases j <;> simp [Function.uncurry_def] <;> fun_prop
      left_inv := fun t x => by
        simp only [F]
        generalize hy : !₂[x 0 * Real.cos (θ t x) - x 2 * Real.sin (θ t x)
            + 2 * t * x 1 * (x 0 * Real.sin (θ t x) + x 2 * Real.cos (θ t x)),
          x 1, x 0 * Real.sin (θ t x) + x 2 * Real.cos (θ t x)] = y
        have := Real.sin_sq_add_cos_sq (θ t x)
        have y₀ : y 0 = x 0 * Real.cos (θ t x) - x 2 * Real.sin (θ t x)
            + 2 * t * x 1 * (x 0 * Real.sin (θ t x) + x 2 * Real.cos (θ t x)) := by simp [← hy]
        have y₁ : y 1 = x 1 := by simp [← hy]
        have y₂ : y 2 = x 0 * Real.sin (θ t x) + x 2 * Real.cos (θ t x) := by simp [← hy]
        have e : θ' t y = θ t x := by
          simp only [θ, θ', y₀, y₁, y₂]
          congr 4
          linear_combination (x 0 ^ 2 + x 2 ^ 2) * this
        ext j
        fin_cases j <;> simp [e, y₀, y₁, y₂]
        · linear_combination x 0 * this
        · linear_combination x 2 * this
      right_inv := fun t x => by
        simp only [F]
        generalize hy : !₂[(x 0 - 2 * t * x 1 * x 2) * Real.cos (θ' t x)
            + x 2 * Real.sin (θ' t x), x 1,
          -((x 0 - 2 * t * x 1 * x 2) * Real.sin (θ' t x)) + x 2 * Real.cos (θ' t x)] = y
        have := Real.sin_sq_add_cos_sq (θ' t x)
        have y₀ : y 0 = (x 0 - 2 * t * x 1 * x 2) * Real.cos (θ' t x)
            + x 2 * Real.sin (θ' t x) := by simp [← hy]
        have y₁ : y 1 = x 1 := by simp [← hy]
        have y₂ : y 2 = -((x 0 - 2 * t * x 1 * x 2) * Real.sin (θ' t x))
            + x 2 * Real.cos (θ' t x) := by simp [← hy]
        have e : θ t y = θ' t x := by
          simp only [θ, θ', y₀, y₂]
          congr 4
          linear_combination ((x 0 - 2 * t * x 1 * x 2) ^ 2 + x 2 ^ 2) * this
        ext j
        fin_cases j <;> simp [e, y₀, y₁, y₂]
        · linear_combination ((x 0 - 2 * t * x 1 * x 2) + 2 * t * x 1 * x 2) * this
        · linear_combination x 2 * this
      map_zero := fun x => by ext j; fin_cases j <;> simp [F, θ] },
    fun _ => .id, fun i t => ?_⟩
  have hc₁ := Real.cos_sq_le_one (2 * π * t)
  show F 1 (Link.unitCircleAt ((i : ℕ) : ℝ) t) =
    (if (i : ℕ) = 0 then curlCurve else Link.unitCircleAt ((i : ℕ) : ℝ)) t
  by_cases hi : (i : ℕ) = 0
  · have hs : Real.smoothTransition ((4 - (Real.cos (2 * π * t) ^ 2 + 0 ^ 2)) / 3) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [if_pos hi]
    ext j
    fin_cases j <;>
      simp [F, θ, Link.unitCircleAt, curlCurve, Real.sin_two_mul, hi] at hs ⊢ <;>
      simp [Real.smoothTransition.one_of_one_le hs]
  · have hge : (4 : ℝ) ≤ (3 * (i : ℕ) + Real.cos (2 * π * t)) ^ 2 := by
      have : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hi
      nlinarith [Real.neg_one_le_cos (2 * π * t)]
    have hs : Real.smoothTransition
        ((4 - (((3 * (i : ℕ) : ℝ) + Real.cos (2 * π * t)) ^ 2 + 0 ^ 2)) / 3) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [if_neg hi]
    ext j
    fin_cases j <;> simp [F, θ, Link.unitCircleAt] at hs ⊢ <;>
      simp [Real.smoothTransition.zero_of_nonpos hs]

end Canon.KnotExample
