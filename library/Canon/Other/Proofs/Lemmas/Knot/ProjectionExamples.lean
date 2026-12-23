import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.Knot.ExampleCurves
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# Diagrams of explicit links

The standard unlink projects to free circles, an unknot over a figure-eight curve to a curl of
either sign, and a Hopf link of two ellipses to the closure of the braid `σ₁²`.
-/

noncomputable section

open scoped ContDiff Real

namespace Canon.KnotExample

lemma two_pi_half : 2 * π * 2⁻¹ = π := by ring

lemma curlKnot_isGeneric : curlKnot.IsGeneric := by
  have hi : ∀ i : Fin curlKnot.numComponents, i = ⟨0, Nat.zero_lt_one⟩ :=
    fun i => Fin.ext (Nat.lt_one_iff.1 i.2)
  have key : ∀ p q : Fin curlKnot.numComponents × ℝ,
      p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 →
      curlKnot.shadow p.1 p.2 = curlKnot.shadow q.1 q.2 →
      p = q ∨ p.2 = 0 ∧ q.2 = 1 / 2 ∨ p.2 = 1 / 2 ∧ q.2 = 0 := by
    intro p q hp hq h
    simp only [Link.shadow, curlKnot, curlCurve, Prod.mk.injEq] at h
    rcases curl_shadow_eq hp hq (by simpa using h.1) (by simpa using h.2) with e | e | e
    · exact Or.inl (Prod.ext ((hi _).trans (hi _).symm) e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  refine ⟨fun i t h => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne h => ?_⟩
  · have h' := (deriv_curl_shadow t).symm.trans h
    simp [Real.pi_ne_zero, Real.cos_two_mul] at h'
    obtain ⟨h₁, h₂⟩ := h'
    rw [h₂] at h₁
    norm_num at h₁
  · rcases key p q hp hq h₁ with e | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl e
    all_goals
      rcases key p r hp hr h₂ with e | ⟨a', b'⟩ | ⟨a', b'⟩
      · exact Or.inr (Or.inl e)
      all_goals
        first
        | exact Or.inr (Or.inr (Prod.ext ((hi _).trans (hi _).symm) (b.trans b'.symm)))
        | (exfalso; linarith)
  · rcases key p q hp hq h with e | ⟨a, b⟩ | ⟨a, b⟩
    · exact absurd e hne
    all_goals
      rw [show deriv (curlKnot.shadow p.1) p.2 = _ from deriv_curl_shadow _,
        show deriv (curlKnot.shadow q.1) q.2 = _ from deriv_curl_shadow _, a, b]
      simp [Link.planeCross, two_pi_half]
      intro h'
      nlinarith [mul_pos Real.pi_pos Real.pi_pos]

lemma curl_isDoublePoint {p : Fin curlKnot.numComponents × ℝ}
    (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) : curlKnot.IsDoublePoint p ↔ p.2 = 0 ∨ p.2 = 1 / 2 := by
  constructor
  · rintro ⟨q, hq, hne, h⟩
    simp only [Link.shadow, curlKnot, curlCurve, Prod.mk.injEq] at h
    rcases curl_shadow_eq hp hq (by simpa using h.1.symm) (by simpa using h.2.symm)
      with e | ⟨e, -⟩ | ⟨e, -⟩
    · refine absurd ⟨?_, 0, by simp [e]⟩ hne
      exact Fin.ext ((Nat.lt_one_iff.1 q.1.2).trans (Nat.lt_one_iff.1 p.1.2).symm)
    · exact Or.inl e
    · exact Or.inr e
  · intro h
    refine ⟨(p.1, if p.2 = 0 then 1 / 2 else 0), by split <;> norm_num, ?_, ?_⟩
    · rintro ⟨-, k, hk⟩
      rcases h with h | h <;> simp [h] at hk
      · have : ((2 * k : ℤ) : ℝ) = (-1 : ℤ) := by push_cast; linarith
        have := Int.cast_inj.1 this
        omega
      · have : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
        have := Int.cast_inj.1 this
        omega
    · rcases h with h | h <;>
        simp [Link.shadow, curlKnot, curlCurve, h,
          two_pi_half]

/-- The places of the strands of the negative curl on the knot over the figure-eight curve. -/
def curlStrand (x : Fin LinkDiagram.curl.mirror.numCrossings × Bool) :
    Fin curlKnot.numComponents × ℝ :=
  (⟨0, Nat.zero_lt_one⟩, if x.2 then 0 else 1 / 2)

lemma curlMirror_isProjectionVia_curlKnot :
    LinkDiagram.curl.mirror.IsProjectionVia curlKnot curlStrand := by
  unfold curlStrand
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
      exact ⟨hx, (curl_isDoublePoint hx).2 (by cases x.2 <;> simp)⟩
    · rintro ⟨hp, hd⟩
      rcases (curl_isDoublePoint hp).1 hd with e | e
      · exact ⟨(⟨0, Nat.zero_lt_one⟩, true),
          Prod.ext (Fin.ext (Nat.lt_one_iff.1 p.1.2).symm) (by simp [e])⟩
      · exact ⟨(⟨0, Nat.zero_lt_one⟩, false),
          Prod.ext (Fin.ext (Nat.lt_one_iff.1 p.1.2).symm) (by simp [e])⟩
  · intro c
    refine ⟨?_, ?_, ?_⟩
    · simp [Link.shadow, curlKnot, curlCurve,
        two_pi_half]
    · simp [curlKnot, curlCurve, two_pi_half]
    · have e : ∀ i t, deriv (curlKnot.shadow i) t =
          (4 * π * Real.cos (2 * (2 * π * t)), 2 * π * Real.cos (2 * π * t)) :=
        fun i t => deriv_curl_shadow t
      rw [show LinkDiagram.curl.mirror.isPositive c = false from rfl]
      simp [Link.planeCross, e, two_pi_half]
      nlinarith [mul_pos Real.pi_pos Real.pi_pos]
  · intro c b
    have hno : ∀ u : ℝ, (0 < u ∧ u < 1 / 2 ∨ 1 / 2 < u ∧ u < 1) →
        ¬ curlKnot.IsDoublePoint (⟨0, Nat.zero_lt_one⟩, u) := by
      intro u hu h
      rcases (curl_isDoublePoint (p := (⟨0, Nat.zero_lt_one⟩, u))
        (by rcases hu with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith)).1 h with e | e <;>
        rcases hu with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only at e <;> linarith
    refine ⟨c, !b, by cases b <;> revert c <;> decide, rfl, 1 / 2, by norm_num,
      by norm_num, ?_, ?_⟩
    · exact ⟨if b then 0 else 1, by cases b <;> norm_num⟩
    · intro u hu
      refine hno u ?_
      cases b <;> norm_num at hu ⊢ <;> [right; left] <;>
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [show LinkDiagram.curl.mirror.numFreeCircles = 0 from rfl]
    have : IsEmpty {i : Fin curlKnot.numComponents //
        ∀ x : Fin LinkDiagram.curl.mirror.numCrossings × Bool,
          (⟨0, Nat.zero_lt_one⟩ : Fin curlKnot.numComponents) ≠ i} :=
      ⟨fun i => i.2 (⟨0, Nat.zero_lt_one⟩, true) (Fin.ext (Nat.lt_one_iff.1 i.1.2).symm)⟩
    exact Nat.card_of_isEmpty.symm

lemma curlMirror_isProjectionOf_curlKnot : LinkDiagram.curl.mirror.IsProjectionOf curlKnot :=
  ⟨curlKnot_isGeneric, curlStrand, curlMirror_isProjectionVia_curlKnot⟩

lemma circles_numComponents (n : ℕ) : (LinkDiagram.circles n).numComponents = n := by
  show numClassesUnder _ _ + n = n
  rw [numClassesUnder, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun S hS => ?_),
    zero_add]
  obtain ⟨x, -⟩ := Finset.mem_image.1 hS
  exact x.1.elim0

lemma unlink_not_isDoublePoint (n : ℕ) (p : Fin (Link.unlink n).numComponents × ℝ) :
    ¬ (Link.unlink n).IsDoublePoint p := by
  rintro ⟨q, -, hne, h⟩
  refine hne ?_
  obtain ⟨hi, k, hk⟩ := (Link.unlink n).eq_imp q.1 p.1 q.2 p.2 (by
    simp [Link.shadow, Link.unlink, Link.unitCircleAt] at h
    ext j
    fin_cases j <;> simp [Link.unlink, Link.unitCircleAt, h.1, h.2])
  exact ⟨hi, k, hk⟩

lemma unlink_isGeneric (n : ℕ) : (Link.unlink n).IsGeneric := by
  refine ⟨fun i t h => ?_, fun p q r hp hq _ h _ => ?_, fun p q hp hq hne h => ?_⟩
  · have e : deriv ((Link.unlink n).shadow i) t =
        (-(2 * π) * Real.sin (2 * π * t), 2 * π * Real.cos (2 * π * t)) := by
      rw [← deriv_circle_shadow (3 * (i : ℕ)) 0 (fun _ => 0) t]
      refine congrArg (fun f => deriv f t) (funext fun u => ?_)
      simp [Link.shadow, Link.unlink, Link.unitCircleAt, overCircle]
    rw [e] at h
    simp [Real.pi_ne_zero] at h
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    simp_all
  · by_contra hne
    push Not at hne
    exact unlink_not_isDoublePoint n p ⟨q, hq, fun ⟨e, k, hk⟩ =>
      hne.1 (Prod.ext e.symm (eq_of_eq_add_int hq hp hk)), h.symm⟩
  · exact absurd ⟨q, hq, fun ⟨e, k, hk⟩ =>
      hne (Prod.ext e.symm (eq_of_eq_add_int hq hp hk)), h.symm⟩ (unlink_not_isDoublePoint n p)

lemma circles_isProjectionOf_unlink (n : ℕ) :
    (LinkDiagram.circles n).IsProjectionOf (Link.unlink n) :=
  ⟨unlink_isGeneric n, fun x => x.1.elim0, fun x => x.1.elim0,
    fun p => ⟨fun ⟨x, _⟩ => x.1.elim0, fun h => absurd h.2 (unlink_not_isDoublePoint n p)⟩,
    fun c => c.elim0, fun c => c.elim0, by
      show n = _
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => fun x => x.1.elim0)]
      simp [Link.unlink]⟩

lemma hopfLink_shadow_eq {p q : Fin hopfLink.numComponents × ℝ}
    (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) (hq : q.2 ∈ Set.Ico (0 : ℝ) 1)
    (h : hopfLink.shadow p.1 p.2 = hopfLink.shadow q.1 q.2) :
    p = q ∨
      p = ((0 : Fin 2), 1 / 6) ∧ q = ((1 : Fin 2), 1 / 3) ∨
      p = ((0 : Fin 2), 5 / 6) ∧ q = ((1 : Fin 2), 2 / 3) ∨
      p = ((1 : Fin 2), 1 / 3) ∧ q = ((0 : Fin 2), 1 / 6) ∨
      p = ((1 : Fin 2), 2 / 3) ∧ q = ((0 : Fin 2), 5 / 6) := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  change Fin 2 at i
  change Fin 2 at j
  fin_cases i <;> fin_cases j <;>
    simp [Link.shadow, hopfLink, circlesLink, overCircle] at h
  · exact Or.inl (Prod.ext rfl (eq_of_cos_sin_eq hp hq h.1 h.2))
  · rcases hopf_shadow_eq hp hq h.1 h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rcases hopf_shadow_eq hq hp h.1.symm h.2.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact Or.inl (Prod.ext rfl (eq_of_cos_sin_eq hp hq h.1 h.2))

lemma hopfLink_shadow (i : Fin 2) (t : ℝ) :
    hopfLink.shadow i t = (![(0 : ℝ), 1] i + Real.cos (2 * π * t), 0 + Real.sin (2 * π * t)) :=
  rfl

lemma hopfLink_height (i : Fin 2) (t : ℝ) :
    hopfLink.curve i t 2 = (![fun t => Real.sin (2 * π * t), fun _ => 0] i : ℝ → ℝ) t :=
  rfl

lemma hopfLink_deriv_shadow (i : Fin hopfLink.numComponents) (t : ℝ) :
    deriv (hopfLink.shadow i) t =
      (-(2 * π) * Real.sin (2 * π * t), 2 * π * Real.cos (2 * π * t)) :=
  deriv_circle_shadow _ _ _ t

lemma hopfLink_isGeneric : hopfLink.IsGeneric := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, d₁, d₂⟩ := cos_sin_sixths
  refine ⟨fun i t h => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne h => ?_⟩
  · rw [hopfLink_deriv_shadow] at h
    simp [Real.pi_ne_zero] at h
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    simp_all
  · rcases hopfLink_shadow_eq hp hq h₁ with e | e | e | e | e
    · exact Or.inl e
    all_goals
      rcases hopfLink_shadow_eq hp hr h₂ with e' | e' | e' | e' | e'
      · exact Or.inr (Or.inl e')
      all_goals
        first
        | exact Or.inr (Or.inr (e.2.trans e'.2.symm))
        | (exfalso; have hc := congrArg Prod.snd (e.1.symm.trans e'.1); norm_num at hc)
  · rcases hopfLink_shadow_eq hp hq h with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact absurd e hne
    all_goals
      subst e₁ e₂
      rw [Link.planeCross, hopfLink_deriv_shadow, hopfLink_deriv_shadow]
      norm_num [a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂]
      intro h'
      nlinarith [mul_pos (mul_pos Real.pi_pos Real.pi_pos) (Real.sqrt_pos.2 zero_lt_three)]

/-- The places of the strands of the two crossings of `LinkDiagram.hopfLink` on the Hopf link. -/
def hopfStrand (x : Fin 2 × Bool) : Fin 2 × ℝ :=
  ![if x.2 then ((0 : Fin 2), 1 / 6) else ((1 : Fin 2), 1 / 3),
    if x.2 then ((1 : Fin 2), 2 / 3) else ((0 : Fin 2), 5 / 6)] x.1

lemma hopf_isDoublePoint {p : Fin hopfLink.numComponents × ℝ}
    (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) : hopfLink.IsDoublePoint p ↔ p ∈ Set.range hopfStrand := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, d₁, d₂⟩ := cos_sin_sixths
  constructor
  · rintro ⟨q, hq, hne, h⟩
    rcases hopfLink_shadow_eq hp hq h.symm with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact absurd ⟨by rw [e], 0, by simp [e]⟩ hne
    · exact ⟨((0 : Fin 2), true), e.symm⟩
    · exact ⟨((1 : Fin 2), false), e.symm⟩
    · exact ⟨((0 : Fin 2), false), e.symm⟩
    · exact ⟨((1 : Fin 2), true), e.symm⟩
  · rintro ⟨⟨c, b⟩, rfl⟩
    refine ⟨hopfStrand (c, !b), ?_, fun e => ?_, ?_⟩
    · fin_cases c <;> cases b <;> norm_num [hopfStrand]
    · have := e.1
      fin_cases c <;> cases b <;> simp [hopfStrand, hopfLink, circlesLink] at this
    · rw [hopfLink_shadow, hopfLink_shadow]
      fin_cases c <;> cases b <;> norm_num [hopfStrand, a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂]

lemma hopfDiagram_isProjectionVia_hopfLink :
    LinkDiagram.hopfLink.IsProjectionVia hopfLink hopfStrand := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, d₁, d₂⟩ := cos_sin_sixths
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 zero_lt_three
  refine ⟨?_, fun p => ?_, fun c => ?_, fun c b => ?_, ?_⟩
  · rintro ⟨c, b⟩ ⟨c', b'⟩ h
    change Fin 2 at c c'
    have h₂ := congrArg (fun p : Fin 2 × ℝ => p.2) h
    fin_cases c <;> fin_cases c' <;> cases b <;> cases b' <;> norm_num [hopfStrand] at h₂ <;> rfl
  · refine ⟨?_, fun h => (hopf_isDoublePoint h.1).1 h.2⟩
    rintro ⟨⟨c, b⟩, rfl⟩
    have hI : (hopfStrand (c, b)).2 ∈ Set.Ico (0 : ℝ) 1 := by
      change Fin 2 at c
      fin_cases c <;> cases b <;> norm_num [hopfStrand]
    exact ⟨hI, (hopf_isDoublePoint hI).2 ⟨_, rfl⟩⟩
  · change Fin 2 at c
    have hd := hopfLink_deriv_shadow
    fin_cases c
    all_goals
      refine ⟨?_, ?_, ?_⟩
      · rw [hopfLink_shadow, hopfLink_shadow]
        norm_num [hopfStrand, a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂]
      · rw [hopfLink_height, hopfLink_height]
        norm_num [hopfStrand, a₂, b₂, c₂, d₂]
      · rw [Link.planeCross, hd, hd]
        simp [hopfStrand, LinkDiagram.hopfLink, LinkDiagram.twoBraid]
        simp only [← one_div, a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂]
        nlinarith [mul_pos (mul_pos Real.pi_pos Real.pi_pos) hs]
  · change Fin 2 at c
    refine ⟨(c + 1 : Fin 2), !b, ?_, ?_, if b then 2 / 3 else 1 / 3, ?_, ?_,
      ⟨if c = 0 then 0 else 1, ?_⟩, ?_⟩
    · fin_cases c <;> cases b <;> rfl
    · fin_cases c <;> cases b <;> rfl
    · split <;> norm_num
    · split <;> norm_num
    · fin_cases c <;> cases b <;>
        norm_num [hopfStrand, show (1 + 1 : Fin 2) = 0 from rfl]
    · intro u hu h
      have h' := (hopfLink.isDoublePoint_iff_of_eq_add_int _ u (-⌊u⌋)).2 h
      obtain ⟨⟨c', b'⟩, he⟩ := (hopf_isDoublePoint
        (p := ((hopfStrand (c, b)).1, u + ((-⌊u⌋ : ℤ) : ℝ))) (by
          push_cast
          exact ⟨by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩)).1 h'
      have e₁ := congrArg Prod.fst he
      have e₂ := congrArg Prod.snd he
      obtain ⟨hu₁, hu₂⟩ := hu
      have hlo : ((-1 : ℤ) : ℝ) < ⌊u⌋ := by
        refine lt_of_lt_of_le ?_ (Int.cast_le.2 (Int.floor_nonneg.2 ?_))
        · norm_num
        · fin_cases c <;> cases b <;> norm_num [hopfStrand] at hu₁ ⊢ <;> linarith
      have hhi : (⌊u⌋ : ℝ) < (2 : ℤ) := by
        push_cast
        fin_cases c <;> cases b <;> norm_num [hopfStrand] at hu₂ <;>
          linarith [Int.floor_le u]
      have := Int.cast_lt.1 hlo
      have := Int.cast_lt.1 hhi
      have hfl : ⌊u⌋ = 0 ∨ ⌊u⌋ = 1 := by omega
      fin_cases c <;> cases b <;> fin_cases c' <;> cases b' <;>
        simp [hopfStrand] at e₁ <;> rcases hfl with hf | hf <;>
        norm_num [hopfStrand, hf] at hu₁ hu₂ e₂ <;> linarith
  · show 0 = _
    have : IsEmpty {i : Fin hopfLink.numComponents //
        ∀ x : Fin LinkDiagram.hopfLink.numCrossings × Bool, (hopfStrand x).1 ≠ i} := by
      refine ⟨fun ⟨i, hi⟩ => ?_⟩
      change Fin 2 at i
      fin_cases i
      · exact hi ((0 : Fin 2), true) rfl
      · exact hi ((1 : Fin 2), true) rfl
    exact (@Nat.card_of_isEmpty _ this).symm

lemma hopfDiagram_isProjectionOf_hopfLink : LinkDiagram.hopfLink.IsProjectionOf hopfLink :=
  ⟨hopfLink_isGeneric, hopfStrand, hopfDiagram_isProjectionVia_hopfLink⟩

/-- The unknot over the figure-eight curve is the round circle turned about the `y`-axis and
then sheared. -/
lemma unlink_one_isIsotopic_curlKnot : (Link.unlink 1).IsIsotopic curlKnot := by
  refine ⟨Equiv.refl _,
    { toFun := fun t x =>
        !₂[x 0 * Real.cos (π * t / 2) - x 2 * Real.sin (π * t / 2)
            + 2 * t * x 1 * (x 0 * Real.sin (π * t / 2) + x 2 * Real.cos (π * t / 2)),
          x 1, x 0 * Real.sin (π * t / 2) + x 2 * Real.cos (π * t / 2)]
      invFun := fun t x =>
        !₂[(x 0 - 2 * t * x 1 * x 2) * Real.cos (π * t / 2) + x 2 * Real.sin (π * t / 2), x 1,
          -((x 0 - 2 * t * x 1 * x 2) * Real.sin (π * t / 2)) + x 2 * Real.cos (π * t / 2)]
      smooth := contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp [Function.uncurry_def] <;> fun_prop
      smooth_inv := contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp [Function.uncurry_def] <;> fun_prop
      left_inv := fun t x => by
        have := Real.sin_sq_add_cos_sq (π * t / 2)
        ext j
        fin_cases j <;> simp
        · linear_combination x 0 * this
        · linear_combination x 2 * this
      right_inv := fun t x => by
        have := Real.sin_sq_add_cos_sq (π * t / 2)
        ext j
        fin_cases j <;> simp
        · linear_combination ((x 0 - 2 * t * x 1 * x 2) + 2 * t * x 1 * x 2) * this
        · linear_combination x 2 * this
      map_zero := fun x => by ext j; fin_cases j <;> simp },
    fun _ => .id, fun i t => ?_⟩
  have hi : (i : ℕ) = 0 := Nat.lt_one_iff.1 i.2
  ext j
  fin_cases j <;>
    simp [Link.unlink, Link.unitCircleAt, curlKnot, curlCurve, CircleReparam.id,
      Real.sin_two_mul]
  exacts [Or.inl hi, hi]

/-- The negative curl is a diagram of the unknot. -/
lemma curlMirror_represents_unlink : LinkDiagram.curl.mirror.Represents (Link.unlink 1) :=
  ⟨curlKnot, unlink_one_isIsotopic_curlKnot, curlMirror_isProjectionOf_curlKnot⟩

/-- The positive curl is a diagram of the unknot. -/
lemma curl_represents_unlink : LinkDiagram.curl.Represents (Link.unlink 1) := by
  refine ⟨curlKnot.mirror, ?_, curlMirror_isProjectionOf_curlKnot.mirror.of_isIso
    ⟨rfl, Equiv.refl _, fun c => by revert c; decide, fun x => by revert x; decide⟩⟩
  refine Link.IsIsotopic.trans (L' := (Link.unlink 1).mirror) ⟨Equiv.refl _, .refl,
    fun _ => .id, fun i t => ?_⟩
    unlink_one_isIsotopic_curlKnot.mirror
  ext j
  fin_cases j <;> simp [Link.unlink, Link.unitCircleAt, Link.mirror, Link.zReflection,
    AmbientIsotopy.refl, CircleReparam.id]
  exact Nat.lt_one_iff.1 i.2

end Canon.KnotExample
