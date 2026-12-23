import Canon.Lemmas.SurfaceSubgroups.GoodPants.Axes
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Good pairs and their classes under conjugation

A good pair in a subgroup `Γ` is a pair `(a, b)` of its elements such that the negated traces of
`a`, `b` and `a b` are within a factor `1 ± ρ` of `e^R`. The rotation `(a, b) ↦ (b, (b a)⁻¹)` and
the reversal `(a, b) ↦ (a⁻¹, b⁻¹)` act on good pairs and on their classes under conjugation by
`Γ`, and the foot frames follow them.

## Main definitions

* `Hyperbolic.GoodPants.GoodPair`: good pairs.
* `Hyperbolic.GoodPants.GoodCuff`: elements which can be the first entry of a good pair.

## Main results

* `Hyperbolic.GoodPants.norm_halfLength_sub_le`: a near trace has half length near `R`.
* `Hyperbolic.GoodPants.IsFrame.mul_inv_mem`: conjugate pairs have the same frame modulo `Γ`.
* `Hyperbolic.GoodPants.GoodPair.rot_not_conj`: the rotation fixes no class.
-/

open Complex Matrix MatrixGroups

noncomputable section

namespace Hyperbolic.GoodPants

/-- The negated trace divided by `e^R`. -/
def scaledTrace (R : ℝ) (a : SL(2, ℂ)) : ℂ :=
  negTrace a / (Real.exp R : ℝ)

variable {R ρ : ℝ} {a b g h h' : SL(2, ℂ)} {u : ℂ} {Γ : Subgroup SL(2, ℂ)}

/-- The negated trace is `e^R` times the scaled trace. -/
theorem negTrace_eq_mul_scaledTrace (R : ℝ) (a : SL(2, ℂ)) :
    negTrace a = (Real.exp R : ℝ) * scaledTrace R a :=
  (mul_div_cancel₀ _ (ofReal_ne_zero.2 (Real.exp_pos R).ne')).symm

/-- A number within a quarter of `e^R` of it is neither `0` nor `±2`. -/
theorem ne_zero_and_sq_ne_four {v : ℂ} (hR : 10 ≤ R) (hv : ‖v - 1‖ ≤ 1 / 4) :
    ((Real.exp R : ℝ) : ℂ) * v ≠ 0 ∧ (((Real.exp R : ℝ) : ℂ) * v) ^ 2 ≠ 4 := by
  have h11 : 11 ≤ Real.exp R := le_trans (by linarith) (Real.add_one_le_exp R)
  have h := norm_sub_norm_le (1 : ℂ) (1 - v)
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at h
  have hn : 8 ≤ ‖((Real.exp R : ℝ) : ℂ) * v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos R).le]
    nlinarith
  refine ⟨norm_pos_iff.1 (by linarith), fun e => ?_⟩
  have := congrArg norm e
  rw [norm_pow, RCLike.norm_ofNat] at this
  nlinarith

/-- Three near traces are good. -/
theorem isGood_of_near {v₁ v₂ v₃ : ℂ} (hR : 10 ≤ R) (h₁ : ‖v₁ - 1‖ ≤ 1 / 4)
    (h₂ : ‖v₂ - 1‖ ≤ 1 / 4) (h₃ : ‖v₃ - 1‖ ≤ 1 / 4) :
    IsGood ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂) ((Real.exp R : ℝ) * v₃) := by
  obtain ⟨a1, b1⟩ := ne_zero_and_sq_ne_four hR h₁
  obtain ⟨a2, b2⟩ := ne_zero_and_sq_ne_four hR h₂
  obtain ⟨a3, b3⟩ := ne_zero_and_sq_ne_four hR h₃
  refine ⟨a1, a2, a3, b1, b2, b3, fun e => ?_⟩
  have := markov_re_ge hR h₁ h₂ h₃
  rw [e, Complex.zero_re] at this
  linarith [pow_pos (Real.exp_pos R) 3]

/-- A trace within a factor `1 ± ρ` of `e^R` has half length within `2 ρ + e^(-R)` of `R`. -/
theorem norm_halfLength_sub_le {v : ℂ} (hR : 10 ≤ R) (hρ : ρ ≤ 1 / 8) (hv : ‖v - 1‖ ≤ ρ) :
    ‖halfLength ((Real.exp R : ℝ) * v) - R‖ ≤ 2 * ρ + Real.exp (-R) := by
  obtain ⟨hlo, -, -, -⟩ := norm_eigen_bounds hR (hv.trans (by linarith))
  have h11 : 11 ≤ Real.exp R := le_trans (by linarith) (Real.add_one_le_exp R)
  have hu := (ne_zero_and_sq_ne_four hR (hv.trans (by linarith : ρ ≤ 1 / 4))).1
  set E : ℂ := ((Real.exp R : ℝ) : ℂ)
  set l := eigen (E * v)
  have hE : E ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos R).ne'
  have hnE : ‖E‖ = Real.exp R := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos R).le]
  have hw : ‖l / E - 1‖ ≤ ρ + Real.exp (-R) / 5 := by
    have e : l / E - 1 = (v - 1) - l⁻¹ / E := by
      have := eigen_add_inv hu
      field_simp
      linear_combination this
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add hv ?_)
    rw [norm_div, norm_inv, hnE, Real.exp_neg, div_le_iff₀ (Real.exp_pos R),
      div_mul_eq_mul_div, inv_mul_cancel₀ (Real.exp_pos R).ne']
    exact (inv_le_comm₀ (by linarith) (by norm_num)).2 (by linarith)
  have he : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hne : l / E ≠ 0 := div_ne_zero (eigen_ne_zero hu) hE
  have hlog : halfLength (E * v) = R + log (l / E) := by
    conv_lhs => rw [halfLength, show eigen (E * v) = E * (l / E) from (mul_div_cancel₀ _ hE).symm,
      log_ofReal_mul (Real.exp_pos R) hne, Real.log_exp]
  rw [hlog, add_sub_cancel_left, show l / E = 1 + (l / E - 1) by ring]
  refine (Complex.norm_log_one_add_half_le_self (hw.trans (by linarith))).trans ?_
  linarith [Real.exp_pos (-R), norm_nonneg (l / E - 1), norm_nonneg (v - 1)]

/-- The half length determines the trace. -/
theorem two_cosh_halfLength (hu : u ≠ 0) : 2 * cosh (halfLength u) = u := by
  rw [Complex.cosh, Complex.exp_neg, exp_halfLength hu]
  linear_combination eigen_add_inv hu

/-- Two frames diagonalising an element differ by a translation along the axis. -/
theorem exists_eq_mul_axisShift (hu : negTrace a ≠ 0) (hu' : negTrace a ^ 2 ≠ 4)
    (hg : (g⁻¹ * a * g).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹])
    (hh : (h⁻¹ * a * h).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹]) :
    ∃ z, h = g * axisShift z := by
  obtain ⟨z, hz⟩ := eq_axisShift_of_commute (k := g⁻¹ * h)
    (x := -eigen (negTrace a)) (y := -(eigen (negTrace a))⁻¹)
    (fun e => eigen_sub_inv_ne_zero hu hu' (by linear_combination -e))
    (by
      conv_lhs => rw [← hh]
      conv_rhs => rw [← hg]
      rw [← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul]
      exact congrArg Subtype.val (show g⁻¹ * h * (h⁻¹ * a * h) = g⁻¹ * a * g * (g⁻¹ * h) by group))
  exact ⟨z, by rw [← hz, mul_inv_cancel_left]⟩

/-- Frames of two pairs conjugate under `Γ` differ by an element of `Γ`. -/
theorem IsFrame.mul_inv_mem (hneg : -1 ∈ Γ)
    (hgood : IsGood (negTrace a) (negTrace b) (negTrace (a * b)))
    (hh : IsFrame a b h) {γ : SL(2, ℂ)} (hγ : γ ∈ Γ)
    (hh' : IsFrame (γ * a * γ⁻¹) (γ * b * γ⁻¹) h') : h' * h⁻¹ ∈ Γ := by
  have hgood' : IsGood (negTrace (γ * a * γ⁻¹)) (negTrace (γ * b * γ⁻¹))
      (negTrace (γ * a * γ⁻¹ * (γ * b * γ⁻¹))) := by
    rw [show γ * a * γ⁻¹ * (γ * b * γ⁻¹) = γ * (a * b) * γ⁻¹ by group, negTrace_conj,
      negTrace_conj, negTrace_conj]
    exact hgood
  rcases (hh.conj γ).eq_or_eq_neg hgood' hh' with e | e <;> rw [e]
  · rwa [mul_inv_cancel_right]
  · rw [neg_mul, mul_inv_cancel_right, ← neg_one_mul]
    exact Γ.mul_mem hneg hγ

/-- An element of `Γ` whose negated trace is within a factor `1 ± ρ` of `e^R`. -/
@[ext]
structure GoodCuff (Γ : Subgroup SL(2, ℂ)) (R ρ : ℝ) where
  /-- The element. -/
  elt : SL(2, ℂ)
  /-- It lies in the group. -/
  mem : elt ∈ Γ
  /-- Its trace is near. -/
  near : ‖scaledTrace R elt - 1‖ ≤ ρ

/-- A pair in `Γ` whose three negated traces are within a factor `1 ± ρ` of `e^R`. -/
@[ext]
structure GoodPair (Γ : Subgroup SL(2, ℂ)) (R ρ : ℝ) where
  /-- The first cuff. -/
  fst : SL(2, ℂ)
  /-- The second cuff. -/
  snd : SL(2, ℂ)
  /-- The first cuff lies in the group. -/
  fst_mem : fst ∈ Γ
  /-- The second cuff lies in the group. -/
  snd_mem : snd ∈ Γ
  /-- The first trace is near. -/
  near₁ : ‖scaledTrace R fst - 1‖ ≤ ρ
  /-- The second trace is near. -/
  near₂ : ‖scaledTrace R snd - 1‖ ≤ ρ
  /-- The trace of the product is near. -/
  near₃ : ‖scaledTrace R (fst * snd) - 1‖ ≤ ρ

/-- Conjugacy of cuffs under `Γ`. -/
instance GoodCuff.setoid (Γ : Subgroup SL(2, ℂ)) (R ρ : ℝ) : Setoid (GoodCuff Γ R ρ) where
  r p q := ∃ γ ∈ Γ, γ * p.elt * γ⁻¹ = q.elt
  iseqv :=
    ⟨fun p => ⟨1, Γ.one_mem, by simp⟩,
      fun {p q} ⟨γ, hγ, e⟩ => ⟨γ⁻¹, Γ.inv_mem hγ, by rw [← e]; group⟩,
      fun {p q r} ⟨γ, hγ, e⟩ ⟨δ, hδ, e'⟩ => ⟨δ * γ, Γ.mul_mem hδ hγ, by rw [← e', ← e]; group⟩⟩

/-- Simultaneous conjugacy of pairs under `Γ`. -/
instance GoodPair.setoid (Γ : Subgroup SL(2, ℂ)) (R ρ : ℝ) : Setoid (GoodPair Γ R ρ) where
  r p q := ∃ γ ∈ Γ, γ * p.fst * γ⁻¹ = q.fst ∧ γ * p.snd * γ⁻¹ = q.snd
  iseqv :=
    ⟨fun p => ⟨1, Γ.one_mem, by simp, by simp⟩,
      fun {p q} ⟨γ, hγ, e, e'⟩ =>
        ⟨γ⁻¹, Γ.inv_mem hγ, by rw [← e]; group, by rw [← e']; group⟩,
      fun {p q r} ⟨γ, hγ, e₁, e₂⟩ ⟨δ, hδ, d₁, d₂⟩ =>
        ⟨δ * γ, Γ.mul_mem hδ hγ, by rw [← d₁, ← e₁]; group, by rw [← d₂, ← e₂]; group⟩⟩

namespace GoodPair

variable (p : GoodPair Γ R ρ)

/-- The first cuff of a pair. -/
def cuff : GoodCuff Γ R ρ := ⟨p.fst, p.fst_mem, p.near₁⟩

/-- The three traces of a good pair are good. -/
theorem isGood (hR : 10 ≤ R) (hρ : ρ ≤ 1 / 8) :
    IsGood (negTrace p.fst) (negTrace p.snd) (negTrace (p.fst * p.snd)) := by
  simpa only [← negTrace_eq_mul_scaledTrace] using
    isGood_of_near hR (p.near₁.trans (by linarith)) (p.near₂.trans (by linarith))
      (p.near₃.trans (by linarith))

/-- The traces of the rotated pair. -/
theorem negTrace_rot (a b : SL(2, ℂ)) :
    negTrace ((b * a)⁻¹) = negTrace (a * b) ∧ negTrace (b * (b * a)⁻¹) = negTrace a := by
  obtain ⟨e1, e2⟩ := negTrace_halfTurn b a
  exact ⟨e1.trans (negTrace_mul_comm b a), e2⟩

/-- The rotation of a good pair. -/
def rot : GoodPair Γ R ρ where
  fst := p.snd
  snd := (p.snd * p.fst)⁻¹
  fst_mem := p.snd_mem
  snd_mem := Γ.inv_mem (Γ.mul_mem p.snd_mem p.fst_mem)
  near₁ := p.near₂
  near₂ := by rw [scaledTrace, (negTrace_rot _ _).1]; exact p.near₃
  near₃ := by rw [scaledTrace, (negTrace_rot _ _).2]; exact p.near₁

/-- Rotating three times changes nothing. -/
theorem rot_rot_rot : p.rot.rot.rot = p := by
  ext1 <;> simp only [rot] <;> group

/-- The traces of the reversed pair. -/
theorem negTrace_rev (a b : SL(2, ℂ)) : negTrace (a⁻¹ * b⁻¹) = negTrace (a * b) := by
  rw [show a⁻¹ * b⁻¹ = (b * a)⁻¹ by group, negTrace_inv, negTrace_mul_comm]

/-- The reversal of a good pair. -/
def rev : GoodPair Γ R ρ where
  fst := p.fst⁻¹
  snd := p.snd⁻¹
  fst_mem := Γ.inv_mem p.fst_mem
  snd_mem := Γ.inv_mem p.snd_mem
  near₁ := by rw [scaledTrace, negTrace_inv]; exact p.near₁
  near₂ := by rw [scaledTrace, negTrace_inv]; exact p.near₂
  near₃ := by rw [scaledTrace, negTrace_rev]; exact p.near₃

/-- Reversing twice changes nothing. -/
theorem rev_rev : p.rev.rev = p := by
  ext1 <;> simp [rev]

/-- The rotation respects conjugacy. -/
theorem rot_equiv {p q : GoodPair Γ R ρ} : p ≈ q → p.rot ≈ q.rot := by
  rintro ⟨γ, hγ, e₁, e₂⟩
  exact ⟨γ, hγ, e₂, by simp only [rot, ← e₁, ← e₂]; group⟩

/-- The reversal respects conjugacy. -/
theorem rev_equiv {p q : GoodPair Γ R ρ} : p ≈ q → p.rev ≈ q.rev := by
  rintro ⟨γ, hγ, e₁, e₂⟩
  exact ⟨γ, hγ, by simp only [rev, ← e₁]; group, by simp only [rev, ← e₂]; group⟩

/-- The frame of the rotated pair: across the seam and half way round the next cuff. -/
theorem isFrame_rot (hR : 10 ≤ R) (hρ : ρ ≤ 1 / 8) (hh : IsFrame p.fst p.snd h) :
    IsFrame p.rot.fst p.rot.snd
      (h * seamShift (seamLength (negTrace p.fst) (negTrace p.snd) (negTrace (p.fst * p.snd))) *
        flip * axisShift (halfLength (negTrace p.snd))) := by
  have hg := p.isGood hR hρ
  have h2 := (hh.seam hg).halfTurn (by rw [negTrace_mul_comm]; exact hg.comm₁₂)
  simpa only [rot, mul_assoc] using h2

/-- In a group whose only elements of finite order are `±1`, no pair is conjugate to its
rotation. -/
theorem rot_not_conj (htf : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) (hR : 10 ≤ R)
    (hρ : ρ ≤ 1 / 8) : ¬ p.rot ≈ p := by
  intro hrel
  obtain ⟨γ, hγ, e₁, e₂⟩ : p ≈ p.rot := Setoid.symm hrel
  simp only [rot] at e₁ e₂
  have hg := p.isGood hR hρ
  have c₁ : γ ^ 3 * p.fst * (γ ^ 3)⁻¹ = p.fst := by
    calc γ ^ 3 * p.fst * (γ ^ 3)⁻¹ = γ * (γ * (γ * p.fst * γ⁻¹) * γ⁻¹) * γ⁻¹ := by rw [pow_three]; group
      _ = γ * (p.snd * p.fst)⁻¹ * γ⁻¹ := by rw [e₁, e₂]
      _ = (γ * p.snd * γ⁻¹ * (γ * p.fst * γ⁻¹))⁻¹ := by group
      _ = p.fst := by rw [e₂, e₁]; group
  have c₂ : γ ^ 3 * p.snd * (γ ^ 3)⁻¹ = p.snd := by
    calc γ ^ 3 * p.snd * (γ ^ 3)⁻¹ = γ * (γ ^ 3 * p.fst * (γ ^ 3)⁻¹) * γ⁻¹ := by
          conv_lhs => rw [← e₁]
          group
      _ = p.snd := by rw [c₁, e₁]
  obtain ⟨h, hh⟩ := exists_isFrame hg
  have hh' := hh.conj (γ ^ 3)
  rw [c₁, c₂] at hh'
  have hfin3 : IsOfFinOrder (γ ^ 3) := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩
    rcases hh.eq_or_eq_neg hg hh' with e | e
    · rw [mul_eq_right.1 e, one_pow]
    · rw [← neg_one_mul h] at e
      rw [mul_right_cancel e, neg_one_sq]
  have hab : p.snd = p.fst := by
    rcases htf γ hγ (hfin3.of_pow (by norm_num)) with rfl | rfl <;> simpa using e₁.symm
  have hinv : p.snd = (p.snd * p.fst)⁻¹ := by
    rcases htf γ hγ (hfin3.of_pow (by norm_num)) with rfl | rfl <;> simpa using e₂
  rw [hab] at hinv
  have h3 : p.fst ^ 3 = 1 := by
    have := congrArg (fun x => p.fst * p.fst * x) hinv
    simp only [mul_inv_cancel] at this
    rw [← this, pow_three, mul_assoc]
  rcases htf _ p.fst_mem (isOfFinOrder_iff_pow_eq_one.2 ⟨3, by norm_num, h3⟩) with e | e <;>
  · refine hg.sq_ne₁ ?_
    rw [e, negTrace]
    simp
    norm_num

end GoodPair

end Hyperbolic.GoodPants
