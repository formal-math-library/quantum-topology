/-
Twists that turn the normal vectors of a set of representations at a corner of the sweep.
-/
import Canon.Lemmas.Walker.Perturbation.Clean
import Canon.Lemmas.Walker.Perturbation.FoxSum

/-!
# Normal vectors at a corner

Let `a`, `b` be standard generators of a surface group and `χ` a character with `χ² = 1` on `a i`
and on all curves `b l`. A crossed homomorphism that vanishes on the curves `b l` with `l ≠ i` has a
pair of values at `a i` and `b i`. Twists along the curves that join the handle `i` to another
handle act on these pairs as shears along the line `z (a i) + z (b i) = 0`, all in the same
direction. So twists with large parameters move the normal vectors of a set of representations off a
closed quadrant.

## Main definitions

* `ComparisonTheorems.Walker.IsSheared a b i s z z'`: the effect of such twists on a normal vector.

## Main results

* `ComparisonTheorems.Walker.exists_cornerTwist`: the twists.
* `ComparisonTheorems.Walker.exists_twistProd_quadrant`: the twists for finitely many characters.
-/

open Function SU2Rep WittenVolume
open scoped ComplexConjugate

namespace ComparisonTheorems.Walker

section Slide

variable {Γ K : Type*} [Group Γ] [Field K] {g : ℕ} {a b : Fin g → Γ} {i j : Fin g} {α : Γ →* K}
  {e : Γ → K}

/-- The direction of the first handle of a slide, on the old generators. -/
theorem direction_slide (he : ∀ γ δ, e (γ * δ) = e γ + α γ * e δ) (hij : i < j)
    (h1 : ∀ k, e (slideA a b i j (joinWord a b i j) k) =
      if k = i then 1 - α (slideA a b i j (joinWord a b i j) k) else 0)
    (h2 : ∀ k, e (slideB b i (joinWord a b i j) k) =
      if k = i then 1 - α (slideB b i (joinWord a b i j) k) else 0) :
    e (a j) = 1 - (α (b i))⁻¹ ∧ e (b j) = 0 ∧
      e (a i) = 1 - α (a i) * (1 + (α (b i))⁻¹ * (α (b j) - 1)) ∧
      e (b i) = (1 - α (b i)) * (1 + (α (b i))⁻¹ * (α (b j) - 1)) ∧
      ∀ k, k ≠ i → k ≠ j → e (a k) = 0 ∧ e (b k) = 0 := by
  have hP := crossed_between he (a := slideA a b i j (joinWord a b i j))
    (b := slideB b i (joinWord a b i j)) (fun k => by
      rw [crossed_commutator he, h1, h2]
      split_ifs <;> ring) i j
  have hw := joinWord_slide hij (joinWord a b i j) (a := a) (b := b)
  have hαw : α (joinWord a b i j) = (α (b i))⁻¹ * α (b j) := by
    have := character_ne_zero α (a j)
    rw [between_slide hij] at hP
    simp only [joinWord, map_mul, map_inv, hP.1]
    field_simp
  rw [inv_mul_cancel, one_mul] at hw
  generalize joinWord a b i j = w at *
  have hb := character_ne_zero α (b i)
  have hb' := character_ne_zero α (b j)
  have ha := character_ne_zero α (a i)
  have hbi : α (slideB b i w i) = α (b i) := by
    have := character_ne_zero α w
    rw [slideB_fst, map_mul, map_mul, map_inv]
    field_simp
  have haj := h1 j
  have hbj := h2 j
  have hbi' := h2 i
  rw [if_neg hij.ne'] at haj hbj
  rw [if_pos rfl, hbi] at hbi'
  have hew : e w = 1 - (α (b i))⁻¹ := by
    rw [← hw, joinWord]
    simp only [he, crossed_inv he, map_mul, map_inv, hP.1, hP.2, haj, hbj, hbi, hbi']
    field_simp
    ring
  rw [between_slide hij] at hP
  have h3 := h1 i
  rw [if_pos rfl, slideA_fst hij, map_mul, he, hαw, hew] at h3
  rw [slideA_snd] at haj
  rw [slideB_of_ne _ hij.ne'] at hbj
  rw [slideB_fst] at hbi'
  simp only [he, crossed_inv he, map_mul, map_inv, hP.1, hP.2, hαw, hew] at haj hbi'
  refine ⟨?_, hbj, by linear_combination h3, ?_, fun k hk hk' => ?_⟩
  · field_simp at haj ⊢
    linear_combination haj
  · field_simp at hbi' ⊢
    linear_combination hbi'
  · have h4 := h1 k
    have h5 := h2 k
    rw [if_neg hk, slideA_of_ne _ hk hk'] at h4
    rw [if_neg hk, slideB_of_ne _ hk] at h5
    exact ⟨h4, h5⟩

end Slide

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ} {i k : Fin g}

section Corner

variable {χ : Γ →* Circle} {z w : Γ → ℂ} (hb : ∀ l, (χ (b l) : ℂ) ^ 2 = 1)
  (ha : (χ (a i) : ℂ) ^ 2 = 1)
include hb ha

/-- A crossed homomorphism that vanishes on the curves `b l` of the other handles vanishes on the
curves that cut off the handles, at a corner. -/
theorem apply_commutator_corner (hz : IsCrossed χ z) (hzb : ∀ l, l ≠ i → z (b l) = 0) (l : Fin g) :
    z (a l * b l * (a l)⁻¹ * (b l)⁻¹) = 0 := by
  rw [hz.apply_commutator, hb, sub_self, zero_mul, zero_sub, neg_eq_zero]
  by_cases h1 : l = i
  · rw [h1, ha, sub_self, zero_mul]
  · rw [hzb l h1, mul_zero]

/-- The cup product of two such crossed homomorphisms. -/
theorem cupForm_corner (hz : IsCrossed χ z) (hzb : ∀ l, l ≠ i → z (b l) = 0)
    (hwb : ∀ l, l ≠ i → w (b l) = 0) :
    cupForm a b χ z w = z (a i) * conj (w (b i)) - z (b i) * conj (w (a i)) := by
  have hP := crossed_commutatorProd_eq_zero (α := squareCharacter χ) hz
    (apply_commutator_corner hb ha hz hzb)
  have hl := apply_commutator_corner hb ha hz hzb
  have h1 : ∀ l, z (a l * b l * (a l)⁻¹) = z (b l) := fun l => by
    have h2 := hz (a l * b l * (a l)⁻¹ * (b l)⁻¹) (b l)
    rwa [hl, inv_mul_cancel_right, (by simp : χ (a l * b l * (a l)⁻¹ * (b l)⁻¹) = 1),
      Circle.coe_one, one_pow, one_mul, zero_add] at h2
  have hR : ∀ m γ, z (commutatorProd a b m * γ) = z γ ∧
      (χ (commutatorProd a b m * γ) : ℂ) ^ 2 = (χ γ : ℂ) ^ 2 := fun m γ => by
    have h2 : (χ (commutatorProd a b m) : ℂ) ^ 2 = 1 := (hP m).1
    rw [hz, (hP m).2, map_mul, Circle.coe_mul, mul_pow, h2, one_mul, one_mul, zero_add]
    exact ⟨rfl, rfl⟩
  have h2 : ∀ l : Fin g, cup χ z w (commutatorProd a b l) (a l) -
      cup χ z w (commutatorProd a b l * a l * b l * (a l)⁻¹) (a l) +
      cup χ z w (commutatorProd a b l * a l) (b l) -
      cup χ z w (commutatorProd a b l * (a l * b l * (a l)⁻¹ * (b l)⁻¹)) (b l) =
      z (a l) * conj ((χ (a l) : ℂ) ^ 2 * w (b l)) - z (b l) * conj (w (a l)) := fun l => by
    have h3 : (χ (a l * b l * (a l)⁻¹) : ℂ) ^ 2 = 1 := by
      rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, hb]
    simp only [cup, mul_assoc (commutatorProd a b l), (hP l).2, hR]
    rw [hl, h1, h3, one_mul]
    ring
  unfold cupForm
  simp only [h2]
  rw [Finset.sum_eq_single i, ha, one_mul]
  · intro l _ hl'
    simp [hzb l hl', hwb l hl']
  · simp

/-- The hermitian form of two such crossed homomorphisms. -/
theorem hermitianForm_corner (hz : IsCrossed χ z) (hw : IsCrossed χ w)
    (hzb : ∀ l, l ≠ i → z (b l) = 0) (hwb : ∀ l, l ≠ i → w (b l) = 0) :
    hermitianForm a b χ z w =
      Complex.I * (z (a i) * conj (w (b i)) - z (b i) * conj (w (a i))) := by
  rw [hermitianForm, cupForm_corner hb ha hz hzb hwb, cupForm_corner hb ha hw hwb hzb]
  simp only [map_sub, map_mul, Complex.conj_conj]
  ring

end Corner

/-- The curve that joins the handles `i` and `k`: its value on a crossed homomorphism that vanishes
on the other curves `b l`, and the direction of the handle that it cuts off. -/
theorem exists_cornerCurve (hab : IsStandardGenerators a b) (hik : i ≠ k) :
    ∃ T : HandleCurve Γ g, T.IsPositive a b ∧ ∀ χ : Γ →* Circle, (∀ l, (χ (b l) : ℂ) ^ 2 = 1) →
      (χ (a i) : ℂ) ^ 2 = 1 → ∀ e, IsHandleDirection T.a T.b T.i χ e →
      ∃ μ ν : ℂ, μ * ν = (‖1 - (χ (a k) : ℂ) ^ 2‖ ^ 2 : ℝ) ∧ (∀ l, l ≠ i → e (b l) = 0) ∧
        e (a i) = ν ∧ e (b i) = -ν ∧ ∀ z, IsCrossed χ z → (∀ l, l ≠ i → z (b l) = 0) →
          z T.curve = μ * (z (a i) + z (b i)) := by
  obtain ⟨b₁, hab₁, hf, hi, hk, hl⟩ : ∃ b₁, IsStandardGenerators a b₁ ∧
      (∀ f : TwoCocycle Γ, foxSum a b₁ f.toFun = foxSum a b f.toFun) ∧ b₁ i = b i * a i ∧
      b₁ k = b k * a k ∧ ∀ l, l ≠ i → l ≠ k → b₁ l = b l :=
    ⟨_, isStandardGenerators_turns hab {i, k}, foxSum_turns {i, k}, by simp, by simp,
      fun l h1 h2 => by simp [h1, h2]⟩
  have hnorm : ∀ (χ : Γ →* Circle) γ, (1 - ((χ γ : ℂ) ^ 2)⁻¹) * (1 - (χ γ : ℂ) ^ 2) =
      (‖1 - (χ γ : ℂ) ^ 2‖ ^ 2 : ℝ) := fun χ γ => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub, map_one, map_pow,
      ← inv_pow, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  have hcomm : ∀ {χ : Γ →* Circle} {z : Γ → ℂ}, (∀ l, (χ (b l) : ℂ) ^ 2 = 1) →
      (χ (a i) : ℂ) ^ 2 = 1 → IsCrossed χ z → (∀ l, l ≠ i → z (b l) = 0) →
      ∀ l, z (a l * b₁ l * (a l)⁻¹ * (b₁ l)⁻¹) = 0 := fun {χ z} hb ha hz hzb l => by
    have e0 : a l * b₁ l * (a l)⁻¹ * (b₁ l)⁻¹ = a l * b l * (a l)⁻¹ * (b l)⁻¹ := by
      by_cases h1 : l = i
      · rw [h1, hi]; group
      by_cases h2 : l = k
      · rw [h2, hk]; group
      rw [hl l h1 h2]
    rw [e0, hz.apply_commutator, hb, sub_self, zero_mul, zero_sub, neg_eq_zero]
    by_cases h1 : l = i
    · rw [h1, ha, sub_self, zero_mul]
    · rw [hzb l h1, mul_zero]
  have h0 : ∀ (χ : Γ →* Circle) γ, (χ γ : ℂ) ^ 2 ≠ 0 := fun χ γ => by simp
  have hs : ∀ {m n}, m < n → ∀ {χ : Γ →* Circle} {z : Γ → ℂ}, IsCrossed χ z →
      (∀ l, z (a l * b₁ l * (a l)⁻¹ * (b₁ l)⁻¹) = 0) →
      -(χ (b₁ n) : ℂ) ^ 2 * z (handle (standardTuple (slideA a b₁ m n (joinWord a b₁ m n))
        (slideB b₁ m (joinWord a b₁ m n))) m) =
      (1 - (χ (b₁ n) : ℂ) ^ 2) * z (b₁ m) + ((χ (b₁ m) : ℂ) ^ 2 - 1) * z (b₁ n) :=
    fun {m n} hmn {χ z} hz h => crossed_slide (α := squareCharacter χ) hz hmn h
  rcases lt_or_gt_of_ne hik with hik | hik
  · refine ⟨⟨_, _, isStandardGenerators_slide hab₁ hik, i⟩,
      fun f => (foxSum_slide hik f).trans (hf f), fun χ hb ha e he => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := direction_slide (α := squareCharacter χ) he.1 hik
      (fun l => he.2 (l, 0)) fun l => he.2 (l, 1)
    simp only [hi, hk, he.1 _ _, squareCharacter_apply, map_mul, hb, ha, one_mul, inv_one, sub_self,
      zero_mul] at h1 h2 h3 h4
    refine ⟨_, _, hnorm χ (a k), fun l hl' => ?_, ?_, ?_, fun z hz hzb => ?_⟩
    · by_cases h6 : l = k
      · rw [h6]
        linear_combination h2 - h1
      · rw [← hl l hl' h6]
        exact (h5 l hl' h6).2
    · linear_combination h3
    · linear_combination h4 - h3
    · have h7 := hs hik hz (hcomm hb ha hz hzb)
      rw [HandleCurve.curve]
      generalize handle (standardTuple (slideA a b₁ i k _) _) i = c at h7 ⊢
      simp only [hi, hk, hz _ _, map_mul, Circle.coe_mul, mul_pow, hb, ha, one_mul, sub_self,
        zero_mul, add_zero] at h7
      refine mul_left_cancel₀ (neg_ne_zero.2 (h0 χ (a k))) (h7.trans ?_)
      field_simp [h0 χ (a k)]
      ring
  · refine ⟨⟨_, _, isStandardGenerators_slide hab₁ hik, k⟩,
      fun f => (foxSum_slide hik f).trans (hf f), fun χ hb ha e he => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := direction_slide (α := squareCharacter χ) he.1 hik
      (fun l => he.2 (l, 0)) fun l => he.2 (l, 1)
    simp only [hi, hk, he.1 _ _, squareCharacter_apply, map_mul, hb, ha, one_mul, sub_self,
      mul_zero, add_zero, mul_one] at h1 h2 h3 h4
    refine ⟨_, _, (mul_comm _ _).trans (hnorm χ (a k)), fun l hl' => ?_, ?_, ?_, fun z hz hzb => ?_⟩
    · by_cases h6 : l = k
      · rw [h6]
        linear_combination h4 - h3
      · rw [← hl l hl' h6]
        exact (h5 l h6 hl').2
    · linear_combination h1
    · linear_combination h2 - h1
    · have h7 := hs hik hz (hcomm hb ha hz hzb)
      rw [HandleCurve.curve]
      generalize handle (standardTuple (slideA a b₁ k i _) _) k = c at h7 ⊢
      simp only [hi, hk, hz _ _, map_mul, Circle.coe_mul, mul_pow, hb, ha, one_mul, sub_self,
        zero_mul, zero_add] at h7
      refine mul_left_cancel₀ (neg_ne_zero.2 one_ne_zero) (h7.trans ?_)
      ring

/-- The values of `z'` at `a i` and `b i` are those of `z` after a shear of their plane along the line
`z (a i) + z (b i) = 0`, and `z'` is `z` if the values of `z` lie on this line; `z` vanishes on the
other curves `b l`.  The other values of `z'` are left open. -/
def IsSheared (a b : Fin g → Γ) (i : Fin g) (s : ℝ) (z z' : Γ → ℂ) : Prop :=
  (∀ l, l ≠ i → z (b l) = 0) ∧ z' (a i) = z (a i) + s * (z (a i) + z (b i)) ∧
    z' (b i) = z (b i) - s * (z (a i) + z (b i)) ∧ (z (a i) + z (b i) = 0 → z' = z)

omit [Group Γ] in
/-- Shears compose. -/
theorem IsSheared.trans {s t : ℝ} {z z' z'' : Γ → ℂ} (h : IsSheared a b i s z z')
    (h' : IsSheared a b i t z' z'') : IsSheared a b i (s + t) z z'' := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨-, h1', h2', h3'⟩ := h'
  have h4 : z' (a i) + z' (b i) = z (a i) + z (b i) := by
    rw [h1, h2]
    ring
  rw [h4] at h1' h2' h3'
  refine ⟨h0, ?_, ?_, fun h5 => (h3' h5).trans (h3 h5)⟩
  · rw [h1', h1]
    push_cast
    ring
  · rw [h2', h2]
    push_cast
    ring

/-- **Twists at a corner.**  A twist along the curve that joins the handles `i` and `k` shears the
normal vectors that vanish on the other curves `b l`. -/
theorem exists_cornerTwist (hab : IsStandardGenerators a b) (hik : i ≠ k) :
    ∃ T : HandleCurve Γ g, T.IsPositive a b ∧ ∀ (r : ℝ) (X : Set _) (χ : Γ →* Circle),
      (∀ l, (χ (b l) : ℂ) ^ 2 = 1) → (χ (a i) : ℂ) ^ 2 = 1 →
      ∀ z' ∈ normalVectors (T.twist r '' X) χ, (∀ l, l ≠ i → z' (b l) = 0) →
      ∃ z ∈ normalVectors X χ, IsSheared a b i (r * ‖1 - (χ (a k) : ℂ) ^ 2‖ ^ 2) z z' := by
  obtain ⟨T, hT, h⟩ := exists_cornerCurve hab hik
  refine ⟨T, hT, fun r X χ hb ha z' hz' hzb => ?_⟩
  obtain ⟨e, he⟩ := exists_isHandleDirection T.isStandardGenerators T.i χ
  obtain ⟨μ, ν, hμν, h1, h2, h3, h4⟩ := h χ hb ha e he
  rw [HandleCurve.twist, normalVectors_image_handleTwist _ T.i r he] at hz'
  obtain ⟨z, hz, rfl⟩ := hz'
  have hzb' : ∀ l, l ≠ i → z (b l) = 0 := fun l hl => by simpa [h1 l hl] using hzb l hl
  have h5 := h4 z (isCrossed_of_mem_normalVectors hz) hzb'
  rw [HandleCurve.curve] at h5
  refine ⟨z, hz, hzb', ?_, ?_, fun h6 => ?_⟩
  · simp only [h5, h2, Complex.ofReal_mul]
    linear_combination r * (z (a i) + z (b i)) * hμν
  · simp only [h5, h3, Complex.ofReal_mul]
    linear_combination -(r * (z (a i) + z (b i)) * hμν)
  · simp [h5, h6]

/-- Twists along curves that join the handle `i` to the handles in `S`, with parameters of at least
`c`, keep a property that every single twist keeps for all but finitely many parameters. -/
theorem exists_twistProd_isSheared (hab : IsStandardGenerators a b)
    {P : Set (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) → Prop}
    (hP : ∀ X, P X → ∀ T : HandleCurve Γ g, T.IsPositive a b →
      ∀ᶠ r in Filter.cofinite, P (T.twist r '' X))
    {X : Set (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hX : P X) (c : ℝ) (S : Finset (Fin g))
    (hS : i ∉ S) :
    ∃ (m : ℕ) (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ), (∀ n, (T n).IsPositive a b) ∧
      P (twistProd T s '' X) ∧ ∀ χ : Γ →* Circle, (∀ l, (χ (b l) : ℂ) ^ 2 = 1) →
        (χ (a i) : ℂ) ^ 2 = 1 → ∃ s' : ℝ, c * ∑ k ∈ S, ‖1 - (χ (a k) : ℂ) ^ 2‖ ^ 2 ≤ s' ∧
          ∀ z' ∈ normalVectors (twistProd T s '' X) χ, (∀ l, l ≠ i → z' (b l) = 0) →
            ∃ z ∈ normalVectors X χ, IsSheared a b i s' z z' := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun n => n.elim0, by simpa [twistProd] using hX,
      fun χ hb ha => ⟨0, by simp, ?_⟩⟩
    intro z hz hzb
    exact ⟨z, by simpa [twistProd] using hz, hzb, by simp, by simp, fun _ => rfl⟩
  | insert k S hk ih =>
    rw [Finset.mem_insert, not_or] at hS
    obtain ⟨m, T, s, hT, hPX, h⟩ := ih hS.2
    obtain ⟨T₀, hT₀, h'⟩ := exists_cornerTwist hab hS.1
    obtain ⟨r, hr, hPr⟩ := ((Filter.frequently_cofinite_iff_infinite.2
      (Set.Ici_infinite c)).and_eventually (hP _ hPX T₀ hT₀)).exists
    have h1 : twistProd (Fin.cons T₀ T : Fin (m + 1) → HandleCurve Γ g) (Fin.cons r s) '' X =
        T₀.twist r '' (twistProd T s '' X) := by
      rw [image_twistProd_succ]
      rfl
    refine ⟨m + 1, Fin.cons T₀ T, Fin.cons r s, Fin.cases hT₀ hT, ?_, fun χ hb ha => ?_⟩
    · rwa [h1]
    · obtain ⟨s', hs, h''⟩ := h χ hb ha
      refine ⟨s' + r * ‖1 - (χ (a k) : ℂ) ^ 2‖ ^ 2, ?_, fun z'' hz'' hzb => ?_⟩
      · rw [Finset.sum_insert hk, mul_add, add_comm]
        exact add_le_add hs (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
      · rw [h1] at hz''
        obtain ⟨z', hz', hs'⟩ := h' r _ χ hb ha z'' hz'' hzb
        obtain ⟨z, hz, hs⟩ := h'' z' hz' hs'.1
        exact ⟨z, hz, hs.trans hs'⟩

/-- A large shear carries an isotropic set of vectors off the quadrant. -/
theorem exists_forall_isSheared {χ : Γ →* Circle} (hb : ∀ l, (χ (b l) : ℂ) ^ 2 = 1)
    (ha : (χ (a i) : ℂ) ^ 2 = 1) {L : Set (Γ → ℂ)} (hL : ∀ z ∈ L, IsCrossed χ z)
    (hiso : ∀ z ∈ L, ∀ w ∈ L, hermitianForm a b χ z w = 0)
    (hclean : ∀ z ∈ L, (∀ l, z (b l) = 0) → ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1)) :
    ∃ R : ℝ, ∀ s, R ≤ s → ∀ z ∈ L, ∀ z', IsSheared a b i s z z' →
      0 ≤ (z' (a i) * conj (z' (b i))).re → ∃ c, ∀ γ, z' γ = c * ((χ γ : ℂ) ^ 2 - 1) := by
  have hzero : ∀ z ∈ L, (∀ l, l ≠ i → z (b l) = 0) → z (b i) = 0 →
      ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1) := fun z hz hzb h0 => hclean z hz fun l => by
    by_cases hl : l = i
    · rw [hl, h0]
    · exact hzb l hl
  by_cases h : ∃ w ∈ L, (∀ l, l ≠ i → w (b l) = 0) ∧ w (a i) + w (b i) ≠ 0
  · obtain ⟨w, hw, hwb, hw0⟩ := h
    have h1 : ∀ z ∈ L, (∀ l, l ≠ i → z (b l) = 0) →
        z (a i) * conj (w (b i)) = z (b i) * conj (w (a i)) := fun z hz hzb => by
      have h2 := hiso z hz w hw
      rw [hermitianForm_corner hb ha (hL z hz) (hL w hw) hzb hwb] at h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero)
    obtain ⟨p, hp⟩ := Complex.conj_eq_iff_real.1 (show conj (w (a i) / (w (a i) + w (b i))) =
        w (a i) / (w (a i) + w (b i)) by
      rw [map_div₀, div_eq_div_iff ((map_ne_zero _).2 hw0) hw0, map_add]
      linear_combination -h1 w hw hwb)
    rw [div_eq_iff hw0] at hp
    have hp' : conj (w (a i)) = p * conj (w (a i) + w (b i)) := by
      conv_lhs => rw [hp, map_mul, Complex.conj_ofReal]
    refine ⟨|p| + 2, fun s hs z hz z' hz' h2 => ?_⟩
    have h3 : z (a i) = p * (z (a i) + z (b i)) := by
      refine mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hw0) ?_
      rw [map_add] at hp' ⊢
      linear_combination h1 z hz hz'.1 + (z (a i) + z (b i)) * hp'
    have h4 : z' (a i) * conj (z' (b i)) =
        ((p + s) * (1 - p - s) * Complex.normSq (z (a i) + z (b i)) : ℝ) := by
      have e1 : z' (a i) = (p + s : ℝ) * (z (a i) + z (b i)) := by
        rw [hz'.2.1, Complex.ofReal_add]
        linear_combination h3
      have e2 : z' (b i) = (1 - p - s : ℝ) * (z (a i) + z (b i)) := by
        rw [hz'.2.2.1, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination -h3
      rw [e1, e2, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul,
        ← Complex.mul_conj]
      ring
    have h5 : z (a i) + z (b i) = 0 := by
      rw [h4, Complex.ofReal_re] at h2
      have h6 := neg_abs_le p
      have h7 := le_abs_self p
      have h8 : (p + s) * (1 - p - s) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      exact Complex.normSq_eq_zero.1 (le_antisymm (by
        by_contra h9
        exact (mul_neg_of_neg_of_pos h8 (not_le.1 h9)).not_ge h2) (Complex.normSq_nonneg _))
    rw [hz'.2.2.2 h5]
    exact hzero z hz hz'.1 (by linear_combination (1 - p) * h5 - h3)
  · push Not at h
    refine ⟨0, fun s _ z hz z' hz' h1 => ?_⟩
    have h2 := h z hz hz'.1
    rw [hz'.2.2.2 h2] at h1 ⊢
    refine hzero z hz hz'.1 ?_
    rw [eq_neg_of_add_eq_zero_left h2, neg_mul, Complex.mul_conj, Complex.neg_re,
      Complex.ofReal_re] at h1
    exact Complex.normSq_eq_zero.1 (le_antisymm (by linarith) (Complex.normSq_nonneg _))

/-- **The corner of the sweep.** Let `X` be a set of representations whose normal vectors are
isotropic at finitely many characters `χ` with `χ² = 1` on `a i` and on all curves `b l`, but not on
all of the group. If `X` meets the representations with value `1` on the curves `b l` cleanly, then
twists move it so that all its normal vectors that vanish on the curves `b l` with `l ≠ i` have
values at `a i` and `b i` outside the closed quadrant `0 ≤ z (a i) / z (b i)`, up to the directions
of conjugation. The twists keep a property that every twist keeps for all but finitely many times.
-/
theorem exists_twistProd_quadrant (hab : IsStandardGenerators a b)
    {P : Set (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) → Prop}
    (hP : ∀ X, P X → ∀ T : HandleCurve Γ g, T.IsPositive a b →
      ∀ᶠ r in Filter.cofinite, P (T.twist r '' X))
    {X : Set (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hX : P X) {A : Set (Γ →* Circle)}
    (hA : A.Finite) (hb : ∀ χ ∈ A, ∀ l, (χ (b l) : ℂ) ^ 2 = 1) (ha : ∀ χ ∈ A, (χ (a i) : ℂ) ^ 2 = 1)
    (hχ : ∀ χ ∈ A, ∃ k, (χ (a k) : ℂ) ^ 2 ≠ 1)
    (hiso : ∀ χ ∈ A, ∀ z ∈ normalVectors X χ, ∀ w ∈ normalVectors X χ, hermitianForm a b χ z w = 0)
    (hclean : ∀ χ ∈ A, ∀ z ∈ normalVectors X χ, (∀ l, z (b l) = 0) →
      ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1)) :
    ∃ (m : ℕ) (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ), (∀ n, (T n).IsPositive a b) ∧
      P (twistProd T s '' X) ∧ ∀ χ ∈ A, ∀ z ∈ normalVectors (twistProd T s '' X) χ,
        (∀ l, l ≠ i → z (b l) = 0) → 0 ≤ (z (a i) * conj (z (b i))).re →
          ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1) := by
  choose! R hR using fun χ hχ => exists_forall_isSheared (hb χ hχ) (ha χ hχ)
    (fun z => isCrossed_of_mem_normalVectors) (hiso χ hχ) (hclean χ hχ)
  let T : (Γ →* Circle) → ℝ := fun χ => ∑ k ∈ Finset.univ.erase i, ‖1 - (χ (a k) : ℂ) ^ 2‖ ^ 2
  obtain ⟨c, hc⟩ := (hA.image fun χ => R χ / T χ).bddAbove
  obtain ⟨m, T', s, hT', hPX, h⟩ := exists_twistProd_isSheared (i := i) hab hP hX c
    (Finset.univ.erase i) (Finset.notMem_erase i _)
  refine ⟨m, T', s, hT', hPX, fun χ hχA z' hz' hzb h1 => ?_⟩
  obtain ⟨s', hs, h2⟩ := h χ (hb χ hχA) (ha χ hχA)
  obtain ⟨z, hz, h3⟩ := h2 z' hz' hzb
  refine hR χ hχA s' ?_ z hz z' h3 h1
  have hT : 0 < T χ := by
    obtain ⟨k, hk⟩ := hχ χ hχA
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨k, Finset.mem_erase.2 ⟨?_, Finset.mem_univ k⟩, ?_⟩
    · rintro rfl
      exact hk (ha χ hχA)
    · have := norm_pos_iff.2 (sub_ne_zero.2 hk.symm)
      positivity
  exact ((div_le_iff₀ hT).1 (hc ⟨χ, hχA, rfl⟩)).trans hs

end ComparisonTheorems.Walker
