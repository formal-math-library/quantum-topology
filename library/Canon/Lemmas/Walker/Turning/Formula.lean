/-
The correction term in terms of the arguments of the two families of Lagrangian subspaces.
-/
import Canon.Lemmas.Walker.Frames.Inverse
import Canon.Lemmas.Walker.Turning.HalfLattice
import Canon.Lemmas.Walker.Turning.Square

/-!
# A formula for the correction term

The correction term of a character is the relative Chern number of a square of characters, up to the
intersection number of two logarithms.  Two opposite sides of the square consist of characters that
extend to the same handlebody: one side leads from the trivial character to `χ`, the other one from
`χ⁻¹` to the trivial character, up to an integral change of the logarithm.  So the correction term
is a contribution of the first handlebody minus one of the second, up to the angles between the
Lagrangian subspaces of the two at the corners.

## Main definition

* `ComparisonTheorems.Walker.logarithmForm`

## Main result

* `ComparisonTheorems.Walker.IsCorrectionTerm.two_mul_eq`
-/

open Complex Set Matrix unitInterval
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F}

/-- The quadratic form `∑ᵢ 4 v(aᵢ) (v(aᵢ) + v(bᵢ))` of a logarithm `v`. -/
def logarithmForm (a b : Fin g → F) (v : Additive F →+ ℝ) : ℝ :=
  ∑ i, 4 * v (.ofMul (a i)) * (v (.ofMul (a i)) + v (.ofMul (b i)))

/-- The difference of the values of the quadratic form at two logarithms. -/
lemma logarithmForm_sub_logarithmForm (v w : Additive F →+ ℝ) :
    2 * logarithmForm a b v - 2 * logarithmForm a b w - 8 * intersectionForm a b v w =
      ∑ i, 8 * v (.ofMul (a i)) * ((v - w) (.ofMul (a i)) + (v - w) (.ofMul (b i))) +
      ∑ i, 8 * w (.ofMul (a i)) * ((v - w) (.ofMul (a i)) + (v - w) (.ofMul (b i))) := by
  simp only [logarithmForm, intersectionForm, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, AddMonoidHom.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quadratic form of a sum of two logarithms. -/
lemma logarithmForm_add (v w : Additive F →+ ℝ) :
    logarithmForm a b (v + w) = logarithmForm a b v + logarithmForm a b w +
      ∑ i, 8 * v (.ofMul (a i)) * (w (.ofMul (a i)) + w (.ofMul (b i))) -
      4 * intersectionForm a b v w := by
  simp only [logarithmForm, intersectionForm, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, AddMonoidHom.add_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quadratic form is even. -/
lemma logarithmForm_neg (v : Additive F →+ ℝ) : logarithmForm a b (-v) = logarithmForm a b v :=
  Finset.sum_congr rfl fun i _ => by simp only [AddMonoidHom.neg_apply]; ring

/-- The character with the logarithm `v + w`. -/
lemma character_add (v w : Additive F →+ ℝ) : character (v + w) = character v * character w := by
  ext γ
  simp [character, mul_add, Circle.exp_add]

/-- The difference of two logarithms of a character is a logarithm of the trivial character. -/
lemma character_sub_eq_one {v w : Additive F →+ ℝ} (h : character v = character w) :
    character (v - w) = 1 := by
  rw [sub_eq_add_neg, character_add, character_neg_log, h, mul_inv_cancel]

/-- The values of the logarithm of a character with the values `1` and `-1` are half integers. -/
lemma exists_eq_half {ν : Additive F →+ ℝ} (h : character ν ^ 2 = 1) (c : Fin g → F) :
    ∃ m : Fin g → ℤ, ∀ i, ν (.ofMul (c i)) = m i / 2 := by
  have h1 (i : Fin g) : Circle.exp (2 * (2 * π * ν (.ofMul (c i)))) = 1 :=
    (two_mul (2 * π * ν (.ofMul (c i))) ▸ Circle.exp_add _ _).trans
      ((pow_two _).symm.trans (DFunLike.congr_fun h (c i)))
  choose m hm using fun i => Circle.exp_eq_one.1 (h1 i)
  exact ⟨m, fun i => mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm i / 2)⟩

/-- The difference of logarithms of characters with the same square. -/
lemma character_sub_sq_eq_one {v w : Additive F →+ ℝ} (h : character v ^ 2 = character w ^ 2) :
    character (v - w) ^ 2 = 1 := by
  rw [sub_eq_add_neg, character_add, character_neg_log, mul_pow, inv_pow, h, mul_inv_cancel]

/-- The normal vectors depend on the square of the character alone: a space of functions that has a
matrix at one logarithm has one at all others that give the same square. -/
lemma HasMatrix.of_sq_eq {v w : Additive F →+ ℝ} (h : character v ^ 2 = character w ^ 2)
    {V : Matrix (Fin g) (Fin g) ℂ} {L : Set (F → ℂ)} (hV : HasMatrix a b v V L) :
    ∃ W, HasMatrix a b w W L := by
  obtain ⟨m, hm⟩ := exists_eq_half (character_sub_sq_eq_one h.symm) a
  obtain ⟨k, hk⟩ := exists_eq_half (character_sub_sq_eq_one h.symm) b
  exact ⟨_, add_sub_cancel v w ▸ hV.add_half hm hk⟩

/-- The angle between two spaces depends on the square of the character alone. -/
lemma meetingAngle_eq_of_sq_eq {v w : Additive F →+ ℝ} (h : character v ^ 2 = character w ^ 2)
    {L L' : Set (F → ℂ)} (hL : ∃ V, HasMatrix a b v V L) (hL' : ∃ V, HasMatrix a b v V L') :
    meetingAngle a b v L L' = meetingAngle a b w L L' := by
  obtain ⟨m, hm⟩ := exists_eq_half (character_sub_sq_eq_one h.symm) a
  obtain ⟨k, hk⟩ := exists_eq_half (character_sub_sq_eq_one h.symm) b
  rw [← meetingAngle_add_half hL hL' hm hk, add_sub_cancel]

variable {S : Type*} [TopologicalSpace S]

/-- An argument along a map of the parameters. -/
lemma IsArgument.comp {v : S → Additive F →+ ℝ} {L : S → Set (F → ℂ)} {θ : S → ℝ}
    (h : IsArgument a b v L θ) {S' : Type*} [TopologicalSpace S'] {f : S' → S}
    (hf : Continuous f) {v' : S' → Additive F →+ ℝ} (hv : ∀ p, v (f p) = v' p)
    {L' : S' → Set (F → ℂ)} (hL : ∀ p, L (f p) = L' p) : IsArgument a b v' L' (θ ∘ f) :=
  ⟨h.1.comp hf, fun p => by rw [← hv, ← hL]; exact h.2 (f p)⟩

/-- Two arguments of a family over a connected space differ by a constant. -/
lemma IsArgument.sub_eq_sub [PreconnectedSpace S] {v : S → Additive F →+ ℝ} {L : S → Set (F → ℂ)}
    {θ η : S → ℝ} (h : IsArgument a b v L θ) (h' : IsArgument a b v L η) (p q : S) :
    θ p - η p = θ q - η q := by
  have h1 (p : S) : Circle.exp (2 * π * θ p) = Circle.exp (2 * π * η p) * 1 := by
    obtain ⟨V, hV, h2⟩ := h.2 p
    refine Circle.ext ?_
    rw [mul_one, Circle.coe_exp, Circle.coe_exp]
    push_cast
    rw [← h2, h'.det_eq hV]
  have h2 := sub_eq_sub_of_exp (h.1.const_mul (2 * π)) (h'.1.const_mul (2 * π)) 1 h1 p q
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination h2)

/-- The logarithm of a character with the values `1` and `-1` is added to the logarithms. -/
lemma IsArgument.add_of_sq_eq_one {v : S → Additive F →+ ℝ} {ν : Additive F →+ ℝ}
    {L : S → Set (F → ℂ)} {θ : S → ℝ} (h : IsArgument a b v L θ) (hν : character ν ^ 2 = 1)
    (hv : ∀ i, Continuous fun p => v p (.ofMul (a i))) :
    IsArgument a b (fun p => v p + ν) L
      (fun p => θ p - ∑ i, 8 * v p (.ofMul (a i)) * (ν (.ofMul (a i)) + ν (.ofMul (b i)))) := by
  obtain ⟨m, hm⟩ := exists_eq_half hν a
  obtain ⟨k, hk⟩ := exists_eq_half hν b
  convert h.add_half hm hk hv using 4 with p i
  rw [hm, hk]
  ring

/-- A logarithm of the trivial character is added to the logarithms. -/
lemma IsArgument.add {v : S → Additive F →+ ℝ} {ν : Additive F →+ ℝ} {L : S → Set (F → ℂ)}
    {θ : S → ℝ} (h : IsArgument a b v L θ) (hν : character ν = 1)
    (hv : ∀ i, Continuous fun p => v p (.ofMul (a i))) :
    IsArgument a b (fun p => v p + ν) L
      (fun p => θ p - ∑ i, 8 * v p (.ofMul (a i)) * (ν (.ofMul (a i)) + ν (.ofMul (b i)))) :=
  h.add_of_sq_eq_one (by rw [hν, one_pow]) hv

section Line

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {l : E →ₗ[ℝ] (Additive F →+ ℝ)}
  (hl : ∀ x y, intersectionForm a b (l x) (l y) = 0)
  {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {T : E → ℝ}
  (hT : IsArgument a b l (fun x => normalVectors Q (character (l x))) T)
include hl hT

/-- The contribution of one handlebody, the argument and the quadratic form of a logarithm, changes
by a constant when a vector is added to the logarithm that does not change the normal vectors. -/
theorem IsArgument.add_sub_eq {x : E} (hx : character (l x) ^ 2 = 1)
    (hQ : ∀ y, normalVectors Q (character (l (y + x))) = normalVectors Q (character (l y)))
    (y z : E) : T (y + x) + logarithmForm a b (l (y + x)) - (T y + logarithmForm a b (l y)) =
      T (z + x) + logarithmForm a b (l (z + x)) - (T z + logarithmForm a b (l z)) := by
  have hf : Continuous fun s : I => z + (s : ℝ) • (y - z) := by fun_prop
  have h1 := (hT.comp hf (fun _ => rfl) fun _ => rfl).add_of_sq_eq_one hx fun i => by
    simp only [map_add, map_smul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply]
    fun_prop
  have h2 := (hT.comp (hf.add_const x) (fun s => map_add l _ _) fun s => hQ _).sub_eq_sub h1 1 0
  simp only [Function.comp_apply, Icc.coe_one, Icc.coe_zero, one_smul, zero_smul, add_zero,
    add_sub_cancel] at h2
  rw [map_add, map_add, logarithmForm_add, logarithmForm_add, hl, hl]
  linear_combination h2

/-- The contribution of one handlebody to the correction term depends on the character alone. -/
theorem IsArgument.add_neg_eq {x y : E} (h : character (l x) = character (l y)) :
    T x + T (-x) + 2 * logarithmForm a b (l x) = T y + T (-y) + 2 * logarithmForm a b (l y) := by
  have hν : character (l (x - y)) = 1 := map_sub l x y ▸ character_sub_eq_one h
  have h1 := hT.add_sub_eq hl (x := x - y) (by rw [hν, one_pow])
    (fun z => by rw [map_add, character_add, hν, mul_one]) y (-x)
  rw [add_sub_cancel, neg_add_eq_sub, sub_sub_cancel_left, map_neg, map_neg, logarithmForm_neg,
    logarithmForm_neg] at h1
  linear_combination h1

end Line

/-- **The correction term in three parts.**  The logarithms of the characters that extend to the
first handlebody form the vector space `E₁`, and `T₁` is an argument of the Lagrangian subspaces of
`Q₁` for all logarithms and times; `E₂` and `T₂` are the same for `Q₂`.  Twice the correction term
is the contribution of `Q₁` minus that of `Q₂` minus that of the angles between the two subspaces at
`χ`, at `χ⁻¹` and at the trivial character. -/
theorem IsCorrectionTerm.two_mul_eq {c : FreeGroupBasis (Fin (2 * g)) F} {a b : Fin g → F}
    (ha : a = Casson.IsCassonOrientation.evenTerms c)
    (hb : b = Casson.IsCassonOrientation.oddTerms c)
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {χ : F →* Circle} {r : ℝ}
    (h : IsCorrectionTerm c Q₁ Q₂ χ r) {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]
    {l₁ : E₁ →ₗ[ℝ] (Additive F →+ ℝ)} {l₂ : E₂ →ₗ[ℝ] (Additive F →+ ℝ)}
    (hl₁ : ∀ v, (∀ s : ℝ, abelianRep (character (s • v)) ∈ Q₁ 0) → v ∈ LinearMap.range l₁)
    (hl₂ : ∀ v, (∀ s : ℝ, abelianRep (character (s • v)) ∈ Q₂) → v ∈ LinearMap.range l₂)
    (h₁ : ∀ x y, intersectionForm a b (l₁ x) (l₁ y) = 0)
    (h₂ : ∀ x y, intersectionForm a b (l₂ x) (l₂ y) = 0)
    {T₁ : I × E₁ → ℝ} {T₂ : E₂ → ℝ}
    (hT₁ : IsArgument a b (fun p : I × E₁ => l₁ p.2)
      (fun p => normalVectors (Q₁ p.1) (character (l₁ p.2))) T₁)
    (hT₂ : IsArgument a b l₂ (fun x => normalVectors Q₂ (character (l₂ x))) T₂)
    {x₁ : E₁} {x₂ : E₂} (hx₁ : character (l₁ x₁) = χ) (hx₂ : character (l₂ x₂) = χ) :
    2 * r = T₁ (1, x₁) + T₁ (1, -x₁) - 2 * T₁ (0, 0) + 2 * logarithmForm a b (l₁ x₁)
      - (T₂ x₂ + T₂ (-x₂) - 2 * T₂ 0 + 2 * logarithmForm a b (l₂ x₂))
      - (meetingAngle a b (l₁ x₁) (normalVectors (Q₁ 1) χ) (normalVectors Q₂ χ)
        + meetingAngle a b (-l₁ x₁) (normalVectors (Q₁ 1) χ⁻¹) (normalVectors Q₂ χ⁻¹)
        - 2 * meetingAngle a b 0 (normalVectors (Q₁ 0) 1) (normalVectors Q₂ 1)) := by
  obtain ⟨v₁, v₂, N, hv₁, hy₁, hv₂, hy₂, hN, rfl⟩ := h
  rw [← ha, ← hb] at hN ⊢
  obtain ⟨y₁, rfl⟩ := hl₁ v₁ hv₁
  obtain ⟨y₂, rfl⟩ := hl₂ v₂ hv₂
  have hν : character (l₁ y₁ - l₂ y₂) = 1 := character_sub_eq_one (hy₁.trans hy₂.symm)
  have h0 : character (0 : Additive F →+ ℝ) = 1 := sub_self (l₁ y₁) ▸ character_sub_eq_one rfl
  have h3 (v : Additive F →+ ℝ) : character (v + (l₁ y₁ - l₂ y₂)) = character v := by
    rw [character_add, hν, mul_one]
  -- the four sides of the square
  have hθ₀ : IsArgument a b (fun s : I => (s : ℝ) • l₁ y₁)
      (fun s => normalVectors (Q₁ s) (character ((s : ℝ) • l₁ y₁))) _ :=
    hT₁.comp (f := fun s : I => (s, (s : ℝ) • y₁)) (by fun_prop) (fun s => map_smul l₁ _ _)
      fun s => by rw [map_smul]
  have hη₀ : IsArgument a b (fun t : I => -((t : ℝ) • l₂ y₂))
      (fun t => normalVectors Q₂ (character (-((t : ℝ) • l₂ y₂)))) _ :=
    hT₂.comp (f := fun s : I => -((s : ℝ) • y₂)) (by fun_prop)
      (fun s => by rw [map_neg, map_smul]) fun s => by rw [map_neg, map_smul]
  have h4 (s : ℝ) : (s - 1) • l₁ y₁ + (l₁ y₁ - l₂ y₂) = s • l₁ y₁ - l₂ y₂ := by module
  have h5 (t : ℝ) : (1 - t) • l₂ y₂ + (l₁ y₁ - l₂ y₂) = l₁ y₁ - t • l₂ y₂ := by module
  have hθ₁ : IsArgument a b (fun s : I => (s : ℝ) • l₁ y₁ - l₂ y₂)
      (fun s => normalVectors (Q₁ (1 - s)) (character ((s : ℝ) • l₁ y₁ - l₂ y₂))) _ :=
    ((hT₁.comp (f := fun s : I => (σ s, ((s : ℝ) - 1) • y₁)) (by fun_prop) (fun _ => rfl)
      fun _ => rfl).add hν fun i => by
        simp only [map_smul, AddMonoidHom.smul_apply]
        fun_prop).comp continuous_id (fun s => by rw [id, map_smul, h4]) fun s => by
          rw [id, coe_symm_eq, ← h4, h3, map_smul]
  have hη₁ : IsArgument a b (fun t : I => l₁ y₁ - (t : ℝ) • l₂ y₂)
      (fun t => normalVectors Q₂ (character (l₁ y₁ - (t : ℝ) • l₂ y₂))) _ :=
    ((hT₂.comp (f := fun s : I => (1 - (s : ℝ)) • y₂) (by fun_prop) (fun _ => rfl)
      fun _ => rfl).add hν fun i => by
        simp only [map_smul, AddMonoidHom.smul_apply]
        fun_prop).comp continuous_id (fun s => by rw [id, map_smul, h5]) fun s => by
          rw [id, ← h5, h3, map_smul]
  have hN := hN.eq_add hθ₀ hθ₁ hη₀ hη₁
  simp only [Function.comp_apply, id, symm_one, symm_zero, Icc.coe_one, Icc.coe_zero, one_smul,
    zero_smul, sub_self, zero_sub, neg_smul, map_neg, neg_zero, map_zero, sub_zero,
    AddMonoidHom.neg_apply, AddMonoidHom.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    mul_neg, neg_mul, Finset.sum_neg_distrib] at hN
  -- the four corners
  have k₁ (s : I) (x : E₁) {v : Additive F →+ ℝ} (hv : character (l₁ x) = character v) :
      ∃ V, HasMatrix a b v V (normalVectors (Q₁ s) (character v)) := by
    obtain ⟨V, hV, -⟩ := hT₁.2 (s, x)
    exact hv ▸ hV.of_sq_eq (by rw [hv])
  have k₂ (x : E₂) {v : Additive F →+ ℝ} (hv : character (l₂ x) = character v) :
      ∃ V, HasMatrix a b v V (normalVectors Q₂ (character v)) := by
    obtain ⟨V, hV, -⟩ := hT₂.2 x
    exact hv ▸ hV.of_sq_eq (by rw [hv])
  have c₁ := meetingAngle_eq_of_sq_eq (w := l₁ x₁) (by rw [hy₁, hx₁]) (k₁ 1 y₁ rfl)
    (k₂ y₂ (hy₂.trans hy₁.symm))
  have c₂ := meetingAngle_eq_of_sq_eq (v := -l₂ y₂) (w := -l₁ x₁)
    (by rw [character_neg_log, character_neg_log, hy₂, hx₁])
    (k₁ 1 (-y₁) (by rw [map_neg, character_neg_log, character_neg_log, hy₁, hy₂]))
    (k₂ (-y₂) (by rw [map_neg]))
  have c₃ := meetingAngle_eq_of_sq_eq (v := l₁ y₁ - l₂ y₂) (w := 0) (by rw [hν, h0])
    (k₁ 0 0 (by rw [map_zero, h0, hν])) (k₂ 0 (by rw [map_zero, h0, hν]))
  rw [Icc.coe_one] at c₁ c₂
  rw [Icc.coe_zero] at c₃
  rw [c₁, c₂, c₃, hy₁, character_neg_log, hy₂, hν, h0] at hN
  -- the change of the logarithms
  have e₁ := IsArgument.add_neg_eq (Q := Q₁ 1) h₁ (hT₁.comp (f := fun x : E₁ => ((1 : I), x))
    (by fun_prop) (fun _ => rfl) fun _ => by rw [Icc.coe_one]) (hx₁.trans hy₁.symm)
  have e₂ := hT₂.add_neg_eq h₂ (hx₂.trans hy₂.symm)
  simp only [Function.comp_apply] at e₁
  linear_combination hN - logarithmForm_sub_logarithmForm (a := a) (b := b) (l₁ y₁) (l₂ y₂) -
    e₁ + e₂

end ComparisonTheorems.Walker
