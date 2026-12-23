import Canon.Lemmas.Published5.SchwartzAction.Flip

/-!
# Quantum dilogarithms of generators and Laurent polynomials

## Main results

* `Published5.SchwartzAction.carries_dilogarithm`: the quantum dilogarithm of a generator carries
  Laurent polynomials to each other that a quantum mutation relates.
* `Published5.SchwartzAction.carries_ratio`: the ratio of the quantum dilogarithms of two commuting
  generators.
-/

open Complex FurtherTheory FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open Skein.QuantumTorus.FractionField
open scoped Real

noncomputable section

namespace Published5.SchwartzAction

variable {R : Type*} [CommRing R] {t : Rˣ} {ι : Type*} [Fintype ι]
  {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {W : (ι → ℝ) → H →L[ℂ] H} {σ : ι → ι → ℤ} {b b₁ b₂ : ι → ℤ}
  {k k₁ k₂ : ι → ℝ} {ħ : ℝ} {D : ℕ}

/-- An operator carries Laurent polynomials to each other if it does so for the parts of each
weight. -/
theorem Carries.of_weightPart {Γ : Type*} [DecidableEq Γ] (w : (ι → ℤ) → Γ) {Z : ℝ → H →L[ℂ] H}
    {A B : Skein.QuantumTorus R t ω}
    (h : ∀ m, Carries ħ W W Z (weightPart t ω w (w m) A) (weightPart t ω w (w m) B)) :
    Carries ħ W W Z A B := by
  classical
  set T := insert (w 0) ((((basis t ω).repr A).support ∪ ((basis t ω).repr B).support).image w)
  rw [← sum_weightPart (w := w) (A := A) (S := T) fun m hm => Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hm)),
    ← sum_weightPart (w := w) (A := B) (S := T) fun m hm => Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hm))]
  refine .sum (Finset.insert_nonempty _ _) fun γ hγ => ?_
  obtain rfl | hγ := Finset.mem_insert.1 hγ
  · exact h 0
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hγ
    exact h m

variable [IsDomain R]

/-- **The quantum dilogarithm of a generator.** It carries Laurent polynomials to each other if
monomial by monomial they differ by the ratios of quantum dilogarithms of the weights. -/
theorem carries_dilogarithm (hσ : ∀ e f, σ e f = -σ f e)
    (hω : ∀ a b, ω a b = ∑ e, ∑ f, σ e f * (a e * b f)) (hħ : 0 < ħ)
    (hW : ∀ u v, W u * W v = cexp ((-(π * ħ * ∑ e, ∑ f, u e * v f * σ e f) : ℝ) * I) • W (u + v))
    (hk : ∀ i, k i = b i) (hU : ∀ s : ℝ, UnitaryGroup fun τ : ℝ => W (s • τ • k)) (hD : 0 < D)
    (hb : b ≠ 0) (hb0 : ω b b = 0) {w : (ι → ℤ) → ℤ} (hw : ∀ m, ω m b = D * w m)
    {A : Skein.QuantumTorus R t ω} {κ : Type*} {S : Finset κ} {c : κ → R} {y : κ → ι → ℤ}
    (h : toFractionField t ω A = ∑ i ∈ S, c i •
      ((dilogRatio (t ^ D) (toFractionField t ω (e t ω b)) (w (y i)))⁻¹ *
        toFractionField t ω (e t ω (y i)))) :
    Carries ħ W W (fun s => (hU s).calculus (fockGoncharovPhiLine (D * (s ^ 2 * ħ)))) A
      (∑ i ∈ S, c i • e t ω (y i)) := by
  have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hw' : ∀ m, w (b + m) = w m := fun m => mul_left_cancel₀ hD' (by
    rw [← hw, ← hw, map_add, AddMonoidHom.add_apply, hb0, zero_add])
  refine .of_weightPart w fun m => IsDilogPair.carries (b := b) ?_ hσ hω hħ hW hk hU hD
  have h1 : ∀ {C : Skein.QuantumTorus R t ω},
      ∀ l ∈ ((basis t ω).repr (weightPart t ω w (w m) C)).support, ω l b = D * w m :=
    fun l hl => by rw [hw, eq_of_mem_support_weightPart hl]
  refine isDilogPair_of_eq hb h1 h1 ?_
  rw [toFractionField_weightPart (A := A) (q := t ^ D) 0 id hb hb rfl hw' hw' (S := S) (c := c)
    (y := y) (by simpa only [Pi.zero_apply, id, dilogRatio_zero, one_mul] using h), Pi.zero_apply,
    id, dilogRatio_zero, one_mul,
    mul_inv_cancel_left₀ (dilogRatio_ne_zero (scaled_dilogFactor_toFractionField_e_ne_zero _ hb) _)]

/-- **The ratio of the quantum dilogarithms of two commuting generators.** It carries Laurent
polynomials to each other if monomial by monomial they differ by the ratios of quantum dilogarithms
of the weights. -/
theorem carries_ratio (hσ : ∀ e f, σ e f = -σ f e)
    (hω : ∀ a b, ω a b = ∑ e, ∑ f, σ e f * (a e * b f)) (hħ : 0 < ħ)
    (hW : ∀ u v, W u * W v = cexp ((-(π * ħ * ∑ e, ∑ f, u e * v f * σ e f) : ℝ) * I) • W (u + v))
    (hk₁ : ∀ i, k₁ i = b₁ i) (hk₂ : ∀ i, k₂ i = b₂ i)
    (hU₁ : ∀ s : ℝ, UnitaryGroup fun τ : ℝ => W (s • τ • k₁))
    (hU₂ : ∀ s : ℝ, UnitaryGroup fun τ : ℝ => W (s • τ • k₂)) (hD : 0 < D) (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0) (h₁₂ : ω b₁ b₂ = 0) {w : (ι → ℤ) → ℤ × ℤ} (hw₁ : ∀ m, ω m b₁ = D * (w m).1)
    (hw₂ : ∀ m, ω m b₂ = D * (w m).2) {A : Skein.QuantumTorus R t ω} {κ : Type*} {S : Finset κ}
    {c : κ → R} {y : κ → ι → ℤ}
    (h : toFractionField t ω A = ∑ i ∈ S, c i •
      (dilogRatio (t ^ D) (toFractionField t ω (e t ω b₁)) (w (y i)).1 *
        ((dilogRatio (t ^ D) (toFractionField t ω (e t ω b₂)) (w (y i)).2)⁻¹ *
          toFractionField t ω (e t ω (y i))))) :
    Carries ħ W W (fun s => (hU₂ s).calculus (fockGoncharovPhiLine (D * (s ^ 2 * ħ))) *
      (hU₁ s).calculus (star (fockGoncharovPhiLine (D * (s ^ 2 * ħ))))) A
        (∑ i ∈ S, c i • e t ω (y i)) := by
  have hω' : ∀ a b, ω b a = -ω a b := fun a b => by
    rw [hω, hω, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hσ]
    ring
  have h₂₁ : ω b₂ b₁ = 0 := by rw [hω', h₁₂, neg_zero]
  have hself : ∀ a, ω a a = 0 := fun a => by linarith [hω' a a]
  have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hwb : ∀ b, ω b b₁ = 0 → ω b b₂ = 0 → ∀ m, w (b + m) = w m := fun b h1 h2 m =>
    Prod.ext (mul_left_cancel₀ hD' (by rw [← hw₁, ← hw₁, map_add, AddMonoidHom.add_apply, h1,
      zero_add])) (mul_left_cancel₀ hD' (by rw [← hw₂, ← hw₂, map_add, AddMonoidHom.add_apply, h2,
      zero_add]))
  have hw₁' := hwb b₁ (hself _) h₁₂
  have hw₂' := hwb b₂ h₂₁ (hself _)
  -- the two groups commute
  have hcomm : ∀ s : ℝ, Commute ((hU₂ s).calculus (fockGoncharovPhiLine (D * (s ^ 2 * ħ))))
      ((hU₁ s).calculus (star (fockGoncharovPhiLine (D * (s ^ 2 * ħ))))) := fun s => by
    refine (hU₂ s).commute_calculus_calculus (hU₁ s) (fun τ τ' => ?_) _ _
    have h0 : ∀ (b b' : ι → ℤ) (k k' : ι → ℝ), ω b b' = 0 → (∀ i, k i = b i) → (∀ i, k' i = b' i) →
        ∀ τ τ' : ℝ, ∑ e, ∑ f, (s • τ • k) e * (s • τ' • k') f * σ e f = 0 :=
      fun b b' k k' h hk hk' τ τ' => by
      have h1 : ((ω b b' : ℤ) : ℝ) = ∑ e, ∑ f, k e * k' f * σ e f := by
        rw [hω]
        push_cast
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by
          rw [hk, hk']; ring
      have h2 : ∑ e, ∑ f, (s • τ • k) e * (s • τ' • k') f * σ e f =
          s ^ 2 * τ * τ' * ∑ e, ∑ f, k e * k' f * σ e f := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
      rw [h2, ← h1, h, Int.cast_zero, mul_zero]
    rw [commute_iff_eq, hW, hW, h0 b₂ b₁ k₂ k₁ h₂₁ hk₂ hk₁, h0 b₁ b₂ k₁ k₂ h₁₂ hk₁ hk₂, add_comm]
  -- one weight
  have key : ∀ {A B : Skein.QuantumTorus R t ω},
      ((∃ C, IsDilogPair D b₂ A C ∧ IsDilogPair D b₁ B C) ∨
        ∃ C, IsDilogPair D b₂ C B ∧ IsDilogPair D b₁ C A) →
      Carries ħ W W (fun s => (hU₂ s).calculus (fockGoncharovPhiLine (D * (s ^ 2 * ħ))) *
        (hU₁ s).calculus (star (fockGoncharovPhiLine (D * (s ^ 2 * ħ))))) A B := fun {A B} h => by
    obtain ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩ := h
    · exact (h1.carries hσ hω hħ hW hk₂ hU₂ hD).comp (h2.carries_star hσ hω hħ hW hk₁ hU₁ hD)
    · exact ((h2.carries_star hσ hω hħ hW hk₁ hU₁ hD).comp
        (h1.carries hσ hω hħ hW hk₂ hU₂ hD)).congr fun s _ => (hcomm s).eq
  exact .of_weightPart w fun m => key
    (exists_isDilogPair hb₁ hb₂ (h₁₂.trans h₂₁.symm) hw₁ hw₂ hw₂' (weightPart_weightPart _ _)
      (weightPart_weightPart _ _) (toFractionField_weightPart Prod.fst Prod.snd hb₁ hb₂
        (h₁₂.trans h₂₁.symm) hw₁' hw₂' h _))

end Published5.SchwartzAction
