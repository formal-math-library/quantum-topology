/-
The normal vectors of a standard handlebody are a product of lines.
-/
import Canon.Lemmas.Walker.Turning.Lifting
import Canon.Lemmas.Walker.Turning.SweepArgument

/-!
# The lines of a standard handlebody

The normal vectors of a standard handlebody are the product of one line for each handle, as those of
the second side of a sweep are.

## Main results

* `ComparisonTheorems.Walker.normalVectors_side`
* `ComparisonTheorems.Walker.angleSide_update`
-/

open Complex Set Function
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F}

/-- A Lagrangian subspace is determined by its matrix. -/
lemma HasMatrix.subset (B : FreeGroupBasis (Fin g ⊕ Fin g) F) (ha : ∀ i, B (Sum.inl i) = a i)
    (hb : ∀ i, B (Sum.inr i) = b i) {v : Additive F →+ ℝ} {V : Matrix (Fin g) (Fin g) ℂ}
    {L L' : Set (F → ℂ)} (h : HasMatrix a b v V L) (h' : HasMatrix a b v V L')
    (hL : ∀ z ∈ L, IsCrossed (character v) z) (hL' : ∀ z ∈ L', IsCrossed (character v) z) :
    L ⊆ L' := by
  obtain rfl : (fun i => B (Sum.inl i)) = a := funext ha
  obtain rfl : (fun i => B (Sum.inr i)) = b := funext hb
  intro z hz
  obtain ⟨w, hw, h1⟩ : coordinate _ _ v 1 z ∈ coordinate _ _ v 1 '' L' := h'.1 ▸ mem_univ _
  have h2 : z - w = 0 := eq_zero_of_coordinate_eq_zero B (fun γ δ => by
      simp only [Pi.sub_apply, hL z hz γ δ, hL' w hw γ δ]
      ring) (by rw [map_sub, h1, sub_self])
    (by rw [map_sub, h.2 z hz, h'.2 w hw, h1, sub_self])
  rwa [sub_eq_zero.1 h2]

section Side

variable {Γ G : Type*} [Group Γ] [Group G] {p : F →* Γ} {j : Γ →* G}
  {x : FreeGroupBasis (Fin g) G} {s : Fin g → ℤ × ℤ}

/-- The normal vectors of a standard handlebody are a product of lines. -/
theorem normalVectors_side (B : FreeGroupBasis (Fin g ⊕ Fin g) F)
    (ha' : ∀ i, B (Sum.inl i) = a i) (hb' : ∀ i, B (Sum.inr i) = b i)
    (hs : ∀ i, s i = (1, 0) ∨ s i = (0, 1) ∨ s i = (1, 1))
    (ha : ∀ i, j (p (a i)) = x i ^ (s i).1) (hb : ∀ i, j (p (b i)) = x i ^ (-(s i).2))
    (hp : Surjective p) (hj : Surjective j) (w : Additive G →+ ℝ) :
    normalVectors (movedRestrictions p j id) (character (w.comp (j.comp p).toAdditive)) =
      angleSide a b (w.comp (j.comp p).toAdditive) (fun i => (s i).1) fun i => -(s i).2 := by
  have h1 (i : Fin g) := handleForm_side (hs i) (u := w (.ofMul (x i)))
    (x := w (.ofMul (j (p (a i))))) (y := w (.ofMul (j (p (b i)))))
    (by rw [ha, ofMul_zpow, map_zsmul, zsmul_eq_mul])
    (by rw [hb, ofMul_zpow, map_zsmul, zsmul_eq_mul, Int.cast_neg, neg_mul])
  have h2 := hasMatrix_side hs ha hb hp hj w
  have h3 := hasMatrix_diagonal B ha' hb' (v := w.comp (j.comp p).toAdditive) (fun i => (h1 i).1)
    fun i => (h1 i).2
  exact (h2.subset B ha' hb' h3 (fun _ => isCrossed_of_mem_normalVectors) fun _ h => h.1).antisymm
    (h3.subset B ha' hb' h2 (fun _ h => h.1) fun _ => isCrossed_of_mem_normalVectors)

end Side

/-- A product of lines depends on the square of the character alone, and on the lines. -/
lemma angleSide_congr {v w : Additive F →+ ℝ} (h : character v ^ 2 = character w ^ 2)
    {X Y X' Y' : Fin g → ℝ} (hc : ∀ i, ∃ c : ℂ, c ≠ 0 ∧
      angleVector (v (.ofMul (a i))) (v (.ofMul (b i))) (X i) (Y i) =
        c • angleVector (w (.ofMul (a i))) (w (.ofMul (b i))) (X' i) (Y' i)) :
    angleSide a b v X Y = angleSide a b w X' Y' := by
  have h1 : squareCharacter (character v) = squareCharacter (character w) := by
    ext γ
    have h2 := congrArg (fun z : Circle => (z : ℂ)) (DFunLike.congr_fun h γ)
    simpa [squareCharacter_apply] using h2
  have h2 (z : F → ℂ) : IsCrossed (character v) z ↔ IsCrossed (character w) z := by
    simp only [IsCrossed, ← squareCharacter_apply, h1]
  ext z
  refine and_congr (h2 z) (forall_congr' fun i => ?_)
  obtain ⟨c, hc, h3⟩ := hc i
  have h4 : handleValue a b (character v) z i = handleValue a b (character w) z i := by
    simp only [handleValue, h1]
  rw [h3, h4]
  exact ⟨fun ⟨d, hd⟩ => ⟨d * c, by rw [hd, smul_smul]⟩,
    fun ⟨d, hd⟩ => ⟨d * c⁻¹, by rw [hd, smul_smul, inv_mul_cancel_right₀ hc]⟩⟩

/-- The line of a standard slope at two logarithms. -/
lemma exists_angleVector_eq_smul {x y x' y' r : ℝ} (hr : r ≠ 0) {σ : ℤ × ℤ}
    (h : (exp (2 * π * x * I) = exp (2 * π * x' * I) ∧ exp (2 * π * y * I) = exp (2 * π * y' * I)) ∨
      σ.1 = 0 ∨ σ.2 = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ angleVector x y σ.1 (-σ.2) = c • angleVector x' y' (r * σ.1) (-(r * σ.2)) := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have hx := exp_ne_zero (2 * π * x' * I)
  have hy := exp_ne_zero (2 * π * y' * I)
  rcases h with ⟨h1, h2⟩ | h | h
  · refine ⟨(r : ℂ)⁻¹, inv_ne_zero hr', ?_⟩
    ext <;> simp [angleVector, h1, h2] <;> field_simp
  · refine ⟨exp (2 * π * y * I) * (exp (2 * π * y' * I))⁻¹ * (r : ℂ)⁻¹,
      mul_ne_zero (mul_ne_zero (exp_ne_zero _) (inv_ne_zero hy)) (inv_ne_zero hr'), ?_⟩
    ext <;> simp [angleVector, h]
    field_simp
  · refine ⟨exp (2 * π * x * I) * (exp (2 * π * x' * I))⁻¹ * (r : ℂ)⁻¹,
      mul_ne_zero (mul_ne_zero (exp_ne_zero _) (inv_ne_zero hx)) (inv_ne_zero hr'), ?_⟩
    ext <;> simp [angleVector, h]
    field_simp

/-- The product of the lines of standard slopes, with the slope `σ` on the handle `k`. -/
lemma angleSide_update {s : Fin g → ℤ × ℤ} {k : Fin g} (hs : ∀ i ≠ k, s i = (1, 0)) {σ : ℤ × ℤ}
    {v w : Additive F →+ ℝ} {r : ℝ} (hr : r ≠ 0) (hvw : character v ^ 2 = character w ^ 2)
    (h : character v = character w ∨ σ.1 = 0 ∨ σ.2 = 0) :
    angleSide a b v (fun i => (update s k σ i).1) (fun i => -(update s k σ i).2) =
      angleSide a b w (update 1 k (r * σ.1)) (update 0 k (-(r * σ.2))) := by
  have h1 (h : character v = character w) (γ : F) :
      exp (2 * π * v (.ofMul γ) * I) = exp (2 * π * w (.ofMul γ) * I) := by
    have h2 := congrArg (fun z : Circle => (z : ℂ)) (DFunLike.congr_fun h γ)
    simpa [character] using h2
  refine angleSide_congr hvw fun i => ?_
  rcases eq_or_ne i k with rfl | hi
  · simp only [update_self]
    exact exists_angleVector_eq_smul hr (h.imp_left fun h => ⟨h1 h _, h1 h _⟩)
  · simpa [hi, hs i hi] using exists_angleVector_eq_smul (x := v (.ofMul (a i)))
      (y := v (.ofMul (b i))) (x' := w (.ofMul (a i))) (y' := w (.ofMul (b i))) one_ne_zero
      (σ := (1, 0)) (.inr (.inr rfl))

end ComparisonTheorems.Walker
