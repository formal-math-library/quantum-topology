import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTangle

/-!
# The morphism of a stable tangle from no points

At a loop value that is not zero, closing the common strands on the right and dividing by the loop
values sends a stable tangle to morphisms from no points, compatibly with stacking morphisms on
top.

## Main definitions

* `Canon.TL.stableClose`

## Main results

* `Canon.TL.stableClose_stableOf`, `Canon.TL.stableClose_stableOf_mul`
-/

noncomputable section

namespace Canon.TL

open CategoryTheory

variable {K : Type*} [Field K] {δ : K} {n m : ℕ}

/-- All the strands beside `N` outgoing ones closed, each for one loop value. -/
def closeRight (N : ℕ) : ∀ n, (TLCat.of δ n ⟶ TLCat.of δ (N + n)) →ₗ[K]
    (TLCat.of δ 0 ⟶ TLCat.of δ N)
  | 0 => LinearMap.id
  | n + 1 => δ⁻¹ • (closeRight N n).comp (closeLast n (N + n))

theorem closeRight_comp {N N' : ℕ} (h : TLCat.of δ N ⟶ TLCat.of δ N') :
    ∀ {n : ℕ} (g : TLCat.of δ n ⟶ TLCat.of δ (N + n)),
      closeRight N' n (g ≫ padRight n rfl rfl h) = closeRight N n g ≫ h
  | 0, g => by rw [show padRight 0 rfl rfl h = h from padRight_zero h]; rfl
  | n + 1, g => by
    rw [← padRight_padRight rfl rfl (l := 1) (k := n) rfl rfl h, ← tensorHom_one_eq_padRight]
    simp only [closeRight, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [closeLast_comp, closeRight_comp h, Linear.smul_comp]
    rfl

theorem closeRight_padRight (hδ : δ ≠ 0) {N : ℕ} (g : TLCat.of δ n ⟶ TLCat.of δ (N + n)) :
    ∀ k, closeRight N (n + k) (padRight k rfl (add_assoc N n k) g) = closeRight N n g
  | 0 => by rw [show padRight 0 rfl (add_assoc N n 0) g = g from padRight_zero g]; rfl
  | k + 1 => by
    rw [← closeRight_padRight hδ g k,
      ← padRight_padRight (rfl : n + k = _) (add_assoc N n k) (l := 1) rfl rfl g,
      ← tensorHom_one_eq_padRight]
    show δ⁻¹ • closeRight N (n + k) (closeLast (n + k) (N + (n + k)) _) = _
    rw [closeLast_tensorHom_one, map_smul, smul_smul, inv_mul_cancel₀ hδ, one_smul]

variable (δ) in
/-- The morphism from no points to `N` that a morphism stands for, zero in other degrees. -/
def closeAt (N n m : ℕ) : (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[K] (TLCat.of δ 0 ⟶ TLCat.of δ N) :=
  if h : m = N + n then (closeRight N n).comp (castHom rfl h) else 0

theorem closeAt_tensorHom_one (hδ : δ ≠ 0) (N : ℕ) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    closeAt δ N (n + 1) (m + 1) (tensorHom δ f (𝟙 (TLCat.of δ 1))) = closeAt δ N n m f := by
  by_cases h : m = N + n
  · subst h
    rw [closeAt, closeAt, dif_pos rfl, dif_pos (add_assoc N n 1)]
    simp only [LinearMap.comp_apply, castHom_rfl]
    show δ⁻¹ • closeRight N n (closeLast n (N + n) _) = _
    rw [closeLast_tensorHom_one, map_smul, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  · rw [closeAt, closeAt, dif_neg h, dif_neg (by omega)]
    rfl

/-- The morphism from no points to `N` of a stable tangle. -/
def stableClose (hδ : δ ≠ 0) (N : ℕ) : StableTangle δ →ₗ[K] (TLCat.of δ 0 ⟶ TLCat.of δ N) :=
  stableLift (closeAt δ N) fun _ _ => closeAt_tensorHom_one hδ N

/-- A morphism from no points is the morphism of its stable tangle. -/
theorem stableClose_stableOf (hδ : δ ≠ 0) {N : ℕ} (f : TLCat.of δ 0 ⟶ TLCat.of δ N) :
    stableClose hδ N (stableOf f) = f := by
  rw [stableClose, stableLift_stableOf, closeAt, dif_pos (add_zero N).symm]
  exact castHom_rfl f

/-- A morphism stacked on the top of a stable tangle composes with its morphism. -/
theorem stableClose_stableOf_mul (hδ : δ ≠ 0) {N N' : ℕ} (h : TLCat.of δ N ⟶ TLCat.of δ N')
    (x : StableTangle δ) :
    stableClose hδ N' (stableOf h * x) = stableClose hδ N x ≫ h := by
  induction x using stable_induction with
  | of n m f =>
    obtain ⟨k, hk⟩ : ∃ k, k = max N m - m := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, N + l = m + k := ⟨max N m - N, by omega⟩
    rw [stableTangle_mul_def, stableMul_stableOf (k := k) (l := l) (rfl : m + k = _) hl rfl rfl]
    by_cases hm : m = N + n
    · subst hm
      obtain rfl : l = n + k := by omega
      simp only [stableClose, stableLift_stableOf]
      simp only [closeAt, dite_true, LinearMap.comp_apply, castHom_rfl]
      rw [← closeRight_comp h, ← closeRight_padRight hδ (f ≫ padRight n rfl rfl h) k,
        padRight_comp rfl rfl (add_assoc N' n k), padRight_padRight]
    · simp only [stableClose, stableLift_stableOf]
      rw [closeAt, closeAt, dif_neg hm, dif_neg (by omega)]
      simp
  | zero => simp
  | add x y hx hy => simp [mul_add, hx, hy]

end Canon.TL

end
