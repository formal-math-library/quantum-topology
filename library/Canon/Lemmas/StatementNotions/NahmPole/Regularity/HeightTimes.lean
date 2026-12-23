/-
Covariant derivatives of a multiple by the height.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.FrameCalculus

/-!
# Covariant derivatives of `y f`

Along a frame whose vectors have constant normal components, `D_a (y f) = E₀ 3 a • f + y D_a f`, so
bounds `O(y^(-|l|-d))` for the iterated derivatives of `f` give bounds with `d - 1` for `y f`.

## Main results

* `KapustinWitten.StatementNotions.exists_bound_covIter_height`: the bounds.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A : Coord → Fin 4 → 𝔸}

/-- The derivative taken first stands at the end of the list. -/
theorem covIter_append (l : List (Fin 4)) (a : Fin 4) (f : Coord → 𝔸) :
    covIter E₀ A (l ++ [a]) f = covIter E₀ A l (covDeriv E₀ A a f) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, covIter, ih]

/-- Iterated derivatives of functions equal on an open set are equal there. -/
theorem covIter_congr {O : Set Coord} (hO : IsOpen O) {f g : Coord → 𝔸} (h : EqOn f g O)
    (l : List (Fin 4)) : EqOn (covIter E₀ A l f) (covIter E₀ A l g) O := by
  induction l with
  | nil => exact h
  | cons a l ih => exact covDeriv_congr hO ih a

variable {O : Set Coord} (hO : IsOpen O) (hE : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E₀ z μ a) O)
  (hA : ∀ a, ContDiffOn ℝ ∞ (fun z => A z a) O)

include hO hE hA

/-- Iterated derivatives of a sum with constant coefficient. -/
theorem covIter_const_smul_add {f g : Coord → 𝔸} (hf : ContDiffOn ℝ ∞ f O)
    (hg : ContDiffOn ℝ ∞ g O) (c : ℝ) :
    ∀ l, EqOn (covIter E₀ A l fun z => c • f z + g z)
      (fun z => c • covIter E₀ A l f z + covIter E₀ A l g z) O
  | [] => fun _ _ => rfl
  | a :: l => fun z hz => by
    have hn := hO.mem_nhds hz
    have hdf : DifferentiableAt ℝ (covIter E₀ A l f) z :=
      ((contDiffOn_covIter hO hE hA hf l).contDiffAt hn).differentiableAt (by simp)
    have hdg : DifferentiableAt ℝ (covIter E₀ A l g) z :=
      ((contDiffOn_covIter hO hE hA hg l).contDiffAt hn).differentiableAt (by simp)
    show covDeriv E₀ A a _ z = _
    rw [covDeriv_congr hO (covIter_const_smul_add hf hg c l) a hz,
      covDeriv_add (f := fun w => c • covIter E₀ A l f w) (hdf.const_smul c) hdg,
      covDeriv_smul (c := fun _ => c) (differentiableAt_const c) hdf]
    simp [covIter, frameDeriv]

/-- **The bounds for `y f`.** -/
theorem exists_bound_covIter_height (hpos : ∀ z ∈ O, 0 < z 3) {ν : Fin 4 → ℝ}
    (hν : ∀ z ∈ O, ∀ a, E₀ z 3 a = ν a) :
    ∀ (l : List (Fin 4)) (d : ℝ) (f : Coord → 𝔸), ContDiffOn ℝ ∞ f O →
      (∀ l', ∃ C, ∀ z ∈ O, ‖covIter E₀ A l' f z‖ ≤ C * z 3 ^ (-(l'.length : ℝ) - d)) →
      ∃ C, ∀ z ∈ O,
        ‖covIter E₀ A l (fun w => w 3 • f w) z‖ ≤ C * z 3 ^ (-(l.length : ℝ) - (d - 1)) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro d f _ hb
    obtain ⟨C, hC⟩ := hb []
    refine ⟨C, fun z hz => ?_⟩
    have hy := hpos z hz
    rw [covIter, norm_smul, Real.norm_eq_abs, abs_of_pos hy]
    refine (mul_le_mul_of_nonneg_left (hC z hz) hy.le).trans_eq ?_
    simp only [List.length_nil, CharP.cast_eq_zero, neg_zero, zero_sub]
    rw [show -(d - 1) = 1 + -d by ring, Real.rpow_add hy, Real.rpow_one]
    ring
  | append_singleton l a ih =>
    intro d f hf hb
    have hD : ContDiffOn ℝ ∞ (covDeriv E₀ A a f) O := contDiffOn_covDeriv hO hE hA hf a
    obtain ⟨C₁, hC₁⟩ := hb l
    obtain ⟨C₂, hC₂⟩ := ih (d + 1) (covDeriv E₀ A a f) hD fun l' => by
      obtain ⟨C, hC⟩ := hb (l' ++ [a])
      refine ⟨C, fun z hz => (covIter_append (E₀ := E₀) (A := A) l' a f ▸ hC z hz).trans_eq ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring_nf
    have hy3 : ∀ z : Coord, DifferentiableAt ℝ (fun w : Coord => w 3) z := fun z =>
      differentiableAt_apply (3 : Fin 4) z
    have heq : EqOn (covDeriv E₀ A a fun w => w 3 • f w)
        (fun w => ν a • f w + w 3 • covDeriv E₀ A a f w) O := fun z hz => by
      rw [covDeriv_smul (hy3 z) ((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
      simp [frameDeriv, frameVec, (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) z).fderiv, hν z hz a]
    refine ⟨|ν a| * C₁ + C₂, fun z hz => ?_⟩
    have hy := hpos z hz
    rw [covIter_append, covIter_congr hO heq l hz,
      covIter_const_smul_add (g := fun w => w 3 • covDeriv E₀ A a f w) hO hE hA hf
        ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.smul hD) (ν a) l hz, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hC₁ z hz).trans_eq ?_) (abs_nonneg _)
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring_nf
    · refine (hC₂ z hz).trans_eq ?_
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring_nf

end KapustinWitten.StatementNotions

end
