/-
The monomials span the skein algebra of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Transverse
import Canon.Lemmas.Skein.Punctured.Cell
import Canon.Lemmas.Skein.Punctured.Return
import Canon.Lemmas.Skein.Punctured.Normal
import Canon.Lemmas.Skein.Punctured.Product
import Canon.Lemmas.Skein.Punctured.Intersect
import Canon.Lemmas.Skein.Punctured.Simple
import Canon.Lemmas.Skein.Punctured.Central
import Canon.Lemmas.Skein.Fibred.Span

/-!
# The monomials span the skein algebra of the once-punctured torus

A simple closed curve of the once-punctured torus, lifted to the plane off the integer lattice,
is moved across the walls `x ∈ ℤ` and `y ∈ ℤ` until it meets them as little as possible; its
class in the skein algebra is then a multiple of the unit, of the class `∂` of the loop round
the puncture, or of the class of the curve of its slope.  The class of a system of disjoint
curves is therefore a multiple of a monomial `∂ ^ m * x_u ^ k`, and these monomials span the
skein algebra, because the links without crossings do.

## Main results

* `Skein.Punctured.isStdLoop_pClass`: the possible classes of a lifted simple closed curve.
* `Skein.Punctured.isStd_pClass`: the class of a system of curves is a multiple of a monomial.
* `Skein.Punctured.span_range_mono`: the monomials span the skein algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- Every lifted simple closed curve transverse to the walls reduces. -/
theorem exists_reduction {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (ht : IsTransverse c) :
    Reduces o' R A w c := by
  by_cases h1 : ∃ s, IsWall c s
  · by_cases h2 : HasReturn c
    · obtain ⟨c', hc', ht', hlt, r, hr⟩ := exists_of_hasReturn o' R A hc ht h2
      exact Or.inr ⟨w, c', fun y => r • y, hc', ht', hlt, fun y hy => hy.smul r, hr⟩
    · exact reduces_of_normal o' R A hc ht h2 h1
  · obtain ⟨r, hr⟩ := pClass_of_no_wall o' R A hc fun s hs => h1 ⟨s, hs⟩
    exact Or.inl ⟨r, Or.inl hr⟩

/-- The class of a lifted simple closed curve transverse to the walls is one of the possible
classes. -/
theorem isStdLoop_pClass_of_isTransverse (N : ℕ) : ∀ (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ), IsPLoop c w →
    IsTransverse c → wallCount c ≤ N → IsStdLoop o' R A w (pClass o' R A ![c]) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro c w hc ht hN
    rcases exists_reduction o' R A hc ht with h | ⟨w', c', f, hc', ht', hlt, hf, hfc⟩
    · exact h
    · rw [hfc]
      exact hf _ (ih (wallCount c') (lt_of_lt_of_le hlt hN) c' w' hc' ht' le_rfl)

/-- **The class of a simple closed curve of the punctured torus** is a multiple of the unit, of
the class of the loop round the puncture, or of the class of the curve of its slope. -/
theorem isStdLoop_pClass {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    IsStdLoop o' R A w (pClass o' R A ![c]) := by
  obtain ⟨c', hc', ht', r, hr⟩ := exists_isTransverse o' R A hc
  rw [hr]
  exact (isStdLoop_pClass_of_isTransverse o' R A _ c' w hc' ht' le_rfl).smul r

/-- **The class of a system of curves is a multiple of a monomial**, in the class of the loop
round the puncture and the class of the curve of the slope of one of the curves. -/
theorem isStd_pClass_aux : ∀ (n : ℕ) (γ : Fin n → ℝ → ℝ × ℝ), IsPMulti γ →
    ∃ (r : R) (m k : ℕ) (u : ℤ × ℤ), m + k ≤ n ∧ IsCoprime u.1 u.2 ∧
      (k ≠ 0 → ∃ i, IsPLoop (γ i) u) ∧
      pClass o' R A γ = r • (punctureClass o' R A ^ m * slopeClass o' R A u ^ k) := by
  intro n
  induction n with
  | zero =>
    intro γ _
    exact ⟨1, 0, 0, (1, 0), le_rfl, isCoprime_one_left, fun h => (h rfl).elim, by
      rw [pClass_of_isEmpty, pow_zero, pow_zero, mul_one, one_smul]⟩
  | succ n ih =>
    intro γ hγ
    have htail : IsPMulti fun j : Fin n => γ ((0 : Fin (n + 1)).succAbove j) :=
      hγ.comp (Fin.succAbove_right_injective)
    obtain ⟨r, m, k, u, hmk, hu, hwit, hy⟩ := ih _ htail
    obtain ⟨w₀, hw₀⟩ := hγ.1 0
    have hd := punctureClass_mem_center o' R A
    have hcomm : ∀ (x : SkeinAlgebra o' R A) (j : ℕ),
        x * punctureClass o' R A ^ j = punctureClass o' R A ^ j * x := fun x j =>
      (Subalgebra.mem_center_iff.1 (pow_mem hd j)) x
    rw [pClass_succAbove o' R A hγ 0, hy]
    obtain ⟨r₀, h0 | h0 | ⟨hcop, h0⟩⟩ := isStdLoop_pClass o' R A hw₀
    · refine ⟨r₀ * r, m, k, u, by omega, hu, fun hk => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := hwit hk
        exact ⟨(0 : Fin (n + 1)).succAbove j, hj⟩
      · rw [h0, smul_mul_smul_comm, one_mul]
    · refine ⟨r₀ * r, m + 1, k, u, by omega, hu, fun hk => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := hwit hk
        exact ⟨(0 : Fin (n + 1)).succAbove j, hj⟩
      · rw [h0, smul_mul_smul_comm, pow_succ', mul_assoc]
    · by_cases hk : k = 0
      · subst hk
        refine ⟨r₀ * r, m, 1, w₀, by omega, hcop, fun _ => ⟨0, hw₀⟩, ?_⟩
        rw [h0, smul_mul_smul_comm, pow_zero, mul_one, pow_one, hcomm]
      · obtain ⟨j, hj⟩ := hwit hk
        have hpair : IsPMulti ![γ 0, γ ((0 : Fin (n + 1)).succAbove j)] := by
          have hne : (0 : Fin (n + 1)) ≠ (0 : Fin (n + 1)).succAbove j := by
            rw [Fin.succAbove_zero]
            exact (Fin.succ_ne_zero j).symm
          have hinj : Function.Injective
              (![0, (0 : Fin (n + 1)).succAbove j] : Fin 2 → Fin (n + 1)) := by
            intro a b hab
            fin_cases a <;> fin_cases b
            · rfl
            · exact (hne hab).elim
            · exact (hne hab.symm).elim
            · rfl
          have := hγ.comp hinj
          convert this using 1
          ext i : 1
          fin_cases i <;> rfl
        have hdet := det_eq_zero_of_isPMulti hpair hw₀ hj
        have hsl : slopeClass o' R A w₀ = slopeClass o' R A u := by
          rcases eq_or_eq_neg_of_det_eq_zero hcop hu hdet with rfl | rfl
          · rfl
          · exact slopeClass_neg o' R A hu
        refine ⟨r₀ * r, m, k + 1, u, by omega, hu,
          fun _ => ⟨(0 : Fin (n + 1)).succAbove j, hj⟩, ?_⟩
        rw [h0, hsl, smul_mul_smul_comm, ← mul_assoc, hcomm, mul_assoc, ← pow_succ']

/-- **The class of a system of curves is a multiple of a monomial.** -/
theorem isStd_pClass {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ) :
    IsStd o' R A n (pClass o' R A γ) := by
  obtain ⟨r, m, k, u, hmk, hu, -, hy⟩ := isStd_pClass_aux o' R A n γ hγ
  exact ⟨r, m, k, u, hmk, hu, hy⟩

/-- The multiples of the monomials lie in the span of the monomials with chosen slopes. -/
theorem mem_span_mono_of_isStd {n : ℕ} {y : SkeinAlgebra o' R A} (h : IsStd o' R A n y) :
    y ∈ Submodule.span R (range (mono o' R A)) := by
  obtain ⟨r, m, c, u, -, hu, rfl⟩ := h
  refine Submodule.smul_mem _ _ ?_
  rcases c with _ | c
  · exact Submodule.subset_span ⟨(m, none), by simp [mono, slopeBasis]⟩
  · have hv : ∃ v : Slope, slopeClass o' R A v.1 = slopeClass o' R A u := by
      rcases eq_zero_or_isRep_or_isRep_neg u with rfl | h | h
      · exact (not_isCoprime_zero_zero hu).elim
      · exact ⟨⟨u, hu, h⟩, rfl⟩
      · exact ⟨⟨-u, by simpa using hu.neg_neg, h⟩, slopeClass_neg o' R A hu⟩
    obtain ⟨v, hv⟩ := hv
    exact Submodule.subset_span ⟨(m, some (c, v)), by simp [mono, slopeBasis, hv]⟩

/-- **The monomials span the skein algebra of the punctured torus.** -/
theorem span_range_mono : Submodule.span R (range (mono o' R A)) = ⊤ := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp
  rw [eq_top_iff, ← Fibred.simpleSpan_eq_top (Fibred.isFibred_fst hE o') R A]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, hL, rfl⟩
  obtain ⟨n, γ, hγ, r, hr⟩ := exists_smul_pClass_of_isSimpleOver o' R A hL
  rw [SetLike.mem_coe, hr]
  exact Submodule.smul_mem _ _ (mem_span_mono_of_isStd o' R A (isStd_pClass o' R A hγ))

end Skein.Punctured
