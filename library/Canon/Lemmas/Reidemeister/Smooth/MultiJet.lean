import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.ComputeDegree
import Canon.Lemmas.Reidemeister.ParametricTransversality
import Canon.Lemmas.Reidemeister.Stability
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

section

/-
Polynomial perturbation fields on Euclidean 3-space realise arbitrary 3-jets along curves.
-/

/-!
# Richness of polynomial perturbation fields

For the parametric transversality argument behind the smooth proof of the hard direction of
Reidemeister's theorem, the projected curves of an isotopy are perturbed by the fields
`pertField S D p : ℝ³ → ℝ²`, polynomial in the point and linear in the coefficient vector `p`.
This file shows that the family is rich: at finitely many distinct points on curves with nonzero
velocity, the derivatives of order at most three of the perturbation along the curves can be
prescribed arbitrarily by a choice of `p`.

The proof has three parts.  A linear functional `sepFun s`, `s < S`, separates the given points
and does not vanish on the given velocities, because a nonzero vector is annihilated by at most
two of these functionals.  A field with coefficients supported on this `s` is a polynomial `Q`
with coefficients in the plane composed with `sepFun s`; the chain rule to the third order is
triangular in the derivatives of `Q`, with nonzero diagonal.  Finally Hermite interpolation with
fourfold nodes provides `Q`.

## Main definitions and results

* `Reidemeister.Smooth.sepFun`, `Reidemeister.Smooth.pertField`: the functionals and the fields.
* `Reidemeister.Smooth.pertField_add`, `Reidemeister.Smooth.pertField_smul`,
  `Reidemeister.Smooth.contDiff_pertField`: the field is linear in `p` and jointly smooth.
* `Reidemeister.Smooth.exists_polynomial_iterate_derivative_eval_eq`: Hermite interpolation with
  fourfold nodes.
* `Reidemeister.Smooth.exists_pertField_jets`, `Reidemeister.Smooth.surjective_pertField_jets`:
  the fields realise arbitrary 3-jets at distinct points of curves with nonzero velocity.
-/

open scoped BigOperators Topology ContDiff
open Polynomial

namespace Reidemeister.Smooth

/-- The linear functional `x ↦ x₀ + s x₁ + s² x₂` of Euclidean 3-space attached to a natural
number `s`. -/
def sepFun (s : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 + s * x 1 + s ^ 2 * x 2

/-- The functional `sepFun s` of a difference is the difference of its values. -/
theorem sepFun_sub (s : ℕ) (x y : EuclideanSpace ℝ (Fin 3)) :
    sepFun s (x - y) = sepFun s x - sepFun s y := by
  simp only [sepFun, PiLp.sub_apply]
  ring

/-- The functional `sepFun s` as a continuous linear map. -/
noncomputable def sepFunL (s : ℕ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 3) + (s : ℝ) • EuclideanSpace.proj (1 : Fin 3)
    + ((s : ℝ) ^ 2) • EuclideanSpace.proj (2 : Fin 3)

/-- The continuous linear map `sepFunL s` is the functional `sepFun s`. -/
theorem sepFunL_apply (s : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : sepFunL s x = sepFun s x := by
  simp [sepFunL, sepFun]

/-- A nonzero vector is annihilated by at most two of the functionals `sepFun s`. -/
theorem card_filter_sepFun_eq_zero_le {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) (S : ℕ) :
    ((Finset.range S).filter fun s => sepFun s w = 0).card ≤ 2 := by
  classical
  set q : ℝ[X] := C (w 0) + C (w 1) * X + C (w 2) * X ^ 2 with hq
  have hq0 : q ≠ 0 := by
    intro h
    apply hw
    have c0 : q.coeff 0 = w 0 := by simp [hq]
    have c1 : q.coeff 1 = w 1 := by simp [hq, coeff_C]
    have c2 : q.coeff 2 = w 2 := by simp [hq]
    rw [h] at c0 c1 c2
    ext i
    fin_cases i
    · simpa using c0.symm
    · simpa using c1.symm
    · simpa using c2.symm
  have hdeg : q.natDegree ≤ 2 := by
    rw [hq]
    compute_degree
  have hsub : ((Finset.range S).filter fun s => sepFun s w = 0).image (fun s : ℕ => (s : ℝ)) ⊆
      q.roots.toFinset := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot.def]
    have := (Finset.mem_filter.1 hs).2
    simp only [sepFun] at this
    simp only [hq, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    linarith
  calc ((Finset.range S).filter fun s => sepFun s w = 0).card
      = (((Finset.range S).filter fun s => sepFun s w = 0).image (fun s : ℕ => (s : ℝ))).card :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q
    _ ≤ 2 := hdeg

/-- Finitely many nonzero vectors are simultaneously not annihilated by one of the functionals
`sepFun s`, `s < S`, as soon as `S` exceeds twice their number. -/
theorem exists_sepFun_ne_zero {ι : Type*} (A : Finset ι) (w : ι → EuclideanSpace ℝ (Fin 3))
    (hw : ∀ a ∈ A, w a ≠ 0) {S : ℕ} (hS : 2 * A.card < S) :
    ∃ s < S, ∀ a ∈ A, sepFun s (w a) ≠ 0 := by
  classical
  set B : Finset ℕ := A.biUnion fun a => (Finset.range S).filter fun s => sepFun s (w a) = 0
    with hB
  have hBcard : B.card ≤ 2 * A.card := by
    calc B.card ≤ ∑ a ∈ A, ((Finset.range S).filter fun s => sepFun s (w a) = 0).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ A, 2 := Finset.sum_le_sum fun a ha => card_filter_sepFun_eq_zero_le (hw a ha) S
      _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hlt : B.card < (Finset.range S).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨s, hs, hsB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨s, Finset.mem_range.1 hs, fun a ha h0 => hsB ?_⟩
  exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨hs, h0⟩⟩

/-- A real polynomial of degree less than `4 k` whose derivatives of order at most three vanish at
`k` distinct points is zero. -/
theorem eq_zero_of_iterate_derivative_eval_eq_zero {k : ℕ} {y : Fin k → ℝ}
    (hy : Function.Injective y) {Q : ℝ[X]} (hQ : Q.degree < (4 * k : ℕ))
    (h : ∀ l, ∀ m ≤ 3, (derivative^[m] Q).eval (y l) = 0) : Q = 0 := by
  classical
  by_contra hne
  have hmult : ∀ l, 3 < Q.rootMultiplicity (y l) := fun l =>
    lt_rootMultiplicity_of_isRoot_iterate_derivative hne fun m hm => h l m hm
  have hle : (∑ l : Fin k, Multiset.replicate 4 (y l)) ≤ Q.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_sum', count_roots]
    by_cases ha : ∃ l, y l = a
    · obtain ⟨l₀, rfl⟩ := ha
      have : ∀ l ∈ Finset.univ, Multiset.count (y l₀) (Multiset.replicate 4 (y l)) =
          if l = l₀ then 4 else 0 := by
        intro l _
        rw [Multiset.count_replicate]
        by_cases hl : l = l₀
        · simp [hl]
        · have hne' : y l ≠ y l₀ := fun h' => hl (hy h')
          simp [hl, hne']
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' Finset.univ l₀]
      rw [if_pos (Finset.mem_univ l₀)]
      exact hmult l₀
    · have : ∀ l ∈ Finset.univ, Multiset.count a (Multiset.replicate 4 (y l)) = 0 := by
        intro l _
        rw [Multiset.count_replicate, if_neg]
        exact fun h' => ha ⟨l, h'⟩
      rw [Finset.sum_congr rfl this]
      simp
  have hcard : 4 * k ≤ Multiset.card Q.roots := by
    have := Multiset.card_le_card hle
    simpa [mul_comm] using this
  have hdeg : Q.natDegree < 4 * k := (natDegree_lt_iff_degree_lt hne).2 hQ
  exact absurd (hcard.trans (card_roots' Q)) (not_le.2 hdeg)

/-- **Hermite interpolation with fourfold nodes.**  Given `k` distinct real numbers and four real
values at each of them, there is a real polynomial of degree less than `4 k` whose derivatives of
order `0`, `1`, `2`, `3` at the given points are the given values. -/
theorem exists_polynomial_iterate_derivative_eval_eq {k : ℕ} {y : Fin k → ℝ}
    (hy : Function.Injective y) (a : Fin k → Fin 4 → ℝ) :
    ∃ Q : ℝ[X], Q.degree < (4 * k : ℕ) ∧
      ∀ l (m : Fin 4), (derivative^[(m : ℕ)] Q).eval (y l) = a l m := by
  classical
  let T : degreeLT ℝ (4 * k) →ₗ[ℝ] (Fin k × Fin 4 → ℝ) :=
    { toFun := fun Q p => (derivative^[(p.2 : ℕ)] (Q : ℝ[X])).eval (y p.1)
      map_add' := fun Q R => by
        funext p
        simp [iterate_map_add]
      map_smul' := fun c Q => by
        funext p
        simp [iterate_derivative_smul] }
  have hT : ∀ (Q : degreeLT ℝ (4 * k)) (p : Fin k × Fin 4),
      T Q p = (derivative^[(p.2 : ℕ)] (Q : ℝ[X])).eval (y p.1) := fun _ _ => rfl
  have : FiniteDimensional ℝ (degreeLT ℝ (4 * k)) :=
    Module.Finite.equiv (degreeLTEquiv ℝ (4 * k)).symm
  have hfin : Module.finrank ℝ (degreeLT ℝ (4 * k)) = Module.finrank ℝ (Fin k × Fin 4 → ℝ) := by
    rw [(degreeLTEquiv ℝ (4 * k)).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_comm]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Q hQ0
    have hdeg : (Q : ℝ[X]).degree < (4 * k : ℕ) := mem_degreeLT.1 Q.2
    have h0 : (Q : ℝ[X]) = 0 := by
      refine eq_zero_of_iterate_derivative_eval_eq_zero hy hdeg fun l m hm => ?_
      have := congrFun hQ0 (l, ⟨m, by omega⟩)
      simpa [hT] using this
    exact Subtype.ext h0
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
  obtain ⟨Q, hQ⟩ := hsurj fun p => a p.1 p.2
  refine ⟨Q, mem_degreeLT.1 Q.2, fun l m => ?_⟩
  have := congrFun hQ (l, m)
  simpa [hT] using this

/-- If the functions `G 0`, `G 1`, ..., `G N` are successive derivatives of each other on an open
set, then `G n` is the `n`-th iterated derivative of `G 0` there. -/
theorem iteratedDeriv_eq_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set ℝ} (hU : IsOpen U) (G : ℕ → ℝ → F) (N : ℕ)
    (hG : ∀ n < N, ∀ τ ∈ U, HasDerivAt (G n) (G (n + 1) τ) τ) :
    ∀ n ≤ N, ∀ τ ∈ U, iteratedDeriv n (G 0) τ = G n τ := by
  intro n
  induction n with
  | zero =>
    intro _ τ _
    simp
  | succ n ih =>
    intro hn τ hτ
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv n (G 0) =ᶠ[𝓝 τ] G n :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hτ) fun σ hσ => ih (by omega) σ hσ
    rw [h1.deriv_eq]
    exact (hG n (by omega) τ hτ).deriv

/-- A real function of class `C³` at a point has three successive derivatives on an open
neighbourhood of the point. -/
theorem exists_isOpen_hasDerivAt_of_contDiffAt {φ : ℝ → ℝ} {t : ℝ} (h : ContDiffAt ℝ 3 φ t) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ (∀ τ ∈ U, HasDerivAt φ (deriv φ τ) τ) ∧
      (∀ τ ∈ U, HasDerivAt (deriv φ) (deriv (deriv φ) τ) τ) ∧
      ∀ τ ∈ U, HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) τ) τ := by
  obtain ⟨u, hu, hcd⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hUo, htU⟩ := mem_nhds_iff.1 hu
  have h0 : ContDiffOn ℝ 3 φ U := hcd.mono hUu
  have h1 : ContDiffOn ℝ 2 (deriv φ) U := h0.deriv_of_isOpen hUo (by norm_num)
  have h2 : ContDiffOn ℝ 1 (deriv (deriv φ)) U := h1.deriv_of_isOpen hUo (by norm_num)
  refine ⟨U, hUo, htU, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · exact ((h0.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hτ)).hasDerivAt
  · exact ((h1.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hτ)).hasDerivAt
  · exact ((h2.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hτ)).hasDerivAt

/-- The derivatives of order at most three of the composition of a polynomial `Q` with a function
`φ`, written by the chain rule in terms of the derivatives of `Q` and of `φ`; zero from the order
four on. -/
noncomputable def polyJet (Q : ℝ[X]) (φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun τ => Q.eval (φ τ)
  | 1 => fun τ => (derivative^[1] Q).eval (φ τ) * deriv φ τ
  | 2 => fun τ => (derivative^[2] Q).eval (φ τ) * deriv φ τ ^ 2
      + (derivative^[1] Q).eval (φ τ) * deriv (deriv φ) τ
  | 3 => fun τ => (derivative^[3] Q).eval (φ τ) * deriv φ τ ^ 3
      + 3 * ((derivative^[2] Q).eval (φ τ) * deriv φ τ * deriv (deriv φ) τ)
      + (derivative^[1] Q).eval (φ τ) * deriv (deriv (deriv φ)) τ
  | _ + 4 => fun _ => 0

/-- The chain rule to the third order for a polynomial composed with a function. -/
theorem hasDerivAt_polyJet (Q : ℝ[X]) {φ : ℝ → ℝ} {τ : ℝ}
    (h1 : HasDerivAt φ (deriv φ τ) τ) (h2 : HasDerivAt (deriv φ) (deriv (deriv φ) τ) τ)
    (h3 : HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) τ) τ) :
    ∀ n < 3, HasDerivAt (polyJet Q φ n) (polyJet Q φ (n + 1) τ) τ := by
  have e : ∀ (P : ℝ[X]), HasDerivAt (fun x => P.eval (φ x))
      ((derivative P).eval (φ τ) * deriv φ τ) τ := fun P => (P.hasDerivAt (φ τ)).comp τ h1
  have e0 := e Q
  have e1 := e (derivative^[1] Q)
  have e2 := e (derivative^[2] Q)
  have i2 : derivative (derivative^[1] Q) = derivative^[2] Q := rfl
  have i3 : derivative (derivative^[2] Q) = derivative^[3] Q := rfl
  have i1 : derivative Q = derivative^[1] Q := rfl
  rw [i1] at e0
  rw [i2] at e1
  rw [i3] at e2
  intro n hn
  interval_cases n
  · exact e0
  · exact (e1.mul h2).congr_deriv (by simp only [polyJet]; ring)
  · exact ((e2.mul (h2.pow 2)).add (e1.mul h3)).congr_deriv (by
      show _ = polyJet Q φ 3 τ
      simp only [polyJet, Pi.pow_apply]
      push_cast
      ring)

/-- A triangular system: values of the derivatives of `Q` that give prescribed derivatives of
`Q ∘ φ` when the first derivative `d₁` of `φ` does not vanish. -/
theorem exists_jet_solve (d₁ d₂ d₃ : ℝ) (hd : d₁ ≠ 0) (j : Fin 4 → ℝ) :
    ∃ a : Fin 4 → ℝ, a 0 = j 0 ∧ a 1 * d₁ = j 1 ∧ a 2 * d₁ ^ 2 + a 1 * d₂ = j 2 ∧
      a 3 * d₁ ^ 3 + 3 * (a 2 * d₁ * d₂) + a 1 * d₃ = j 3 := by
  refine ⟨![j 0, j 1 / d₁, (j 2 - j 1 / d₁ * d₂) / d₁ ^ 2,
    (j 3 - 3 * ((j 2 - j 1 / d₁ * d₂) / d₁ ^ 2 * d₁ * d₂) - j 1 / d₁ * d₃) / d₁ ^ 3], ?_, ?_, ?_, ?_⟩
  · simp
  · simp
    field_simp
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

/-- The polynomial vector field on Euclidean 3-space with values in the plane and with
coefficients `p`: the sum over `s < S` and `m ≤ D` of the `m`-th power of the functional
`sepFun s` times the vector `p s m`. -/
noncomputable def pertField (S D : ℕ) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ s : Fin S, ∑ m : Fin (D + 1), sepFun s x ^ (m : ℕ) • p s m

/-- The field whose coefficients vanish except for one index `s₀`. -/
theorem pertField_single {S D : ℕ} {s₀ : ℕ} (hs₀ : s₀ < S)
    (q : Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)) :
    pertField S D (fun s m => if (s : ℕ) = s₀ then q m else 0) x =
      ∑ m : Fin (D + 1), sepFun s₀ x ^ (m : ℕ) • q m := by
  unfold pertField
  rw [Finset.sum_eq_single (⟨s₀, hs₀⟩ : Fin S)]
  · simp
  · intro s _ hs
    have hne : (s : ℕ) ≠ s₀ := fun h => hs (Fin.ext h)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The field supported on one index `s₀` whose coefficients are those of two real polynomials
is, coordinate by coordinate, these polynomials evaluated on the functional `sepFun s₀`. -/
theorem pertField_polynomial {S D : ℕ} {s₀ : ℕ} (hs₀ : s₀ < S) (Q : Fin 2 → ℝ[X])
    (hQ : ∀ c, (Q c).natDegree < D + 1) (x : EuclideanSpace ℝ (Fin 3)) :
    pertField S D (fun s m => if (s : ℕ) = s₀ then
        ∑ c, (Q c).coeff m • EuclideanSpace.single c (1 : ℝ) else 0) x =
      ∑ c, (Q c).eval (sepFun s₀ x) • EuclideanSpace.single c (1 : ℝ) := by
  rw [pertField_single hs₀]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [eval_eq_sum_range' (hQ c),
    ← Fin.sum_univ_eq_sum_range (fun i => (Q c).coeff i * sepFun s₀ x ^ i)]
  exact Finset.sum_congr rfl fun m _ => mul_comm (sepFun s₀ x ^ (m : ℕ)) ((Q c).coeff m)

/-- The chain-rule expressions take prescribed values when the derivatives of the polynomial
solve the triangular system. -/
theorem polyJet_eq_of_eval {Q : ℝ[X]} {φ : ℝ → ℝ} {t : ℝ} {a j : Fin 4 → ℝ}
    (hQ : ∀ m : Fin 4, (derivative^[(m : ℕ)] Q).eval (φ t) = a m)
    (h0 : a 0 = j 0) (h1 : a 1 * deriv φ t = j 1)
    (h2 : a 2 * deriv φ t ^ 2 + a 1 * deriv (deriv φ) t = j 2)
    (h3 : a 3 * deriv φ t ^ 3 + 3 * (a 2 * deriv φ t * deriv (deriv φ) t)
      + a 1 * deriv (deriv (deriv φ)) t = j 3) (m : Fin 4) :
    polyJet Q φ m t = j m := by
  have q0 : Q.eval (φ t) = a 0 := hQ 0
  have q1 : (derivative^[1] Q).eval (φ t) = a 1 := hQ 1
  have q2 : (derivative^[2] Q).eval (φ t) = a 2 := hQ 2
  have q3 : (derivative^[3] Q).eval (φ t) = a 3 := hQ 3
  fin_cases m
  · show polyJet Q φ 0 t = j 0
    simp only [polyJet]
    rw [q0, h0]
  · show polyJet Q φ 1 t = j 1
    simp only [polyJet]
    rw [q1, h1]
  · show polyJet Q φ 2 t = j 2
    simp only [polyJet]
    rw [q1, q2, h2]
  · show polyJet Q φ 3 t = j 3
    simp only [polyJet]
    rw [q1, q2, q3, h3]

/-- **Richness of the polynomial perturbation fields.**  Given `k` curves in 3-space of class `C³`
near parameters `t l`, passing through `k` distinct points with nonzero velocities there, and
arbitrary vectors `J l m` of the plane, there is a polynomial field `pertField S D p` whose
composition with the `l`-th curve has `J l 0`, `J l 1`, `J l 2`, `J l 3` as its derivatives of
order `0`, `1`, `2`, `3` at `t l`, for every `l`; it suffices that `S > 2 (k(k-1)/2 + k)` and
`D + 1 ≥ 4 k`. -/
theorem exists_pertField_jets {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S) (hD : 4 * k ≤ D + 1)
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) (t : Fin k → ℝ)
    (hγ : ∀ l, ContDiffAt ℝ 3 (γ l) (t l)) (hinj : Function.Injective fun l => γ l (t l))
    (hder : ∀ l, deriv (γ l) (t l) ≠ 0) (J : Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    ∃ p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2),
      ∀ l (m : Fin 4), iteratedDeriv m (fun τ => pertField S D p (γ l τ)) (t l) = J l m := by
  classical
  set A : Finset ((Fin k × Fin k) ⊕ Fin k) :=
    (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).disjSum Finset.univ with hA
  set w : (Fin k × Fin k) ⊕ Fin k → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim (fun p => γ p.1 (t p.1) - γ p.2 (t p.2)) (fun l => deriv (γ l) (t l)) with hw
  have hAcard : A.card = k.choose 2 + k := by
    rw [hA, Finset.card_disjSum, Fintype.card_product_filter_lt, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fin]
  have hwne : ∀ a ∈ A, w a ≠ 0 := by
    rintro (⟨l, l'⟩ | l) ha
    · have hlt : l < l' := by simpa [hA] using ha
      intro h0
      exact hlt.ne (hinj (sub_eq_zero.1 h0))
    · exact hder l
  obtain ⟨s₀, hs₀, hsep⟩ := exists_sepFun_ne_zero A w hwne (by rw [hAcard]; exact hS)
  have hsepT : ∀ l, sepFun s₀ (deriv (γ l) (t l)) ≠ 0 := fun l =>
    hsep (Sum.inr l) (by simp [hA])
  have hsepP : ∀ l l', l < l' → sepFun s₀ (γ l (t l)) ≠ sepFun s₀ (γ l' (t l')) := by
    intro l l' hlt h
    refine hsep (Sum.inl (l, l')) (by simp [hA, hlt]) ?_
    simp only [hw, Sum.elim_inl]
    rw [sepFun_sub, h, sub_self]
  set φ : Fin k → ℝ → ℝ := fun l τ => sepFun s₀ (γ l τ) with hφ
  set y : Fin k → ℝ := fun l => sepFun s₀ (γ l (t l)) with hy
  have hyinj : Function.Injective y := by
    intro l l' h
    rcases lt_trichotomy l l' with hlt | heq | hgt
    · exact absurd h (hsepP l l' hlt)
    · exact heq
    · exact absurd h.symm (hsepP l' l hgt)
  have hφcd : ∀ l, ContDiffAt ℝ 3 (φ l) (t l) := by
    intro l
    have hfun : φ l = fun τ => sepFunL s₀ (γ l τ) := by
      funext τ
      rw [sepFunL_apply]
    rw [hfun]
    exact (sepFunL s₀).contDiff.contDiffAt.comp (t l) (hγ l)
  have hφd : ∀ l, deriv (φ l) (t l) ≠ 0 := by
    intro l
    have hd : DifferentiableAt ℝ (γ l) (t l) := (hγ l).differentiableAt (by norm_num)
    have hfun : φ l = fun τ => sepFunL s₀ (γ l τ) := by
      funext τ
      rw [sepFunL_apply]
    have h1 : HasDerivAt (φ l) (sepFunL s₀ (deriv (γ l) (t l))) (t l) := by
      rw [hfun]
      exact (sepFunL s₀).hasFDerivAt.comp_hasDerivAt (t l) hd.hasDerivAt
    rw [h1.deriv, sepFunL_apply]
    exact hsepT l
  have hsolve : ∀ (l : Fin k) (c : Fin 2), ∃ a : Fin 4 → ℝ, a 0 = J l 0 c ∧
      a 1 * deriv (φ l) (t l) = J l 1 c ∧
      a 2 * deriv (φ l) (t l) ^ 2 + a 1 * deriv (deriv (φ l)) (t l) = J l 2 c ∧
      a 3 * deriv (φ l) (t l) ^ 3 + 3 * (a 2 * deriv (φ l) (t l) * deriv (deriv (φ l)) (t l))
        + a 1 * deriv (deriv (deriv (φ l))) (t l) = J l 3 c := fun l c =>
    exists_jet_solve _ _ _ (hφd l) fun m => J l m c
  choose a ha0 ha1 ha2 ha3 using hsolve
  have hherm : ∀ c : Fin 2, ∃ Q : ℝ[X], Q.degree < (4 * k : ℕ) ∧
      ∀ l (m : Fin 4), (derivative^[(m : ℕ)] Q).eval (y l) = a l c m := fun c =>
    exists_polynomial_iterate_derivative_eval_eq hyinj fun l => a l c
  choose Q hQdeg hQ using hherm
  have hQnat : ∀ c, (Q c).natDegree < D + 1 := by
    intro c
    by_cases h0 : Q c = 0
    · simp [h0]
    · exact lt_of_lt_of_le ((natDegree_lt_iff_degree_lt h0).2 (hQdeg c)) hD
  refine ⟨fun s m => if (s : ℕ) = s₀ then
    ∑ c, (Q c).coeff m • EuclideanSpace.single c (1 : ℝ) else 0, fun l m => ?_⟩
  obtain ⟨U, hUo, htU, h1, h2, h3⟩ := exists_isOpen_hasDerivAt_of_contDiffAt (hφcd l)
  set G : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun n τ =>
    ∑ c, polyJet (Q c) (φ l) n τ • EuclideanSpace.single c (1 : ℝ) with hG
  have hG0 : (fun τ => pertField S D (fun s m => if (s : ℕ) = s₀ then
      ∑ c, (Q c).coeff m • EuclideanSpace.single c (1 : ℝ) else 0) (γ l τ)) = G 0 := by
    funext τ
    rw [pertField_polynomial hs₀ Q hQnat]
    rfl
  have hGd : ∀ n < 3, ∀ τ ∈ U, HasDerivAt (G n) (G (n + 1) τ) τ := by
    intro n hn τ hτ
    exact HasDerivAt.fun_sum fun c _ =>
      (hasDerivAt_polyJet (Q c) (h1 τ hτ) (h2 τ hτ) (h3 τ hτ) n hn).smul_const _
  rw [hG0, iteratedDeriv_eq_of_hasDerivAt hUo G 3 hGd m (by omega) (t l) htU]
  have hval : ∀ c, polyJet (Q c) (φ l) m (t l) = J l m c := fun c =>
    polyJet_eq_of_eval (φ := φ l) (t := t l) (j := fun m => J l m c) (hQ c l) (ha0 l c) (ha1 l c) (ha2 l c) (ha3 l c) m
  simp only [hG, hval]
  ext c
  fin_cases c <;> simp [Fin.sum_univ_two]

/-- The field `pertField S D p` is additive in the coefficients `p`. -/
theorem pertField_add (S D : ℕ) (p q : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    pertField S D (p + q) x = pertField S D p x + pertField S D q x := by
  simp [pertField, smul_add, Finset.sum_add_distrib]

/-- The field `pertField S D p` is homogeneous in the coefficients `p`. -/
theorem pertField_smul (S D : ℕ) (c : ℝ) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : pertField S D (c • p) x = c • pertField S D p x := by
  simp [pertField, Finset.smul_sum, smul_comm c]

/-- The field `pertField S D p` at the point `x` is a smooth function of the pair `(p, x)`. -/
theorem contDiff_pertField (S D : ℕ) :
    ContDiff ℝ ∞ fun q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => pertField S D q.1 q.2 := by
  unfold pertField
  refine ContDiff.sum fun s _ => ContDiff.sum fun m _ => ContDiff.fun_smul ?_ ?_
  · have h : ContDiff ℝ ∞ fun q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 3) => sepFunL s q.2 := (sepFunL s).contDiff.comp contDiff_snd
    simp only [sepFunL_apply] at h
    exact h.pow m
  · exact (contDiff_apply_apply ℝ (EuclideanSpace ℝ (Fin 2)) s m).comp contDiff_fst

/-- The field `pertField S D p` is a smooth map of 3-space to the plane. -/
theorem contDiff_pertField_right (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => pertField S D p x := by
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (p, x) :=
    ContDiff.prodMk contDiff_const contDiff_id
  have h2 := ContDiff.comp (g := fun q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => pertField S D q.1 q.2) (contDiff_pertField S D) h
  exact h2

/-- **Richness, as a surjectivity statement.**  Under the hypotheses of
`Reidemeister.Smooth.exists_pertField_jets`, the map which sends the coefficients `p` to the
derivatives of order at most three, along the curves and at the given parameters, of the field
`pertField S D p` is onto. -/
theorem surjective_pertField_jets {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S)
    (hD : 4 * k ≤ D + 1) (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) (t : Fin k → ℝ)
    (hγ : ∀ l, ContDiffAt ℝ 3 (γ l) (t l)) (hinj : Function.Injective fun l => γ l (t l))
    (hder : ∀ l, deriv (γ l) (t l) ≠ 0) :
    Function.Surjective fun (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (l : Fin k)
      (m : Fin 4) => iteratedDeriv m (fun τ => pertField S D p (γ l τ)) (t l) := by
  intro J
  obtain ⟨p, hp⟩ := exists_pertField_jets hS hD γ t hγ hinj hder J
  exact ⟨p, funext fun l => funext fun m => hp l m⟩

end Reidemeister.Smooth


end

section

/-
Transversality for systems of equations on the jets of a perturbed family of plane curves.
-/

/-!
# Multi-jet transversality for a perturbed family of plane curves

Let `F u i t` be a smooth family of curves in space and `c u i t` a smooth family of plane curves
(in the applications, a projection of `F`).  The family `c` is perturbed by the polynomial fields
of `Canon/Lemmas/Reidemeister/Smooth/Richness.lean`,

`pertCurve S D θ F c p u i t = c u i t + θ u i t • pertField S D p (F u i t)`,

with coefficient vector `p` and a smooth damping function `θ` of the time `u`, the component `i`
and the parameter `t`.  This file proves that a system of equations on the derivatives of order at
most three of the perturbed curves at `k` points is, for almost every `p`, as regular as its
number of equations allows, at all families of points which are good for the perturbation: the
damping function and the velocities of the space curves do not vanish at them, and the
corresponding points of the space curves are pairwise distinct.  Nothing global is assumed of the
space curves, so the results apply to closed curves and to arcs alike.

## Main definitions

* `Reidemeister.Smooth.pertCurve`: the perturbed family.
* `Reidemeister.Smooth.jets c κ (u, τ)`: the derivatives `iteratedDeriv m (c u (κ l)) (τ l)`,
  `m ≤ 3`, at the `k` parameter points `(κ l, τ l)`.
* `Reidemeister.Smooth.GoodPts`: the families of parameter points which are good for the
  perturbation.
* `Reidemeister.Smooth.jetDomain`: the open set of coefficients, times and parameters at which
  the points are good and the jets lie in a given open set `W`.
* `Reidemeister.Smooth.detSystem Λ A B`: a system with a linear part `Λ` and equations
  `planeDet (A r J) (B r J) = 0`.
* `Reidemeister.Smooth.prodSystem`: two systems on two families of points.

## Main results

* `Reidemeister.Smooth.surjective_jetsPert`: the jets of the damped perturbation field at good
  points are arbitrary (richness and the Leibniz rule).
* `Reidemeister.Smooth.surjective_fderiv_inl_jetSystem`: where the derivative of the system in the
  jets is onto, so is its partial derivative in the coefficients `p`.
* `Reidemeister.Smooth.ae_nondegenerate_jetSystem`, `Reidemeister.Smooth.ae_ne_zero_jetSystem`:
  with `k + 1` equations almost every `p` has only nondegenerate zeros, with more equations none.
* `Reidemeister.Smooth.surjective_fderiv_detSystem`, `ae_nondegenerate_detSystem`,
  `ae_ne_zero_detSystem`: the same for systems with determinant equations whose linear data are
  independent.
* `Reidemeister.Smooth.ae_not_simultaneous`: generically two systems have no zeros at the same
  time on two families of points which together are good.
* `Reidemeister.Smooth.GenericJetsOn`, `Reidemeister.Smooth.ae_genericJetsOn`: the list of generic
  properties (nondegenerate cusps, tangencies and triple points; nothing worse; one at a time)
  at the families of points singled out by a predicate, and the theorem that almost every
  perturbation has them at the good families.
* `Reidemeister.Smooth.GenericJets`, `Reidemeister.Smooth.ae_genericJets`: the case of closed
  embedded curves and a damping function of the time alone, in terms of points of the circles.
-/

open scoped BigOperators Topology ContDiff
open Set Filter MeasureTheory Diagram

namespace Reidemeister.Smooth

section Calculus

variable {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The derivative in the last variable of a jointly smooth map is jointly smooth. -/
theorem contDiff_deriv_uncurry {f : Q → ℝ → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun q t => deriv (f q) t) := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (z : Q × ℝ) (t : ℝ) => f z.1 t) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : Q × ℝ => fderiv ℝ (f z.1) z.2 1 :=
    ContDiff.fderiv_apply (m := ∞) (n := ∞) h1 contDiff_snd contDiff_const (by simp)
  have h3 : (Function.uncurry fun q t => deriv (f q) t) =
      fun z : Q × ℝ => fderiv ℝ (f z.1) z.2 1 := by
    funext z
    rfl
  rw [h3]
  exact h2

/-- The iterated derivatives in the last variable of a jointly smooth map are jointly smooth. -/
theorem contDiff_iteratedDeriv_uncurry {f : Q → ℝ → E} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (m : ℕ) : ContDiff ℝ ∞ (Function.uncurry fun q t => iteratedDeriv m (f q) t) := by
  induction m generalizing f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih =>
    have h := ih (contDiff_deriv_uncurry hf)
    have h3 : (Function.uncurry fun q t => iteratedDeriv (m + 1) (f q) t) =
        Function.uncurry fun q t => iteratedDeriv m (fun s => deriv (f q) s) t := by
      funext z
      simp only [Function.uncurry]
      rw [iteratedDeriv_succ']
    rw [h3]
    exact h

end Calculus

variable {ι : Type*}

/-- The family of plane curves `c` perturbed by the polynomial field with coefficients `p`,
evaluated along the family of space curves `F` and damped by the function `θ` of the time, the
component and the parameter. -/
noncomputable def pertCurve (S D : ℕ) (θ : ℝ → ι → ℝ → ℝ)
    (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2))
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  c u i t + θ u i t • pertField S D p (F u i t)

/-- The derivatives of order at most three of the curves of a family of plane curves `c` at the
time `x.1`, on the components `κ l` and at the parameters `x.2 l`. -/
noncomputable def jets (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)) {k : ℕ} (κ : Fin k → ι)
    (x : ℝ × (Fin k → ℝ)) : Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  fun l m => iteratedDeriv m (c x.1 (κ l)) (x.2 l)

/-- The derivatives of order at most three, along the curves of the family `F` of space curves,
of the perturbation field with coefficients `p` damped by the function `θ`. -/
noncomputable def jetsPert (S D : ℕ) (θ : ℝ → ι → ℝ → ℝ)
    (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)) {k : ℕ} (κ : Fin k → ι) (x : ℝ × (Fin k → ℝ))
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) :
    Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  fun l m => iteratedDeriv m
    (fun t => θ x.1 (κ l) t • pertField S D p (F x.1 (κ l) t)) (x.2 l)

/-- A curve of a jointly smooth family is smooth. -/
theorem contDiff_of_contDiff_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2) (u : ℝ) :
    ContDiff ℝ ∞ (f u) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

/-- The perturbation field along a curve of a jointly smooth family is a smooth curve. -/
theorem contDiff_pertField_comp (S D : ℕ) {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) :
    ContDiff ℝ ∞ fun t => pertField S D p (F u i t) :=
  (contDiff_pertField_right S D p).comp
    (contDiff_of_contDiff_uncurry (f := fun u t => F u i t) (hF i) u)

/-- The damped perturbation field along a curve of a jointly smooth family is a smooth curve. -/
theorem contDiff_smul_pertField_comp (S D : ℕ) {θ : ℝ → ι → ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) :
    ContDiff ℝ ∞ fun t => θ u i t • pertField S D p (F u i t) :=
  (contDiff_of_contDiff_uncurry (f := fun u t => θ u i t) (hθ i) u).smul
    (contDiff_pertField_comp S D hF p u i)

/-- The jets of the damped perturbation field are additive in the coefficients. -/
theorem jetsPert_add (S D : ℕ) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2) {k : ℕ} (κ : Fin k → ι)
    (x : ℝ × (Fin k → ℝ)) (p q : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) :
    jetsPert S D θ F κ x (p + q) = jetsPert S D θ F κ x p + jetsPert S D θ F κ x q := by
  funext l m
  simp only [jetsPert, Pi.add_apply]
  have h : (fun t => θ x.1 (κ l) t • pertField S D (p + q) (F x.1 (κ l) t)) =
      (fun t => θ x.1 (κ l) t • pertField S D p (F x.1 (κ l) t)) +
        fun t => θ x.1 (κ l) t • pertField S D q (F x.1 (κ l) t) := by
    funext t
    rw [Pi.add_apply, pertField_add, smul_add]
  rw [h]
  exact iteratedDeriv_add
    (contDiff_infty.1 (contDiff_smul_pertField_comp S D hθ hF p x.1 (κ l)) m).contDiffAt
    (contDiff_infty.1 (contDiff_smul_pertField_comp S D hθ hF q x.1 (κ l)) m).contDiffAt

/-- The jets of the damped perturbation field are homogeneous in the coefficients. -/
theorem jetsPert_smul (S D : ℕ) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2) {k : ℕ} (κ : Fin k → ι)
    (x : ℝ × (Fin k → ℝ)) (a : ℝ) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) :
    jetsPert S D θ F κ x (a • p) = a • jetsPert S D θ F κ x p := by
  funext l m
  simp only [jetsPert, Pi.smul_apply]
  have h : (fun t => θ x.1 (κ l) t • pertField S D (a • p) (F x.1 (κ l) t)) =
      a • fun t => θ x.1 (κ l) t • pertField S D p (F x.1 (κ l) t) := by
    funext t
    rw [Pi.smul_apply, pertField_smul, smul_comm]
  rw [h]
  exact iteratedDeriv_const_smul
    (contDiff_infty.1 (contDiff_smul_pertField_comp S D hθ hF p x.1 (κ l)) m).contDiffAt a

/-- The jets of the perturbed family are the jets of the family plus the jets of the damped
perturbation field. -/
theorem jets_pertCurve (S D : ℕ) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) {k : ℕ} (κ : Fin k → ι)
    (x : ℝ × (Fin k → ℝ)) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) :
    jets (pertCurve S D θ F c p) κ x = jets c κ x + jetsPert S D θ F κ x p := by
  funext l m
  simp only [jets, jetsPert, Pi.add_apply]
  have h : pertCurve S D θ F c p x.1 (κ l) =
      c x.1 (κ l) + fun t => θ x.1 (κ l) t • pertField S D p (F x.1 (κ l) t) := by
    funext t
    rfl
  have h1 : ContDiffAt ℝ (m : ℕ) (fun t => θ x.1 (κ l) t • pertField S D p (F x.1 (κ l) t))
      (x.2 l) :=
    (contDiff_infty.1 (contDiff_smul_pertField_comp S D hθ hF p x.1 (κ l)) m).contDiffAt
  have h2 : ContDiffAt ℝ (m : ℕ) (c x.1 (κ l)) (x.2 l) :=
    (contDiff_infty.1 (contDiff_of_contDiff_uncurry (f := fun u t => c u (κ l) t) (hc (κ l)) x.1)
      m).contDiffAt
  rw [h, iteratedDeriv_add h2 h1]

/-- **Leibniz rule** for the iterated derivatives of the product of a scalar function and a
vector valued function. -/
theorem iteratedDeriv_smul_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} {g : ℝ → E} {t : ℝ} {n : ℕ} (hw : ContDiffAt ℝ n w t)
    (hg : ContDiffAt ℝ n g t) :
    iteratedDeriv n (fun s => w s • g s) t = ∑ i ∈ Finset.range (n + 1),
      n.choose i • iteratedDeriv i w t • iteratedDeriv (n - i) g t := by
  have h := iteratedDerivWithin_smul (Set.mem_univ t) uniqueDiffOn_univ hw.contDiffWithinAt
    hg.contDiffWithinAt
  rw [iteratedDerivWithin_univ] at h
  simp only [iteratedDerivWithin_univ] at h
  exact h

/-- A triangular system of the shape of the Leibniz rule, with nonzero diagonal, can be
solved. -/
theorem exists_leibniz_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℕ → ℝ)
    (h0 : a 0 ≠ 0) (J : ℕ → E) (N : ℕ) :
    ∃ J' : ℕ → E, ∀ m < N,
      ∑ i ∈ Finset.range (m + 1), m.choose i • a i • J' (m - i) = J m := by
  induction N with
  | zero => exact ⟨fun _ => 0, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ N ih =>
    obtain ⟨J', hJ'⟩ := ih
    let v : E := (a 0)⁻¹ • (J N - ∑ i ∈ Finset.range N,
      N.choose (i + 1) • a (i + 1) • J' (N - (i + 1)))
    refine ⟨Function.update J' N v, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · rw [← hJ' m hlt]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.update_of_ne (by omega)]
    · rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero, Function.update_self, one_smul]
      have h1 : ∀ i ∈ Finset.range m, m.choose (i + 1) • a (i + 1) •
          Function.update J' m v (m - (i + 1)) =
          m.choose (i + 1) • a (i + 1) • J' (m - (i + 1)) := by
        intro i hi
        rw [Function.update_of_ne (by have := Finset.mem_range.1 hi; omega)]
      rw [Finset.sum_congr rfl h1]
      simp only [v]
      rw [smul_inv_smul₀ h0]
      abel

/-- The `k` parameter points `(κ l, x.2 l)` of the curves at the time `x.1` are good for the
perturbation: the damping function does not vanish at them, the velocities of the space curves
do not vanish at them, and the corresponding points of the space curves are pairwise distinct. -/
def GoodPts (θ : ℝ → ι → ℝ → ℝ) (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)) {k : ℕ}
    (κ : Fin k → ι) (x : ℝ × (Fin k → ℝ)) : Prop :=
  (∀ l, θ x.1 (κ l) (x.2 l) ≠ 0) ∧ (∀ l, deriv (F x.1 (κ l)) (x.2 l) ≠ 0) ∧
    ∀ l l', l ≠ l' → F x.1 (κ l) (x.2 l) ≠ F x.1 (κ l') (x.2 l')

/-- **The damped perturbation moves the jets at good points independently.**  At good points the
map which sends the coefficients `p` to the jets of the damped perturbation field is onto: by
richness the jets of the field itself are arbitrary, and by the Leibniz rule the jets of the
damped field are obtained from them by a triangular transformation with nonzero diagonal. -/
theorem surjective_jetsPert {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S) (hD : 4 * k ≤ D + 1)
    {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2) {κ : Fin k → ι}
    {x : ℝ × (Fin k → ℝ)} (hx : GoodPts θ F κ x) :
    Function.Surjective (jetsPert S D θ F κ x) := by
  obtain ⟨hθ0, hder, hdist⟩ := hx
  intro J
  have hsol : ∀ l, ∃ J' : ℕ → EuclideanSpace ℝ (Fin 2), ∀ m < 4,
      ∑ i ∈ Finset.range (m + 1), m.choose i •
        iteratedDeriv i (θ x.1 (κ l)) (x.2 l) • J' (m - i) =
        if h : m < 4 then J l ⟨m, h⟩ else 0 := fun l =>
    exists_leibniz_solution (fun i => iteratedDeriv i (θ x.1 (κ l)) (x.2 l))
      (by simpa using hθ0 l) _ 4
  choose J' hJ' using hsol
  have hinj' : Function.Injective fun l => F x.1 (κ l) (x.2 l) := by
    intro l l' hll
    by_contra hne
    exact hdist l l' hne hll
  obtain ⟨p, hp⟩ := surjective_pertField_jets hS hD (fun l => F x.1 (κ l)) x.2
    (fun l => (contDiff_of_contDiff_uncurry (f := fun u t => F u (κ l) t) (hF (κ l))
      x.1).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hinj' hder
    (fun l m => J' l m)
  refine ⟨p, ?_⟩
  funext l m
  have hwm : ContDiffAt ℝ ((m : ℕ) : ℕ) (θ x.1 (κ l)) (x.2 l) :=
    (contDiff_infty.1 (contDiff_of_contDiff_uncurry (f := fun u t => θ u (κ l) t) (hθ (κ l))
      x.1) m).contDiffAt
  have hgm : ContDiffAt ℝ ((m : ℕ) : ℕ) (fun t => pertField S D p (F x.1 (κ l) t)) (x.2 l) :=
    (contDiff_infty.1 (contDiff_pertField_comp S D hF p x.1 (κ l)) m).contDiffAt
  have hm4 : (m : ℕ) < 4 := m.2
  have h1 := hJ' l m hm4
  rw [dif_pos hm4] at h1
  simp only [jetsPert]
  rw [iteratedDeriv_smul_eq_sum hwm hgm, ← h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi4 : (m : ℕ) - i < 4 := lt_of_le_of_lt (Nat.sub_le _ _) hm4
  have h2 := congrFun (congrFun hp l) ⟨(m : ℕ) - i, hi4⟩
  simp only at h2
  rw [h2]

/-- The perturbed family is jointly smooth in the coefficients, the time and the parameter. -/
theorem contDiff_pertCurve (S D : ℕ) {θ : ℝ → ι → ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (i : ι) :
    ContDiff ℝ ∞ (Function.uncurry fun (q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ)
      (t : ℝ) => pertCurve S D θ F c q.1 q.2 i t) := by
  have hut : ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      ((z.1.2, z.2) : ℝ × ℝ) := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have h1 : ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      c z.1.2 i z.2 := (hc i).comp hut
  have h2 : ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      θ z.1.2 i z.2 := (hθ i).comp hut
  have hFz : ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      F z.1.2 i z.2 := (hF i).comp hut
  have hpz : ContDiff ℝ ∞ fun z : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
      z.1.1 := contDiff_fst.comp contDiff_fst
  have h3 := (contDiff_pertField S D).comp (hpz.prodMk hFz)
  exact h1.add (h2.smul h3)

/-- The jets of the perturbed family are jointly smooth in the coefficients, the time and the
parameters. -/
theorem contDiff_jets_pertCurve (S D : ℕ) {θ : ℝ → ι → ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) {k : ℕ} (κ : Fin k → ι) :
    ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × (ℝ × (Fin k → ℝ)) =>
      jets (pertCurve S D θ F c z.1) κ z.2 := by
  refine contDiff_pi.2 fun l => contDiff_pi.2 fun m => ?_
  have h := contDiff_iteratedDeriv_uncurry (contDiff_pertCurve S D hθ hF hc (κ l)) m
  have h2 : ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      (ℝ × (Fin k → ℝ)) => (((z.1, z.2.1), z.2.2 l) :
        ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      ((contDiff_apply ℝ ℝ l).comp (contDiff_snd.comp contDiff_snd))
  exact h.comp h2

/-- The set of good families of `k` parameter points is open. -/
theorem isOpen_setOf_goodPts {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2) {k : ℕ} (κ : Fin k → ι) :
    IsOpen {x : ℝ × (Fin k → ℝ) | GoodPts θ F κ x} := by
  have hpt : ∀ l : Fin k, Continuous fun x : ℝ × (Fin k → ℝ) => ((x.1, x.2 l) : ℝ × ℝ) :=
    fun l => continuous_fst.prodMk ((continuous_apply l).comp continuous_snd)
  have h1 : IsOpen {x : ℝ × (Fin k → ℝ) | ∀ l, θ x.1 (κ l) (x.2 l) ≠ 0} := by
    have e : {x : ℝ × (Fin k → ℝ) | ∀ l, θ x.1 (κ l) (x.2 l) ≠ 0} =
        ⋂ l, {x : ℝ × (Fin k → ℝ) | θ x.1 (κ l) (x.2 l) ≠ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_ne_fun ((hθ (κ l)).continuous.comp (hpt l)) continuous_const
  have h2 : IsOpen {x : ℝ × (Fin k → ℝ) | ∀ l, deriv (F x.1 (κ l)) (x.2 l) ≠ 0} := by
    have e : {x : ℝ × (Fin k → ℝ) | ∀ l, deriv (F x.1 (κ l)) (x.2 l) ≠ 0} =
        ⋂ l, {x : ℝ × (Fin k → ℝ) | deriv (F x.1 (κ l)) (x.2 l) ≠ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    refine isOpen_iInter_of_finite fun l => ?_
    have hd := (contDiff_deriv_uncurry (f := fun u t => F u (κ l) t) (hF (κ l))).continuous
    exact isOpen_ne_fun (hd.comp (hpt l)) continuous_const
  have h3 : IsOpen {x : ℝ × (Fin k → ℝ) |
      ∀ l l', l ≠ l' → F x.1 (κ l) (x.2 l) ≠ F x.1 (κ l') (x.2 l')} := by
    have e : {x : ℝ × (Fin k → ℝ) |
        ∀ l l', l ≠ l' → F x.1 (κ l) (x.2 l) ≠ F x.1 (κ l') (x.2 l')} =
        ⋂ l, ⋂ l', {x : ℝ × (Fin k → ℝ) |
          l ≠ l' → F x.1 (κ l) (x.2 l) ≠ F x.1 (κ l') (x.2 l')} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    refine isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun l' => ?_
    by_cases hll : l = l'
    · have e' : {x : ℝ × (Fin k → ℝ) |
          l ≠ l' → F x.1 (κ l) (x.2 l) ≠ F x.1 (κ l') (x.2 l')} = Set.univ := by
        ext x
        simp [hll]
      rw [e']
      exact isOpen_univ
    · have e' : {x : ℝ × (Fin k → ℝ) |
          l ≠ l' → F x.1 (κ l) (x.2 l) ≠ F x.1 (κ l') (x.2 l')} =
          {x : ℝ × (Fin k → ℝ) | F x.1 (κ l) (x.2 l) ≠ F x.1 (κ l') (x.2 l')} := by
        ext x
        simp [hll]
      rw [e']
      exact isOpen_ne_fun ((hF (κ l)).continuous.comp (hpt l))
        ((hF (κ l')).continuous.comp (hpt l'))
  exact h1.inter (h2.inter h3)

/-- The domain of a system of equations on the jets of the perturbed family at `k` points: the
`k` points are good for the perturbation, and the jets lie in the set `W`. -/
def jetDomain (S D : ℕ) (θ : ℝ → ι → ℝ → ℝ) (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)) {k : ℕ} (κ : Fin k → ι)
    (W : Set (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2))) :
    Set ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × (ℝ × (Fin k → ℝ))) :=
  {z | GoodPts θ F κ z.2 ∧ jets (pertCurve S D θ F c z.1) κ z.2 ∈ W}

/-- The domain of a system of equations on jets is open. -/
theorem isOpen_jetDomain (S D : ℕ) {θ : ℝ → ι → ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) {k : ℕ} (κ : Fin k → ι)
    {W : Set (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) :
    IsOpen (jetDomain S D θ F c κ W) := by
  have h1 : IsOpen ((fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      (ℝ × (Fin k → ℝ)) => z.2) ⁻¹' {x | GoodPts θ F κ x}) :=
    (isOpen_setOf_goodPts hθ hF κ).preimage continuous_snd
  have h3 : IsOpen ((fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      (ℝ × (Fin k → ℝ)) => jets (pertCurve S D θ F c z.1) κ z.2) ⁻¹' W) :=
    hW.preimage (contDiff_jets_pertCurve S D hθ hF hc κ).continuous
  exact h1.inter h3

/-- A system of equations on the jets of the perturbed family at `k` points, as a function of the
coefficients of the perturbation, the time and the `k` parameters. -/
noncomputable def jetSystem (S D : ℕ) (θ : ℝ → ι → ℝ → ℝ)
    (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (κ : Fin k → ι) {Y : Type*} (Ψ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y)
    (z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × (ℝ × (Fin k → ℝ))) : Y :=
  Ψ (jets (pertCurve S D θ F c z.1) κ z.2)

/-- A system of equations on jets that is smooth on `W` is smooth on its domain. -/
theorem contDiffOn_jetSystem (S D : ℕ) {θ : ℝ → ι → ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) {k : ℕ} (κ : Fin k → ι)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ψ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y}
    {W : Set (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2))} (hΨ : ContDiffOn ℝ ∞ Ψ W) :
    ContDiffOn ℝ ∞ (jetSystem S D θ F c κ Ψ) (jetDomain S D θ F c κ W) :=
  hΨ.comp (contDiff_jets_pertCurve S D hθ hF hc κ).contDiffOn fun _ hz => hz.2

/-- **Richness gives transversality.**  At a point of the domain of a system of equations on jets
where the derivative of the system with respect to the jets is onto, the partial derivative of
the system with respect to the coefficients of the perturbation is onto: the jets at good points
can be moved independently by the perturbation. -/
theorem surjective_fderiv_inl_jetSystem {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S)
    (hD : 4 * k ≤ D + 1) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (κ : Fin k → ι)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ψ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y}
    {W : Set (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hΨ : ContDiffOn ℝ ∞ Ψ W)
    {z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × (ℝ × (Fin k → ℝ))}
    (hz : z ∈ jetDomain S D θ F c κ W)
    (hsurj : Function.Surjective (fderiv ℝ Ψ (jets (pertCurve S D θ F c z.1) κ z.2))) :
    Function.Surjective (fderiv ℝ (jetSystem S D θ F c κ Ψ) z ∘L
      ContinuousLinearMap.inl ℝ (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
        (ℝ × (Fin k → ℝ))) := by
  obtain ⟨p, x⟩ := z
  obtain ⟨hgood, hJW⟩ := hz
  -- the linear part of the jets in the coefficients
  let L : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.toContinuousLinearMap (IsLinearMap.mk' (jetsPert S D θ F κ x)
      ⟨jetsPert_add S D hθ hF κ x, jetsPert_smul S D hθ hF κ x⟩)
  have hL : ∀ q, L q = jetsPert S D θ F κ x q := fun q => rfl
  have hLsurj : Function.Surjective L := surjective_jetsPert hS hD hθ hF hgood
  -- the jets are affine in the coefficients
  have hA : HasFDerivAt (fun q : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2) =>
      jets (pertCurve S D θ F c q) κ x) L p := by
    have h1 : (fun q : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2) =>
        jets (pertCurve S D θ F c q) κ x) = fun q => jets c κ x + L q := by
      funext q
      rw [jets_pertCurve S D hθ hF hc κ x q, hL]
    rw [h1]
    exact L.hasFDerivAt.const_add (jets c κ x)
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (jets (pertCurve S D θ F c p) κ x))
      (jets (pertCurve S D θ F c p) κ x) :=
    ((hΨ.contDiffAt (hW.mem_nhds hJW)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2) =>
      jetSystem S D θ F c κ Ψ (q, x))
      ((fderiv ℝ Ψ (jets (pertCurve S D θ F c p) κ x)).comp L) p :=
    hΨd.comp p hA
  have hg : HasFDerivAt (jetSystem S D θ F c κ Ψ) (fderiv ℝ (jetSystem S D θ F c κ Ψ) (p, x))
      (p, x) :=
    (((contDiffOn_jetSystem S D hθ hF hc κ hΨ).contDiffAt
      ((isOpen_jetDomain S D hθ hF hc κ hW).mem_nhds ⟨hgood, hJW⟩)).differentiableAt
        (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2) =>
      jetSystem S D θ F c κ Ψ (q, x))
      ((fderiv ℝ (jetSystem S D θ F c κ Ψ) (p, x)).comp
        (ContinuousLinearMap.inl ℝ (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
          (ℝ × (Fin k → ℝ)))) p :=
    HasFDerivAt.comp (g := jetSystem S D θ F c κ Ψ) p hg (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x)
  rw [h2.unique h1]
  have hsurj' : Function.Surjective (fderiv ℝ Ψ (jets (pertCurve S D θ F c p) κ x)) := hsurj
  exact hsurj'.comp hLsurj

/-- The space of times and `k` parameters has dimension `k + 1`. -/
theorem finrank_time_params (k : ℕ) : Module.finrank ℝ (ℝ × (Fin k → ℝ)) = k + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]

/-- **Generic nondegeneracy of a square system.**  Let `Ψ` be a system of `k + 1` equations on
the jets at `k` points, smooth on the open set `W` and with onto derivative at each of its zeros
in `W`.  For almost every coefficient vector `p` of the perturbation, every zero of the system
along the perturbed family, at `k` good points and with jets in `W`, is nondegenerate: the
derivative of the system with respect to the time and the `k` parameters is injective there. -/
theorem ae_nondegenerate_jetSystem {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S)
    (hD : 4 * k ≤ D + 1) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (κ : Fin k → ι)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hY : Module.finrank ℝ Y = k + 1)
    {Ψ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y}
    {W : Set (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hΨ : ContDiffOn ℝ ∞ Ψ W)
    (hsurj : ∀ J ∈ W, Ψ J = 0 → Function.Surjective (fderiv ℝ Ψ J))
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ x, (p, x) ∈ jetDomain S D θ F c κ W →
      Ψ (jets (pertCurve S D θ F c p) κ x) = 0 →
      Function.Injective (fderiv ℝ (fun x => Ψ (jets (pertCurve S D θ F c p) κ x)) x) := by
  have hΩ := isOpen_jetDomain S D hθ hF hc κ hW
  have hg := contDiffOn_jetSystem S D hθ hF hc κ hΨ
  have h := ParamTransversality.ae_injective_fderiv_inr μ hΩ (hg.of_le (by simp))
    ((finrank_time_params k).trans hY.symm) fun z hz h0 =>
      surjective_fderiv_inl_jetSystem hS hD hθ hF hc κ hW hΨ hz (hsurj _ hz.2 h0)
  filter_upwards [h] with p hp x hx h0
  have h1 : HasFDerivAt (jetSystem S D θ F c κ Ψ) (fderiv ℝ (jetSystem S D θ F c κ Ψ) (p, x))
      (p, x) :=
    ((hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun x' : ℝ × (Fin k → ℝ) => jetSystem S D θ F c κ Ψ (p, x'))
      ((fderiv ℝ (jetSystem S D θ F c κ Ψ) (p, x)).comp
        (ContinuousLinearMap.inr ℝ (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
          (ℝ × (Fin k → ℝ)))) x :=
    HasFDerivAt.comp (g := jetSystem S D θ F c κ Ψ) x h1 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x)
  have h3 : fderiv ℝ (fun x => Ψ (jets (pertCurve S D θ F c p) κ x)) x =
      (fderiv ℝ (jetSystem S D θ F c κ Ψ) (p, x)).comp
        (ContinuousLinearMap.inr ℝ (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
          (ℝ × (Fin k → ℝ))) := h2.fderiv
  rw [h3]
  exact hp x hx h0

/-- **Generic absence of zeros of an overdetermined system.**  Let `Ψ` be a system of more than
`k + 1` equations on the jets at `k` points, smooth on the open set `W` and with onto derivative
at each of its zeros in `W`.  For almost every coefficient vector `p` of the perturbation, the
system has no zero along the perturbed family at `k` good points and with jets in `W`. -/
theorem ae_ne_zero_jetSystem {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S)
    (hD : 4 * k ≤ D + 1) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (κ : Fin k → ι)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hY : k + 1 < Module.finrank ℝ Y)
    {Ψ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y}
    {W : Set (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hΨ : ContDiffOn ℝ ∞ Ψ W)
    (hsurj : ∀ J ∈ W, Ψ J = 0 → Function.Surjective (fderiv ℝ Ψ J))
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ x, (p, x) ∈ jetDomain S D θ F c κ W →
      Ψ (jets (pertCurve S D θ F c p) κ x) ≠ 0 := by
  have hΩ := isOpen_jetDomain S D hθ hF hc κ hW
  have hg := contDiffOn_jetSystem S D hθ hF hc κ hΨ
  exact ParamTransversality.ae_ne_zero μ hΩ (hg.of_le (by simp))
    (lt_of_eq_of_lt (finrank_time_params k) hY) fun z hz h0 =>
      surjective_fderiv_inl_jetSystem hS hD hθ hF hc κ hW hΨ hz (hsurj _ hz.2 h0)

section DetSystem

variable {V Y₀ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y₀]
  [NormedSpace ℝ Y₀] {d : ℕ}

/-- A system of equations consisting of a linear part `Λ` and of `d` equations of the form
`planeDet (A r J) (B r J) = 0` with `A r`, `B r` linear. -/
noncomputable def detSystem (Λ : V →L[ℝ] Y₀) (A B : Fin d → V →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (J : V) : Y₀ × (Fin d → ℝ) :=
  (Λ J, fun r => planeDet (A r J) (B r J))

/-- The set on which a system with determinant equations is regular: in each determinant one of
the two vectors is nonzero. -/
def detDomain (A B : Fin d → V →L[ℝ] EuclideanSpace ℝ (Fin 2)) : Set V :=
  {J | ∀ r, A r J ≠ 0 ∨ B r J ≠ 0}

/-- The regular set of a system with determinant equations is open. -/
theorem isOpen_detDomain (A B : Fin d → V →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsOpen (detDomain A B) := by
  have h : detDomain A B = ⋂ r, ({J | A r J ≠ 0} ∪ {J | B r J ≠ 0}) := by
    ext J
    simp [detDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun r =>
    (isOpen_ne_fun (A r).continuous continuous_const).union
      (isOpen_ne_fun (B r).continuous continuous_const)

/-- The derivative of a system with determinant equations. -/
noncomputable def detSystemDeriv (Λ : V →L[ℝ] Y₀)
    (A B : Fin d → V →L[ℝ] EuclideanSpace ℝ (Fin 2)) (J : V) : V →L[ℝ] Y₀ × (Fin d → ℝ) :=
  Λ.prod (ContinuousLinearMap.pi fun r =>
    ((A r J) 0 • ((EuclideanSpace.proj (1 : Fin 2)).comp (B r)) +
      (B r J) 1 • ((EuclideanSpace.proj (0 : Fin 2)).comp (A r))) -
    ((A r J) 1 • ((EuclideanSpace.proj (0 : Fin 2)).comp (B r)) +
      (B r J) 0 • ((EuclideanSpace.proj (1 : Fin 2)).comp (A r))))

/-- The derivative of a system with determinant equations, evaluated. -/
theorem detSystemDeriv_apply (Λ : V →L[ℝ] Y₀)
    (A B : Fin d → V →L[ℝ] EuclideanSpace ℝ (Fin 2)) (J v : V) :
    detSystemDeriv Λ A B J v =
      (Λ v, fun r => planeDet (A r v) (B r J) + planeDet (A r J) (B r v)) := by
  refine Prod.ext rfl ?_
  funext r
  simp only [detSystemDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
    sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, planeDet]
  ring

/-- A system with determinant equations is differentiable, with the expected derivative. -/
theorem hasFDerivAt_detSystem (Λ : V →L[ℝ] Y₀)
    (A B : Fin d → V →L[ℝ] EuclideanSpace ℝ (Fin 2)) (J : V) :
    HasFDerivAt (detSystem Λ A B) (detSystemDeriv Λ A B J) J := by
  refine Λ.hasFDerivAt.prodMk (hasFDerivAt_pi.2 fun r => ?_)
  have hA : ∀ i : Fin 2, HasFDerivAt (fun J => (A r J) i)
      ((EuclideanSpace.proj i).comp (A r)) J := fun i =>
    ((EuclideanSpace.proj i).comp (A r)).hasFDerivAt
  have hB : ∀ i : Fin 2, HasFDerivAt (fun J => (B r J) i)
      ((EuclideanSpace.proj i).comp (B r)) J := fun i =>
    ((EuclideanSpace.proj i).comp (B r)).hasFDerivAt
  exact ((hA 0).mul (hB 1)).sub ((hA 1).mul (hB 0))

/-- A system with determinant equations is smooth. -/
theorem contDiff_detSystem (Λ : V →L[ℝ] Y₀)
    (A B : Fin d → V →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (detSystem Λ A B) := by
  refine Λ.contDiff.prodMk (contDiff_pi.2 fun r => ?_)
  have hA : ∀ i : Fin 2, ContDiff ℝ ∞ fun J => (A r J) i := fun i =>
    ((EuclideanSpace.proj i).comp (A r)).contDiff
  have hB : ∀ i : Fin 2, ContDiff ℝ ∞ fun J => (B r J) i := fun i =>
    ((EuclideanSpace.proj i).comp (B r)).contDiff
  exact ((hA 0).mul (hB 1)).sub ((hA 1).mul (hB 0))

/-- For a nonzero vector `b` of the plane, every real number is `planeDet w b` for some `w`. -/
theorem exists_planeDet_left_eq {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) (ρ : ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin 2), planeDet w b = ρ := by
  have h : b 0 ^ 2 + b 1 ^ 2 ≠ 0 := by
    intro h0
    apply hb
    have h1 : b 0 = 0 := by nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
    have h2 : b 1 = 0 := by nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
    ext i
    fin_cases i <;> simp [h1, h2]
  refine ⟨!₂[ρ / (b 0 ^ 2 + b 1 ^ 2) * b 1, -(ρ / (b 0 ^ 2 + b 1 ^ 2) * b 0)], ?_⟩
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- For a nonzero vector `a` of the plane, every real number is `planeDet a w` for some `w`. -/
theorem exists_planeDet_right_eq {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (ρ : ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin 2), planeDet a w = ρ := by
  obtain ⟨w, hw⟩ := exists_planeDet_left_eq ha (-ρ)
  refine ⟨w, ?_⟩
  simp only [planeDet] at hw ⊢
  linarith

/-- **Regularity of a system with determinant equations.**  If the linear data of the system are
independent, that is if `J ↦ (Λ J, (A r J, B r J))` is onto, then the derivative of the system is
onto at every point where in each determinant one of the two vectors is nonzero. -/
theorem surjective_fderiv_detSystem {Λ : V →L[ℝ] Y₀}
    {A B : Fin d → V →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hlin : Function.Surjective fun J : V => (Λ J, fun r => (A r J, B r J)))
    {J : V} (hJ : J ∈ detDomain A B) :
    Function.Surjective (fderiv ℝ (detSystem Λ A B) J) := by
  rw [(hasFDerivAt_detSystem Λ A B J).fderiv]
  rintro ⟨y, ρ⟩
  have hw : ∀ r, ∃ w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      planeDet w.1 (B r J) + planeDet (A r J) w.2 = ρ r := by
    intro r
    rcases hJ r with h | h
    · obtain ⟨w, hw⟩ := exists_planeDet_right_eq h (ρ r)
      exact ⟨(0, w), by simp [planeDet, ← hw]⟩
    · obtain ⟨w, hw⟩ := exists_planeDet_left_eq h (ρ r)
      exact ⟨(w, 0), by simp [planeDet, ← hw]⟩
  choose w hw using hw
  obtain ⟨v, hv⟩ := hlin (y, w)
  have hv1 : Λ v = y := congrArg Prod.fst hv
  have hv2 : ∀ r, (A r v, B r v) = w r := fun r => congrFun (congrArg Prod.snd hv) r
  refine ⟨v, ?_⟩
  rw [detSystemDeriv_apply, hv1]
  refine Prod.ext rfl ?_
  funext r
  have h1 : A r v = (w r).1 := congrArg Prod.fst (hv2 r)
  have h2 : B r v = (w r).2 := congrArg Prod.snd (hv2 r)
  show planeDet (A r v) (B r J) + planeDet (A r J) (B r v) = ρ r
  rw [h1, h2, hw r]

end DetSystem

/-! ### Systems with determinant equations along the perturbed family -/

/-- The dimension of the target of a system with `d` determinant equations. -/
theorem finrank_detSystem_target (Y₀ : Type*) [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [FiniteDimensional ℝ Y₀] (d : ℕ) :
    Module.finrank ℝ (Y₀ × (Fin d → ℝ)) = Module.finrank ℝ Y₀ + d := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]

/-- A system with determinant equations vanishes exactly if its linear part vanishes and all its
determinants vanish. -/
theorem detSystem_eq_zero_iff {V Y₀ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] {d : ℕ} (Λ : V →L[ℝ] Y₀)
    (A B : Fin d → V →L[ℝ] EuclideanSpace ℝ (Fin 2)) (J : V) :
    detSystem Λ A B J = 0 ↔ Λ J = 0 ∧ ∀ r, planeDet (A r J) (B r J) = 0 := by
  rw [detSystem, Prod.mk_eq_zero, funext_iff]
  rfl

/-- **Generic nondegeneracy, systems with determinant equations.**  For a system with independent
linear data and as many equations as unknowns (the time and the `k` parameters), almost every
perturbation has only nondegenerate zeros. -/
theorem ae_nondegenerate_detSystem [Finite ι] {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S)
    (hD : 4 * k ≤ D + 1) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [FiniteDimensional ℝ Y₀] {d : ℕ}
    (hY : Module.finrank ℝ Y₀ + d = k + 1)
    (Λ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] Y₀)
    (A B : Fin d → (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hlin : Function.Surjective fun J : Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2) =>
      (Λ J, fun r => (A r J, B r J)))
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ (κ : Fin k → ι) (x : ℝ × (Fin k → ℝ)),
      (p, x) ∈ jetDomain S D θ F c κ (detDomain A B) →
      detSystem Λ A B (jets (pertCurve S D θ F c p) κ x) = 0 →
      Function.Injective
        (fderiv ℝ (fun x => detSystem Λ A B (jets (pertCurve S D θ F c p) κ x)) x) := by
  rw [ae_all_iff]
  intro κ
  exact ae_nondegenerate_jetSystem hS hD hθ hF hc κ
    ((finrank_detSystem_target Y₀ d).trans hY) (isOpen_detDomain A B)
    (contDiff_detSystem Λ A B).contDiffOn (fun J hJ _ => surjective_fderiv_detSystem hlin hJ) μ

/-- **Generic absence of zeros, systems with determinant equations.**  For a system with
independent linear data and more equations than unknowns, almost every perturbation has no
zero. -/
theorem ae_ne_zero_detSystem [Finite ι] {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S)
    (hD : 4 * k ≤ D + 1) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [FiniteDimensional ℝ Y₀] {d : ℕ}
    (hY : k + 1 < Module.finrank ℝ Y₀ + d)
    (Λ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] Y₀)
    (A B : Fin d → (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hlin : Function.Surjective fun J : Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2) =>
      (Λ J, fun r => (A r J, B r J)))
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ (κ : Fin k → ι) (x : ℝ × (Fin k → ℝ)),
      (p, x) ∈ jetDomain S D θ F c κ (detDomain A B) →
      detSystem Λ A B (jets (pertCurve S D θ F c p) κ x) ≠ 0 := by
  rw [ae_all_iff]
  intro κ
  exact ae_ne_zero_jetSystem hS hD hθ hF hc κ
    (lt_of_lt_of_eq hY (finrank_detSystem_target Y₀ d).symm) (isOpen_detDomain A B)
    (contDiff_detSystem Λ A B).contDiffOn (fun J hJ _ => surjective_fderiv_detSystem hlin hJ) μ

/-! ### Two systems at one time -/

/-- The jets at the first `k₁` of `k₁ + k₂` points. -/
noncomputable def jetsLeft (k₁ k₂ : ℕ) :
    (Fin (k₁ + k₂) → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (Fin k₁ → Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (Fin.castAdd k₂ l)

/-- The jets at the last `k₂` of `k₁ + k₂` points. -/
noncomputable def jetsRight (k₁ k₂ : ℕ) :
    (Fin (k₁ + k₂) → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (Fin k₂ → Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (Fin.natAdd k₁ l)

/-- The jets at the first points of two concatenated families of points. -/
theorem jetsLeft_jets (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)) {k₁ k₂ : ℕ} (κ₁ : Fin k₁ → ι)
    (κ₂ : Fin k₂ → ι) (u : ℝ) (τ₁ : Fin k₁ → ℝ) (τ₂ : Fin k₂ → ℝ) :
    jetsLeft k₁ k₂ (jets c (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂)) = jets c κ₁ (u, τ₁) := by
  funext l m
  simp [jetsLeft, jets, Fin.append_left]

/-- The jets at the last points of two concatenated families of points. -/
theorem jetsRight_jets (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)) {k₁ k₂ : ℕ} (κ₁ : Fin k₁ → ι)
    (κ₂ : Fin k₂ → ι) (u : ℝ) (τ₁ : Fin k₁ → ℝ) (τ₂ : Fin k₂ → ℝ) :
    jetsRight k₁ k₂ (jets c (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂)) = jets c κ₂ (u, τ₂) := by
  funext l m
  simp [jetsRight, jets, Fin.append_right]

/-- Jets at `k₁ + k₂` points are arbitrary pairs of jets at `k₁` and at `k₂` points. -/
theorem surjective_jetsLeft_jetsRight (k₁ k₂ : ℕ) :
    Function.Surjective fun J : Fin (k₁ + k₂) → Fin 4 → EuclideanSpace ℝ (Fin 2) =>
      (jetsLeft k₁ k₂ J, jetsRight k₁ k₂ J) := by
  rintro ⟨J₁, J₂⟩
  refine ⟨Fin.append J₁ J₂, Prod.ext ?_ ?_⟩
  · funext l
    simp [jetsLeft, Fin.append_left]
  · funext l
    simp [jetsRight, Fin.append_right]

/-- The system formed by a system on the first `k₁` points and a system on the last `k₂`
points. -/
noncomputable def prodSystem (k₁ k₂ : ℕ) {Y₁ Y₂ : Type*}
    (Ψ₁ : (Fin k₁ → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y₁)
    (Ψ₂ : (Fin k₂ → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y₂)
    (J : Fin (k₁ + k₂) → Fin 4 → EuclideanSpace ℝ (Fin 2)) : Y₁ × Y₂ :=
  (Ψ₁ (jetsLeft k₁ k₂ J), Ψ₂ (jetsRight k₁ k₂ J))

/-- The derivative of a product of two systems is onto where the derivatives of the two systems
are onto. -/
theorem surjective_fderiv_prodSystem {k₁ k₂ : ℕ} {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁]
    [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {Ψ₁ : (Fin k₁ → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y₁}
    {Ψ₂ : (Fin k₂ → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y₂}
    {J : Fin (k₁ + k₂) → Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (h₁ : DifferentiableAt ℝ Ψ₁ (jetsLeft k₁ k₂ J))
    (h₂ : DifferentiableAt ℝ Ψ₂ (jetsRight k₁ k₂ J))
    (hs₁ : Function.Surjective (fderiv ℝ Ψ₁ (jetsLeft k₁ k₂ J)))
    (hs₂ : Function.Surjective (fderiv ℝ Ψ₂ (jetsRight k₁ k₂ J))) :
    Function.Surjective (fderiv ℝ (prodSystem k₁ k₂ Ψ₁ Ψ₂) J) := by
  have hd : HasFDerivAt (prodSystem k₁ k₂ Ψ₁ Ψ₂)
      (((fderiv ℝ Ψ₁ (jetsLeft k₁ k₂ J)).comp (jetsLeft k₁ k₂)).prod
        ((fderiv ℝ Ψ₂ (jetsRight k₁ k₂ J)).comp (jetsRight k₁ k₂))) J :=
    (h₁.hasFDerivAt.comp J (jetsLeft k₁ k₂).hasFDerivAt).prodMk
      (h₂.hasFDerivAt.comp J (jetsRight k₁ k₂).hasFDerivAt)
  rw [hd.fderiv]
  rintro ⟨y₁, y₂⟩
  obtain ⟨v₁, hv₁⟩ := hs₁ y₁
  obtain ⟨v₂, hv₂⟩ := hs₂ y₂
  obtain ⟨v, hv⟩ := surjective_jetsLeft_jetsRight k₁ k₂ (v₁, v₂)
  have hvl : jetsLeft k₁ k₂ v = v₁ := congrArg Prod.fst hv
  have hvr : jetsRight k₁ k₂ v = v₂ := congrArg Prod.snd hv
  refine ⟨v, ?_⟩
  rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hvl, hvr, hv₁, hv₂]

/-- **Generically no two events at one time.**  Given two systems on the jets at `k₁` and at
`k₂` points, each smooth on an open set and with onto derivative at its zeros there, and with
more than `k₁ + k₂ + 1` equations altogether, for almost every perturbation the two systems have
no zeros at the same time at two families of points which together form a good family. -/
theorem ae_not_simultaneous [Finite ι] {k₁ k₂ S D : ℕ}
    (hS : 2 * ((k₁ + k₂).choose 2 + (k₁ + k₂)) < S) (hD : 4 * (k₁ + k₂) ≤ D + 1)
    {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [FiniteDimensional ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [FiniteDimensional ℝ Y₂]
    (hY : k₁ + k₂ + 1 < Module.finrank ℝ Y₁ + Module.finrank ℝ Y₂)
    {Ψ₁ : (Fin k₁ → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y₁}
    {W₁ : Set (Fin k₁ → Fin 4 → EuclideanSpace ℝ (Fin 2))} (hW₁ : IsOpen W₁)
    (hΨ₁ : ContDiffOn ℝ ∞ Ψ₁ W₁)
    (hs₁ : ∀ J ∈ W₁, Ψ₁ J = 0 → Function.Surjective (fderiv ℝ Ψ₁ J))
    {Ψ₂ : (Fin k₂ → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y₂}
    {W₂ : Set (Fin k₂ → Fin 4 → EuclideanSpace ℝ (Fin 2))} (hW₂ : IsOpen W₂)
    (hΨ₂ : ContDiffOn ℝ ∞ Ψ₂ W₂)
    (hs₂ : ∀ J ∈ W₂, Ψ₂ J = 0 → Function.Surjective (fderiv ℝ Ψ₂ J))
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ (κ₁ : Fin k₁ → ι) (κ₂ : Fin k₂ → ι) (u : ℝ) (τ₁ : Fin k₁ → ℝ)
      (τ₂ : Fin k₂ → ℝ), GoodPts θ F (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂) →
      jets (pertCurve S D θ F c p) κ₁ (u, τ₁) ∈ W₁ →
      jets (pertCurve S D θ F c p) κ₂ (u, τ₂) ∈ W₂ →
      Ψ₁ (jets (pertCurve S D θ F c p) κ₁ (u, τ₁)) = 0 →
      Ψ₂ (jets (pertCurve S D θ F c p) κ₂ (u, τ₂)) ≠ 0 := by
  have hW : IsOpen (jetsLeft k₁ k₂ ⁻¹' W₁ ∩ jetsRight k₁ k₂ ⁻¹' W₂) :=
    (hW₁.preimage (jetsLeft k₁ k₂).continuous).inter (hW₂.preimage (jetsRight k₁ k₂).continuous)
  have hΨ : ContDiffOn ℝ ∞ (prodSystem k₁ k₂ Ψ₁ Ψ₂)
      (jetsLeft k₁ k₂ ⁻¹' W₁ ∩ jetsRight k₁ k₂ ⁻¹' W₂) :=
    (hΨ₁.comp (jetsLeft k₁ k₂).contDiff.contDiffOn fun J hJ => hJ.1).prodMk
      (hΨ₂.comp (jetsRight k₁ k₂).contDiff.contDiffOn fun J hJ => hJ.2)
  have hsurj : ∀ J ∈ jetsLeft k₁ k₂ ⁻¹' W₁ ∩ jetsRight k₁ k₂ ⁻¹' W₂,
      prodSystem k₁ k₂ Ψ₁ Ψ₂ J = 0 →
      Function.Surjective (fderiv ℝ (prodSystem k₁ k₂ Ψ₁ Ψ₂) J) := by
    intro J hJ h0
    have h01 : Ψ₁ (jetsLeft k₁ k₂ J) = 0 := congrArg Prod.fst h0
    have h02 : Ψ₂ (jetsRight k₁ k₂ J) = 0 := congrArg Prod.snd h0
    exact surjective_fderiv_prodSystem
      ((hΨ₁.contDiffAt (hW₁.mem_nhds hJ.1)).differentiableAt (by simp))
      ((hΨ₂.contDiffAt (hW₂.mem_nhds hJ.2)).differentiableAt (by simp))
      (hs₁ _ hJ.1 h01) (hs₂ _ hJ.2 h02)
  have h : ∀ᵐ p ∂μ, ∀ (κ : Fin (k₁ + k₂) → ι) (x : ℝ × (Fin (k₁ + k₂) → ℝ)),
      (p, x) ∈ jetDomain S D θ F c κ (jetsLeft k₁ k₂ ⁻¹' W₁ ∩ jetsRight k₁ k₂ ⁻¹' W₂) →
      prodSystem k₁ k₂ Ψ₁ Ψ₂ (jets (pertCurve S D θ F c p) κ x) ≠ 0 := by
    rw [ae_all_iff]
    intro κ
    exact ae_ne_zero_jetSystem hS hD hθ hF hc κ
      (lt_of_lt_of_eq hY (Module.finrank_prod (R := ℝ) (M := Y₁) (M' := Y₂)).symm) hW hΨ hsurj μ
  filter_upwards [h] with p hp κ₁ κ₂ u τ₁ τ₂ hgood hz₁ hz₂ h0₁ h0₂
  refine hp (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂) ⟨hgood, ?_, ?_⟩ ?_
  · show jetsLeft k₁ k₂ (jets (pertCurve S D θ F c p) (Fin.append κ₁ κ₂)
      (u, Fin.append τ₁ τ₂)) ∈ W₁
    rw [jetsLeft_jets]
    exact hz₁
  · show jetsRight k₁ k₂ (jets (pertCurve S D θ F c p) (Fin.append κ₁ κ₂)
      (u, Fin.append τ₁ τ₂)) ∈ W₂
    rw [jetsRight_jets]
    exact hz₂
  · rw [prodSystem, jetsLeft_jets, jetsRight_jets, h0₁, h0₂]
    rfl

/-! ### Coordinates of jets -/

/-- The coordinate `J ↦ J l m` of the jets at `k` points, as a continuous linear map. -/
noncomputable def jetCoord {k : ℕ} (l : Fin k) (m : Fin 4) :
    (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => EuclideanSpace ℝ (Fin 2)) m).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k => Fin 4 → EuclideanSpace ℝ (Fin 2)) l)

/-- The coordinate of a jet. -/
theorem jetCoord_apply {k : ℕ} (l : Fin k) (m : Fin 4)
    (J : Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) : jetCoord l m J = J l m :=
  rfl

/-- The jet with a single nonzero entry. -/
noncomputable def jetSingle {k : ℕ} (l : Fin k) (m : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) :
    Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  Pi.single l (Pi.single m v)

/-- The entries of a jet with a single nonzero entry. -/
theorem jetSingle_apply {k : ℕ} (l : Fin k) (m : Fin 4) (v : EuclideanSpace ℝ (Fin 2))
    (l' : Fin k) (m' : Fin 4) : jetSingle l m v l' m' = if l' = l ∧ m' = m then v else 0 := by
  unfold jetSingle
  by_cases hl : l' = l
  · subst hl
    by_cases hm : m' = m
    · subst hm
      simp
    · simp [hm]
  · simp [hl]

/-! ### The systems -/

/-- The cusp system: the velocity at one point. -/
noncomputable def cuspSys : (Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  jetCoord 0 1

/-- The system of a point with vanishing velocity and acceleration. -/
noncomputable def flatSys : (Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (jetCoord 0 1).prod (jetCoord 0 2)

/-- The system of a cusp with another branch through it. -/
noncomputable def cuspBranchSys : (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (jetCoord 0 1).prod (jetCoord 0 0 - jetCoord 1 0)

/-- The linear part of the tangency system: the difference of two points. -/
noncomputable def doubleSys : (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  jetCoord 0 0 - jetCoord 1 0

/-- The triple point system: the differences of three points. -/
noncomputable def tripleSys : (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (jetCoord 0 0 - jetCoord 1 0).prod (jetCoord 1 0 - jetCoord 2 0)

/-- The quadruple point system: the differences of four points. -/
noncomputable def quadSys : (Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((jetCoord 1 0 - jetCoord 2 0).prod
    (jetCoord 2 0 - jetCoord 3 0))

/-- The cusp system is onto. -/
theorem surjective_cuspSys : Function.Surjective cuspSys := fun y =>
  ⟨jetSingle 0 1 y, by simp [cuspSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a point with vanishing velocity and acceleration is onto. -/
theorem surjective_flatSys : Function.Surjective flatSys := by
  rintro ⟨y, z⟩
  exact ⟨jetSingle 0 1 y + jetSingle 0 2 z, by simp [flatSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a cusp with another branch through it is onto. -/
theorem surjective_cuspBranchSys : Function.Surjective cuspBranchSys := by
  rintro ⟨y, z⟩
  exact ⟨jetSingle 0 1 y + jetSingle 0 0 z,
    by simp [cuspBranchSys, jetCoord_apply, jetSingle_apply]⟩

/-- The triple point system is onto. -/
theorem surjective_tripleSys : Function.Surjective tripleSys := by
  rintro ⟨y, z⟩
  exact ⟨jetSingle 0 0 (y + z) + jetSingle 1 0 z,
    by simp [tripleSys, jetCoord_apply, jetSingle_apply]⟩

/-- The quadruple point system is onto. -/
theorem surjective_quadSys : Function.Surjective quadSys := by
  rintro ⟨y, z, w⟩
  exact ⟨jetSingle 0 0 (y + z + w) + jetSingle 1 0 (z + w) + jetSingle 2 0 w,
    by simp [quadSys, jetCoord_apply, jetSingle_apply]⟩

/-- The linear data of the system of a cusp that is not an ordinary cusp are independent. -/
theorem surjective_cuspDet_data :
    Function.Surjective fun J : Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2) =>
      (cuspSys J, fun _ : Fin 1 => (jetCoord (0 : Fin 1) 2 J, jetCoord (0 : Fin 1) 3 J)) := by
  rintro ⟨y, w⟩
  refine ⟨jetSingle 0 1 y + jetSingle 0 2 (w 0).1 + jetSingle 0 3 (w 0).2, Prod.ext ?_ ?_⟩
  · simp [cuspSys, jetCoord_apply, jetSingle_apply]
  · funext r
    have hr : r = 0 := Subsingleton.elim _ _
    subst hr
    simp [jetCoord_apply, jetSingle_apply]

/-- The linear data of the tangency system are independent. -/
theorem surjective_tangency_data :
    Function.Surjective fun J : Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2) =>
      (doubleSys J, fun _ : Fin 1 => (jetCoord (0 : Fin 2) 1 J, jetCoord (1 : Fin 2) 1 J)) := by
  rintro ⟨y, w⟩
  refine ⟨jetSingle 0 0 y + jetSingle 0 1 (w 0).1 + jetSingle 1 1 (w 0).2, Prod.ext ?_ ?_⟩
  · simp [doubleSys, jetCoord_apply, jetSingle_apply]
  · funext r
    have hr : r = 0 := Subsingleton.elim _ _
    subst hr
    simp [jetCoord_apply, jetSingle_apply]

/-- The linear data of the system of a triple point with a tangency are independent. -/
theorem surjective_tripleTangency_data :
    Function.Surjective fun J : Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2) =>
      (tripleSys J, fun _ : Fin 1 => (jetCoord (0 : Fin 3) 1 J, jetCoord (1 : Fin 3) 1 J)) := by
  rintro ⟨⟨y, z⟩, w⟩
  refine ⟨jetSingle 0 0 (y + z) + jetSingle 1 0 z + jetSingle 0 1 (w 0).1 +
    jetSingle 1 1 (w 0).2, Prod.ext ?_ ?_⟩
  · simp [tripleSys, jetCoord_apply, jetSingle_apply]
  · funext r
    have hr : r = 0 := Subsingleton.elim _ _
    subst hr
    simp [jetCoord_apply, jetSingle_apply]

/-! ### Linear systems along the perturbed family -/

section Linear

variable {ι : Type*}

/-- **Generic nondegeneracy, linear systems.**  For an onto linear system with as many equations
as unknowns, almost every perturbation has only nondegenerate zeros. -/
theorem ae_nondegenerate_linSystem [Finite ι] {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S)
    (hD : 4 * k ≤ D + 1) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hY : Module.finrank ℝ Y = k + 1)
    (Λ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] Y) (hΛ : Function.Surjective Λ)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ (κ : Fin k → ι) (x : ℝ × (Fin k → ℝ)),
      (p, x) ∈ jetDomain S D θ F c κ Set.univ →
      Λ (jets (pertCurve S D θ F c p) κ x) = 0 →
      Function.Injective (fderiv ℝ (fun x => Λ (jets (pertCurve S D θ F c p) κ x)) x) := by
  rw [ae_all_iff]
  intro κ
  exact ae_nondegenerate_jetSystem hS hD hθ hF hc κ hY isOpen_univ
    Λ.contDiff.contDiffOn (fun J _ _ => by rw [Λ.fderiv]; exact hΛ) μ

/-- **Generic absence of zeros, linear systems.**  For an onto linear system with more equations
than unknowns, almost every perturbation has no zero. -/
theorem ae_ne_zero_linSystem [Finite ι] {k S D : ℕ} (hS : 2 * (k.choose 2 + k) < S)
    (hD : 4 * k ≤ D + 1) {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hY : k + 1 < Module.finrank ℝ Y)
    (Λ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] Y) (hΛ : Function.Surjective Λ)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ (κ : Fin k → ι) (x : ℝ × (Fin k → ℝ)),
      (p, x) ∈ jetDomain S D θ F c κ Set.univ →
      Λ (jets (pertCurve S D θ F c p) κ x) ≠ 0 := by
  rw [ae_all_iff]
  intro κ
  exact ae_ne_zero_jetSystem hS hD hθ hF hc κ hY isOpen_univ
    Λ.contDiff.contDiffOn (fun J _ _ => by rw [Λ.fderiv]; exact hΛ) μ

end Linear

/-! ### The generic properties, in terms of jets -/

section Generic

variable {ι : Type*}

/-- The parameter points `(κ l, τ l)` of the circles are pairwise distinct. -/
def PtsDistinct {k : ℕ} (κ : Fin k → ι) (τ : Fin k → ℝ) : Prop :=
  ∀ l l', l ≠ l' → ¬ SameParam (2 * Real.pi) (κ l) (κ l') (τ l) (τ l')

/-- No parameter point `(κ₁ l, τ₁ l)` of the circles is a point `(κ₂ l', τ₂ l')`. -/
def PtsDisjoint {k₁ k₂ : ℕ} (κ₁ : Fin k₁ → ι) (τ₁ : Fin k₁ → ℝ) (κ₂ : Fin k₂ → ι)
    (τ₂ : Fin k₂ → ℝ) : Prop :=
  ∀ l l', ¬ SameParam (2 * Real.pi) (κ₁ l) (κ₂ l') (τ₁ l) (τ₂ l')

/-- A single point is a family of pairwise distinct points. -/
theorem ptsDistinct_one (κ : Fin 1 → ι) (τ : Fin 1 → ℝ) : PtsDistinct κ τ :=
  fun l l' h => absurd (Subsingleton.elim l l') h

/-- The acceleration at the point of the cusp system. -/
noncomputable def cuspA : Fin 1 → (Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  fun _ => jetCoord 0 2

/-- The third derivative at the point of the cusp system. -/
noncomputable def cuspB : Fin 1 → (Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  fun _ => jetCoord 0 3

/-- The velocity at the first point of the tangency system. -/
noncomputable def tanA : Fin 1 → (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  fun _ => jetCoord 0 1

/-- The velocity at the second point of the tangency system. -/
noncomputable def tanB : Fin 1 → (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  fun _ => jetCoord 1 1

/-- The velocity at the first point of the triple point system. -/
noncomputable def triA : Fin 1 → (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  fun _ => jetCoord 0 1

/-- The velocity at the second point of the triple point system. -/
noncomputable def triB : Fin 1 → (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  fun _ => jetCoord 1 1

/-- The generic properties of a family `c` of plane curves at the times of the set `U`, in terms
of systems of equations on jets: the zeros of the cusp system, of the tangency system and of the
triple point system are nondegenerate; there is no point with vanishing velocity and
acceleration, no cusp other than an ordinary one, no cusp with a second branch through it, no
triple point with a tangency, no quadruple point; and no two zeros of the cusp, tangency and
triple point systems occur at the same time on disjoint families of points. -/
structure GenericJets (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)) (U : Set ℝ) : Prop where
  /-- Cusps are nondegenerate zeros of the velocity. -/
  cusp : ∀ (κ : Fin 1 → ι) (x : ℝ × (Fin 1 → ℝ)), x.1 ∈ U → cuspSys (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => cuspSys (jets c κ x)) x)
  /-- Velocity and acceleration do not vanish together. -/
  flat : ∀ (κ : Fin 1 → ι) (x : ℝ × (Fin 1 → ℝ)), x.1 ∈ U → flatSys (jets c κ x) ≠ 0
  /-- Every cusp is an ordinary cusp. -/
  cuspDet : ∀ (κ : Fin 1 → ι) (x : ℝ × (Fin 1 → ℝ)), x.1 ∈ U →
    jets c κ x ∈ detDomain cuspA cuspB → detSystem cuspSys cuspA cuspB (jets c κ x) ≠ 0
  /-- No second branch passes through a cusp. -/
  cuspBranch : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), x.1 ∈ U → PtsDistinct κ x.2 →
    cuspBranchSys (jets c κ x) ≠ 0
  /-- Tangencies are nondegenerate. -/
  tangency : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), x.1 ∈ U → PtsDistinct κ x.2 →
    jets c κ x ∈ detDomain tanA tanB → detSystem doubleSys tanA tanB (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => detSystem doubleSys tanA tanB (jets c κ x)) x)
  /-- Triple points are nondegenerate. -/
  triple : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), x.1 ∈ U → PtsDistinct κ x.2 →
    tripleSys (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => tripleSys (jets c κ x)) x)
  /-- No two branches through a triple point are tangent. -/
  tripleTangency : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), x.1 ∈ U → PtsDistinct κ x.2 →
    jets c κ x ∈ detDomain triA triB → detSystem tripleSys triA triB (jets c κ x) ≠ 0
  /-- There are no quadruple points. -/
  quad : ∀ (κ : Fin 4 → ι) (x : ℝ × (Fin 4 → ℝ)), x.1 ∈ U → PtsDistinct κ x.2 →
    quadSys (jets c κ x) ≠ 0
  /-- No two cusps at one time. -/
  cusp_cusp : ∀ (κ₁ κ₂ : Fin 1 → ι) (u : ℝ) (τ₁ τ₂ : Fin 1 → ℝ), u ∈ U →
    PtsDisjoint κ₁ τ₁ κ₂ τ₂ → cuspSys (jets c κ₁ (u, τ₁)) = 0 →
    cuspSys (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No cusp and tangency at one time. -/
  cusp_tangency : ∀ (κ₁ : Fin 1 → ι) (κ₂ : Fin 2 → ι) (u : ℝ) (τ₁ : Fin 1 → ℝ)
    (τ₂ : Fin 2 → ℝ), u ∈ U → PtsDistinct κ₂ τ₂ → PtsDisjoint κ₁ τ₁ κ₂ τ₂ →
    jets c κ₂ (u, τ₂) ∈ detDomain tanA tanB → cuspSys (jets c κ₁ (u, τ₁)) = 0 →
    detSystem doubleSys tanA tanB (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No cusp and triple point at one time. -/
  cusp_triple : ∀ (κ₁ : Fin 1 → ι) (κ₂ : Fin 3 → ι) (u : ℝ) (τ₁ : Fin 1 → ℝ)
    (τ₂ : Fin 3 → ℝ), u ∈ U → PtsDistinct κ₂ τ₂ → PtsDisjoint κ₁ τ₁ κ₂ τ₂ →
    cuspSys (jets c κ₁ (u, τ₁)) = 0 → tripleSys (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No two tangencies at one time. -/
  tangency_tangency : ∀ (κ₁ κ₂ : Fin 2 → ι) (u : ℝ) (τ₁ τ₂ : Fin 2 → ℝ), u ∈ U →
    PtsDistinct κ₁ τ₁ → PtsDistinct κ₂ τ₂ → PtsDisjoint κ₁ τ₁ κ₂ τ₂ →
    jets c κ₁ (u, τ₁) ∈ detDomain tanA tanB → jets c κ₂ (u, τ₂) ∈ detDomain tanA tanB →
    detSystem doubleSys tanA tanB (jets c κ₁ (u, τ₁)) = 0 →
    detSystem doubleSys tanA tanB (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No tangency and triple point at one time. -/
  tangency_triple : ∀ (κ₁ : Fin 2 → ι) (κ₂ : Fin 3 → ι) (u : ℝ) (τ₁ : Fin 2 → ℝ)
    (τ₂ : Fin 3 → ℝ), u ∈ U → PtsDistinct κ₁ τ₁ → PtsDistinct κ₂ τ₂ →
    PtsDisjoint κ₁ τ₁ κ₂ τ₂ → jets c κ₁ (u, τ₁) ∈ detDomain tanA tanB →
    detSystem doubleSys tanA tanB (jets c κ₁ (u, τ₁)) = 0 →
    tripleSys (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No two triple points at one time. -/
  triple_triple : ∀ (κ₁ κ₂ : Fin 3 → ι) (u : ℝ) (τ₁ τ₂ : Fin 3 → ℝ), u ∈ U →
    PtsDistinct κ₁ τ₁ → PtsDistinct κ₂ τ₂ → PtsDisjoint κ₁ τ₁ κ₂ τ₂ →
    tripleSys (jets c κ₁ (u, τ₁)) = 0 → tripleSys (jets c κ₂ (u, τ₂)) ≠ 0

/-- The dimension of the plane. -/
theorem finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  simp

/-- The generic properties of a family `c` of plane curves, in terms of systems of equations on
jets, at the families of parameter points singled out by the predicate `P` (`P k κ x` for the
`k` points `(κ l, x.2 l)` at the time `x.1`): the properties of
`Reidemeister.Smooth.GenericJets`, with `P` in place of the conditions on the time and on the
points; for two systems at one time, `P` is asked of the concatenated family of points. -/
structure GenericJetsOn (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2))
    (P : ∀ k : ℕ, (Fin k → ι) → ℝ × (Fin k → ℝ) → Prop) : Prop where
  /-- Cusps are nondegenerate zeros of the velocity. -/
  cusp : ∀ (κ : Fin 1 → ι) (x : ℝ × (Fin 1 → ℝ)), P 1 κ x → cuspSys (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => cuspSys (jets c κ x)) x)
  /-- Velocity and acceleration do not vanish together. -/
  flat : ∀ (κ : Fin 1 → ι) (x : ℝ × (Fin 1 → ℝ)), P 1 κ x → flatSys (jets c κ x) ≠ 0
  /-- Every cusp is an ordinary cusp. -/
  cuspDet : ∀ (κ : Fin 1 → ι) (x : ℝ × (Fin 1 → ℝ)), P 1 κ x →
    jets c κ x ∈ detDomain cuspA cuspB → detSystem cuspSys cuspA cuspB (jets c κ x) ≠ 0
  /-- No second branch passes through a cusp. -/
  cuspBranch : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), P 2 κ x →
    cuspBranchSys (jets c κ x) ≠ 0
  /-- Tangencies are nondegenerate. -/
  tangency : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), P 2 κ x →
    jets c κ x ∈ detDomain tanA tanB → detSystem doubleSys tanA tanB (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => detSystem doubleSys tanA tanB (jets c κ x)) x)
  /-- Triple points are nondegenerate. -/
  triple : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), P 3 κ x → tripleSys (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => tripleSys (jets c κ x)) x)
  /-- No two branches through a triple point are tangent. -/
  tripleTangency : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), P 3 κ x →
    jets c κ x ∈ detDomain triA triB → detSystem tripleSys triA triB (jets c κ x) ≠ 0
  /-- There are no quadruple points. -/
  quad : ∀ (κ : Fin 4 → ι) (x : ℝ × (Fin 4 → ℝ)), P 4 κ x → quadSys (jets c κ x) ≠ 0
  /-- No two cusps at one time. -/
  cusp_cusp : ∀ (κ₁ κ₂ : Fin 1 → ι) (u : ℝ) (τ₁ τ₂ : Fin 1 → ℝ),
    P (1 + 1) (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂) → cuspSys (jets c κ₁ (u, τ₁)) = 0 →
    cuspSys (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No cusp and tangency at one time. -/
  cusp_tangency : ∀ (κ₁ : Fin 1 → ι) (κ₂ : Fin 2 → ι) (u : ℝ) (τ₁ : Fin 1 → ℝ)
    (τ₂ : Fin 2 → ℝ), P (1 + 2) (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂) →
    jets c κ₂ (u, τ₂) ∈ detDomain tanA tanB → cuspSys (jets c κ₁ (u, τ₁)) = 0 →
    detSystem doubleSys tanA tanB (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No cusp and triple point at one time. -/
  cusp_triple : ∀ (κ₁ : Fin 1 → ι) (κ₂ : Fin 3 → ι) (u : ℝ) (τ₁ : Fin 1 → ℝ)
    (τ₂ : Fin 3 → ℝ), P (1 + 3) (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂) →
    cuspSys (jets c κ₁ (u, τ₁)) = 0 → tripleSys (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No two tangencies at one time. -/
  tangency_tangency : ∀ (κ₁ κ₂ : Fin 2 → ι) (u : ℝ) (τ₁ τ₂ : Fin 2 → ℝ),
    P (2 + 2) (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂) →
    jets c κ₁ (u, τ₁) ∈ detDomain tanA tanB → jets c κ₂ (u, τ₂) ∈ detDomain tanA tanB →
    detSystem doubleSys tanA tanB (jets c κ₁ (u, τ₁)) = 0 →
    detSystem doubleSys tanA tanB (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No tangency and triple point at one time. -/
  tangency_triple : ∀ (κ₁ : Fin 2 → ι) (κ₂ : Fin 3 → ι) (u : ℝ) (τ₁ : Fin 2 → ℝ)
    (τ₂ : Fin 3 → ℝ), P (2 + 3) (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂) →
    jets c κ₁ (u, τ₁) ∈ detDomain tanA tanB →
    detSystem doubleSys tanA tanB (jets c κ₁ (u, τ₁)) = 0 →
    tripleSys (jets c κ₂ (u, τ₂)) ≠ 0
  /-- No two triple points at one time. -/
  triple_triple : ∀ (κ₁ κ₂ : Fin 3 → ι) (u : ℝ) (τ₁ τ₂ : Fin 3 → ℝ),
    P (3 + 3) (Fin.append κ₁ κ₂) (u, Fin.append τ₁ τ₂) →
    tripleSys (jets c κ₁ (u, τ₁)) = 0 → tripleSys (jets c κ₂ (u, τ₂)) ≠ 0

/-- **Almost every perturbation is generic at the good points.**  For smooth families `F` of
space curves and `c` of plane curves and a smooth damping function `θ`, the perturbed family
`pertCurve S D θ F c p` has the generic properties at all good families of parameter points
(the damping function and the velocities of the space curves do not vanish at them, and the
points of the space curves are pairwise distinct), for almost every coefficient vector `p`, as
soon as `S > 42` and `D ≥ 23`. -/
theorem ae_genericJetsOn [Finite ι] {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D) {θ : ℝ → ι → ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, GenericJetsOn (pertCurve S D θ F c p) fun _ κ x => GoodPts θ F κ x := by
  have hS1 : 2 * ((1 : ℕ).choose 2 + 1) < S := by norm_num [Nat.choose]; omega
  have hS2 : 2 * ((2 : ℕ).choose 2 + 2) < S := by norm_num [Nat.choose]; omega
  have hS3 : 2 * ((3 : ℕ).choose 2 + 3) < S := by norm_num [Nat.choose]; omega
  have hS4 : 2 * ((4 : ℕ).choose 2 + 4) < S := by norm_num [Nat.choose]; omega
  have hS5 : 2 * ((5 : ℕ).choose 2 + 5) < S := by norm_num [Nat.choose]; omega
  have hS6 : 2 * ((6 : ℕ).choose 2 + 6) < S := by norm_num [Nat.choose]; omega
  have hD1 : 4 * 1 ≤ D + 1 := by omega
  have hD2 : 4 * 2 ≤ D + 1 := by omega
  have hD3 : 4 * 3 ≤ D + 1 := by omega
  have hD4 : 4 * 4 ≤ D + 1 := by omega
  have hD5 : 4 * 5 ≤ D + 1 := by omega
  have hD6 : 4 * 6 ≤ D + 1 := by omega
  have hf2 := finrank_plane
  have hf4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 4 := by
    rw [Module.finrank_prod, finrank_plane]
  have hf6 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2)) = 6 := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_plane]
  have hf3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ)) = 3 := by
    rw [finrank_detSystem_target, finrank_plane]
  -- the three event systems
  have hcs : ∀ J ∈ (Set.univ : Set (Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2))), cuspSys J = 0 →
      Function.Surjective (fderiv ℝ cuspSys J) := fun J _ _ => by
    rw [cuspSys.fderiv]; exact surjective_cuspSys
  have hts : ∀ J ∈ detDomain tanA tanB, detSystem doubleSys tanA tanB J = 0 →
      Function.Surjective (fderiv ℝ (detSystem doubleSys tanA tanB) J) := fun J hJ _ =>
    surjective_fderiv_detSystem surjective_tangency_data hJ
  have hqs : ∀ J ∈ (Set.univ : Set (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2))),
      tripleSys J = 0 → Function.Surjective (fderiv ℝ tripleSys J) := fun J _ _ => by
    rw [tripleSys.fderiv]; exact surjective_tripleSys
  have hcd := cuspSys.contDiff.contDiffOn (s := Set.univ) (n := ∞)
  have htd := (contDiff_detSystem doubleSys tanA tanB).contDiffOn (s := detDomain tanA tanB)
  have hqd := tripleSys.contDiff.contDiffOn (s := Set.univ) (n := ∞)
  have htW := isOpen_detDomain tanA tanB
  filter_upwards [ae_nondegenerate_linSystem hS1 hD1 hθ hF hc hf2 cuspSys
      surjective_cuspSys μ,
    ae_ne_zero_linSystem hS1 hD1 hθ hF hc (by rw [hf4]; norm_num) flatSys
      surjective_flatSys μ,
    ae_ne_zero_detSystem hS1 hD1 hθ hF hc (by rw [hf2]; norm_num) cuspSys cuspA cuspB
      surjective_cuspDet_data μ,
    ae_ne_zero_linSystem hS2 hD2 hθ hF hc (by rw [hf4]; norm_num) cuspBranchSys
      surjective_cuspBranchSys μ,
    ae_nondegenerate_detSystem hS2 hD2 hθ hF hc (by rw [hf2]) doubleSys tanA tanB
      surjective_tangency_data μ,
    ae_nondegenerate_linSystem hS3 hD3 hθ hF hc hf4 tripleSys surjective_tripleSys μ,
    ae_ne_zero_detSystem hS3 hD3 hθ hF hc (by rw [hf4]; norm_num) tripleSys triA triB
      surjective_tripleTangency_data μ,
    ae_ne_zero_linSystem hS4 hD4 hθ hF hc (by rw [hf6]; norm_num) quadSys
      surjective_quadSys μ,
    ae_not_simultaneous (k₁ := 1) (k₂ := 1) hS2 hD2 hθ hF hc (by rw [hf2]; norm_num)
      isOpen_univ hcd hcs isOpen_univ hcd hcs μ,
    ae_not_simultaneous (k₁ := 1) (k₂ := 2) hS3 hD3 hθ hF hc
      (by rw [hf2, hf3]; norm_num) isOpen_univ hcd hcs htW htd hts μ,
    ae_not_simultaneous (k₁ := 1) (k₂ := 3) hS4 hD4 hθ hF hc
      (by rw [hf2, hf4]; norm_num) isOpen_univ hcd hcs isOpen_univ hqd hqs μ,
    ae_not_simultaneous (k₁ := 2) (k₂ := 2) hS4 hD4 hθ hF hc
      (by rw [hf3]; norm_num) htW htd hts htW htd hts μ,
    ae_not_simultaneous (k₁ := 2) (k₂ := 3) hS5 hD5 hθ hF hc
      (by rw [hf3, hf4]; norm_num) htW htd hts isOpen_univ hqd hqs μ,
    ae_not_simultaneous (k₁ := 3) (k₂ := 3) hS6 hD6 hθ hF hc
      (by rw [hf4]; norm_num) isOpen_univ hqd hqs isOpen_univ hqd hqs μ]
    with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact
    { cusp := fun κ x hx h0 => h1 κ x ⟨hx, Set.mem_univ _⟩ h0
      flat := fun κ x hx => h2 κ x ⟨hx, Set.mem_univ _⟩
      cuspDet := fun κ x hx hW => h3 κ x ⟨hx, hW⟩
      cuspBranch := fun κ x hx => h4 κ x ⟨hx, Set.mem_univ _⟩
      tangency := fun κ x hx hW h0 => h5 κ x ⟨hx, hW⟩ h0
      triple := fun κ x hx h0 => h6 κ x ⟨hx, Set.mem_univ _⟩ h0
      tripleTangency := fun κ x hx hW => h7 κ x ⟨hx, hW⟩
      quad := fun κ x hx => h8 κ x ⟨hx, Set.mem_univ _⟩
      cusp_cusp := fun κ₁ κ₂ u τ₁ τ₂ hg h0 =>
        h9 κ₁ κ₂ u τ₁ τ₂ hg (Set.mem_univ _) (Set.mem_univ _) h0
      cusp_tangency := fun κ₁ κ₂ u τ₁ τ₂ hg hW h0 =>
        h10 κ₁ κ₂ u τ₁ τ₂ hg (Set.mem_univ _) hW h0
      cusp_triple := fun κ₁ κ₂ u τ₁ τ₂ hg h0 =>
        h11 κ₁ κ₂ u τ₁ τ₂ hg (Set.mem_univ _) (Set.mem_univ _) h0
      tangency_tangency := fun κ₁ κ₂ u τ₁ τ₂ hg hW₁ hW₂ h0 =>
        h12 κ₁ κ₂ u τ₁ τ₂ hg hW₁ hW₂ h0
      tangency_triple := fun κ₁ κ₂ u τ₁ τ₂ hg hW₁ h0 =>
        h13 κ₁ κ₂ u τ₁ τ₂ hg hW₁ (Set.mem_univ _) h0
      triple_triple := fun κ₁ κ₂ u τ₁ τ₂ hg h0 =>
        h14 κ₁ κ₂ u τ₁ τ₂ hg (Set.mem_univ _) (Set.mem_univ _) h0 }

/-- Two families of pairwise distinct points of the circles with no point in common form a
family of pairwise distinct points. -/
theorem ptsDistinct_append {k₁ k₂ : ℕ} {κ₁ : Fin k₁ → ι} {κ₂ : Fin k₂ → ι} {τ₁ : Fin k₁ → ℝ}
    {τ₂ : Fin k₂ → ℝ} (h₁ : PtsDistinct κ₁ τ₁) (h₂ : PtsDistinct κ₂ τ₂)
    (h : PtsDisjoint κ₁ τ₁ κ₂ τ₂) : PtsDistinct (Fin.append κ₁ κ₂) (Fin.append τ₁ τ₂) := by
  intro l l' hne
  induction l using Fin.addCases with
  | left l =>
    induction l' using Fin.addCases with
    | left l' =>
      simp only [Fin.append_left]
      exact h₁ l l' fun e => hne (by rw [e])
    | right l' =>
      simp only [Fin.append_left, Fin.append_right]
      exact h l l'
  | right l =>
    induction l' using Fin.addCases with
    | left l' =>
      simp only [Fin.append_left, Fin.append_right]
      exact fun e => h l' l e.symm
    | right l' =>
      simp only [Fin.append_right]
      exact h₂ l l' fun e => hne (by rw [e])

/-- For a family of embedded closed curves in space with nonvanishing velocities and a damping
function of the time alone, pairwise distinct points of the circles, at a time where the damping
function does not vanish, are good for the perturbation. -/
theorem goodPts_of_ptsDistinct {χ : ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hinj : ∀ u i j s t, F u i s = F u j t → i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi))
    (hder : ∀ u i t, deriv (F u i) t ≠ 0) {k : ℕ} {κ : Fin k → ι} {x : ℝ × (Fin k → ℝ)}
    (hx : χ x.1 ≠ 0) (hd : PtsDistinct κ x.2) : GoodPts (fun u _ _ => χ u) F κ x :=
  ⟨fun _ => hx, fun _ => hder _ _ _, fun l l' hne h => hd l l' hne (hinj _ _ _ _ _ h)⟩

/-- The generic properties at the families of points singled out by a predicate give the generic
properties at the times of a set `U` and at pairwise distinct points of the circles, if all such
families satisfy the predicate. -/
theorem GenericJetsOn.genericJets {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    {P : ∀ k : ℕ, (Fin k → ι) → ℝ × (Fin k → ℝ) → Prop} {U : Set ℝ} (h : GenericJetsOn c P)
    (hP : ∀ (k : ℕ) (κ : Fin k → ι) (x : ℝ × (Fin k → ℝ)), x.1 ∈ U → PtsDistinct κ x.2 →
      P k κ x) : GenericJets c U :=
  { cusp := fun κ x hx h0 => h.cusp κ x (hP 1 κ x hx (ptsDistinct_one κ x.2)) h0
    flat := fun κ x hx => h.flat κ x (hP 1 κ x hx (ptsDistinct_one κ x.2))
    cuspDet := fun κ x hx hW => h.cuspDet κ x (hP 1 κ x hx (ptsDistinct_one κ x.2)) hW
    cuspBranch := fun κ x hx hd => h.cuspBranch κ x (hP 2 κ x hx hd)
    tangency := fun κ x hx hd hW h0 => h.tangency κ x (hP 2 κ x hx hd) hW h0
    triple := fun κ x hx hd h0 => h.triple κ x (hP 3 κ x hx hd) h0
    tripleTangency := fun κ x hx hd hW => h.tripleTangency κ x (hP 3 κ x hx hd) hW
    quad := fun κ x hx hd => h.quad κ x (hP 4 κ x hx hd)
    cusp_cusp := fun κ₁ κ₂ u τ₁ τ₂ hu hdj h0 =>
      h.cusp_cusp κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
        (ptsDistinct_append (ptsDistinct_one κ₁ τ₁) (ptsDistinct_one κ₂ τ₂) hdj)) h0
    cusp_tangency := fun κ₁ κ₂ u τ₁ τ₂ hu hd hdj hW h0 =>
      h.cusp_tangency κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
        (ptsDistinct_append (ptsDistinct_one κ₁ τ₁) hd hdj)) hW h0
    cusp_triple := fun κ₁ κ₂ u τ₁ τ₂ hu hd hdj h0 =>
      h.cusp_triple κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
        (ptsDistinct_append (ptsDistinct_one κ₁ τ₁) hd hdj)) h0
    tangency_tangency := fun κ₁ κ₂ u τ₁ τ₂ hu hd₁ hd₂ hdj hW₁ hW₂ h0 =>
      h.tangency_tangency κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
        (ptsDistinct_append hd₁ hd₂ hdj)) hW₁ hW₂ h0
    tangency_triple := fun κ₁ κ₂ u τ₁ τ₂ hu hd₁ hd₂ hdj hW₁ h0 =>
      h.tangency_triple κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
        (ptsDistinct_append hd₁ hd₂ hdj)) hW₁ h0
    triple_triple := fun κ₁ κ₂ u τ₁ τ₂ hu hd₁ hd₂ hdj h0 =>
      h.triple_triple κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
        (ptsDistinct_append hd₁ hd₂ hdj)) h0 }

/-- **Almost every perturbation is generic.**  For a smooth family `F` of embedded closed curves
in space and a smooth family `c` of plane curves, the family `c` perturbed with a damping
function `χ` of the time has the generic properties at all times where `χ` does not vanish, for
almost every coefficient vector `p`, as soon as `S > 42` and `D ≥ 23`. -/
theorem ae_genericJets [Finite ι] {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D) {χ : ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hχ : ContDiff ℝ ∞ χ) (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hinj : ∀ u i j s t, F u i s = F u j t → i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi))
    (hder : ∀ u i t, deriv (F u i) t ≠ 0)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, GenericJets (pertCurve S D (fun u _ _ => χ u) F c p) {u | χ u ≠ 0} := by
  filter_upwards [ae_genericJetsOn hS hD (θ := fun u _ _ => χ u)
    (fun _ => hχ.comp contDiff_fst) hF hc μ] with p hp
  exact hp.genericJets fun k κ x hx hd => goodPts_of_ptsDistinct hinj hder hx hd

end Generic

end Reidemeister.Smooth


end
