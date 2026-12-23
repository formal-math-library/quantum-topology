/-
Staircases over the crossed axis separate the Schur functions.
-/
import Canon.Lemmas.SkeinStructure.Independence.Pieri
import Canon.Lemmas.SkeinStructure.LowerCover
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.ContentSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.SeriesAlgebra
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Mathlib.Algebra.Polynomial.Roots

/-!
# The separation by staircases

The series of a crossed staircase is made from `1` by `G ↦ twist ^ c (h₁ G)`, for deep `c`.  The
twist exponents of the diagrams with one cell more than a given one differ, so by Pieri's rule a
functional that commutes with `Q` and kills all these series kills every Schur function of the
degree.

## Main statement

* `SkeinStructure.PlaneCurve.apply_C_schur_eq_zero_of_staircase`.
-/

open Finset
open SymmetricFunction (schur complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The depths of a staircase are greater than one. -/
theorem IsStaircase.one_lt : ∀ {n : ℕ} {Ns : List ℕ}, IsStaircase n Ns → ∀ m ∈ Ns, 1 < m
  | _, [], _ => by simp
  | _, N :: t, ⟨_, hN, ht⟩ => by
      rintro m (_ | ⟨_, hm⟩)
      exacts [hN, ht.one_lt m hm]

/-- A staircase deep enough stays one when its depths are shifted. -/
theorem IsStaircase.map_add : ∀ {n : ℕ} {M : List ℕ} (c : ℕ),
    IsStaircase (n + (M.length + 1) * c) M → IsStaircase n (M.map (· + c))
  | _, [], _, _ => trivial
  | n, m :: t, c, ⟨h, h1, ht⟩ => by
      simp only [List.length_cons, add_one_mul] at h ht
      refine ⟨show 2 * n < m + c by omega, show 1 < m + c by omega, IsStaircase.map_add c ?_⟩
      rwa [add_one_mul,
        show n + (m + c) + (t.length * c + c) = n + (t.length * c + c + c) + m by ring]

/-- The upper covers of a diagram have different twist exponents. -/
theorem twistExponent_injOn_upperCovers (μ : YoungDiagram) :
    Set.InjOn twistExponent (μ.upperCovers : Set YoungDiagram) := by
  intro ν hν ν' hν' h
  obtain ⟨hle, hcard⟩ := YoungDiagram.mem_upperCovers.1 hν
  obtain ⟨hle', hcard'⟩ := YoungDiagram.mem_upperCovers.1 hν'
  obtain ⟨x, hx, hins, hx1, hx2⟩ := YoungDiagram.exists_cell_of_le_of_card hle hcard
  obtain ⟨y, hy, hins', hy1, hy2⟩ := YoungDiagram.exists_cell_of_le_of_card hle' hcard'
  suffices x = y by subst this; exact YoungDiagram.ext (hins.trans hins'.symm)
  have hax : μ.IsAddable x := ⟨hx, hx1, hx2⟩
  have hay : μ.IsAddable y := ⟨hy, hy1, hy2⟩
  suffices (x.2 : ℤ) - x.1 = (y.2 : ℤ) - y.1 by
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hlt
    · have := hax.content_sub hay hlt
      omega
    · exact hax.eq_of_fst_eq hay heq
    · have := hay.content_sub hax hlt
      omega
  have b := contentSum_le ν
  have b' := contentSum_le ν'
  have c : ν.contentSum = ((x.2 : ℤ) - x.1) + μ.contentSum := by
    rw [YoungDiagram.contentSum, hins,
      sum_insert (fun hm => hx ((YoungDiagram.mem_cells _).1 hm)), YoungDiagram.contentSum]
  have c' : ν'.contentSum = ((y.2 : ℤ) - y.1) + μ.contentSum := by
    rw [YoungDiagram.contentSum, hins',
      sum_insert (fun hm => hy ((YoungDiagram.mem_cells _).1 hm)), YoungDiagram.contentSum]
  have e : ν.cells.card = ν'.cells.card := hcard.trans hcard'.symm
  simp only [twistExponent] at h
  rw [← e] at h b'
  omega

variable {K : Type*} [Field K] {q : K}

/-- A functional that commutes with `Q` on a power of `Q`. -/
theorem apply_X_pow_mul {L : PowerSeries (MvPolynomial ℕ ℤ) →+ K}
    (hL : ∀ G, L (PowerSeries.X * G) = q * L G) (k : ℕ) (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    L (PowerSeries.X ^ k * G) = q ^ k * L G := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_assoc, hL, ih]

/-- The iterates of the twist are additive. -/
theorem iterate_twistSeries_add (c : ℕ) (G H : PowerSeries (MvPolynomial ℕ ℤ)) :
    twistSeries^[c] (G + H) = twistSeries^[c] G + twistSeries^[c] H :=
  Function.Semiconj₂.eq (Function.Semiconj₂.iterate twistSeries_add c) G H

/-- The iterates of the twist on a constant Schur function. -/
theorem iterate_twistSeries_C_schur (c : ℕ) (μ : YoungDiagram) :
    twistSeries^[c] (PowerSeries.C (schur ℤ μ)) =
      PowerSeries.X ^ (c * twistExponent μ) * PowerSeries.C (schur ℤ μ) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Function.iterate_succ_apply', ih, twistSeries_X_pow_mul, twistSeries_C_schur,
      ← mul_assoc, ← pow_add, ← Nat.succ_mul]

/-- A functional that commutes with `Q` and kills the series of the deep crossed staircases of
one length kills the Schur functions of that degree. -/
theorem apply_C_schur_eq_zero_of_staircase (hq : Function.Injective fun i : ℕ => q ^ i)
    (G : List ℕ → PowerSeries (MvPolynomial ℕ ℤ)) (hnil : G [] = PowerSeries.C 1)
    (hcons : ∀ (c : ℕ) (M : List ℕ), (∀ m ∈ M, 1 < m) → G ((c + 1) :: M.map (· + c)) =
      twistSeries^[c] (PowerSeries.C (complete ℤ 1) * G M))
    (k n : ℕ) (L : PowerSeries (MvPolynomial ℕ ℤ) →+ K)
    (hL : ∀ H, L (PowerSeries.X * H) = q * L H)
    (h : ∀ Ns, Ns.length = k → IsStaircase n Ns → L (G Ns) = 0)
    (ν : YoungDiagram) (hν : ν.cells.card = k) :
    L (PowerSeries.C (schur ℤ ν)) = 0 := by
  induction k generalizing n L ν with
  | zero =>
    obtain rfl : ν = ⊥ := YoungDiagram.eq_bot_of_card_eq_zero hν
    rw [SymmetricFunction.SmallDiagrams.schur_bot, ← hnil]
    exact h [] rfl trivial
  | succ k ih =>
    obtain ⟨μ, hμν, (hμ : μ.cells.card + 1 = ν.cells.card)⟩ :=
      exists_mem_upperCovers (ν := ν) (by show ν.cells.card ≠ 0; omega)
    have key : ∀ c, 2 * n + 1 ≤ c →
        ∑ ρ ∈ μ.upperCovers, q ^ (c * twistExponent ρ) * L (PowerSeries.C (schur ℤ ρ)) = 0 := by
      intro c hc
      let L' : PowerSeries (MvPolynomial ℕ ℤ) →+ K := AddMonoidHom.mk'
        (fun H => L (twistSeries^[c] (PowerSeries.C (complete ℤ 1) * H)))
        fun H H' => by rw [mul_add, iterate_twistSeries_add, map_add]
      have hL' : ∀ H, L' (PowerSeries.X * H) = q * L' H := fun H => by
        have hc : Function.Commute twistSeries
            (fun F : PowerSeries (MvPolynomial ℕ ℤ) => PowerSeries.X * F) := twistSeries_X_mul
        simp only [L', AddMonoidHom.mk'_apply]
        rw [mul_left_comm, (hc.iterate_left c).eq, hL]
      have := ih (n + (c + 1) + (k + 1) * c) L' hL' (fun M hM hMs => by
        have hsh : IsStaircase (n + (c + 1)) (M.map (· + c)) :=
          IsStaircase.map_add c (by rwa [hM])
        simp only [L', AddMonoidHom.mk'_apply, ← hcons c M hMs.one_lt]
        exact h _ (by simp [hM]) ⟨by omega, by omega, hsh⟩) μ (by omega)
      simp only [L', AddMonoidHom.mk'_apply, ← map_mul, complete_one_mul_schur, map_sum] at this
      rw [← this]
      clear this
      classical
      induction μ.upperCovers using Finset.induction_on with
      | empty => simp [show twistSeries^[c] 0 = 0 by
          simpa using iterate_twistSeries_add c 0 0]
      | insert a s ha ih' =>
        rw [sum_insert ha, sum_insert ha, iterate_twistSeries_add, map_add, ← ih',
          iterate_twistSeries_C_schur, apply_X_pow_mul hL]
    set p : Polynomial K := ∑ ρ ∈ μ.upperCovers,
      Polynomial.monomial (twistExponent ρ) (L (PowerSeries.C (schur ℤ ρ))) with hp
    have hp0 : p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot p <|
        (Set.infinite_range_of_injective fun i j e => ?_).mono
          (s := Set.range fun i : ℕ => q ^ (2 * n + 1 + i)) ?_
      · exact Nat.add_left_cancel (hq e)
      · rintro _ ⟨i, rfl⟩
        simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, Polynomial.eval_finsetSum,
          Polynomial.eval_monomial, ← pow_mul]
        rw [← key (2 * n + 1 + i) (by omega)]
        exact sum_congr rfl fun ρ _ => mul_comm _ _
    have := congrArg (fun r => Polynomial.coeff r (twistExponent ν)) hp0
    rw [hp] at this
    simpa [Polynomial.coeff_monomial, sum_ite, filter_eq',
      sum_eq_single_of_mem ν hμν fun ρ hρ hne => if_neg fun e =>
        hne (twistExponent_injOn_upperCovers μ hρ hμν e)] using this

end SkeinStructure.PlaneCurve

end
