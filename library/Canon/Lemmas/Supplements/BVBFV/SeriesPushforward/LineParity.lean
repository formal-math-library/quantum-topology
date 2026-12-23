/-
Gaussian integrals over the complement of a reduction have integral powers of the formal parameter.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.GaussianProduct
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The number of even lines

A Lagrangian subspace of the complement of a symplectic embedding, on which some quadratic form of
degree zero is nondegenerate, has the same number of lines in every degree, whatever the subspace.
For spaces of residual fields this number is even in total over the even degrees, because the
complement is acyclic.  So the Gaussian integral over such a subspace is a multiple of an integral
power of `ħ`, and no square root of `ħ` occurs.

## Main results

* `Supplements.SeriesPushforward.exists_equiv_degree_eq`: the degrees of the lines depend on the
  embedding alone.
* `Supplements.SeriesPushforward.even_card_even_of_isResidualReduction`: the complement of a
  reduction has evenly many even lines.
* `Supplements.SeriesPushforward.isPushforward_of_isSeriesPushforward`: along a reduction no
  square root of `ħ` occurs.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.SeriesPushforward

open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV

/-- The rows and columns of a nondegenerate matrix are matched by a permutation through entries that
do not vanish. -/
theorem exists_perm_of_det_ne_zero {T : Type*} [Fintype T] [DecidableEq T] {A : Matrix T T ℝ}
    (h : A.det ≠ 0) : ∃ σ : Equiv.Perm T, ∀ x, A (σ x) x ≠ 0 := by
  rw [Matrix.det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, fun x hx => hσ ?_⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ x), smul_zero]
  exact hx

/-- Functions `N` on the integers with finite support are determined by `N j + N (j + 1)`. -/
theorem eq_of_add_succ_eq {N N' : ℤ → ℕ} {b : ℤ} (hN : ∀ j, b ≤ j → N j = 0)
    (hN' : ∀ j, b ≤ j → N' j = 0) (h : ∀ j, N j + N (j + 1) = N' j + N' (j + 1)) (j : ℤ) :
    N j = N' j := by
  by_cases hj : b ≤ j
  · rw [hN j hj, hN' j hj]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = b - k := ⟨(b - j).toNat, by omega⟩
    clear hj
    induction k generalizing j with
    | zero => rw [hN j (by omega), hN' j (by omega)]
    | succ k ih =>
      have h1 := h j
      rw [ih (j + 1) (by push_cast at hk; omega)] at h1
      omega

section Frames

variable {n : ℕ} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ}
  {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {m : ℕ} {de : Fin m → ℤ}
  {e f : Fin m → Bool × ι × ρ → ℝ}

/-- A homogeneous frame is matched with the coordinates by a bijection that keeps degrees. -/
theorem exists_equiv_frameDegree (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (hdeg : ∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de r → f r y = 0))
    (hspan : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤) :
    ∃ τ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ,
      ∀ x, coordinateDegree deg (τ x) = frameDegree deg' de x := by
  classical
  let row : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m → Bool × ι × ρ → ℝ := Sum.elim M (Sum.elim e f)
  have hrow : ∀ x y, coordinateDegree deg y ≠ frameDegree deg' de x → row x y = 0 := by
    rintro (x | r | r) y h
    exacts [hM x y h, (hdeg r y).1 h, (hdeg r y).2 h]
  have hli : LinearIndependent ℝ row := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · simp only [row, Set.Sum.elim_range, ← Set.union_assoc]
      exact hspan.ge
    · rw [finrank_fintype_fun_eq_card, Fintype.card_congr σ]
  let A : Matrix ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ℝ :=
    Matrix.of fun x y => row x (σ y)
  have hA : A.det ≠ 0 := by
    have h : LinearIndependent ℝ A.row :=
      hli.map' (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap (LinearEquiv.ker _)
    exact ((Matrix.isUnit_iff_isUnit_det A).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero
  obtain ⟨π, hπ⟩ := exists_perm_of_det_ne_zero hA
  refine ⟨π.symm.trans σ, fun x => by_contra fun h => hπ (π.symm x) ?_⟩
  rw [π.apply_symm_apply]
  exact hrow x _ h

/-- The number of coordinates of a degree, in terms of a frame and a nondegenerate form. -/
theorem card_coordinateDegree (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (hdeg : ∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de r → f r y = 0))
    (hspan : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤)
    {q : Matrix (Fin m) (Fin m) ℝ} (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (hdet : q.det ≠ 0)
    (j : ℤ) :
    Nat.card {y : Bool × ι × ρ // coordinateDegree deg y = j} =
      Nat.card {x : Bool × ι × ρ' // coordinateDegree deg' x = j} +
        (Nat.card {r // de r = j} + Nat.card {r // de r = j + 1}) := by
  obtain ⟨τ, hτ⟩ := exists_equiv_frameDegree σ hM hdeg hspan
  obtain ⟨π, hπ⟩ := exists_perm_of_det_ne_zero hdet
  have hde (r : Fin m) : de (π r) = -de r := by
    by_contra h
    exact hπ r (hq _ _ fun h' => h (by omega))
  rw [← Nat.card_congr (τ.subtypeEquiv (p := fun x => frameDegree deg' de x = j) fun x => by
      rw [hτ x]), Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.card_congr Equiv.subtypeSum,
    Nat.card_sum]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  refine Nat.card_congr (π.subtypeEquiv fun r => ?_)
  rw [hde]
  show -1 - de r = j ↔ _
  omega

/-- **The degrees of the lines depend on the embedding alone:** two Lagrangian subspaces of the
complement on which quadratic forms of degree zero are nondegenerate have lines of the same
degrees. -/
theorem exists_equiv_degree_eq {m' : ℕ} {de' : Fin m' → ℤ} {e' f' : Fin m' → Bool × ι × ρ → ℝ}
    (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    (σ' : (Bool × ι × ρ') ⊕ Fin m' ⊕ Fin m' ≃ Bool × ι × ρ)
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (hdeg : ∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de r → f r y = 0))
    (hdeg' : ∀ r y, (coordinateDegree deg y ≠ de' r → e' r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de' r → f' r y = 0))
    (hspan : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤)
    (hspan' : Submodule.span ℝ (Set.range M ∪ Set.range e' ∪ Set.range f') = ⊤)
    {q : Matrix (Fin m) (Fin m) ℝ} (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (hdet : q.det ≠ 0)
    {q' : Matrix (Fin m') (Fin m') ℝ} (hq' : ∀ r s, de' r + de' s ≠ 0 → q' r s = 0)
    (hdet' : q'.det ≠ 0) : ∃ τ : Fin m ≃ Fin m', ∀ r, de' (τ r) = de r := by
  have hb : ∀ {k : ℕ} (d : Fin k → ℤ), ∃ b, ∀ r, d r < b := fun d => by
    obtain ⟨b, hb⟩ := (Set.finite_range d).bddAbove
    exact ⟨b + 1, fun r => Int.lt_add_one_of_le (hb ⟨r, rfl⟩)⟩
  obtain ⟨b, hb₁⟩ := hb de
  obtain ⟨b', hb₂⟩ := hb de'
  have h (j : ℤ) : Nat.card {r // de r = j} = Nat.card {r // de' r = j} := by
    refine eq_of_add_succ_eq (N := fun j => Nat.card {r // de r = j})
      (N' := fun j => Nat.card {r // de' r = j}) (b := max b b') (fun j hj => ?_) (fun j hj => ?_)
      (fun j => ?_) j
    · have : IsEmpty {r // de r = j} := ⟨fun r => by
        have := hb₁ r.1
        have := r.2
        omega⟩
      exact Nat.card_of_isEmpty
    · have : IsEmpty {r // de' r = j} := ⟨fun r => by
        have := hb₂ r.1
        have := r.2
        omega⟩
      exact Nat.card_of_isEmpty
    · exact Nat.add_left_cancel ((card_coordinateDegree σ hM hdeg hspan hq hdet j).symm.trans
        (card_coordinateDegree σ' hM hdeg' hspan' hq' hdet' j))
  exact ⟨Equiv.ofFiberEquiv fun j => (Finite.card_eq.1 (h j)).some, Equiv.ofFiberEquiv_map _⟩

end Frames

section Spaces

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {ι : Type} [Fintype ι]
  {L : Submodule ℝ (Bool × ι × W.Res → ℝ)} {m : ℕ} {de : Fin m → ℤ}
  {e f : Fin m → Bool × ι × W.Res → ℝ}

/-- **The complement of a reduction has evenly many even lines:** the even lines of a Lagrangian
subspace with a nondegenerate quadratic form of degree zero are even in number. -/
theorem even_card_even_of_isResidualReduction (hM : IsResidualReduction W W' M)
    (σ : (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
    (hL : IsLagrangianFrame n W.deg (componentMatrix ι M) L de e f)
    {q : Matrix (Fin m) (Fin m) ℝ} (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (hdet : q.det ≠ 0) : Even (Fintype.card {r // Even (de r)}) := by
  classical
  obtain ⟨m', de', e', f', σ', hdeg', -, -, hspan', -, heven, hdet', -⟩ :=
    exists_frame (ι := ι) hM
  obtain ⟨τ, hτ⟩ := exists_equiv_degree_eq σ σ'
    (isSymplecticEmbedding_componentMatrix (ι := ι) hM).1 hL.2.1 hdeg' hL.2.2.2.2 hspan' hq hdet
    (fun r s h => actionValue_eq_zero W _ _ (fun y => (hdeg' r y).1) (fun y => (hdeg' s y).1) h)
    hdet'
  rwa [Fintype.card_congr (τ.subtypeEquiv (p := fun r => Even (de r)) (q := fun r => Even (de' r))
    fun r => by rw [hτ r])]

/-- **No square root of `ħ` occurs between spaces of residual fields:** the exponent is even, and
the series times a power of `ħ` is the pushforward. -/
theorem isPushforward_of_isSeriesPushforward (hM : IsResidualReduction W W' M)
    {Ψ : List (W.fields ι).Point → StateRing} {Φ : List (W'.fields ι).Point → StateRing} {p : ℕ}
    (h : IsSeriesPushforward n P.aPart W.deg W'.deg (componentMatrix ι M) L Ψ Φ p) :
    Even p ∧ W.IsPushforward W' M L Ψ (PowerSeries.C (hbarMonomial 1 (p / 2 : ℕ)) • Φ) := by
  obtain ⟨hΨ, hS, m, de, e, f, σ, q, g, z, d, Ψ₀, hL, hpar, hq, hg, hg2, hgeq, hc, hΨ₀, rfl⟩ := h
  have hp := ((gaussianIntegral_mul_eq_iff hq q.det_ne_zero
    (frameBerezinian_pos hS.1 hL.2.1 hL.2.2.2.2 hpar)).1 hc).1.1
      (even_card_even_of_isResidualReduction hM σ hL (fun r s => (hq r s).2) q.det_ne_zero)
  refine ⟨hp, hM, hΨ, hS, m, de, e, f, σ, q, g, z, d + (p / 2 : ℕ), Ψ₀, hL, hpar, hq, hg, hg2, hgeq,
    fun ħ hħ => (hc ħ hħ).trans ?_, hΨ₀, ?_⟩
  · obtain ⟨k, rfl⟩ := hp.two_dvd
    rw [Nat.mul_div_cancel_left k two_pos, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hħ.le,
      pow_zero, mul_one, zpow_add₀ (Complex.ofReal_ne_zero.2 hħ.ne'), zpow_natCast, mul_assoc]
  · rw [monomial_smul_smul, mul_one]

end Spaces

end Supplements.SeriesPushforward
