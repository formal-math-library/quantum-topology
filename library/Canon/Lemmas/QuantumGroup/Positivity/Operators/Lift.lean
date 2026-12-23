import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.AlgebraMap
import Canon.Lemmas.Soergel.Demazure

/-!
# Operators that lift to a line layer

An operator `F` on polynomials lifts from `E` to `E'`, two polynomials in a further variable `t`,
when it is the reduction at `t = 0` of a linear operator on polynomials in `t` that commutes with
`t` and with the given invariants and maps multiples of `E` to multiples of `E'`.  Lifts compose;
multiplications lift, and so does a divided difference when `E = E'` is fixed by its transposition.

* `QuantumGroup.PositivityRoute.Lifts`: the property.
* `QuantumGroup.PositivityRoute.Lifts.dvd`: the operator maps multiples of `E (0)` to multiples
  of `E' (0)`.
-/

open MvPolynomial

noncomputable section

namespace QuantumGroup.PositivityRoute

variable {R σ τ : Type*} [CommRing R]

/-- The coefficientwise extension of a linear operator to polynomials in a further variable. -/
def mapCoeff (D : Module.End R (MvPolynomial σ R)) :
    Module.End R (Polynomial (MvPolynomial σ R)) :=
  Polynomial.lsum fun k => ((Polynomial.monomial k).restrictScalars R).comp D

@[simp]
theorem coeff_mapCoeff (D : Module.End R (MvPolynomial σ R)) (g : Polynomial (MvPolynomial σ R))
    (k : ℕ) : (mapCoeff D g).coeff k = D (g.coeff k) := by
  classical
  rw [mapCoeff, Polynomial.lsum_apply, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hk : k ∈ g.support
  · rw [if_pos hk]
  · rw [if_neg hk, Polynomial.notMem_support_iff.1 hk, map_zero]

/-- The operator `F` is the reduction at `t = 0` of an operator on polynomials in `t` that commutes
with `t` and the invariants `S` and maps the multiples of `E` to multiples of `E'`. -/
def Lifts (S : Set (MvPolynomial σ R)) (E E' : Polynomial (MvPolynomial σ R))
    (F : Module.End R (MvPolynomial σ R)) : Prop :=
  ∃ G : Module.End R (Polynomial (MvPolynomial σ R)),
    (∀ g, G (Polynomial.X * g) = Polynomial.X * G g) ∧
    (∀ s ∈ S, ∀ g, G (Polynomial.C s * g) = Polynomial.C s * G g) ∧
    (∀ g, E' ∣ G (E * g)) ∧
    ∀ g, (G g).coeff 0 = F (g.coeff 0)

namespace Lifts

variable {S : Set (MvPolynomial σ R)} {E E' E'' : Polynomial (MvPolynomial σ R)}
  {F F' : Module.End R (MvPolynomial σ R)}

/-- The zero operator lifts. -/
theorem zero : Lifts S E E' 0 :=
  ⟨0, fun _ => (mul_zero _).symm, fun _ _ _ => (mul_zero _).symm, fun _ => dvd_zero _,
    fun _ => Polynomial.coeff_zero _⟩

/-- Sums of liftable operators lift. -/
theorem add (h : Lifts S E E' F) (h' : Lifts S E E' F') : Lifts S E E' (F + F') := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  obtain ⟨G', h1', h2', h3', h4'⟩ := h'
  exact ⟨G + G', fun g => by simp [h1, h1', mul_add], fun s hs g => by
    simp [h2 s hs, h2' s hs, mul_add], fun g => dvd_add (h3 g) (h3' g), fun g => by simp [h4, h4']⟩

/-- Composites of liftable operators lift. -/
theorem comp (h : Lifts S E E' F) (h' : Lifts S E' E'' F') : Lifts S E E'' (F' * F) := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  obtain ⟨G', h1', h2', h3', h4'⟩ := h'
  refine ⟨G' * G, fun g => by simp [h1, h1'], fun s hs g => by simp [h2 s hs, h2' s hs],
    fun g => ?_, fun g => by simp [h4, h4']⟩
  obtain ⟨q, hq⟩ := h3 g
  rw [Module.End.mul_apply, hq]
  exact h3' q

/-- Multiplication by `A` lifts when `E' ∣ A E`. -/
theorem mulLeft {A : Polynomial (MvPolynomial σ R)} (h : E' ∣ A * E) :
    Lifts S E E' (LinearMap.mulLeft R (A.coeff 0)) :=
  ⟨LinearMap.mulLeft R A, fun g => mul_left_comm _ _ _, fun _ _ g => mul_left_comm _ _ _,
    fun g => by rw [LinearMap.mulLeft_apply, ← mul_assoc]; exact h.mul_right g,
    fun g => Polynomial.mul_coeff_zero A g⟩

/-- The identity lifts from `E` to itself. -/
theorem one : Lifts S E E 1 :=
  ⟨1, fun _ => rfl, fun _ _ _ => rfl, fun g => dvd_mul_right E g, fun _ => rfl⟩

/-- Multiples of liftable operators by polynomials lift. -/
theorem smul (p : MvPolynomial σ R) (h : Lifts S E E' F) : Lifts S E E' (p • F) := by
  have h' := h.comp (mulLeft (S := S) (A := Polynomial.C p) (dvd_mul_left E' _))
  rw [Polynomial.coeff_C_zero] at h'
  exact h'

/-- A lift shows that the operator is linear over the invariants. -/
theorem linear (h : Lifts S E E' F) {s : MvPolynomial σ R} (hs : s ∈ S) (f : MvPolynomial σ R) :
    F (s * f) = s * F f := by
  obtain ⟨G, -, h2, -, h4⟩ := h
  have h := congrArg (Polynomial.coeff · 0) (h2 s hs (Polynomial.C f))
  simp only [Polynomial.mul_coeff_zero, h4, Polynomial.coeff_C_zero] at h
  exact h

/-- A liftable operator maps multiples of `E (0)` to multiples of `E' (0)`. -/
theorem dvd (h : Lifts S E E' F) (f : MvPolynomial σ R) :
    E'.coeff 0 ∣ F (E.coeff 0 * f) := by
  obtain ⟨G, -, -, h3, h4⟩ := h
  obtain ⟨q, hq⟩ := h3 (Polynomial.C f)
  refine ⟨q.coeff 0, ?_⟩
  rw [← Polynomial.mul_coeff_zero, ← hq, h4, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero]

/-- A divided difference lifts from `E` to itself when the transposition fixes the coefficients
of `E` and the invariants. -/
theorem demazure [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    (hS : ∀ s ∈ S, rename (Equiv.swap a b) s = s)
    (hE : ∀ k, rename (Equiv.swap a b) (E.coeff k) = E.coeff k) :
    Lifts S E E (Soergel.demazure a b) := by
  refine ⟨mapCoeff (Soergel.demazure a b), fun g => ?_, fun s hs g => ?_, fun g => ?_,
    fun g => coeff_mapCoeff _ _ _⟩
  · ext1 k
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul]
  · ext1 k
    simp [Polynomial.coeff_C_mul, Soergel.demazure_invariant_mul hab (hS s hs)]
  · refine ⟨mapCoeff (Soergel.demazure a b) g, ?_⟩
    ext1 k
    rw [coeff_mapCoeff, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [coeff_mapCoeff, Soergel.demazure_invariant_mul hab (hE p.1)]

/-- Lifting is transported by an isomorphism of the polynomial rings. -/
theorem map (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R) {S' : Set (MvPolynomial τ R)}
    (hS : ∀ s ∈ S', φ.symm s ∈ S) (h : Lifts S E E' F) :
    Lifts S' (E.map (φ : MvPolynomial σ R →+* MvPolynomial τ R))
      (E'.map (φ : MvPolynomial σ R →+* MvPolynomial τ R))
      ((φ.toLinearMap.comp F).comp φ.symm.toLinearMap) := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  let Φ := Polynomial.mapAlgEquiv φ
  have hΦ : ∀ p, Φ p = p.map (φ : MvPolynomial σ R →+* MvPolynomial τ R) := fun p => rfl
  have hX : Φ Polynomial.X = Polynomial.X := (hΦ _).trans (Polynomial.map_X _)
  have hX' : Φ.symm Polynomial.X = Polynomial.X := by rw [AlgEquiv.symm_apply_eq, hX]
  have hC : ∀ s, Φ.symm (Polynomial.C s) = Polynomial.C (φ.symm s) := fun s => by
    rw [AlgEquiv.symm_apply_eq, hΦ, Polynomial.map_C]
    simp
  refine ⟨(Φ.toLinearMap.comp G).comp Φ.symm.toLinearMap, fun g => ?_, fun s hs g => ?_,
    fun g => ?_, fun g => ?_⟩
  · simp [hX', h1, hX]
  · simp [hC, h2 _ (hS s hs), hΦ, Polynomial.map_mul, Polynomial.map_C]
  · rw [← hΦ, ← hΦ]
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
      AlgEquiv.symm_apply_apply]
    exact map_dvd Φ (h3 _)
  · have hg : (Φ.symm g).coeff 0 = φ.symm (g.coeff 0) := by
      conv_rhs => rw [← Φ.apply_symm_apply g, hΦ, Polynomial.coeff_map]
      simp
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hΦ, Polynomial.coeff_map, h4, hg]
    rfl

end Lifts

end QuantumGroup.PositivityRoute

end
