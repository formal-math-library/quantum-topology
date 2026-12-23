/-
Representations of parallel arrows between two lines as points of the multiplicative quiver variety.
-/
import Canon.Lemmas.ShortProofs.QuiverReductionTests.LocusStable
import Canon.Lemmas.ShortProofs.QuiverSections.DegreeFractions
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Representations of the arrows alone

The representations of a quiver, with zero on the reverse arrows, lie in the fibre of the moment map
over one, as do all in which the composites at each arrow are zero.  For parallel arrows between two
lines the semi-invariants of weight `(1, -1) ^ k` are homogeneous of degree `k` on the former, so
proportional ones are zeros of the same semi-invariants.

## Main results

* `ShortProofs.QuiverReductionTests.exists_fibrePoint`: these points of the fibre.
* `ShortProofs.QuiverReductionTests.eq_zero_iff_of_proportional`: proportional representations.
* `ShortProofs.QuiverReductionTests.locus_derivation_eq_zero`: a derivation is determined by its
  values on the coordinates.
-/

noncomputable section

open QuantumGroup ReductiveDatum
open scoped Polynomial

namespace ShortProofs.QuiverReductionTests

/-- A derivation out of a localised polynomial ring that kills the variables is zero. -/
theorem away_derivation_eq_zero {ι A : Type*} [Ring A] [Algebra ℂ A] {f : MvPolynomial ι ℂ}
    (χ : Localization.Away f →ₐ[ℂ] A) (D : Localization.Away f →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = χ a * D b + D a * χ b)
    (hX : ∀ e, D (algebraMap (MvPolynomial ι ℂ) _ (MvPolynomial.X e)) = 0) : D = 0 := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  let ψ : Localization.Away f →ₐ[ℂ] TrivSqZeroExt A A :=
    AlgHom.ofLinearMap
      ((TrivSqZeroExt.inlAlgHom ℂ A A).toLinearMap ∘ₗ χ.toLinearMap +
        ((TrivSqZeroExt.inrHom A A).restrictScalars ℂ) ∘ₗ D)
      (by ext <;> simp [h1])
      (fun a b => by ext <;> simp [hD])
  have e : ψ = (TrivSqZeroExt.inlAlgHom ℂ A A).comp χ :=
    Localization.algHom_ext (A := MvPolynomial ι ℂ) (Submonoid.powers f)
      (MvPolynomial.algHom_ext fun e => TrivSqZeroExt.ext (add_zero _)
        ((zero_add _).trans (hX e)))
  exact LinearMap.ext fun z => by
    simpa [ψ] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e z)

/-- A derivation out of `O(M_fr(Q, d)°)` that kills the coordinates is zero. -/
theorem locus_derivation_eq_zero {Q : SourceTargetQuiver} [Fintype Q.I₁] {d : Q.I₀ → ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] (χ : FramedLocusRing ℂ Q d →ₐ[ℂ] A) (D : FramedLocusRing ℂ Q d →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = χ a * D b + D a * χ b)
    (hX : ∀ x i j, D (FramedLocusRing.gen ℂ Q d x i j) = 0) : D = 0 :=
  away_derivation_eq_zero (f := locusDeterminant ℂ Q d) χ D hD fun e => hX e.1 e.2.1 e.2.2

section Representation

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]

/-- The representations of the doubled quiver in which the two composites at each arrow are zero lie
in the fibre over one. -/
theorem exists_fibrePoint (X : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B)
    (Y : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B) (hX : ∀ e, X e * Y e = 0)
    (hY : ∀ e, Y e * X e = 0) :
    ∃ x : FramedLocusRing ℂ Q d →ₐ[ℂ] B,
      (∀ e i j, x (FramedLocusRing.gen ℂ Q d (.inl e) i j) = X e i j) ∧
      (∀ e i j, x (FramedLocusRing.gen ℂ Q d (.inr e) i j) = Y e i j) ∧
        ∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d 1, x z = 0 := by
  let F : Q.MatrixFamily d B := Sum.rec X Y
  obtain ⟨x, hx⟩ := QuiverFrobenius.exists_locusPoint (k := ℂ) F fun e => by
    change IsUnit (1 + X e * Y e).det
    rw [hX, add_zero, Matrix.det_one]
    exact isUnit_one
  refine ⟨x, fun e => hx (.inl e), fun e => hx (.inr e), fun z hz => ?_⟩
  have hl : ∀ e, (FramedLocusRing.gen ℂ Q d (.inl e)).map x = X e := fun e =>
    Matrix.ext fun i j => hx (.inl e) i j
  have hr : ∀ e, (FramedLocusRing.gen ℂ Q d (.inr e)).map x = Y e := fun e =>
    Matrix.ext fun i j => hx (.inr e) i j
  have one : ∀ {m n : ℕ} {M : Matrix (Fin m) (Fin n) (FramedLocusRing ℂ Q d)}
      {N : Matrix (Fin n) (Fin m) (FramedLocusRing ℂ Q d)} {A B}, M.map x = A → N.map x = B →
      A * B = 0 → (1 + M * N).map x = 1 := fun h h' h0 => by
    rw [Matrix.map_add _ (map_add x), Matrix.map_mul (f := x),
      Matrix.map_one _ (map_zero x) (map_one x), h, h', h0, add_zero]
  have ha : ∀ a, (momentFactor ℂ Q d a).map x = 1 := by
    rintro (e | e)
    · exact one (hl e) (hr e) (hX e)
    · let M : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
      let N : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
      have h : IsUnit (1 + N * M).det := by
        rw [Matrix.det_one_add_mul_comm]
        exact QuiverFrobenius.isUnit_det_locus ℂ d e
      exact (QuiverFrobenius.map_nonsing_inv x.toRingHom h).trans
        ((congrArg Inv.inv (one (hr e) (hl e) (hY e))).trans inv_one)
  have hμ : ∀ v, (FramedLocusRing.momentMap ℂ Q d v).map x = 1 := fun v => by
    refine (map_list_prod x.mapMatrix.toRingHom _).trans (List.prod_eq_one fun M hM => ?_)
    obtain ⟨M', hM', rfl⟩ := List.mem_map.1 hM
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hM'
    change Matrix.map _ x = 1
    split_ifs with h
    · subst h
      exact ha a
    · exact Matrix.map_one _ (map_zero x) (map_one x)
  refine (Ideal.span_le (I := RingHom.ker x)).2 ?_ hz
  rintro _ ⟨v, i, j, rfl⟩
  have h1 := congrFun (congrFun (hμ v) i) j
  rw [Matrix.map_apply] at h1
  change x _ = 0
  rw [Pi.one_apply, one_smul, Matrix.sub_apply, map_sub, h1, sub_eq_zero, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- So do the representations of `Q` itself, with zero on the reverse arrows. -/
theorem exists_representation (X : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B) :
    ∃ x : FramedLocusRing ℂ Q d →ₐ[ℂ] B,
      (∀ e i j, x (FramedLocusRing.gen ℂ Q d (.inl e) i j) = X e i j) ∧
      (∀ e i j, x (FramedLocusRing.gen ℂ Q d (.inr e) i j) = 0) ∧
        ∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d 1, x z = 0 :=
  exists_fibrePoint X 0 (fun _ => Matrix.mul_zero _) fun _ => Matrix.zero_mul _

end Representation

section Lines

open QuiverSections

variable {n : ℕ}

/-- The functions on the open locus of parallel arrows between two lines. -/
abbrev LocusLines (n : ℕ) := FramedLocusRing ℂ (parallelArrows n) fun _ => 1

/-- The coordinate of an arrow. -/
abbrev lineCoord (e : Fin n) : LocusLines n :=
  FramedLocusRing.gen ℂ (parallelArrows n) (fun _ => 1) (.inl e) (0 : Fin 1) (0 : Fin 1)

/-- The coordinate of the reverse of an arrow. -/
abbrev lineReverse (e : Fin n) : LocusLines n :=
  FramedLocusRing.gen ℂ (parallelArrows n) (fun _ => 1) (.inr e) (0 : Fin 1) (0 : Fin 1)

/-- The fibre over one. -/
abbrev linesFibre (n : ℕ) : Ideal (LocusLines n) :=
  FramedLocusRing.fibreIdeal ℂ (parallelArrows n) (fun _ => 1) 1

/-- The semi-invariants of weight `(1, -1) ^ k` are homogeneous of degree `k` on every line of
representations of the arrows alone. -/
theorem exists_eq_monomial_of_semiInvariant {a : Fin n → ℂ} {φ : LocusLines n →ₐ[ℂ] ℂ[X]}
    (hφ : ∀ e, φ (lineCoord e) = Polynomial.C (a e) * Polynomial.X)
    (hφ' : ∀ e, φ (lineReverse e) = 0) (hI : ∀ z ∈ linesFibre n, φ z = 0) {k : ℕ} {z : LocusLines n}
    (hz : z ∈ (FramedLocusRing.action (parallelArrows n) fun _ => 1).semiInvariants (linesFibre n)
      (![1, -1] : Fin 2 → ℤ) k) : φ z = Polynomial.monomial k ((φ z).coeff k) := by
  let μ := Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1)
  let E := vertexDerivation (FramedLocusRing.action (parallelArrows n) fun _ => 1) (0 : Fin 2)
    (lieAlgebra.h _ ℂ μ)
  have hnat := QuiverFrobenius.isNaturalAction_locusAction (Q := parallelArrows n) (d := fun _ => 1)
  have hE : ∀ e, E (lineCoord e) = lineCoord e ∧ E (lineReverse e) = -lineReverse e := fun e => by
    have h1 := hnat.act_h (0 : Fin 2) (.inl e) (0 : Fin 1) (0 : Fin 1) μ
    have h2 := hnat.act_h (0 : Fin 2) (.inr e) (0 : Fin 1) (0 : Fin 1) μ
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> simp [vertexWeight, μ, Algebra.smul_def]
  have key : φ.toLinearMap ∘ₗ E.toLinearMap =
      (LinearMap.mulLeft ℂ Polynomial.X ∘ₗ Polynomial.derivative) ∘ₗ φ.toLinearMap := by
    refine sub_eq_zero.1 (locus_derivation_eq_zero φ _ (fun x y => ?_) ?_)
    · simp
      ring
    · rintro (e | e) i j <;> obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _ <;>
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      · change φ (E (lineCoord e)) - Polynomial.X * Polynomial.derivative (φ (lineCoord e)) = 0
        rw [(hE e).1, hφ, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, mul_comm,
          sub_self]
      · change φ (E (lineReverse e)) - Polynomial.X * Polynomial.derivative (φ (lineReverse e)) = 0
        rw [(hE e).2, map_neg, hφ']
        simp
  have h : Polynomial.X * Polynomial.derivative (φ z) = (k : ℂ) • φ z := by
    have h1 := hI _ ((hz (0 : Fin 2)).1 μ)
    rw [map_sub, sub_eq_zero, map_smul] at h1
    refine (LinearMap.congr_fun key z).symm.trans (h1.trans ?_)
    simp [μ]
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_monomial]
  split_ifs with hi
  · rw [hi]
  · have h1 := congrArg (fun p => Polynomial.coeff p i) h
    rcases i with _ | i
    · simp at h1
      exact h1.resolve_left hi
    · simp [Polynomial.coeff_derivative] at h1
      have h2 : ((k : ℂ) - ((i + 1 : ℕ) : ℂ)) * (φ z).coeff (i + 1) = 0 := by
        push_cast
        linear_combination -h1
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Nat.cast_injective.ne hi))

/-- Two maps out of `O(M_fr(Q, d)°)` with the same values on the coordinates are equal. -/
theorem locus_algHom_ext {Q : SourceTargetQuiver} [Fintype Q.I₁] {d : Q.I₀ → ℕ} {A : Type*}
    [CommRing A] [Algebra ℂ A] {φ ψ : FramedLocusRing ℂ Q d →ₐ[ℂ] A}
    (h : ∀ x i j, φ (FramedLocusRing.gen ℂ Q d x i j) = ψ (FramedLocusRing.gen ℂ Q d x i j)) :
    φ = ψ :=
  Localization.algHom_ext (A := MvPolynomial (Q.Entry d) ℂ)
    (Submonoid.powers (locusDeterminant ℂ Q d)) (MvPolynomial.algHom_ext fun e => h e.1 e.2.1 e.2.2)

/-- **Proportional representations of the arrows alone are zeros of the same semi-invariants.** -/
theorem eq_zero_iff_of_proportional {x y : LocusLines n →ₐ[ℂ] ℂ} {c : ℂ} (hc : c ≠ 0)
    (hy : ∀ e, y (lineCoord e) = c * x (lineCoord e)) (hx' : ∀ e, x (lineReverse e) = 0)
    (hy' : ∀ e, y (lineReverse e) = 0) {k : ℕ} {z : LocusLines n}
    (hz : z ∈ (FramedLocusRing.action (parallelArrows n) fun _ => 1).semiInvariants (linesFibre n)
      (![1, -1] : Fin 2 → ℤ) k) : x z = 0 ↔ y z = 0 := by
  obtain ⟨φ, h, h', hI⟩ := exists_representation (Q := parallelArrows n) (d := fun _ => 1)
    (fun e => Matrix.of fun _ _ => Polynomial.C (x (lineCoord e)) * Polynomial.X)
  have hev : ∀ (w : LocusLines n →ₐ[ℂ] ℂ) (b : ℂ), (∀ e, w (lineCoord e) = b * x (lineCoord e)) →
      (∀ e, w (lineReverse e) = 0) → w z = (φ z).coeff k * b ^ k := fun w b hw hw' => by
    have e : w = (Polynomial.aeval b).comp φ := locus_algHom_ext fun a i j => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      rcases a with a | a
      · refine (hw a).trans ((mul_comm _ _).trans ?_)
        simp [h]
      · exact (hw' a).trans (by simp [h'])
    rw [e, AlgHom.comp_apply, exists_eq_monomial_of_semiInvariant (fun e => h e 0 0)
      (fun e => h' e 0 0) hI hz, Polynomial.aeval_monomial]
    simp
  rw [hev x 1 (fun e => (one_mul _).symm) hx', hev y c hy hy', one_pow, mul_one,
    mul_eq_zero_iff_right (pow_ne_zero k hc)]

end Lines

end ShortProofs.QuiverReductionTests

end
