/-
Equivariance of the powers of the generators of an arrow between different vertices.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusGenerators
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentre
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardAction

/-!
# The `ℓ`-th powers of an arrow transform classically

A standard action sends a matrix of generators `X` to `S X S'` in the convolution algebra.  If `X`
exchanges with itself, the entrywise `ℓ`-th power of `S X S'` is the product of those of the three
factors by the `q`-binomial theorem, so the quantum group acts on `x_ij ^ ℓ` by the steps of the
natural action.

* `QuantumGroup.QuiverFrobenius.map_pow_gauge`: the entrywise power of `S X T'`.
* `QuantumGroup.QuiverFrobenius.ActsBySteps`: a matrix on which the quantum group acts by steps.
* `QuantumGroup.QuiverFrobenius.actsBySteps_pow`: the powers of an arrow.
* `QuantumGroup.QuiverFrobenius.isRestrictedEquivariant_of_actsBySteps`: equivariance.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver WithConv

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

section Powers

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M ℓ : ℕ}

/-- The entries in a row of an exchanged matrix. -/
theorem exch_row {S S' : Matrix (Fin N) (Fin N) B}
    (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S') (i : Fin N) {a b : Fin N} (hab : a < b) :
    S i a * S i b = (↑q⁻¹ : k) • (S i b * S i a) := by
  have e := congrFun (congrFun hS.exch (i, i)) (a, b)
  rw [Matrix.mul_assoc, rMat_mul_apply, mul_rMat_apply, legTwo_mul_legOne_apply,
    legOne_mul_legTwo_apply, legOne_mul_legTwo_apply] at e
  simp only [glRDiag, glROff, if_pos hab, if_neg hab.ne, if_true, if_neg (lt_irrefl i), one_smul,
    zero_smul, add_zero] at e
  linear_combination (norm := module) -e

theorem exch_one (N : ℕ) :
    Exch (rMat q N) (rMat q⁻¹ N) (1 : Matrix (Fin N) (Fin N) B) 1 1 1 where
  exch := by simp [legOne, legTwo]
  r_mul := rMat_mul_inv q N
  r'_mul := rMat_inv_mul q N
  t_mul := Matrix.one_mul 1
  t'_mul := Matrix.one_mul 1
  s_mul := Matrix.one_mul 1
  s'_mul := Matrix.one_mul 1

/-- The entrywise `ℓ`-th power of `S X T'` is the product of those of the factors. -/
theorem map_pow_gauge (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ)
    {X : Matrix (Fin N) (Fin M) B} {S S' : Matrix (Fin N) (Fin N) B}
    {T T' : Matrix (Fin M) (Fin M) B}
    (hX : rMat q N * legTwo N X * legOne X M = legOne X N * legTwo M X * rMat21 q M)
    (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S') (hT : Exch (rMat q M) (rMat q⁻¹ M) T T' T T')
    (hST : ∀ i j a b, Commute (S i j) (T a b)) (hXS : ∀ i j a b, Commute (X i j) (S a b))
    (hXT : ∀ i j a b, Commute (X i j) (T a b)) :
    (S * X * T').map (· ^ ℓ) = S.map (· ^ ℓ) * (X.map (· ^ ℓ) * T'.map (· ^ ℓ)) := by
  have cXT : ∀ i j a b, Commute (X i j) (T' a b) := fun i j a b =>
    commute_inverse_entry hT.t_mul hT.t'_mul (hXT i j) a b
  have cST : ∀ i j a b, Commute (S i j) (T' a b) := fun i j a b =>
    commute_inverse_entry hT.t_mul hT.t'_mul (hST i j) a b
  have hP : rMat q N * legTwo N (S * X) * legOne (S * X) M =
      legOne (S * X) N * legTwo M (S * X) * rMat21 q M := by
    have := exchange_gauge hX hS (exch_one M) (fun i j a b => ?_) hXS fun i j a b => ?_
    · simpa only [Matrix.mul_one] using this
    all_goals rcases eq_or_ne a b with rfl | h <;> simp [*]
  have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  have hleft : ∀ i b, (S * X) i b ^ ℓ = ∑ a, S i a ^ ℓ * X a b ^ ℓ := fun i b => by
    rw [Matrix.mul_apply, sum_pow_of_qcomm (q := q⁻¹) hq' hℓ fun a c hac => ?_]
    · exact Finset.sum_congr rfl fun a _ => ((hXS a b i a).symm).mul_pow ℓ
    have e : X a b * X c b = (↑q⁻¹ : k) • (X c b * X a b) := by
      rw [exch_same_col hX hac b, smul_smul, Units.inv_mul, one_smul]
    calc S i a * X a b * (S i c * X c b) = S i a * S i c * (X a b * X c b) := by
          rw [mul_assoc, ← mul_assoc (X a b), (hXS a b i c).eq]; simp only [mul_assoc]
      _ = ((↑q⁻¹ : k) ^ 2) • (S i c * S i a * (X c b * X a b)) := by
          rw [exch_row hS i hac, e, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
      _ = ((↑q⁻¹ : k) ^ 2) • (S i c * X c b * (S i a * X a b)) := by
          rw [mul_assoc (S i c) (X c b), ← mul_assoc (X c b), (hXS c b i a).eq]
          simp only [mul_assoc]
  ext i j
  have hz : IsPlane q (Matrix.of fun (_ : Fin 1) b => (S * X) i b) := fun a b hab =>
    exch_same_row hP i hab
  have hc : ∀ c a b, Commute ((S * X) i c) (T' a b) := fun c a b => by
    rw [Matrix.mul_apply]
    exact Commute.sum_left _ _ _ fun e _ => (cST i e a b).mul_left (cXT e c a b)
  calc (S * X * T') i j ^ ℓ
      = ((Matrix.of fun (_ : Fin 1) b => (S * X) i b) * T' : Matrix (Fin 1) (Fin M) B) 0 j ^ ℓ :=
        rfl
    _ = ∑ b, (S * X) i b ^ ℓ * T' b j ^ ℓ := by
        rw [hz.mul_pow_of_exch hq hℓ hT (fun _ c a b => hc c a b) j]
        rfl
    _ = _ := by
        simp only [hleft]
        simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc, Matrix.map_apply]
        exact Finset.sum_comm

end Powers

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {A : Type*}
  [Ring A] [Algebra ℂ A] {ℓ : ℕ}

/-- The quantum group acts on the entries of `M` along every step family by the divided powers of
the steps. -/
def ActsBySteps (ρ : QuantumGlModuleAlgebra q d A) (ℓ : ℕ) {r c : Q.I₀}
    (M : Matrix (Fin (d r)) (Fin (d c)) A) : Prop :=
  ∀ (w : Q.I₀) (h : ((Fin (d w) → ℤ) →+ ℤ) → ℕ → VertexUq d q w) (u : ℕ → ℕ → ℂ)
    (lft rgt : ((Fin (d w) → ℤ) →+ ℤ) → ℕ → ℕ → ((Fin (d w) → ℤ) →+ ℤ))
    (S : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ), IsStepFamily d q w A ℓ h u lft rgt S →
      ∀ ν n, M.map ((ρ.atVertex w).act (h ν n)) = frobeniusStep ℓ (S r) (S c) M n

theorem frobeniusStep_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (S : Matrix m m ℂ) (S' : Matrix n n ℂ) (a : ℂ) (M : Matrix m n A) (e : ℕ) :
    frobeniusStep ℓ S S' (a • M) e = a • frobeniusStep ℓ S S' M e := by
  have hM : M.map (a • (LinearMap.id : A →ₗ[ℂ] A)) = a • M := by ext i j; simp
  rw [frobeniusStep, frobeniusStep]
  split_ifs
  · rw [← hM, ← map_dividedStep]
    ext i j
    simp
  · simp

theorem ActsBySteps.smul {ρ : QuantumGlModuleAlgebra q d A} {r c : Q.I₀}
    {M : Matrix (Fin (d r)) (Fin (d c)) A} (hM : ActsBySteps ρ ℓ M) (a : ℂ) :
    ActsBySteps ρ ℓ (a • M) := fun w h u lft rgt S hS ν n => by
  rw [frobeniusStep_smul, ← hM w h u lft rgt S hS ν n]
  ext i j
  simp

/-- **The `ℓ`-th powers of the entries of an arrow between different vertices.** -/
theorem actsBySteps_pow (hℓ : Odd ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) {G : Q.MatrixFamily d A}
    {ρ : QuantumGlModuleAlgebra q d A} (hρ : IsStandardAction G ρ) (x : Q.I₁ ⊕ Q.I₁)
    (hx : Q.doubledSource x ≠ Q.doubledTarget x)
    (hX : rMat q _ * legTwo _ (G x) * legOne (G x) _ =
      legOne (G x) _ * legTwo _ (G x) * rMat21 q _) :
    ActsBySteps ρ ℓ ((G x).map (· ^ ℓ)) := fun w h u lft rgt S hS ν n => by
  rw [← hS.family.sandwich_eq_frobeniusStep hℓ.pos.ne' (hS.row _) (hS.col _) (hS.sq_zero _)
    (hS.sq_zero _) _ ν n]
  have hf := isExchangeFamily_coeff d q w A
  have e := map_pow_gauge (X := (G x).map (constHom (k := ℂ) (H := VertexUq d q w))) hq hℓ
    (S := rowCoeff A (vertexRep d q w _)) (T := rowCoeff A (vertexRep d q w _)) ?_
    (hf.exch_self (Q.doubledSource x)) (hf.exch_self (Q.doubledTarget x)) (hf.commute hx)
    (fun i j a b => ?_) (fun i j a b => ?_)
  · rw [← actionHom_gen hρ w x] at e
    have hp : ((G x).map (constHom (k := ℂ) (H := VertexUq d q w))).map (· ^ ℓ) =
        ((G x).map (· ^ ℓ)).map constHom := by
      ext i j
      simp
    rw [hp] at e
    rw [← e]
    ext i j
    simp only [Matrix.map_apply, ← map_pow]
    rfl
  · have key := congrArg (fun Z => Z.map (constHom (k := ℂ) (H := VertexUq d q w))) hX
    simpa only [Matrix.map_mul, map_legOne, map_legTwo, map_rMat, map_rMat21]
      using key
  · exact commute_constHom_rowCoeff _ _ a b
  · exact commute_constHom_rowCoeff _ _ a b

/-- **Equivariance holds once the quantum group acts by steps on the images of the coordinate
functions.** -/
theorem isRestrictedEquivariant_of_actsBySteps
    {σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d)}
    (hσ : IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ) (ρ : QuantumGlModuleAlgebra q d A)
    (φ : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] A)
    (hFr : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q))
    (hℓ : Odd ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (hφ : ∀ x, ActsBySteps ρ ℓ ((QuiverCoordinateRing.gen ℂ Q d x).map φ)) :
    IsRestrictedEquivariant σ ρ φ := by
  have hq' : q ^ ℓ = 1 := Units.ext (by simpa using hq.pow_eq_one)
  refine isRestrictedEquivariant_of_steps hσ ρ φ hFr
    (orderOf_units.symm.trans hq.eq_orderOf.symm) (fun w μ x i j => ?_) (fun w p n x i j => ?_)
    fun w p n x i j => ?_
  · have := congrFun (congrFun (hφ x w _ _ _ _ _ (isStepFamily_K hℓ.pos.ne' hq') μ 0) i) j
    simpa [torusFamily, frobeniusStep, dividedStep_zero] using this
  · have := congrFun (congrFun (hφ x w _ _ _ _ _ (isStepFamily_E hℓ hq' p) 0 n) i) j
    simpa [RestrictedUq.K_zero] using this
  · have := congrFun (congrFun (hφ x w _ _ _ _ _ (isStepFamily_F hℓ hq' p) 0 n) i) j
    simpa [RestrictedUq.K_zero] using this

end QuantumGroup.QuiverFrobenius

end
