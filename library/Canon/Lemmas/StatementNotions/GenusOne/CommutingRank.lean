/-
The number of parameters of a commuting pair of matrices.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CommutantTrace
import Canon.Lemmas.StatementNotions.SurfaceRelations.Count

/-!
# Parameters of a commuting pair

Lemmas only.  Let `X` and `Y` be points over an algebraically closed field of a linear group whose
Lie algebra has a non-degenerate trace form, with `Y X = Z X Y` for a constant matrix `Z`.  Then the
logarithmic derivatives of the pair have rank at most the dimension of the group plus the number of
parameters of the eigenvalues of `X`.

## Main results

* `StatementNotions.GenusOne.finrank_range_logDerivative_add_le`: one matrix.
* `StatementNotions.GenusOne.finrank_range_prod_logDerivative_le`: the pair.
-/

noncomputable section

open Module StatementNotions.SurfaceRelations

namespace StatementNotions.GenusOne

variable {N : ℕ} {k E : Type*} [Field k] [Field E] [Algebra k E] [IsAlgClosed E]

/-- The logarithmic derivative of a matrix along a derivation that kills its eigenvalues is
orthogonal to the matrices that commute with it. -/
theorem trace_logDerivative_mul_eq_zero (X : GL (Fin N) E) {D : Derivation k E E}
    (hD : ∀ a, X.val.charpoly.IsRoot a → D a = 0) {w : Matrix (Fin N) (Fin N) E}
    (hw : X.val * w = w * X.val) : (logDerivative X D * w).trace = 0 := by
  have hw' : X.val * (w * (X⁻¹).val) = w * (X⁻¹).val * X.val := by
    rw [← mul_assoc, hw, mul_assoc, mul_assoc, X.mul_inv, X.inv_mul]
  have h := trace_commutator_mul_eq_zero (V := Fin N → E) (X := X.val.toLin')
    (w := (w * (X⁻¹).val).toLin') (B := (X.val.map D).toLin') (p := X.val.charpoly) D
    (AddMonoidHom.mk' (fun v => D ∘ v) fun v v' => funext fun i => D.map_add _ _)
    (fun a v => funext fun i => ?_) ?_ ?_ hD fun v => funext fun i => ?_
  · rw [End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq] at h
    change ((X⁻¹).val * X.val.map D * w).trace = 0
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, h]
  · simp [D.leibniz, mul_comm, add_comm]
  · exact (Matrix.toLin'_mul _ _).symm.trans ((congrArg _ hw').trans (Matrix.toLin'_mul _ _))
  · exact (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : _ ≃ₐ[E] _).toAlgHom X.val _).trans
      ((congrArg _ X.val.aeval_self_charpoly).trans (map_zero _))
  · simp [Matrix.mulVec, dotProduct, D.leibniz, Finset.sum_add_distrib, mul_comm]

variable {𝔤 : Submodule E (Matrix (Fin N) (Fin N) E)}
  (h𝔤 : ∀ y ∈ 𝔤, (∀ z ∈ 𝔤, (y * z).trace = 0) → y = 0)
  {U : Type*} [AddCommGroup U] [Module E U] [FiniteDimensional E U]

include h𝔤

omit [IsAlgClosed E] in
/-- The matrices that are orthogonal to a subspace. -/
theorem finrank_add_finrank_le_of_trace {S Z : Submodule E (Matrix (Fin N) (Fin N) E)}
    (hS : S ≤ 𝔤) (hZ : Z ≤ 𝔤) (h : ∀ y ∈ S, ∀ z ∈ Z, (y * z).trace = 0) :
    finrank E S + finrank E Z ≤ finrank E 𝔤 := by
  let B : LinearMap.BilinForm E 𝔤 := LinearMap.mk₂ E (fun y z => (y.1 * z.1).trace)
    (fun y y' z => by simp [add_mul]) (fun c y z => by simp) (fun y z z' => by simp [mul_add])
    fun c y z => by simp
  have hB : LinearMap.ker B = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy => Subtype.ext
    (h𝔤 y.1 y.2 fun z hz => LinearMap.congr_fun hy ⟨z, hz⟩)
  have h1 := B.finrank_add_finrank_orthogonal' (Z.comap 𝔤.subtype)
  have hle : S.comap 𝔤.subtype ≤ B.orthogonal (Z.comap 𝔤.subtype) := fun y hy z hz =>
    (Matrix.trace_mul_comm z.1 y.1).trans (h _ hy _ hz)
  have h2 := Submodule.finrank_mono hle
  rw [hB, inf_bot_eq, finrank_bot] at h1
  rw [(Submodule.comapSubtypeEquivOfLe hS).finrank_eq] at h2
  rw [(Submodule.comapSubtypeEquivOfLe hZ).finrank_eq] at h1
  omega

/-- **The logarithmic derivatives of one matrix**: their rank is at most the dimension of its
conjugacy class plus the number of parameters of its eigenvalues. -/
theorem finrank_range_logDerivative_add_le (X : GL (Fin N) E)
    (hX : ∀ D : Derivation k E E, logDerivative X D ∈ 𝔤) (τ : Derivation k E E →ₗ[E] U)
    (hτ : ∀ D, τ D = 0 → ∀ a, X.val.charpoly.IsRoot a → D a = 0) :
    finrank E (LinearMap.range (logDerivative (k := k) X)) +
      finrank E (𝔤 ⊓ LinearMap.ker (LinearMap.mulLeft E X.val - LinearMap.mulRight E X.val) :
        Submodule E (Matrix (Fin N) (Fin N) E)) ≤ finrank E 𝔤 + finrank E (LinearMap.range τ) := by
  have h1 := finrank_range_add_finrank_map_ker (logDerivative (k := k) X) τ
  have h2 := finrank_add_finrank_le_of_trace h𝔤 (S := (LinearMap.ker τ).map (logDerivative X))
    (Submodule.map_le_iff_le_comap.2 fun D _ => hX D) (inf_le_left (b := LinearMap.ker
      (LinearMap.mulLeft E X.val - LinearMap.mulRight E X.val))) (by
      rintro _ ⟨D, hD, rfl⟩ z hz
      exact trace_logDerivative_mul_eq_zero X (hτ D hD) (sub_eq_zero.1 hz.2))
  omega

/-- **The logarithmic derivatives of a pair of matrices that commute up to a constant.** -/
theorem finrank_range_prod_logDerivative_le {X Y Z : GL (Fin N) E}
    (hXY : Y.val * X.val = Z.val * X.val * Y.val) (hZ : ∀ D : Derivation k E E, Z.val.map D = 0)
    (hX : ∀ D : Derivation k E E, logDerivative X D ∈ 𝔤)
    (hY : ∀ D : Derivation k E E, logDerivative Y D ∈ 𝔤) (τ : Derivation k E E →ₗ[E] U)
    (hτ : ∀ D, τ D = 0 → ∀ a, X.val.charpoly.IsRoot a → D a = 0) :
    finrank E (LinearMap.range ((logDerivative (k := k) X).prod (logDerivative Y))) ≤
      finrank E 𝔤 + finrank E (LinearMap.range τ) := by
  have h1 := finrank_range_logDerivative_add_le h𝔤 X hX τ hτ
  have h2 : finrank E ((LinearMap.ker (logDerivative (k := k) X)).map (logDerivative Y)) ≤ _ :=
    Submodule.finrank_mono (t := 𝔤 ⊓ LinearMap.ker
      (LinearMap.mulLeft E X.val - LinearMap.mulRight E X.val)) (by
      rintro _ ⟨D, hD, rfl⟩
      refine ⟨hY D, sub_eq_zero.2 ?_⟩
      have hD' := logDerivative_eq_zero_iff.1 hD
      have h3 := congrArg (fun m : Matrix (Fin N) (Fin N) E =>
        (m.map D : Matrix (Fin N) (Fin N) E)) hXY
      simp only [map_mul_derivation, hD', hZ D, zero_mul, mul_zero, add_zero, zero_add] at h3
      have h4 : X.val * (Y⁻¹).val = (Y⁻¹).val * (Z.val * X.val) := by
        rw [← one_mul (X.val * (Y⁻¹).val), ← Y.inv_mul, mul_assoc, ← mul_assoc Y.val, hXY,
          mul_assoc _ Y.val, Y.mul_inv, mul_one]
      change X.val * ((Y⁻¹).val * Y.val.map D) = (Y⁻¹).val * Y.val.map D * X.val
      rw [← mul_assoc, h4, mul_assoc, ← h3, mul_assoc])
  rw [finrank_range_prod]
  omega

end StatementNotions.GenusOne

end
