/-
The localised algebra of a quiver with one arrow between different vertices.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# A single arrow between different vertices

The algebra of such a quiver depends only on the two dimensions, and a family for it is an edge
pair with one inverse matrix.

* `QuantumGroup.QuiverFrobenius.one_add_mul_flip_inv`: from an inverse of `1 + c X D` one of
  `1 + c D X`.
* `QuantumGroup.QuiverFrobenius.isLocalizedFamily_of_edge`: families for a single arrow.
* `QuantumGroup.QuiverFrobenius.IsPowerMap`: a map of polynomials onto the powers of the
  generators.
* `QuantumGroup.QuiverFrobenius.PowersIndependent`: such maps are injective.
* `QuantumGroup.QuiverFrobenius.powersIndependent_of_oneArrow`: reduction to the quiver
  `oneArrow`.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]

section Flip

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : k}
  {X : Matrix m n B} {D : Matrix n m B} {Y : Matrix m m B}

theorem one_add_mul_flip_inv (h : (1 + c • (X * D)) * Y = 1) :
    (1 + c • (D * X)) * (1 - c • (D * (Y * X))) = 1 := by
  have e : Y * X + c • (X * (D * (Y * X))) = X := by
    have := congrArg (fun Z => Z * X) h
    simpa [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.smul_mul] using this
  calc (1 + c • (D * X)) * (1 - c • (D * (Y * X)))
      = 1 + c • (D * X) - c • (D * (Y * X + c • (X * (D * (Y * X))))) := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_assoc, smul_add]
    _ = 1 := by rw [e, add_sub_cancel_right]

theorem one_add_mul_flip_inv' (h : Y * (1 + c • (X * D)) = 1) :
    (1 - c • (D * (Y * X))) * (1 + c • (D * X)) = 1 := by
  have e : Y * X + c • (Y * (X * (D * X))) = X := by
    have := congrArg (fun Z => Z * X) h
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
      using this
  calc (1 - c • (D * (Y * X))) * (1 + c • (D * X))
      = 1 + c • (D * X) - c • (D * (Y * X + c • (Y * (X * (D * X))))) := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_add, smul_sub]
        abel
    _ = 1 := by rw [e, add_sub_cancel_right]

end Flip

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] in
variable (q) in
/-- The inverse of `1 + c D X` built from one of `1 + c X D`. -/
def edgeTargetInv (G : Q.MatrixFamily d B)
    (Ys : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B) (e : Q.I₁) :
    Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B :=
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
  let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
  1 - ((q : k) - (↑q⁻¹ : k)) • (D * (Ys e * X))

variable [Subsingleton Q.I₁] (hne : ∀ e, Q.s e ≠ Q.t e)

include hne in
/-- A family of one edge pair with an inverse of `1 + c X D` satisfies the relations of the
localised algebra. -/
theorem isLocalizedFamily_of_edge (G : Q.MatrixFamily d B)
    (Ys : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (hG : ∀ e, IsEdgePair q (G (.inl e)) (G (.inr e)))
    (h₁ : ∀ e, sourceFactor ((q : k) - ↑q⁻¹) G e * Ys e = 1)
    (h₂ : ∀ e, Ys e * sourceFactor ((q : k) - ↑q⁻¹) G e = 1) :
    IsLocalizedFamily q G Ys (edgeTargetInv q G Ys) where
  loop e h := absurd h (hne e)
  edge e _ := hG e
  braid x y hxy := absurd hxy (by
    rcases x with e | e <;> rcases y with f | f <;> simp [Subsingleton.elim e f])
  source_mul := h₁
  mul_source := h₂
  target_mul e := by
    have h := h₁ e
    simp only [sourceFactor, targetFactor, edgeTargetInv, dif_neg (hne e)] at h ⊢
    exact one_add_mul_flip_inv h
  mul_target e := by
    have h := h₂ e
    simp only [sourceFactor, targetFactor, edgeTargetInv, dif_neg (hne e)] at h ⊢
    exact one_add_mul_flip_inv' h

variable (q) (ℓ : ℕ)

omit [Subsingleton Q.I₁] in
/-- The map sends every variable to the `ℓ`-th power of its generator. -/
def IsPowerMap (φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d) : Prop :=
  ∀ z : Q.Entry d, φ (MvPolynomial.X z) =
    LocalizedQuantumQuiverAlgebra.gen q Q d z.1 z.2.1 z.2.2 ^ ℓ

omit [Subsingleton Q.I₁] in
variable (Q d) in
/-- The `ℓ`-th powers of the generators of the localised algebra are algebraically independent. -/
def PowersIndependent : Prop :=
  ∀ φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d,
    IsPowerMap q ℓ φ → Function.Injective φ

variable {q ℓ}

include hne in
/-- The powers are independent for a single arrow with dimensions `N`, `M` if they are for
`oneArrow`. -/
theorem powersIndependent_of_oneArrow {N M : ℕ} (hs : ∀ e, d (Q.s e) = N)
    (ht : ∀ e, d (Q.t e) = M) [Inhabited Q.I₁] (h : PowersIndependent q oneArrow ![N, M] ℓ) :
    PowersIndependent q Q d ℓ := by
  intro φ hφ
  let c : k := (q : k) - ↑q⁻¹
  let G₀ := LocalizedQuantumQuiverAlgebra.gen q oneArrow ![N, M]
  have hG₀ := isLocalizedFamily_gen (q := q) (Q := oneArrow) (d := ![N, M])
  let G : Q.MatrixFamily d (LocalizedQuantumQuiverAlgebra q oneArrow ![N, M]) := fun x =>
    match x with
    | .inl e => (G₀ (.inl 0)).submatrix (Fin.cast (hs e)) (Fin.cast (ht e))
    | .inr e => (G₀ (.inr 0)).submatrix (Fin.cast (ht e)) (Fin.cast (hs e))
  let Ys : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e)))
      (LocalizedQuantumQuiverAlgebra q oneArrow ![N, M]) := fun e =>
    (genSourceInv q oneArrow ![N, M] 0).submatrix (Fin.cast (hs e)) (Fin.cast (hs e))
  let X₀ : Matrix (Fin N) (Fin M) _ := G₀ (.inl 0)
  let D₀ : Matrix (Fin M) (Fin N) _ := G₀ (.inr 0)
  let Y₀ : Matrix (Fin N) (Fin N) _ := genSourceInv q oneArrow ![N, M] 0
  have gen : ∀ {a b : ℕ} (ea : a = N) (eb : b = M),
      IsEdgePair q (X₀.submatrix (Fin.cast ea) (Fin.cast eb))
          (D₀.submatrix (Fin.cast eb) (Fin.cast ea)) ∧
        (1 + c • (X₀.submatrix (Fin.cast ea) (Fin.cast eb) *
            D₀.submatrix (Fin.cast eb) (Fin.cast ea))) *
          Y₀.submatrix (Fin.cast ea) (Fin.cast ea) = 1 ∧
        Y₀.submatrix (Fin.cast ea) (Fin.cast ea) * (1 + c • (X₀.submatrix (Fin.cast ea)
            (Fin.cast eb) * D₀.submatrix (Fin.cast eb) (Fin.cast ea))) = 1 := by
    rintro a b rfl rfl
    have h₁ := hG₀.source_mul 0
    have h₂ := hG₀.mul_source 0
    simp only [sourceFactor, dif_neg (show ¬((0 : Fin 2) = 1) by decide)] at h₁ h₂
    exact ⟨hG₀.edge 0 (show ¬((0 : Fin 2) = 1) by decide), h₁, h₂⟩
  have key : ∀ e, IsEdgePair q (G (.inl e)) (G (.inr e)) ∧
      sourceFactor c G e * Ys e = 1 ∧ Ys e * sourceFactor c G e = 1 := fun e => by
    simp only [sourceFactor, dif_neg (hne e)]
    exact gen (hs e) (ht e)
  let ψ := localizedLift G Ys _ (isLocalizedFamily_of_edge hne G Ys (fun e => (key e).1)
    (fun e => (key e).2.1) fun e => (key e).2.2)
  let ρ : oneArrow.Entry ![N, M] → Q.Entry d := fun z =>
    match z with
    | ⟨.inl _, p⟩ => ⟨.inl default, (Fin.cast (hs _).symm p.1, Fin.cast (ht _).symm p.2)⟩
    | ⟨.inr _, p⟩ => ⟨.inr default, (Fin.cast (ht _).symm p.1, Fin.cast (hs _).symm p.2)⟩
  have hρ : Function.Surjective ρ := by
    rintro ⟨e | e, i, j⟩ <;> obtain rfl : e = default := Subsingleton.elim _ _
    · exact ⟨⟨.inl 0, (Fin.cast (hs _) i, Fin.cast (ht _) j)⟩, rfl⟩
    · exact ⟨⟨.inr 0, (Fin.cast (ht _) i, Fin.cast (hs _) j)⟩, rfl⟩
  have hinj := h ((ψ.comp φ).comp (MvPolynomial.rename ρ)) fun z => by
    obtain ⟨e | e, i, j⟩ := z <;> obtain rfl := Fin.eq_zero (e : Fin 1) <;>
      (rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, hφ, map_pow]
       refine congrArg (· ^ ℓ) ((localizedLift_gen G _ _ _ _).trans ?_)
       rfl)
  intro a b hab
  obtain ⟨a', rfl⟩ := MvPolynomial.rename_surjective ρ hρ a
  obtain ⟨b', rfl⟩ := MvPolynomial.rename_surjective ρ hρ b
  exact congrArg _ (hinj (congrArg ψ hab))

end QuantumGroup.QuiverFrobenius
