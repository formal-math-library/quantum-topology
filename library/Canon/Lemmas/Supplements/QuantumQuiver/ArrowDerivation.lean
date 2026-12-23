/-
Lie algebras that act on the spaces at both ends of the arrows of a quiver act by derivations.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction

/-!
# Derivations given by representations at the ends of the arrows

Matrices `S a` and `T a`, at the start and at the end of every arrow `a` of a doubled quiver, give a
derivation of the polynomials in the matrix entries: it takes the matrix `X_a` of coordinates to
`(S a)ᵀ X_a - X_a (T a)ᵀ`.  The bracket of two such derivations is taken arrow by arrow, so that
representations of a Lie algebra at the ends of the arrows make it act by derivations.

## Main definitions

* `Supplements.arrowDerivation S T`: the derivation.
* `Supplements.arrowDerivationHom ρ σ`: the action of a Lie algebra with the representations `ρ a`
  and `σ a` at the ends of the arrows.
* `Supplements.quiverLieAction f ρ σ h`: the action of `GL_d` on a localisation.
-/

noncomputable section

universe u v

namespace Supplements

open QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

section Bracket

variable {τ l m : Type*} [Fintype l] [Fintype m]

/-- The change of basis by two brackets is a commutator. -/
theorem bracketWith_lie (S S' : Matrix l l ℂ) (T T' : Matrix m m ℂ)
    (Y : Matrix l m (MvPolynomial τ ℂ)) :
    bracketWith ⁅S, S'⁆ ⁅T, T'⁆ Y =
      bracketWith S' T' (bracketWith S T Y) - bracketWith S T (bracketWith S' T' Y) := by
  simp only [bracketWith, constMatrix, Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.map_sub _ (map_sub C), Matrix.map_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- The change of basis is additive in the two matrices. -/
theorem bracketWith_add (S S' : Matrix l l ℂ) (T T' : Matrix m m ℂ)
    (Y : Matrix l m (MvPolynomial τ ℂ)) :
    bracketWith (S + S') (T + T') Y = bracketWith S T Y + bracketWith S' T' Y := by
  simp only [bracketWith, constMatrix, Matrix.transpose_add, Matrix.map_add _ (map_add C),
    Matrix.add_mul, Matrix.mul_add]
  abel

/-- The change of basis is homogeneous in the two matrices. -/
theorem bracketWith_smul (c : ℂ) (S : Matrix l l ℂ) (T : Matrix m m ℂ)
    (Y : Matrix l m (MvPolynomial τ ℂ)) :
    bracketWith (c • S) (c • T) Y = c • bracketWith S T Y := by
  have hc {n : Type _} (M : Matrix n n ℂ) : constMatrix τ (c • M) = c • constMatrix τ M :=
    Matrix.map_smul C c (fun a => by simp [MvPolynomial.smul_eq_C_mul]) M
  have hc' {n : Type _} (M : Matrix n n ℂ) : constMatrix τ (c • M) = c • constMatrix τ M :=
    Matrix.map_smul C c (fun a => by simp [MvPolynomial.smul_eq_C_mul]) M
  simp only [bracketWith, Matrix.transpose_smul]
  rw [hc, hc', Matrix.smul_mul, Matrix.mul_smul, smul_sub]

end Bracket

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The derivation of the polynomials in the entries of the matrices of a doubled quiver that takes
the matrix `X_a` of every arrow `a` to `(S a)ᵀ X_a - X_a (T a)ᵀ`. -/
def arrowDerivation
    (S : ∀ a, Matrix (Fin (d (Q.doubledSource a))) (Fin (d (Q.doubledSource a))) ℂ)
    (T : ∀ a, Matrix (Fin (d (Q.doubledTarget a))) (Fin (d (Q.doubledTarget a))) ℂ) :
    Derivation ℂ (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ) :=
  mkDerivation ℂ fun e => bracketWith (S e.1) (T e.1) (coordMatrix e.1) e.2.1 e.2.2

section

variable (S S' : ∀ a, Matrix (Fin (d (Q.doubledSource a))) (Fin (d (Q.doubledSource a))) ℂ)
  (T T' : ∀ a, Matrix (Fin (d (Q.doubledTarget a))) (Fin (d (Q.doubledTarget a))) ℂ)

/-- The value on the matrix of an arrow. -/
theorem map_arrowDerivation (a : Q.I₁ ⊕ Q.I₁) :
    (coordMatrix a).map (arrowDerivation S T) = bracketWith (S a) (T a) (coordMatrix a) :=
  Matrix.ext fun i j => mkDerivation_X _ _ (⟨a, (i, j)⟩ : Q.Entry d)

/-- Derivations with equal values on all coordinate matrices are equal. -/
theorem derivation_ext_coord
    {D D' : Derivation ℂ (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ)}
    (h : ∀ a, (coordMatrix a).map D = (coordMatrix a).map D') : D = D' :=
  derivation_ext fun ⟨a, (i, j)⟩ => congrFun (congrFun (h a) i) j

/-- The bracket of two derivations is taken arrow by arrow. -/
theorem lie_arrowDerivation : ⁅arrowDerivation S T, arrowDerivation S' T'⁆ =
    arrowDerivation (fun a => ⁅S a, S' a⁆) fun a => ⁅T a, T' a⁆ := by
  refine derivation_ext_coord fun a => ?_
  have comp (U U' : ∀ a, Matrix (Fin (d (Q.doubledSource a))) (Fin (d (Q.doubledSource a))) ℂ)
      (V V' : ∀ a, Matrix (Fin (d (Q.doubledTarget a))) (Fin (d (Q.doubledTarget a))) ℂ) :
      ((coordMatrix a).map (arrowDerivation U' V')).map (arrowDerivation U V) =
        bracketWith (U' a) (V' a) (bracketWith (U a) (V a) (coordMatrix a)) := by
    rw [map_arrowDerivation, bracketWith, Matrix.map_sub _ (map_sub _), derivation_map_const_mul,
      derivation_map_mul_const, map_arrowDerivation]
    rfl
  rw [map_arrowDerivation, bracketWith_lie, ← comp, ← comp]
  exact Matrix.ext fun i j => Derivation.commutator_apply ..

end

/-- Representations `ρ a` and `σ a` of a Lie algebra on the spaces at the start and at the end of
every arrow `a` make it act by derivations: `x` takes the matrix `X_a` of coordinates to
`(ρ_a x)ᵀ X_a - X_a (σ_a x)ᵀ`. -/
def arrowDerivationHom {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (ρ : ∀ a, L →ₗ⁅ℂ⁆ Matrix (Fin (d (Q.doubledSource a))) (Fin (d (Q.doubledSource a))) ℂ)
    (σ : ∀ a, L →ₗ⁅ℂ⁆ Matrix (Fin (d (Q.doubledTarget a))) (Fin (d (Q.doubledTarget a))) ℂ) :
    L →ₗ⁅ℂ⁆ Derivation ℂ (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ) where
  toFun x := arrowDerivation (fun a => ρ a x) fun a => σ a x
  map_add' x y := derivation_ext_coord fun a => by
    have key (z : L) := map_arrowDerivation (fun a => ρ a z) (fun a => σ a z) a
    rw [key, map_add, map_add, bracketWith_add, ← key, ← key]
    rfl
  map_smul' c x := derivation_ext_coord fun a => by
    have key (z : L) := map_arrowDerivation (fun a => ρ a z) (fun a => σ a z) a
    rw [key, map_smul, map_smul, bracketWith_smul, ← key]
    rfl
  map_lie' {x y} := by
    rw [lie_arrowDerivation]
    simp only [LieHom.map_lie]

/-- Representations that commute at both ends of every arrow give derivations that commute. -/
theorem lie_arrowDerivationHom {L L' : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L']
    [LieAlgebra ℂ L']
    (ρ : ∀ a, L →ₗ⁅ℂ⁆ Matrix (Fin (d (Q.doubledSource a))) (Fin (d (Q.doubledSource a))) ℂ)
    (σ : ∀ a, L →ₗ⁅ℂ⁆ Matrix (Fin (d (Q.doubledTarget a))) (Fin (d (Q.doubledTarget a))) ℂ)
    (ρ' : ∀ a, L' →ₗ⁅ℂ⁆ Matrix (Fin (d (Q.doubledSource a))) (Fin (d (Q.doubledSource a))) ℂ)
    (σ' : ∀ a, L' →ₗ⁅ℂ⁆ Matrix (Fin (d (Q.doubledTarget a))) (Fin (d (Q.doubledTarget a))) ℂ)
    {x : L} {y : L'} (h : ∀ a, ⁅ρ a x, ρ' a y⁆ = 0 ∧ ⁅σ a x, σ' a y⁆ = 0) :
    ⁅arrowDerivationHom ρ σ x, arrowDerivationHom ρ' σ' y⁆ = 0 := by
  refine (lie_arrowDerivation (fun a => ρ a x) (fun a => ρ' a y) (fun a => σ a x)
    fun a => σ' a y).trans (derivation_ext_coord fun a => ?_)
  rw [map_arrowDerivation, (h a).1, (h a).2]
  exact Matrix.ext fun i j => by simp [bracketWith, constMatrix]

/-- Matrices at different vertices commute. -/
theorem lie_vertexMatrix [DecidableEq Q.I₀] {v w : Q.I₀} (h : v ≠ w) (r : Q.I₀)
    (M : Matrix (Fin (d v)) (Fin (d v)) ℂ) (M' : Matrix (Fin (d w)) (Fin (d w)) ℂ) :
    ⁅vertexMatrix v r M, vertexMatrix w r M'⁆ = 0 := by
  rcases eq_or_ne r v with rfl | hr
  · rw [vertexMatrix_of_ne h, lie_zero]
  · rw [vertexMatrix_of_ne hr, zero_lie]

section Action

variable [DecidableEq Q.I₀] (f : MvPolynomial (Q.Entry d) ℂ)
  (ρ : ∀ w a, (ReductiveDatum.gl (d w)).lieAlgebra ℂ →ₗ⁅ℂ⁆
    Matrix (Fin (d (Q.doubledSource a))) (Fin (d (Q.doubledSource a))) ℂ)
  (σ : ∀ w a, (ReductiveDatum.gl (d w)).lieAlgebra ℂ →ₗ⁅ℂ⁆
    Matrix (Fin (d (Q.doubledTarget a))) (Fin (d (Q.doubledTarget a))) ℂ)
  (h : ∀ v w, v ≠ w → ∀ x y a, ⁅ρ v a x, ρ w a y⁆ = 0 ∧ ⁅σ v a x, σ w a y⁆ = 0)

/-- The action of `GL_d` on the localisation of the polynomials in the matrix entries at an element
`f`, taken infinitesimally: at the vertex `w` an element `x` of `𝔤𝔩_(d w)` acts by the derivation
that takes the matrix `X_a` of every arrow `a` to `(ρ w a x)ᵀ X_a - X_a (σ w a x)ᵀ`.  The
representations at different vertices have to commute. -/
def quiverLieAction : GlModuleAlgebra d (Localization.Away f) where
  atVertex w := derivationModuleAlgebra _
    ((localizedDerivationHom (Submonoid.powers f)).comp (arrowDerivationHom (ρ w) (σ w)))
  commute v w hvw := commute_derivationAct (A := Localization.Away f) _ _ fun x y =>
    (LieHom.map_lie (localizedDerivationHom (Submonoid.powers f)) _ _).symm.trans
      ((congrArg _ (lie_arrowDerivationHom _ _ _ _ (h v w hvw x y))).trans (map_zero _))

/-- The action on the coordinates. -/
theorem quiverLieAction_X (w : Q.I₀) (x : (ReductiveDatum.gl (d w)).lieAlgebra ℂ)
    (a : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource a))) (j : Fin (d (Q.doubledTarget a))) :
    let X' (k : Fin (d (Q.doubledSource a))) (l : Fin (d (Q.doubledTarget a))) :
        Localization.Away f := algebraMap (MvPolynomial (Q.Entry d) ℂ) _ (X ⟨a, (k, l)⟩)
    ((quiverLieAction f ρ σ h).atVertex w).act (ReductiveDatum.envelopingAlgebra.ι _ ℂ x) (X' i j) =
      ∑ k, ρ w a x k i • X' k j - ∑ k, σ w a x j k • X' i k := by
  intro X'
  let Y (k : Fin (d (Q.doubledSource a))) (l : Fin (d (Q.doubledTarget a))) :
    MvPolynomial (Q.Entry d) ℂ := X ⟨a, (k, l)⟩
  let φ : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] Localization.Away f := IsScalarTower.toAlgHom ..
  have e : arrowDerivationHom (ρ w) (σ w) x (Y i j) =
      ∑ k, ρ w a x k i • Y k j - ∑ k, σ w a x j k • Y i k := by
    refine (mkDerivation_X _ _ (⟨a, (i, j)⟩ : Q.Entry d)).trans ((bracketWith_apply ..).trans ?_)
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)
    · exact (smul_eq_C_mul (Y k j) (ρ w a x k i)).symm
    · exact (mul_comm _ _).trans (smul_eq_C_mul (Y i k) (σ w a x j k)).symm
  have e' : φ (∑ k, ρ w a x k i • Y k j - ∑ k, σ w a x j k • Y i k) =
      ∑ k, ρ w a x k i • X' k j - ∑ k, σ w a x j k • X' i k := by
    rw [map_sub, map_sum, map_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ => map_smul φ _ _)
      (Finset.sum_congr rfl fun k _ => map_smul φ _ _)
  exact (derivationAct_ι _ _ _ _).trans ((localizedDerivation_algebraMap
    (L := Localization.Away f) (Submonoid.powers f) _ _).trans ((congrArg φ e).trans e'))

/-- The value at a point of the image of a coordinate. -/
theorem map_quiverLieAction_X {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : Localization.Away f →ₐ[ℂ] B) (w : Q.I₀) (x : (ReductiveDatum.gl (d w)).lieAlgebra ℂ)
    (a : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource a))) (j : Fin (d (Q.doubledTarget a)))
    {G : Matrix (Fin (d (Q.doubledSource a))) (Fin (d (Q.doubledTarget a))) B}
    (hG : ∀ k l, φ (algebraMap (MvPolynomial (Q.Entry d) ℂ) _ (X ⟨a, (k, l)⟩)) = G k l) :
    φ (((quiverLieAction f ρ σ h).atVertex w).act (ReductiveDatum.envelopingAlgebra.ι _ ℂ x)
        (algebraMap (MvPolynomial (Q.Entry d) ℂ) _ (X ⟨a, (i, j)⟩))) =
      ∑ k, ρ w a x k i • G k j - ∑ k, σ w a x j k • G i k := by
  rw [quiverLieAction_X, map_sub, map_sum, map_sum]
  exact congrArg₂ (· - ·)
    (Finset.sum_congr rfl fun k _ => (map_smul φ _ _).trans (congrArg (_ • ·) (hG k j)))
    (Finset.sum_congr rfl fun k _ => (map_smul φ _ _).trans (congrArg (_ • ·) (hG i k)))

end Action

end Supplements

end
