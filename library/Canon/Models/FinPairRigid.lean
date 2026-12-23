import Canon.Models.FinPair
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Canon.Models.FinPair

/-- `ℚ^n` as an object of `ModuleCat ℚ`. -/
abbrev V (n : ℕ) : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin n →₀ ℚ)

/-- The dot product `⟨y, w⟩ = Σ yᵢ wᵢ` on `ℚ^n`. -/
def dot (n : ℕ) : (Fin n →₀ ℚ) →ₗ[ℚ] (Fin n →₀ ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun y w => ∑ i, y i * w i)
    (fun y y' w => by
      simp only [Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c y w => by
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun y w w' => by
      simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c y w => by
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm (y i) c (w i))

/-- `⟨y, eᵢ⟩ = yᵢ`. -/
theorem dot_single_right (n : ℕ) (y : Fin n →₀ ℚ) (i : Fin n) :
    dot n y (Finsupp.single i 1) = y i := by
  simp only [dot, LinearMap.mk₂_apply, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- `⟨eᵢ, x⟩ = xᵢ`. -/
theorem dot_single_left (n : ℕ) (x : Fin n →₀ ℚ) (i : Fin n) :
    dot n (Finsupp.single i 1) x = x i := by
  simp only [dot, LinearMap.mk₂_apply, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The copairing `Σ eᵢ ⊗ eᵢ ∈ ℚ^n ⊗ ℚ^n`. -/
def copair (n : ℕ) : (Fin n →₀ ℚ) ⊗[ℚ] (Fin n →₀ ℚ) :=
  ∑ i, Finsupp.single i (1 : ℚ) ⊗ₜ Finsupp.single i (1 : ℚ)

/-- The evaluation `ℚ^n ⊗ ℚ^n → ℚ` in `ModuleCat ℚ`. -/
def vEval (n : ℕ) : V n ⊗ V n ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom (TensorProduct.lift (dot n))

/-- The coevaluation `ℚ → ℚ^n ⊗ ℚ^n` in `ModuleCat ℚ`. -/
def vCoev (n : ℕ) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ V n ⊗ V n :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ((Fin n →₀ ℚ) ⊗[ℚ] (Fin n →₀ ℚ)) (copair n))

/-- `Σ yᵢ ⊗ eᵢ = 1 ⊗ y`. -/
theorem sum_coord_tmul (n : ℕ) (y : Fin n →₀ ℚ) :
    ∑ i, y i ⊗ₜ[ℚ] Finsupp.single i (1 : ℚ) = (1 : ℚ) ⊗ₜ y := by
  conv_rhs => rw [← Finsupp.univ_sum_single y, tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finsupp.smul_single_one i (y i), tmul_smul, smul_tmul', smul_eq_mul, mul_one]

/-- `Σ eᵢ ⊗ xᵢ = x ⊗ 1`. -/
theorem sum_single_tmul_coord (n : ℕ) (x : Fin n →₀ ℚ) :
    ∑ i, Finsupp.single i (1 : ℚ) ⊗ₜ[ℚ] x i = x ⊗ₜ (1 : ℚ) := by
  conv_rhs => rw [← Finsupp.univ_sum_single x, sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finsupp.smul_single_one i (x i), smul_tmul, smul_eq_mul, mul_one]

/-- The first zigzag on `ℚ^n`, on a pure tensor `y ⊗ r`. -/
theorem zig_left (n : ℕ) (y : Fin n →₀ ℚ) (r : ℚ) :
    (lift (dot n)).rTensor (Fin n →₀ ℚ) ((TensorProduct.assoc ℚ _ _ _).symm
      ((LinearMap.toSpanSingleton ℚ _ (copair n)).lTensor (Fin n →₀ ℚ) (y ⊗ₜ r))) =
      (1 : ℚ) ⊗ₜ TensorProduct.rid ℚ (Fin n →₀ ℚ) (y ⊗ₜ r) := by
  simp only [copair, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, tmul_smul,
    tmul_sum, map_smul, map_sum, assoc_symm_tmul, LinearMap.rTensor_tmul,
    lift.tmul, dot_single_right, sum_coord_tmul, rid_tmul]

/-- The second zigzag on `ℚ^n`, on a pure tensor `r ⊗ x`. -/
theorem zig_right (n : ℕ) (r : ℚ) (x : Fin n →₀ ℚ) :
    (lift (dot n)).lTensor (Fin n →₀ ℚ) (TensorProduct.assoc ℚ _ _ _
      ((LinearMap.toSpanSingleton ℚ _ (copair n)).rTensor (Fin n →₀ ℚ) (r ⊗ₜ x))) =
      TensorProduct.lid ℚ (Fin n →₀ ℚ) (r ⊗ₜ x) ⊗ₜ (1 : ℚ) := by
  simp only [copair, LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply, ← smul_tmul',
    sum_tmul, map_smul, map_sum, assoc_tmul, LinearMap.lTensor_tmul,
    lift.tmul, dot_single_left, sum_single_tmul_coord, lid_tmul]

/-- The exact pairing of `ℚ^n` with itself in `ModuleCat ℚ`, written by hand. -/
@[instance_reducible]
def exactV (n : ℕ) : ExactPairing (V n) (V n) where
  coevaluation' := vCoev n
  evaluation' := vEval n
  coevaluation_evaluation' :=
    ModuleCat.MonoidalCategory.tensor_ext fun y r => zig_left n y r
  evaluation_coevaluation' :=
    ModuleCat.MonoidalCategory.tensor_ext fun r x => zig_right n r x

/-- The exact pairing of `(ℚ^p, ℚ^q)` with itself in `Vect × Vect`, part by part. -/
@[instance_reducible]
def exactVV (p q : ℕ) :
    ExactPairing ((V p, V q) : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) (V p, V q) :=
  letI := exactV p
  letI := exactV q
  { coevaluation' := (η_ (V p) (V p), η_ (V q) (V q))
    evaluation' := (ε_ (V p) (V p), ε_ (V q) (V q))
    coevaluation_evaluation' := Prod.hom_ext
      (ExactPairing.coevaluation_evaluation (V p) (V p))
      (ExactPairing.coevaluation_evaluation (V q) (V q))
    evaluation_coevaluation' := Prod.hom_ext
      (ExactPairing.evaluation_coevaluation (V p) (V p))
      (ExactPairing.evaluation_coevaluation (V q) (V q)) }

/-- The exact pairing of `(p, q)` with itself in `FinPair`: evaluation and coevaluation are the
written-out `G`-preimages of those of `Vect × Vect`, the zigzags checked through `G`. -/
@[instance_reducible]
def exactSelf (X : FinPair) : ExactPairing X X :=
  letI : ExactPairing (G.obj X) (G.obj X) := exactVV X.p X.q
  ExactPairing.ofFaithful G
    (fullyFaithfulG.preimage
      (Functor.OplaxMonoidal.δ G X X ≫ ε_ (G.obj X) (G.obj X) ≫ Functor.LaxMonoidal.ε G))
    (fullyFaithfulG.preimage
      (Functor.OplaxMonoidal.η G ≫ η_ (G.obj X) (G.obj X) ≫ Functor.LaxMonoidal.μ G X X))
    (fullyFaithfulG.map_preimage _) (fullyFaithfulG.map_preimage _)

/-- `FinPair` is rigid: every object `(p, q)` is its own left and right dual (`exactSelf`). -/
instance instRigid : RigidCategory FinPair where
  rightDual X := { rightDual := X, exact := exactSelf X }
  leftDual X := { leftDual := X, exact := exactSelf X }

/-- The right dual of `(p, q)` is `(p, q)`. -/
theorem rightDual_eq (X : FinPair) : Xᘁ = X := rfl

/-- The left dual of `(p, q)` is `(p, q)`. -/
theorem leftDual_eq (X : FinPair) : HasLeftDual.leftDual X = X := rfl

end Canon.Models.FinPair

end
