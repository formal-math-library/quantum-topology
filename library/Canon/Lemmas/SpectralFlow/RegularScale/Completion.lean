/-
The scale of Hilbert spaces of a solvable operator, realised on one completion.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Solve
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The scale of a solvable operator

Let `T` be solvable on the space `S` of smooth sections and `A = T - c` a shift with a bounded
inverse.  The space of order `m` is the completion of `S` for the norm `‖Aᵐ u‖`.  All of them are
realised on the one completion of `S`, a smooth section `u` being the point `Aᵐ u` of the space of
order `m`.  Operators bounded from one order to another extend by density, and the inclusion of
order `m + 1` in order `m` is for every `m` the extension of the inverse of `A`.

## Main definitions

* `SpectralFlow.SolvableOperator.shiftEquiv`: the invertible shift `A`.
* `SpectralFlow.SolvableOperator.embed m`: the embedding of `S` in the space of order `m`.
* `SpectralFlow.SolvableOperator.IsScaleBounded`, `IsScaleBounded₂`: bounded maps between orders.
* `SpectralFlow.SolvableOperator.scaleMap`, `scaleMap₂`: their extensions.
* `SpectralFlow.SolvableOperator.inclusion`: the inclusion of order `m + 1` in order `m`.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- The shift. -/
def shiftConst : ℝ := hT.exists_bijective_sub.choose

/-- A bound of the inverse of the shifted operator. -/
theorem exists_bound_shift : ∃ C : ℝ, Function.Bijective (fun u => T u - hT.shiftConst • u) ∧
    ∀ u, ‖u‖ ≤ C * ‖T u - hT.shiftConst • u‖ :=
  hT.exists_bijective_sub.choose_spec

/-- The shifted operator, invertible on the space itself. -/
def shiftEquiv : S ≃ₗ[ℝ] S :=
  LinearEquiv.ofBijective (T - hT.shiftConst • LinearMap.id) hT.exists_bound_shift.choose_spec.1

/-- The value of the shifted operator. -/
theorem shiftEquiv_apply (u : S) : hT.shiftEquiv u = T u - hT.shiftConst • u := rfl

/-- The shifted operator is bounded below. -/
theorem exists_norm_le_shiftEquiv : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖u‖ ≤ C * ‖hT.shiftEquiv u‖ := by
  obtain ⟨C, -, h⟩ := hT.exists_bound_shift
  exact ⟨|C|, abs_nonneg C, fun u => (h u).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))⟩

/-- The shifted operator is symmetric. -/
theorem inner_shiftEquiv (u v : S) : ⟪hT.shiftEquiv u, v⟫ = ⟪u, hT.shiftEquiv v⟫ := by
  simp only [shiftEquiv_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hT.isSymmetric u v]

/-- The inverse of the shifted operator is symmetric. -/
theorem inner_shiftEquiv_symm (u v : S) :
    ⟪hT.shiftEquiv.symm u, v⟫ = ⟪u, hT.shiftEquiv.symm v⟫ := by
  conv_lhs => rw [← hT.shiftEquiv.apply_symm_apply v, ← inner_shiftEquiv,
    LinearEquiv.apply_symm_apply]

/-- The operator commutes with its shift. -/
theorem apply_shiftEquiv (u : S) : T (hT.shiftEquiv u) = hT.shiftEquiv (T u) := by
  simp only [shiftEquiv_apply, map_sub, map_smul]

/-- The operator commutes with the powers of its shift. -/
theorem apply_shiftEquiv_pow (m : ℕ) (u : S) :
    T ((hT.shiftEquiv ^ m) u) = (hT.shiftEquiv ^ m) (T u) := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => rw [pow_succ, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih, apply_shiftEquiv]

/-- A power of the shift on the kernel of the operator. -/
theorem shiftEquiv_pow_of_apply_eq_zero (m : ℕ) {z : S} (hz : T z = 0) :
    (hT.shiftEquiv ^ m) z = (-hT.shiftConst) ^ m • z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, map_smul, shiftEquiv_apply, hz, zero_sub,
      pow_succ, mul_smul, neg_smul]

/-- The powers of the shifted operator are symmetric. -/
theorem inner_shiftEquiv_pow (m : ℕ) (u v : S) :
    ⟪(hT.shiftEquiv ^ m) u, v⟫ = ⟪u, (hT.shiftEquiv ^ m) v⟫ := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    conv_lhs => rw [pow_succ', LinearEquiv.mul_apply, inner_shiftEquiv, ih, ← LinearEquiv.mul_apply,
      ← pow_succ]

/-- The norms of the orders increase up to constants. -/
theorem exists_norm_pow_le {m n : ℕ} (h : m ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖(hT.shiftEquiv ^ m) u‖ ≤ C * ‖(hT.shiftEquiv ^ n) u‖ := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨1, zero_le_one, fun u => (one_mul _).ge⟩
  | succ n _ ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, hD, hd⟩ := hT.exists_norm_le_shiftEquiv
    refine ⟨C * D, mul_nonneg hC hD, fun u => (h u).trans ?_⟩
    rw [mul_assoc, pow_succ', LinearEquiv.mul_apply]
    exact mul_le_mul_of_nonneg_left (hd _) hC

/-- The embedding of the space in the space of order `m`. -/
def embed (m : ℕ) : S →ₗ[ℝ] Completion S :=
  (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap ∘ₗ (hT.shiftEquiv ^ m).toLinearMap

/-- The embedding is the shifted power in the completion. -/
theorem embed_apply (m : ℕ) (u : S) :
    hT.embed m u = ((hT.shiftEquiv ^ m) u : Completion S) := rfl

/-- The norm of order `m`. -/
theorem norm_embed (m : ℕ) (u : S) : ‖hT.embed m u‖ = ‖(hT.shiftEquiv ^ m) u‖ :=
  Completion.norm_coe _

/-- The order zero is the completion itself. -/
theorem embed_zero (u : S) : hT.embed 0 u = (u : Completion S) := rfl

/-- Smooth sections are dense in every order. -/
theorem denseRange_embed (m : ℕ) : DenseRange (hT.embed m) := by
  have h : Set.range (hT.embed m) = Set.range ((↑) : S → Completion S) :=
    (hT.shiftEquiv ^ m).surjective.range_comp ((↑) : S → Completion S)
  rw [DenseRange, h]
  exact Completion.denseRange_coe

/-- The embeddings are injective. -/
theorem embed_injective (m : ℕ) : Function.Injective (hT.embed m) :=
  (Completion.coe_injective S).comp (hT.shiftEquiv ^ m).injective

/-- The map `P` is bounded from order `a` to order `b`. -/
def IsScaleBounded (a b : ℕ) (P : S →ₗ[ℝ] S) : Prop :=
  ∃ C : ℝ, ∀ u, ‖(hT.shiftEquiv ^ b) (P u)‖ ≤ C * ‖(hT.shiftEquiv ^ a) u‖

/-- The bilinear map `B` is bounded from orders `a`, `b` to order `c`. -/
def IsScaleBounded₂ (a b c : ℕ) (B : S →ₗ[ℝ] S →ₗ[ℝ] S) : Prop :=
  ∃ C : ℝ, ∀ u v, ‖(hT.shiftEquiv ^ c) (B u v)‖ ≤
    C * ‖(hT.shiftEquiv ^ a) u‖ * ‖(hT.shiftEquiv ^ b) v‖

variable {hT}

/-- The extension of a map bounded from order `a` to order `b`. -/
def scaleMap {a b : ℕ} {P : S →ₗ[ℝ] S} (hP : hT.IsScaleBounded a b P) :
    Completion S →L[ℝ] Completion S :=
  ((((hT.shiftEquiv ^ b).toLinearMap ∘ₗ P ∘ₗ (hT.shiftEquiv ^ a).symm.toLinearMap)
    ).mkContinuousOfExistsBound <| hP.imp fun C hC u => by
      simpa using hC ((hT.shiftEquiv ^ a).symm u)).completion

/-- The extension on smooth sections. -/
theorem scaleMap_embed {a b : ℕ} {P : S →ₗ[ℝ] S} (hP : hT.IsScaleBounded a b P) (u : S) :
    scaleMap hP (hT.embed a u) = hT.embed b (P u) := by
  simp [scaleMap, embed_apply]

/-- Two continuous maps that agree on smooth sections are equal. -/
theorem ext_embed {m : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f f' : Completion S →L[ℝ] G} (h : ∀ u, f (hT.embed m u) = f' (hT.embed m u)) : f = f' :=
  ContinuousLinearMap.coeFn_injective
    ((hT.denseRange_embed m).equalizer f.continuous f'.continuous (funext h))

/-- The extension of a bilinear map bounded from orders `a`, `b` to order `c`. -/
def scaleMap₂ {a b c : ℕ} {B : S →ₗ[ℝ] S →ₗ[ℝ] S} (hB : hT.IsScaleBounded₂ a b c B) :
    Completion S →L[ℝ] Completion S →L[ℝ] Completion S :=
  ((((B.compl₁₂ (hT.shiftEquiv ^ a).symm.toLinearMap (hT.shiftEquiv ^ b).symm.toLinearMap).compr₂
    (hT.embed c)).mkContinuousOfExistsBound₂ <| hB.imp fun C hC u v => by
      simpa [embed_apply] using hC ((hT.shiftEquiv ^ a).symm u) ((hT.shiftEquiv ^ b).symm v)
    ).fromCompletion.flip.fromCompletion).flip

/-- The bilinear extension on smooth sections. -/
theorem scaleMap₂_embed {a b c : ℕ} {B : S →ₗ[ℝ] S →ₗ[ℝ] S} (hB : hT.IsScaleBounded₂ a b c B)
    (u v : S) : scaleMap₂ hB (hT.embed a u) (hT.embed b v) = hT.embed c (B u v) := by
  simp [scaleMap₂, embed_apply, LinearMap.mkContinuousOfExistsBound₂]

/-- The identity is bounded towards lower orders. -/
theorem isScaleBounded_id {m n : ℕ} (h : m ≤ n) : hT.IsScaleBounded n m LinearMap.id :=
  (hT.exists_norm_pow_le h).imp fun _ hC => hC.2

/-- The operator is bounded from each order to the one below. -/
theorem isScaleBounded_self (m : ℕ) : hT.IsScaleBounded (m + 1) m T := by
  obtain ⟨C, hC, h⟩ := hT.exists_norm_pow_le m.le_succ
  refine ⟨1 + |hT.shiftConst| * C, fun u => ?_⟩
  have h1 : (hT.shiftEquiv ^ m) (T u) =
      (hT.shiftEquiv ^ (m + 1)) u + hT.shiftConst • (hT.shiftEquiv ^ m) u := by
    rw [pow_succ', LinearEquiv.mul_apply, shiftEquiv_apply, apply_shiftEquiv_pow, sub_add_cancel]
  rw [h1, add_mul, one_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h u) (abs_nonneg _)

/-- A composite of bounded maps is bounded. -/
theorem IsScaleBounded.comp {a b c : ℕ} {P Q : S →ₗ[ℝ] S} (hP : hT.IsScaleBounded b c P)
    (hQ : hT.IsScaleBounded a b Q) : hT.IsScaleBounded a c (P ∘ₗ Q) := by
  obtain ⟨C, hC⟩ := hP
  obtain ⟨D, hD⟩ := hQ
  refine ⟨max C 0 * D, fun u => ((hC (Q u)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD u) (le_max_right C 0)

/-- The extension of a composite is the composite of the extensions. -/
theorem scaleMap_comp {a b c : ℕ} {P Q : S →ₗ[ℝ] S} (hP : hT.IsScaleBounded b c P)
    (hQ : hT.IsScaleBounded a b Q) : scaleMap (hP.comp hQ) = (scaleMap hP).comp (scaleMap hQ) :=
  ext_embed (hT := hT) (m := a) fun u => by simp [scaleMap_embed]

variable (hT)

/-- The inclusion of order `m + 1` in order `m`: the extension of the inverse of the shift. -/
def inclusion : Completion S →L[ℝ] Completion S :=
  scaleMap (hT.isScaleBounded_id (Nat.zero_le 1))

/-- The inclusion on smooth sections. -/
theorem inclusion_embed (m : ℕ) (u : S) :
    hT.inclusion (hT.embed (m + 1) u) = hT.embed m u := by
  have h : hT.embed (m + 1) u = hT.embed 1 ((hT.shiftEquiv ^ m) u) := by
    simp [embed_apply, pow_succ']
  rw [h, inclusion, scaleMap_embed]
  rfl

/-- The inclusion on the completion of the space itself. -/
theorem inclusion_coe (u : S) :
    hT.inclusion (u : Completion S) = (hT.shiftEquiv.symm u : Completion S) := by
  simpa [embed_apply] using hT.inclusion_embed 0 (hT.shiftEquiv.symm u)

end SpectralFlow.SolvableOperator
