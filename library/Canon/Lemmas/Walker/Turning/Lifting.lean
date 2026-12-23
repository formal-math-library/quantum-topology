/-
Existence of continuous arguments of Lagrangian subspaces.
-/
import Canon.Lemmas.Walker.Turning.Argument

/-!
# Arguments of families of Lagrangian subspaces exist

The Lagrangian subspaces of a continuous family are graphs of unitary matrices, which depend
continuously on the parameters.  The determinants of these matrices have a continuous argument, if
the space of the parameters is simply connected.

## Main statements

* `ComparisonTheorems.Walker.exists_hasMatrix`
* `ComparisonTheorems.Walker.exists_isArgument`
-/

open Complex Set Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

/-- A complex matrix is zero if all values of its quadratic form are. -/
lemma eq_zero_of_forall_dotProduct {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (h : ∀ y, star y ⬝ᵥ M *ᵥ y = 0) : M = 0 := by
  have h1 : toEuclideanLin M = 0 := (inner_map_self_eq_zero _).1 fun x => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_dotProduct]
    exact (congrArg star (h _)).trans (star_zero _)
  exact (LinearEquiv.map_eq_zero_iff _).1 h1

variable {g : ℕ} {F : Type*} [Group F]

/-- A crossed homomorphism is zero if its coordinates are. -/
lemma eq_zero_of_coordinate_eq_zero (B : FreeGroupBasis (Fin g ⊕ Fin g) F) {v : Additive F →+ ℝ}
    {z : F → ℂ} (hz : IsCrossed (character v) z)
    (h : coordinate (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) v 1 z = 0)
    (h' : coordinate (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) v (-1) z = 0) : z = 0 :=
  eq_zero_of_hermitianForm_eq_zero B hz fun w hw => by
    rw [hermitianForm_eq_coordinate hz hw, h, h', dotProduct_zero, dotProduct_zero, sub_zero]

variable {S : Type*} [TopologicalSpace S]

/-- **The matrices of Lagrangian subspaces are unitary and continuous**, if the subspaces are the
images of a continuous family of injective linear maps. -/
theorem exists_hasMatrix (B : FreeGroupBasis (Fin g ⊕ Fin g) F) {v : S → Additive F →+ ℝ}
    (hv : ∀ k, Continuous fun p => v p (.ofMul (B k))) {L : S → Set (F → ℂ)}
    {N : S → (Fin g → ℂ) →ₗ[ℂ] F → ℂ} (hN : ∀ p, L p = range (N p))
    (hi : ∀ p, Function.Injective (N p)) (hc : ∀ y γ, Continuous fun p => N p y γ)
    (hL : ∀ p, ∀ z ∈ L p, IsCrossed (character (v p)) z)
    (hL' : ∀ p, ∀ z ∈ L p, hermitianForm (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i))
      (character (v p)) z z = 0) :
    ∃ V : C(S, unitaryGroup (Fin g) ℂ), ∀ p,
      HasMatrix (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) (v p) (V p).1 (L p) := by
  set a : Fin g → F := fun i => B (Sum.inl i)
  set b : Fin g → F := fun i => B (Sum.inr i)
  let A (s : ℤ) (p : S) : Matrix (Fin g) (Fin g) ℂ :=
    coordinateMatrix a b (v p) s fun k => N p (Pi.single k 1)
  have hA (s : ℤ) (p : S) (y : Fin g → ℂ) : coordinate a b (v p) s (N p y) = A s p *ᵥ y := by
    rw [LinearMap.pi_apply_eq_sum_univ (N p) y]
    exact (congrArg _ (Finset.sum_congr rfl fun k _ => by
      congr 2; ext l; simp [Pi.single_apply, eq_comm])).trans (coordinate_sum _ _ _ _)
  have hm (p : S) (y : Fin g → ℂ) : N p y ∈ L p := by
    rw [hN]
    exact ⟨y, rfl⟩
  have h1 (p : S) : (A 1 p)ᴴ * A 1 p = (A (-1) p)ᴴ * A (-1) p := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_dotProduct fun y => ?_
    have h2 := hL' p _ (hm p y)
    rw [hermitianForm_eq_coordinate (hL p _ (hm p y)) (hL p _ (hm p y)), hA, hA] at h2
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (A 1 p)ᴴ,
      dotProduct_mulVec _ (A (-1) p)ᴴ, ← star_mulVec, ← star_mulVec, h2]
  have h2 (p : S) : IsUnit (A 1 p) := isUnit_of_conjTranspose_mul_eq (h1 p) fun y h3 h4 => by
    rw [← hA] at h3 h4
    exact hi p ((eq_zero_of_coordinate_eq_zero B (hL p _ (hm p y)) h3 h4).trans (map_zero _).symm)
  have h3 {s : ℤ} (hs : s = 1 ∨ s = -1) : Continuous (A s) :=
    continuous_coordinateMatrix (fun _ => hv _) (fun _ => hv _)
      (continuous_pi fun _ => continuous_pi fun _ => hc _ _) hs
  refine ⟨⟨fun p => ⟨A (-1) p * (A 1 p)⁻¹, mul_inv_mem_unitaryGroup (h1 p) (h2 p)⟩,
    ((h3 (.inr rfl)).mul (continuous_matrix_inv (h3 (.inl rfl)) h2)).subtype_mk _⟩,
    fun p => ⟨eq_univ_of_forall fun y => ⟨_, hm p ((A 1 p)⁻¹ *ᵥ y), ?_⟩, fun z hz => ?_⟩⟩
  · rw [hA, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (h2 p)), one_mulVec]
  · rw [hN] at hz
    obtain ⟨y, rfl⟩ := hz
    rw [hA, hA, ContinuousMap.coe_mk, mulVec_mulVec, mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (h2 p)), mul_one]

/-- **Continuous arguments exist** for the determinants of Lagrangian subspaces over a simply
connected space. -/
theorem exists_isArgument [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] {a b : Fin g → F}
    {v : S → Additive F →+ ℝ} {L : S → Set (F → ℂ)} {V : C(S, unitaryGroup (Fin g) ℂ)}
    (h : ∀ p, HasMatrix a b (v p) (V p).1 (L p)) : ∃ θ, IsArgument a b v L θ := by
  have h1 (p : S) : (V p).1.det ∈ Submonoid.unitSphere ℂ :=
    mem_sphere_zero_iff_norm.2 (CStarRing.norm_of_mem_unitary (det_of_mem_unitary (V p).2))
  let f : C(S, Circle) := ⟨fun p => ⟨(V p).1.det, h1 p⟩,
    (continuous_subtype_val.comp V.continuous).matrix_det.subtype_mk _⟩
  obtain ⟨p₀⟩ : Nonempty S := inferInstance
  obtain ⟨r, hr⟩ := Circle.exp_surjective (f p₀)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f p₀ r hr
  refine ⟨fun p => θ p / (2 * π), by fun_prop, fun p => ⟨_, h p, ?_⟩⟩
  have h2 : ((Circle.exp (θ p) : Circle) : ℂ) = (V p).1.det :=
    congrArg Subtype.val (congrFun hθ p)
  rw [← h2, Circle.coe_exp]
  congr 1
  push_cast
  field_simp

end ComparisonTheorems.Walker
