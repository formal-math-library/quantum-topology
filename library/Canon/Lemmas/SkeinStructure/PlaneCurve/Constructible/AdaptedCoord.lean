/-
Projectors of preimages in adapted bases, and the exponent of a nested Hilbert scheme.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.FixedSubspaces
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Coordinates

/-!
# Coordinates in adapted bases

A surjection `π : V → U` has a basis of `V` adapted to one of `U`: it ends in a basis of the
kernel.  In it the orthogonal projector with kernel `π⁻¹ X` is that with kernel `X` bordered by
zeros, so its coordinates are those of `X` filled up with zeros.  For `R/𝔪^N' → R/𝔪^N` this makes
the nested punctual Hilbert schemes at two exponents homeomorphic in coordinates.

## Main definitions

* `SkeinStructure.Constructible.extendCoord`: coordinates bordered by zeros.

## Main results

* `SkeinStructure.Constructible.exists_adapted_basis`.
* `SkeinStructure.Constructible.grassmannianCoord_eq_extendCoord`.
* `SkeinStructure.Constructible.nonempty_homeomorph_nestedHilbertSpaceAt`: the space of a nested
  punctual Hilbert scheme does not depend on the exponent.
* `SkeinStructure.Constructible.eulerCharacteristic_nestedHilbertSpaceAt`: the exponent of a
  nested Hilbert scheme does not matter.
-/

open Set Topology AlgebraicTopology Module Matrix
open _root_.PlaneCurve

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] Module.Grassmannian.classicalTopology

noncomputable section

namespace SkeinStructure.Constructible

variable {ι κ : Type} {D : ℕ}

/-- The coordinates of a matrix bordered by zeros. -/
def extendCoord (e : ι ⊕ κ ≃ Fin D) (y : ι × ι × Bool → ℝ) : Fin D × Fin D × Bool → ℝ :=
  matrixCoord ((Matrix.fromBlocks (toMatrix y) 0 0 (0 : Matrix κ κ ℂ)).submatrix e.symm e.symm)

/-- The coordinates of the upper left corner. -/
def restrictCoord (e : ι ⊕ κ ≃ Fin D) (x : Fin D × Fin D × Bool → ℝ) : ι × ι × Bool → ℝ :=
  fun t => x (e (.inl t.1), e (.inl t.2.1), t.2.2)

variable (e : ι ⊕ κ ≃ Fin D)

/-- Restriction undoes extension. -/
theorem restrictCoord_extendCoord (y : ι × ι × Bool → ℝ) :
    restrictCoord e (extendCoord e y) = y := by
  funext t
  obtain ⟨i, j, b⟩ := t
  cases b <;> simp [restrictCoord, extendCoord, matrixCoord, toMatrix]

/-- The restriction is regular. -/
theorem isRegularOn_restrictCoord (X : Set (Fin D × Fin D × Bool → ℝ)) :
    IsRegularOn (restrictCoord e) X :=
  isRegularOn_coordMap
    (fun t : ι × ι × Bool => (e (.inl t.1), e (.inl t.2.1), t.2.2)) X

/-- The extension is regular. -/
theorem isRegularOn_extendCoord (X : Set (ι × ι × Bool → ℝ)) :
    IsRegularOn (extendCoord e) X := by
  refine isRegularOn_of_polynomial (fun t =>
    match e.symm t.1, e.symm t.2.1 with
    | .inl i, .inl j => MvPolynomial.X (i, j, t.2.2)
    | _, _ => 0) fun y _ t => ?_
  obtain ⟨a, b, c⟩ := t
  rcases h : e.symm a with i | i <;> rcases h' : e.symm b with j | j <;> cases c <;>
    simp [extendCoord, matrixCoord, toMatrix, h, h']

/-- The extension is continuous. -/
theorem continuous_extendCoord : Continuous (extendCoord e) := by
  refine continuous_pi fun t => ?_
  obtain ⟨a, b, c⟩ := t
  rcases h : e.symm a with i | i <;> rcases h' : e.symm b with j | j <;> cases c <;>
    simp only [extendCoord, matrixCoord, toMatrix, Matrix.submatrix_apply, h, h',
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, if_true, Bool.false_eq_true, if_false] <;>
    fun_prop

/-- The restriction is continuous. -/
theorem continuous_restrictCoord : Continuous (restrictCoord e) :=
  continuous_pi fun _ => continuous_apply _

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [Fintype ι]

/-- A surjection has a basis of the source adapted to a basis of the target. -/
theorem exists_adapted_basis [Module.Finite ℂ V] (π : V →ₗ[ℂ] U) (hπ : Function.Surjective π)
    (b : Basis ι ℂ U) :
    ∃ (D k : ℕ) (e : ι ⊕ Fin k ≃ Fin D) (B : Basis (Fin D) ℂ V),
      ∀ v i, b.repr (π v) i = B.repr v (e (.inl i)) := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hs' : ∀ u, π (s u) = u := LinearMap.congr_fun hs
  let bK := Module.finBasis ℂ (LinearMap.ker π)
  let E : V ≃ₗ[ℂ] U × LinearMap.ker π :=
    { toFun := fun v => (π v, ⟨v - s (π v), by simp [hs']⟩)
      map_add' := fun v w => by
        refine Prod.ext (map_add π v w) (Subtype.ext ?_)
        simp only [map_add, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun c v => by
        refine Prod.ext (map_smul π c v) (Subtype.ext ?_)
        simp [smul_sub]
      invFun := fun p => s p.1 + (p.2 : V)
      left_inv := fun v => by simp
      right_inv := fun p => by
        obtain ⟨u, k, hk⟩ := p
        rw [LinearMap.mem_ker] at hk
        simp [hs', hk] }
  let e := (Fintype.equivFin (ι ⊕ Fin (finrank ℂ (LinearMap.ker π))))
  refine ⟨_, _, e, (((b.prod bK).map E.symm).reindex e), fun v i => ?_⟩
  simp [E]

variable [Fintype κ] [DecidableEq κ] {c : ℕ} {e} (b : Basis ι ℂ U) (π : V →ₗ[ℂ] U)
  (B : Basis (Fin D) ℂ V)

/-- In an adapted basis the projector with kernel a preimage is bordered by zeros. -/
theorem grassmannianCoord_eq_extendCoord (hB : ∀ v i, b.repr (π v) i = B.repr v (e (.inl i)))
    {W : Grassmannian ℂ V c} {y : ι × ι × Bool → ℝ} (hy : toMatrix y * toMatrix y = toMatrix y)
    (hy' : (toMatrix y)ᴴ = toMatrix y)
    (hW : ∀ v, v ∈ W.toSubmodule ↔ toMatrix y *ᵥ b.equivFun (π v) = 0) :
    grassmannianCoord B W = extendCoord e y := by
  have hp := isProjector_toMatrix_grassmannianCoord B W
  rw [← matrixCoord_toMatrix (grassmannianCoord B W), extendCoord]
  refine congrArg matrixCoord (eq_of_forall_mulVec_eq_zero_iff hp.1 hp.2.1 ?_ ?_ fun u => ?_)
  · rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [hy]
  · rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
    simp [hy']
  · have h := hp.2.2 (B.equivFun.symm u)
    rw [LinearEquiv.apply_symm_apply] at h
    have hu : b.equivFun (π (B.equivFun.symm u)) = (u ∘ e) ∘ Sum.inl := funext fun i => by
      rw [Basis.equivFun_apply, hB, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      rfl
    rw [← h, hW, hu, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Equiv.symm_symm]
    constructor
    · intro h'
      funext a
      rcases h'' : e.symm a with i | i <;> simp [Function.comp_apply, h']
    · intro h'
      funext i
      simpa using! congrFun h' (e (.inl i))

variable {f : convergentSeries} {l m N N₀ : ℕ}

/-- The projection from a truncation to a coarser one. -/
theorem exists_truncation_projection (f : convergentSeries) (hN : N₀ ≤ N) :
    ∃ τ : Truncation f N →ₗ[ℂ] Truncation f N₀, Function.Surjective τ ∧
      ∀ x, τ (toTruncation f N x) = toTruncation f N₀ x := by
  have hle : Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ N ≤
      Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ N₀ :=
    sup_le_sup le_rfl (Ideal.pow_le_pow_right hN)
  refine ⟨(Ideal.Quotient.factorₐ ℂ hle).toLinearMap, Ideal.Quotient.factor_surjective hle,
    fun x => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The space of a nested punctual Hilbert scheme at an exponent `N ≥ l + m` is homeomorphic to
the one at the exponent `l + m`. -/
theorem nonempty_homeomorph_nestedHilbertSpaceAt (hN : l + m ≤ N) :
    Nonempty (nestedHilbertSpaceAt f l m N ≃ₜ nestedHilbertSpace f l m) := by
  have := finite_truncation f N
  have := finite_truncation f (l + m)
  obtain ⟨π, hπ, hπx⟩ := exists_truncation_projection f hN
  let b := Module.finBasis ℂ (Truncation f (l + m))
  obtain ⟨D, k, e, B, hB⟩ := exists_adapted_basis π hπ b
  let F := fun z : (_ ⊕ _) → ℝ =>
    Sum.elim (extendCoord e (z ∘ Sum.inl)) (extendCoord e (z ∘ Sum.inr))
  let G := fun z : (_ ⊕ _) → ℝ =>
    Sum.elim (restrictCoord e (z ∘ Sum.inl)) (restrictCoord e (z ∘ Sum.inr))
  have hFc : Continuous F := continuous_pi fun t => by
    rcases t with t | t
    · exact (continuous_apply t).comp ((continuous_extendCoord e).comp
        (continuous_pi fun _ => continuous_apply _))
    · exact (continuous_apply t).comp ((continuous_extendCoord e).comp
        (continuous_pi fun _ => continuous_apply _))
  have hGc : Continuous G := continuous_pi fun t => by
    rcases t with t | t
    · exact (continuous_apply t).comp ((continuous_restrictCoord e).comp
        (continuous_pi fun _ => continuous_apply _))
    · exact (continuous_apply t).comp ((continuous_restrictCoord e).comp
        (continuous_pi fun _ => continuous_apply _))
  have hGF : Function.LeftInverse G F := fun z => by
    funext t
    rcases t with t | t <;> simp [F, G, restrictCoord_extendCoord]
  have key : ∀ {c : ℕ} {I : Ideal (LocalRing f)}, maximalIdeal f ^ (l + m) ≤ I →
      ∀ (W : Grassmannian ℂ (Truncation f N) c) (W₀ : Grassmannian ℂ (Truncation f (l + m)) c),
      truncate f N I = W.toSubmodule → truncate f (l + m) I = W₀.toSubmodule →
      grassmannianCoord B W = extendCoord e (grassmannianCoord b W₀) := by
    intro c I hI W W₀ hW hW₀
    have hp := isProjector_toMatrix_grassmannianCoord b W₀
    refine grassmannianCoord_eq_extendCoord b π B hB hp.1 hp.2.1 fun v => ?_
    rw [← hp.2.2, ← hW, ← hW₀]
    obtain ⟨x, rfl⟩ := toTruncation_surjective f N v
    rw [hπx, toTruncation_mem_truncate_iff ((Ideal.pow_le_pow_right hN).trans hI),
      toTruncation_mem_truncate_iff hI]
  have himage : grassmannianPairCoord B '' nestedHilbertImage f l m N =
      F '' (grassmannianPairCoord b '' nestedHilbertImage f l m (l + m)) := by
    obtain ⟨e₁, he₁⟩ := exists_nestedPairsEquiv (f := f) hN
    obtain ⟨e₂, he₂⟩ := exists_nestedPairsEquiv (f := f) (le_refl (l + m))
    have hp : ∀ p : nestedPairs f l m,
        grassmannianPairCoord B (e₁ p).1 = F (grassmannianPairCoord b (e₂ p).1) := fun p => by
      simp only [F, grassmannianPairCoord, Sum.elim_comp_inl, Sum.elim_comp_inr,
        key (pow_le_fst p.2 le_rfl) _ _ (he₁ p).1.symm (he₂ p).1.symm,
        key (pow_le_snd p.2 le_rfl) _ _ (he₁ p).2.symm (he₂ p).2.symm]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨W, hW, rfl⟩
      obtain ⟨p, hp'⟩ := e₁.surjective ⟨W, hW⟩
      exact ⟨_, ⟨_, (e₂ p).2, rfl⟩, (hp p).symm.trans (by rw [hp'])⟩
    · rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      obtain ⟨p, hp'⟩ := e₂.surjective ⟨W, hW⟩
      exact ⟨_, (e₁ p).2, (hp p).trans (by rw [hp'])⟩
  rw [nestedHilbertSpaceAt_eq hN]
  exact ⟨((((isClosedEmbedding_grassmannianPairCoord B).isEmbedding.homeomorphImage
    (nestedHilbertImage f l m N)).trans (Homeomorph.setCongr himage)).trans
      ((hGF.isEmbedding hGc hFc).homeomorphImage _).symm).trans
        ((isClosedEmbedding_grassmannianPairCoord b).isEmbedding.homeomorphImage
          (nestedHilbertImage f l m (l + m))).symm⟩

/-- The exponent of a nested punctual Hilbert scheme does not change its Euler characteristic. -/
theorem eulerCharacteristic_nestedHilbertSpaceAt (hN : l + m ≤ N) :
    eulerCharacteristic (nestedHilbertSpaceAt f l m N) =
      eulerCharacteristic (nestedHilbertSpace f l m) :=
  eulerCharacteristic_eq_of_homeomorph (nonempty_homeomorph_nestedHilbertSpaceAt hN).some

end SkeinStructure.Constructible

end
