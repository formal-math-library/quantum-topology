/-
The laws of the λ-lattice of the infinite tensor power of matrices.
-/
import Canon.Lemmas.Links3.SpinSystem.JonesProjection
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Towards the λ-lattice of the infinite tensor power of matrices

The algebras of the finite sets of sites of a spin system have finite dimension, the trace is a
faithful state, and the product of an algebra with a Jones projection is as large as the algebra
without one of the two sites of the projection.

* `Published3.LocalObservables.supportedOn_mono`,
  `Published3.LocalObservables.supportedOn_empty`
* `Published3.LocalObservables.finrank_supportedOn`: the dimensions.
* `Published3.LocalObservables.normalizedTrace_star_mul_self_pos`: the trace is faithful.
* `Published3.LocalObservables.exists_mul_entangledProjection`: a site can be pushed to the other
  one of a Jones projection.
* `Published3.LocalObservables.finrank_mul_entangledProjection`: the dimensions of the products.
-/

open Quantum.Lattice Published3.SpinSystem Module
open scoped ComplexOrder Matrix

namespace Published3.LocalObservables

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {X Y : Finset V}

/-- The algebra of a set of sites lies in that of a larger one. -/
theorem supportedOn_mono (h : X ⊆ Y) : supportedOn (d := d) X ≤ supportedOn Y := by
  rintro _ ⟨a, rfl⟩
  exact ⟨includeOp h a, of_includeOp h a⟩

/-- Every element lies in the algebra of a finite set of sites. -/
theorem exists_mem_supportedOn (a : LocalObservables d) : ∃ X, a ∈ supportedOn X := by
  obtain ⟨X, x, rfl⟩ := exists_of a
  exact ⟨X, x, rfl⟩

/-- The algebra of the empty set of sites consists of the scalars. -/
theorem supportedOn_empty : supportedOn (d := d) ∅ = ⊥ := by
  refine le_antisymm (fun a ha => ?_) bot_le
  have key : (⊥ : StarSubalgebra ℂ (LocalObservables d)).toSubalgebra.toSubmodule.mkQ a = 0 :=
    ext_supportedOn (f := (⊥ : StarSubalgebra ℂ (LocalObservables d)).toSubalgebra.toSubmodule.mkQ)
      (g := 0) (fun u => (Submodule.Quotient.mk_eq_zero _).2 (by
        rw [elementary_congr (v := fun _ => 1) fun x hx => absurd hx (Finset.notMem_empty x),
          elementary_one]
        exact one_mem (⊥ : StarSubalgebra ℂ (LocalObservables d)))) ha
  exact (Submodule.Quotient.mk_eq_zero _).1 key

/-- Observables of disjoint sets of sites commute. -/
theorem commute_of_disjoint (h : Disjoint X Y) {a b : LocalObservables d}
    (ha : a ∈ supportedOn X) (hb : b ∈ supportedOn Y) : Commute a b := by
  refine ext_supportedOn (f := LinearMap.mulRight ℂ b) (g := LinearMap.mulLeft ℂ b) (fun u => ?_) ha
  refine ext_supportedOn (f := LinearMap.mulLeft ℂ (elementary X u))
    (g := LinearMap.mulRight ℂ (elementary X u)) (fun v => ?_) hb
  rw [LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    elementary_of_subset u (Finset.subset_union_left (s₂ := Y)),
    elementary_of_subset v (Finset.subset_union_right (s₁ := X)), elementary_mul, elementary_mul]
  refine elementary_congr fun x _ => ?_
  by_cases hx : x ∈ X
  · simp [Finset.disjoint_left.1 h hx]
  · simp [hx]

section NeZero

variable [∀ x, NeZero (d x)]

/-- The algebra of a finite set of sites as the algebra of its operators. -/
noncomputable def supportedOnEquiv (X : Finset V) : VolumeOp d X ≃ₗ[ℂ] supportedOn (d := d) X :=
  (StarAlgEquiv.ofInjective (of X) (of_injective X)).toAlgEquiv.toLinearEquiv

instance (X : Finset V) : FiniteDimensional ℂ (supportedOn (d := d) X) :=
  (supportedOnEquiv X).finiteDimensional

/-- The dimension of the algebra of a finite set of sites. -/
theorem finrank_supportedOn (X : Finset V) :
    finrank ℂ (supportedOn (d := d) X) = ∏ x ∈ X, d x ^ 2 := by
  rw [← (supportedOnEquiv X).finrank_eq, ← (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x))
    (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, finrank_self, mul_one,
    Fintype.card_pi, Finset.prod_coe_sort X fun x => Fintype.card (Fin (d x)), ← sq,
    Finset.prod_pow]
  simp

/-- The trace of the identity is one. -/
theorem normalizedTrace_one : normalizedTrace (1 : LocalObservables d) = 1 := by
  rw [← elementary_one ∅, normalizedTrace_elementary, Finset.prod_empty]

/-- The trace property. -/
theorem normalizedTrace_mul_comm (a b : LocalObservables d) :
    normalizedTrace (a * b) = normalizedTrace (b * a) := by
  obtain ⟨X, x, y, rfl, rfl⟩ := exists_of₂ a b
  rw [← map_mul, ← map_mul]
  exact volumeTrace_mul_comm x y

/-- The trace is positive and faithful. -/
theorem normalizedTrace_star_mul_self_pos {a : LocalObservables d} (ha : a ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ normalizedTrace (star a * a) = r := by
  have h0 : 0 ≤ normalizedTrace (star a * a) := by
    obtain ⟨X, b, rfl⟩ := exists_of a
    have h2 : opMatrix (star b * b) = (opMatrix b)ᴴ * opMatrix b :=
      (map_mul (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm (star b) b).trans
        (congrArg (· * opMatrix b)
          ((Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm.map_star' b))
    rw [← map_star, ← map_mul, normalizedTrace_of, h2]
    exact div_nonneg (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg (Nat.cast_nonneg _)
  have h1 : normalizedTrace (star a * a) ≠ 0 := fun h => by
    rw [← star_star a, star_star (star a)] at h
    exact ha (star_eq_zero.1 (eq_zero_of_normalizedTrace_mul_star h))
  obtain ⟨h2, h3⟩ := Complex.pos_iff.1 (lt_of_le_of_ne h0 h1.symm)
  exact ⟨_, h2, Complex.ext rfl h3.symm⟩

end NeZero

section Entangled

variable {n : ℕ} {x y : V}

/-- An element of the algebra of `X` and a site `x` that commutes with the matrix units at `x` lies
in the algebra of `X`. -/
theorem mem_supportedOn_of_commute [NeZero n] (hx : x ∉ X) {a : LocalObservables fun _ : V => n}
    (ha : a ∈ supportedOn (insert x X)) (h : ∀ k l, Commute (matrixUnit x k l) a) :
    a ∈ supportedOn X := by
  let f : LocalObservables (fun _ : V => n) →ₗ[ℂ] LocalObservables fun _ : V => n :=
    ∑ k, ∑ l, LinearMap.mulRight ℂ (matrixUnit x l k) ∘ₗ LinearMap.mulLeft ℂ (matrixUnit x k l)
  have hf : ∀ b, f b = ∑ k, ∑ l, matrixUnit x k l * b * matrixUnit x l k := fun b => by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply]
  have h1 : f a = (n : ℂ) • a := by
    simp only [hf, (h _ _).eq, mul_assoc, matrixUnit_mul, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, ← Finset.mul_sum, sum_matrixUnit,
      mul_one, Nat.cast_smul_eq_nsmul]
  have h2 : f a ∈ supportedOn X := by
    refine (Submodule.Quotient.mk_eq_zero _).1 (ext_supportedOn
      (f := (supportedOn X).toSubalgebra.toSubmodule.mkQ ∘ₗ f) (g := 0) (fun u => ?_) ha)
    have h3 : ∀ k l, matrixUnit x k l * siteHom (d := fun _ : V => n) x (u x) * matrixUnit x l k =
        u x l l • matrixUnit x k k := fun k l => by
      simp only [siteHom_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        matrixUnit_mul, ite_mul, zero_mul, smul_ite, smul_zero]
      simp
    have h4 : f (elementary (insert x X) u) = (u x).trace • elementary X u := by
      simp only [hf, elementary_insert _ hx, mul_assoc,
        ← (commute_matrixUnit_elementary hx _ _ u).eq]
      simp only [← mul_assoc, h3, ← Finset.sum_mul, ← Finset.sum_smul, ← Finset.smul_sum,
        sum_matrixUnit, smul_mul_assoc, one_mul]
      rfl
    rw [LinearMap.comp_apply, h4]
    exact (Submodule.Quotient.mk_eq_zero _).2 (SMulMemClass.smul_mem _ (elementary_mem u X))
  rw [h1] at h2
  have h3 := SMulMemClass.smul_mem (n : ℂ)⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_smul] at h3

/-- Next to the projection onto the maximally entangled vector a matrix at one site is its transpose
at the other one. -/
theorem siteHom_mul_entangledProjection (h : x ≠ y) (M : Matrix (Fin n) (Fin n) ℂ) :
    siteHom (d := fun _ : V => n) y M * entangledProjection x y =
      siteHom (d := fun _ : V => n) x Mᵀ * entangledProjection x y := by
  have key : ∀ p q : Fin n, matrixUnit y p q * entangledProjection x y =
      matrixUnit x q p * entangledProjection x y := fun p q => by
    rw [matrixUnit_mul_entangledProjection h, entangledProjection_comm h,
      matrixUnit_mul_entangledProjection h.symm]
    simp only [(commute_matrixUnit h _ _ _ _).eq]
  rw [siteHom_eq_sum, siteHom_eq_sum, Finset.sum_comm]
  simp only [Finset.sum_mul, smul_mul_assoc, key, Matrix.transpose_apply]

/-- Next to the projection onto the maximally entangled vector of a site `x` in `X` and a site `y`
outside `X`, every element of the algebra of `X` and `y` is one of the algebra of `X`. -/
theorem exists_mul_entangledProjection (hx : x ∈ X) (hy : y ∉ X)
    {a : LocalObservables fun _ : V => n} (ha : a ∈ supportedOn (insert y X)) :
    ∃ b ∈ supportedOn X, b * entangledProjection x y = a * entangledProjection x y := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hm : ∀ u : V → Matrix (Fin n) (Fin n) ℂ,
      elementary (d := fun _ : V => n) X u * siteHom x (u y)ᵀ ∈ supportedOn X := fun u => by
    rw [siteHom_apply, elementary_of_subset _ (Finset.singleton_subset_iff.2 hx)]
    exact mul_mem (elementary_mem _ _) (elementary_mem _ _)
  have key := ext_supportedOn (f := (((supportedOn X).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (entangledProjection x y))).mkQ ∘ₗ
        LinearMap.mulRight ℂ (entangledProjection x y))) (g := 0) (fun u => by
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨_, hm u, ?_⟩
      rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, elementary_insert _ hy,
        (commute_siteHom_elementary u hy (u y)).eq, mul_assoc, mul_assoc,
        siteHom_mul_entangledProjection hxy]) ha
  exact (Submodule.Quotient.mk_eq_zero _).1 key

/-- The products of the elements of the algebra of `X` and `y` with the projection form a space of
the dimension of the algebra of `X`. -/
theorem finrank_mul_entangledProjection [NeZero n] (hx : x ∈ X) (hy : y ∉ X) :
    finrank ℂ ((supportedOn (d := fun _ : V => n) (insert y X)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (entangledProjection x y))) =
        finrank ℂ (supportedOn (d := fun _ : V => n) X) := by
  have h1 : (supportedOn (d := fun _ : V => n) (insert y X)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (entangledProjection x y)) =
        (supportedOn X).toSubalgebra.toSubmodule.map
          (LinearMap.mulRight ℂ (entangledProjection x y)) := by
    refine le_antisymm ?_ (Submodule.map_mono (supportedOn_mono (Finset.subset_insert y X)))
    rintro _ ⟨a, ha, rfl⟩
    exact exists_mul_entangledProjection hx hy ha
  rw [h1, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun b hb => Subtype.ext ?_)
  have h2 := congrArg (condExp X) (show (b : LocalObservables fun _ : V => n) *
    entangledProjection x y = 0 from hb)
  rw [condExp_mul_left b.2, condExp_entangledProjection hx hy, map_zero, mul_smul_comm,
    mul_one] at h2
  exact (smul_eq_zero.1 h2).resolve_left
    (inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne n))))

end Entangled

end Published3.LocalObservables
