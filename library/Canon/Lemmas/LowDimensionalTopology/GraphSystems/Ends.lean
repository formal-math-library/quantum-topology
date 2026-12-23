/-
The matrices by which isomorphisms of pieces act on their ends.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.EndModel

/-!
# The matrices of isomorphisms at ends

An end of a vertex group is marked by a homomorphism from a model.  An isomorphism of vertex
groups that carries an end to a conjugate of an end acts there by one matrix, and isomorphisms of
the two sides of a glued pair agree on the glued groups exactly when the equation of the gluing
holds between the matrices.

## Main definitions

* `LowDimensionalTopology.GraphSystems.IsEndModel`: a model with matrices for its automorphisms.
* `LowDimensionalTopology.GraphSystems.ActsBy`: a homomorphism acts at an end by a matrix.

## Main results

* `LowDimensionalTopology.GraphSystems.isEndModel_torus`, `LowDimensionalTopology.GraphSystems.isEndModel_annulus`.
* `LowDimensionalTopology.GraphSystems.IsEndModel.exists_actsBy`,
  `LowDimensionalTopology.GraphSystems.IsEndModel.actsBy_unique`.
* `LowDimensionalTopology.GraphSystems.IsEndModel.glue_eq_of_comm`,
  `LowDimensionalTopology.GraphSystems.IsEndModel.comm_of_glue_eq`.

This file contains lemmas and auxiliary definitions only.
-/

open Matrix

namespace LowDimensionalTopology.GraphSystems

/-- A model of ends: every automorphism is, up to an inner one, the map of exactly one of the
allowed matrices. -/
structure IsEndModel (A : Type*) [Group A] (S : Matrix (Fin 2) (Fin 2) ℤ → Prop)
    (f : Matrix (Fin 2) (Fin 2) ℤ → A →* A) : Prop where
  /-- Products of allowed matrices are allowed. -/
  mul_mem : ∀ {M N}, S M → S N → S (M * N)
  /-- The maps compose as the matrices multiply. -/
  map_matrix_mul : ∀ {M N}, S M → S N → f (M * N) = (f M).comp (f N)
  /-- The maps are bijective. -/
  bijective : ∀ {M}, S M → Function.Bijective (f M)
  /-- Every automorphism has a matrix. -/
  exists_matrix : ∀ θ : A ≃* A, ∃ M, S M ∧ ∃ a, ∀ y, θ y = a * f M y * a⁻¹
  /-- The matrix is unique. -/
  unique : ∀ {M N}, S M → S N → ∀ a, (∀ y, a * f M y * a⁻¹ = f N y) → M = N

/-- The diagonal matrix of two signs. -/
def signMatrix (s d : ℤˣ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(s : ℤ), 0; 0, (d : ℤ)]

/-- The matrices of signs multiply by entries. -/
theorem signMatrix_mul (s d s' d' : ℤˣ) :
    signMatrix s d * signMatrix s' d' = signMatrix (s * s') (d * d') := by
  simp [signMatrix]

/-- The map of the annular model of a matrix of signs. -/
noncomputable def annulusMatrixMap (M : Matrix (Fin 2) (Fin 2) ℤ) : AnnulusEnd →* AnnulusEnd :=
  annulusMap (if M 0 0 = 1 then 1 else -1) (if M 1 1 = 1 then 1 else -1)

/-- The map of a matrix of signs is that of the signs. -/
theorem annulusMatrixMap_signMatrix (s d : ℤˣ) :
    annulusMatrixMap (signMatrix s d) = annulusMap s d := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;>
    simp [annulusMatrixMap, signMatrix]

/-- The toral model. -/
theorem isEndModel_torus : IsEndModel TorusEnd (fun M => IsUnit M.det) torusMap where
  mul_mem hM hN := by rw [Matrix.det_mul]; exact hM.mul hN
  map_matrix_mul _ _ := torusMap_mul _ _
  bijective hM := (bijective_torusMap_iff _).2 hM
  exists_matrix θ := by
    obtain ⟨M, hM, -⟩ := existsUnique_torusMap θ.toMonoidHom
    exact ⟨M, (bijective_torusMap_iff M).1 (hM ▸ θ.bijective), 1,
      fun y => by rw [one_mul, inv_one, mul_one]; exact DFunLike.congr_fun hM y⟩
  unique {M N} _ _ a h := (existsUnique_torusMap (torusMap N)).unique
    (MonoidHom.ext fun y => by rw [← h y, mul_comm a, mul_inv_cancel_right]) rfl

/-- The annular model. -/
theorem isEndModel_annulus :
    IsEndModel AnnulusEnd (fun M => ∃ s d, M = signMatrix s d) annulusMatrixMap where
  mul_mem := by
    rintro _ _ ⟨s, d, rfl⟩ ⟨s', d', rfl⟩
    exact ⟨_, _, signMatrix_mul s d s' d'⟩
  map_matrix_mul := by
    rintro _ _ ⟨s, d, rfl⟩ ⟨s', d', rfl⟩
    simp only [signMatrix_mul, annulusMatrixMap_signMatrix, annulusMap_mul]
  bijective := by
    rintro _ ⟨s, d, rfl⟩
    rw [annulusMatrixMap_signMatrix]
    exact bijective_annulusMap s d
  exists_matrix θ := by
    obtain ⟨s, d, a, h⟩ := exists_annulusMap θ
    exact ⟨_, ⟨s, d, rfl⟩, a, fun y => by rw [annulusMatrixMap_signMatrix]; exact h y⟩
  unique := by
    rintro _ _ ⟨s, d, rfl⟩ ⟨s', d', rfl⟩ a h
    simp only [annulusMatrixMap_signMatrix] at h
    obtain ⟨rfl, rfl⟩ := annulusMap_unique h
    rfl

variable {A G G' : Type*} [Group A] [Group G] [Group G']
  {S : Matrix (Fin 2) (Fin 2) ℤ → Prop} {f : Matrix (Fin 2) (Fin 2) ℤ → A →* A}

/-- The homomorphism carries the marked end `m` to a conjugate of `m'` by the matrix. -/
def ActsBy (f : Matrix (Fin 2) (Fin 2) ℤ → A →* A) (ψ : G →* G') (m : A →* G) (m' : A →* G')
    (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ x, ∀ y, ψ (m y) = x * m' (f M y) * x⁻¹

namespace IsEndModel

variable (hA : IsEndModel A S f)
include hA

/-- A homomorphism that carries an end onto a conjugate of an end is there, after conjugating
back, an inner automorphism of the model after the map of a matrix. -/
theorem exists_conj_matrix {ψ : G →* G'} (hψ : Function.Injective ψ) {m : A →* G} {m' : A →* G'}
    (hm : Function.Injective m) (hm' : Function.Injective m') (x : G')
    (h : ∀ z, z ∈ (ψ.comp m).range ↔ x⁻¹ * z * x ∈ m'.range) :
    ∃ M, S M ∧ ∃ a, ∀ y, x⁻¹ * ψ (m y) * x = m' (a * f M y * a⁻¹) := by
  have hto : ∀ y, ∃ y', m' y' = x⁻¹ * ψ (m y) * x := fun y => (h _).1 ⟨y, rfl⟩
  choose t ht using hto
  let θ : A →* A :=
    { toFun := t
      map_one' := hm' (by simp [ht])
      map_mul' := fun a b => hm' (by rw [map_mul, ht, ht, ht, map_mul, map_mul]; group) }
  have hθ : Function.Bijective θ := by
    refine ⟨fun a b hab => hm (hψ ?_), fun y => ?_⟩
    · have he : m' (t a) = m' (t b) := congrArg m' hab
      rw [ht, ht] at he
      exact mul_left_cancel (mul_right_cancel he)
    · obtain ⟨a, ha⟩ := (h (x * m' y * x⁻¹)).2 ⟨y, by group⟩
      rw [MonoidHom.comp_apply] at ha
      exact ⟨a, hm' (by show m' (t a) = m' y; rw [ht, ha]; group)⟩
  obtain ⟨M, hM, a, ha⟩ := hA.exists_matrix (MulEquiv.ofBijective θ hθ)
  exact ⟨M, hM, a, fun y => by rw [← ha]; exact (ht y).symm⟩

/-- **A homomorphism that carries an end onto a conjugate of an end has a matrix there.** -/
theorem exists_actsBy {ψ : G →* G'} (hψ : Function.Injective ψ) {m : A →* G} {m' : A →* G'}
    (hm : Function.Injective m) (hm' : Function.Injective m') (x : G')
    (h : ∀ z, z ∈ (ψ.comp m).range ↔ x⁻¹ * z * x ∈ m'.range) :
    ∃ M, S M ∧ ActsBy f ψ m m' M := by
  obtain ⟨M, hM, a, ha⟩ := hA.exists_conj_matrix hψ hm hm' x h
  refine ⟨M, hM, x * m' a, fun y => ?_⟩
  calc ψ (m y) = x * (x⁻¹ * ψ (m y) * x) * x⁻¹ := by group
    _ = x * m' a * m' (f M y) * (x * m' a)⁻¹ := by
      rw [ha, map_mul, map_mul, map_inv]; group

/-- **The matrix is unique at an end that is its own normaliser.** -/
theorem actsBy_unique {ψ : G →* G'} {m : A →* G} {m' : A →* G'} (hm' : Function.Injective m')
    (hnorm : ∀ x, (∀ z, z ∈ m'.range ↔ x * z * x⁻¹ ∈ m'.range) → x ∈ m'.range)
    {M N : Matrix (Fin 2) (Fin 2) ℤ} (hM : S M) (hN : S N) (h : ActsBy f ψ m m' M)
    (h' : ActsBy f ψ m m' N) : M = N := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨x', hx'⟩ := h'
  have key : ∀ y, (x'⁻¹ * x) * m' (f M y) * (x'⁻¹ * x)⁻¹ = m' (f N y) := fun y =>
    calc (x'⁻¹ * x) * m' (f M y) * (x'⁻¹ * x)⁻¹ = x'⁻¹ * (x * m' (f M y) * x⁻¹) * x' := by group
      _ = x'⁻¹ * (x' * m' (f N y) * x'⁻¹) * x' := by rw [← hx, hx']
      _ = m' (f N y) := by group
  obtain ⟨a, ha⟩ := hnorm (x'⁻¹ * x) fun z => by
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := (hA.bijective hM).2 y
      exact ⟨_, (key y).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := (hA.bijective hN).2 y
      exact ⟨f M y, by rwa [← key y, mul_left_inj, mul_right_inj] at hy⟩
  exact hA.unique hM hN a fun y => hm' (by rw [map_mul, map_mul, map_inv, ha, key])

/-- **Maps that agree on a glued pair satisfy the equation of the gluing.** -/
theorem glue_eq_of_comm {M M' g g' : Matrix (Fin 2) (Fin 2) ℤ} (hM : S M) (hM' : S M') (hg : S g)
    (hg' : S g') (a b : A) (h : ∀ y, f g' (a * f M y * a⁻¹) = b * f M' (f g y) * b⁻¹) :
    g' * M = M' * g := by
  refine hA.unique (hA.mul_mem hg' hM) (hA.mul_mem hM' hg) (b⁻¹ * f g' a) fun y => ?_
  rw [hA.map_matrix_mul hg' hM, hA.map_matrix_mul hM' hg, MonoidHom.comp_apply,
      MonoidHom.comp_apply]
  have h' := h y
  rw [_root_.map_mul, _root_.map_mul, map_inv] at h'
  calc b⁻¹ * f g' a * f g' (f M y) * (b⁻¹ * f g' a)⁻¹
      = b⁻¹ * (f g' a * f g' (f M y) * (f g' a)⁻¹) * b := by group
    _ = b⁻¹ * (b * f M' (f g y) * b⁻¹) * b := by rw [h']
    _ = f M' (f g y) := by group

/-- **The equation of the gluing makes the maps agree on the glued pair.** -/
theorem comm_of_glue_eq {M M' g g' : Matrix (Fin 2) (Fin 2) ℤ} (hM : S M) (hM' : S M') (hg : S g)
    (hg' : S g') (h : g' * M = M' * g) (y : A) : f g' (f M y) = f M' (f g y) := by
  rw [← MonoidHom.comp_apply, ← hA.map_matrix_mul hg' hM, h, hA.map_matrix_mul hM' hg,
      MonoidHom.comp_apply]

end IsEndModel

end LowDimensionalTopology.GraphSystems
