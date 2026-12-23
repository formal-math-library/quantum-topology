/-
Extensions by a lattice of rank two without fixed directions.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lattice extensions of Sol type

A group `G` is an extension of `Q` by `ℤ²` through matrices `act q`.  When `(act q - 1)² ≠ 0` for
`q ≠ 1` the lattice consists of the elements that commute with all their conjugates, so every
isomorphism of two such groups keeps the lattices, acts on them by an invertible matrix and
intertwines the two actions.

## Main results

* `LowDimensionalTopology.Sol.IsSolExtension.mem_core_iff`: the lattice from the group alone.
* `LowDimensionalTopology.Sol.IsSolExtension.exists_intertwiner`: what an isomorphism gives.
* `LowDimensionalTopology.Sol.IsSolExtension.exists_power_mem`: conjugates of commuting pairs.
-/

open Matrix Multiplicative

namespace LowDimensionalTopology.Sol

/-- The lattice `ℤ²`. -/
abbrev Vec : Type := Fin 2 → ℤ

/-- An element that commutes with all its conjugates. -/
def InCore {G : Type*} [Group G] (g : G) : Prop :=
  ∀ x : G, Commute g (x * g * x⁻¹)

/-- An isomorphism keeps the elements commuting with their conjugates. -/
theorem InCore.map {G H : Type*} [Group G] [Group H] (e : G ≃* H) {g : G} (h : InCore g) :
    InCore (e g) := fun x => by
  have := (h (e.symm x)).map e.toMonoidHom
  simpa using this

variable {G Q : Type*} [Group G] [Group Q]

/-- The group `G` is an extension of `Q` by `ℤ²`, acted on by `act`, whose matrices but the
identity have `(act q - 1)² ≠ 0`. -/
structure IsSolExtension (ι : Multiplicative Vec →* G) (π : G →* Q)
    (act : Q →* Matrix (Fin 2) (Fin 2) ℤ) : Prop where
  /-- The lattice is embedded. -/
  injective : Function.Injective ι
  /-- The quotient map is onto. -/
  surjective : Function.Surjective π
  /-- The lattice is the kernel. -/
  exact : ∀ g : G, π g = 1 ↔ ∃ v : Vec, ι (ofAdd v) = g
  /-- Conjugation acts by the matrices. -/
  conj : ∀ (g : G) (v : Vec), g * ι (ofAdd v) * g⁻¹ = ι (ofAdd (act (π g) *ᵥ v))
  /-- No matrix but the identity is unipotent. -/
  sol : ∀ q : Q, q ≠ 1 → (act q - 1) * (act q - 1) ≠ 0

/-- A monoid homomorphism into matrices lands in those with unit determinant. -/
theorem isUnit_det_act (act : Q →* Matrix (Fin 2) (Fin 2) ℤ) (q : Q) : IsUnit (act q).det :=
  (isUnit_iff_isUnit_det _).1 ((Group.isUnit q).map act)

/-- Matrices that agree on all vectors are equal. -/
theorem matrix_eq_of_mulVec {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : ∀ v : Vec, M *ᵥ v = N *ᵥ v) :
    M = N :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

namespace IsSolExtension

variable {ι : Multiplicative Vec →* G} {π : G →* Q} {act : Q →* Matrix (Fin 2) (Fin 2) ℤ}
  (h : IsSolExtension ι π act)
include h

/-- The lattice goes to the identity. -/
theorem map_lattice (v : Vec) : π (ι (ofAdd v)) = 1 := (h.exact _).2 ⟨v, rfl⟩

/-- Equal lattice elements have equal vectors. -/
theorem lattice_inj {v w : Vec} : ι (ofAdd v) = ι (ofAdd w) ↔ v = w := by
  simp [h.injective.eq_iff]

/-- An element of the lattice and any element commute exactly on fixed vectors. -/
theorem commute_lattice_iff (g : G) (v : Vec) :
    Commute g (ι (ofAdd v)) ↔ act (π g) *ᵥ v = v := by
  rw [← h.lattice_inj, ← h.conj g v, mul_inv_eq_iff_eq_mul]
  rfl

/-- **The lattice consists of the elements that commute with their conjugates.** -/
theorem mem_core_iff (g : G) : InCore g ↔ π g = 1 := by
  constructor
  · intro hg
    by_contra hq
    refine h.sol _ hq (matrix_eq_of_mulVec fun v => ?_)
    have hx : ι (ofAdd v) * g * (ι (ofAdd v))⁻¹ =
        ι (ofAdd (v - act (π g) *ᵥ v)) * g := by
      rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, ← h.conj g v]
      group
    have hc := hg (ι (ofAdd v))
    rw [hx] at hc
    have hu : act (π g) *ᵥ (v - act (π g) *ᵥ v) = v - act (π g) *ᵥ v := by
      rw [← h.commute_lattice_iff]
      have := hc.mul_right (Commute.refl g).inv_right
      simpa using this
    rw [mulVec_sub] at hu
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, mulVec_sub]
    ext i
    have := congrFun hu i
    simp only [Pi.sub_apply, Pi.zero_apply] at this ⊢
    linarith
  · intro hg x
    obtain ⟨v, rfl⟩ := (h.exact g).1 hg
    rw [h.conj]
    exact (Commute.all _ _).map ι

variable {G' Q' : Type*} [Group G'] [Group Q'] {ι' : Multiplicative Vec →* G'} {π' : G' →* Q'}
  {act' : Q' →* Matrix (Fin 2) (Fin 2) ℤ} (h' : IsSolExtension ι' π' act')
include h'

/-- An isomorphism carries kernel to kernel. -/
theorem map_eq_one_iff (e : G ≃* G') (g : G) : π' (e g) = 1 ↔ π g = 1 := by
  rw [← h.mem_core_iff, ← h'.mem_core_iff]
  exact ⟨fun hg => by simpa using hg.map e.symm, fun hg => hg.map e⟩

/-- An isomorphism is linear on the lattice. -/
theorem exists_matrix (e : G ≃* G') : ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
    ∀ v : Vec, e (ι (ofAdd v)) = ι' (ofAdd (M *ᵥ v)) := by
  choose f hf using fun v : Vec => (h'.exact (e (ι (ofAdd v)))).1
    ((h.map_eq_one_iff h' e _).2 (h.map_lattice v))
  let fl : Vec →+ Vec := AddMonoidHom.mk' f fun v w => by
    rw [← h'.lattice_inj, ofAdd_add, map_mul, hf, hf, hf, ← map_mul, ← map_mul, ← ofAdd_add]
  refine ⟨LinearMap.toMatrix' fl.toIntLinearMap, fun v => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact (hf v).symm

/-- **An isomorphism keeps the lattices and intertwines the actions.** -/
theorem exists_intertwiner (e : G ≃* G') : ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (qe : Q ≃* Q'),
    (M.det = 1 ∨ M.det = -1) ∧ (∀ v : Vec, e (ι (ofAdd v)) = ι' (ofAdd (M *ᵥ v))) ∧
      (∀ g, π' (e g) = qe (π g)) ∧ ∀ q, M * act q = act' (qe q) * M := by
  obtain ⟨M, hM⟩ := h.exists_matrix h' e
  obtain ⟨N, hN⟩ := h'.exists_matrix h e.symm
  have hNM : N * M = 1 := matrix_eq_of_mulVec fun v => by
    rw [← mulVec_mulVec, one_mulVec, ← h.lattice_inj, ← hN, ← hM, e.symm_apply_apply]
  choose s hs using h.surjective
  have key : ∀ g₁ g₂, π g₁ = π g₂ ↔ π' (e g₁) = π' (e g₂) := fun g₁ g₂ => by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← h.map_eq_one_iff h' e]
    simp [mul_inv_eq_one]
  have hfun : ∀ g, π' (e (s (π g))) = π' (e g) := fun g => (key _ _).1 (hs _)
  let qe : Q →* Q' := MonoidHom.mk' (fun q => π' (e (s q))) fun a b => by
    have := hfun (s a * s b)
    rw [map_mul, hs, hs] at this
    simpa using this
  have hbij : Function.Bijective qe := by
    refine ⟨fun a b hab => ?_, fun q => ?_⟩
    · rw [← hs a, ← hs b]
      exact (key _ _).2 hab
    · obtain ⟨y, hy⟩ := h'.surjective q
      exact ⟨π (e.symm y), (hfun (e.symm y)).trans (by rw [e.apply_symm_apply, hy])⟩
  refine ⟨M, MulEquiv.ofBijective qe hbij, Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right N.det
    (by rw [← det_mul, hNM, det_one])), hM, fun g => (hfun g).symm, fun q => ?_⟩
  refine matrix_eq_of_mulVec fun v => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← h'.lattice_inj, ← hM, ← hs q, ← h.conj, map_mul,
    map_mul, map_inv, hM, h'.conj, hs]
  rfl

omit h'

/-- **Conjugates of commuting pairs in the lattice.**  Of two lattice elements with no common
power, every conjugate of one has a power among the products of powers of the two. -/
theorem exists_power_mem {u w : Vec} (hind : u 0 * w 1 - u 1 * w 0 ≠ 0) (g : G) :
    ∃ a b : ℤ, (g * ι (ofAdd u) * g⁻¹) ^ (u 0 * w 1 - u 1 * w 0) =
      ι (ofAdd u) ^ a * ι (ofAdd w) ^ b := by
  have hne := hind
  rw [h.conj]
  set x := act (π g) *ᵥ u
  refine ⟨x 0 * w 1 - x 1 * w 0, u 0 * x 1 - u 1 * x 0, ?_⟩
  simp only [← map_zpow, ← map_mul, ← ofAdd_zsmul, ← ofAdd_add]
  congr 2
  ext i
  fin_cases i <;> simp <;> ring

end IsSolExtension

end LowDimensionalTopology.Sol
