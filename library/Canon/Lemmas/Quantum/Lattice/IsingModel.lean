/-
The classical Ising interaction on the square lattice.
-/
import Canon.Lemmas.Quantum.Lattice.DiagonalGround
import Mathlib.Tactic.FinCases

/-!
# The classical Ising interaction on the square lattice of qubits

Qubit matrices at the sites, and the Ising interaction along the first axis with its two product
ground states, each with the inequality of a gap.

## Main results

* `Quantum.Lattice.PlanarModel.ising_vacuum`: the all-zero state and its gap inequality.
* `Quantum.Lattice.PlanarModel.ising_two_groundStates`: the two ground states.
-/

open Filter Topology Set
open scoped ComplexOrder

namespace Quantum.Lattice.PlanarModel

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- The Pauli matrix `σ^x`. -/
def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σ^z`. -/
def sz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The quarter turn. -/
def turn : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- The flip squares to one, is self-adjoint and negates `σ^z`. -/
theorem sx_mul : sx * sx = 1 ∧ star sx = sx ∧ sx * sz * sx = -sz := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sx, sz, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

/-- `σ^z` squares to one and is self-adjoint. -/
theorem sz_mul : sz * sz = 1 ∧ star sz = sz := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sz, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

/-- The quarter turn squares to minus one and is anti-self-adjoint. -/
theorem turn_mul : turn * turn = -1 ∧ star turn = -turn := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [turn, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

/-- The matrix `M` at the site `p`. -/
noncomputable def atSite (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (p : Fin 2 → ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ) : A :=
  ι {p} (productOp fun _ => M)

/-- The one-site operator has the entries of its matrix. -/
theorem opMatrix_site (p : Fin 2 → ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : ∀ _ : ({p} : Finset (Fin 2 → ℤ)), Fin 2) :
    opMatrix (d := fun _ => 2) (productOp fun _ : ({p} : Finset (Fin 2 → ℤ)) => M) u v =
      M (u ⟨p, Finset.mem_singleton_self p⟩) (v ⟨p, Finset.mem_singleton_self p⟩) := by
  rw [opMatrix_productOp]
  exact Fintype.prod_eq_single _ fun x hx =>
    absurd (Subtype.ext (Finset.mem_singleton.1 x.2)) hx

/-- Negation passes through the one-site product. -/
theorem productOp_site_neg (p : Fin 2 → ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    productOp (d := fun _ => 2) (fun _ : ({p} : Finset (Fin 2 → ℤ)) => -M) =
      -productOp (fun _ : ({p} : Finset (Fin 2 → ℤ)) => M) := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [opMatrix_site,
    show opMatrix (d := fun _ => 2) (-productOp fun _ : ({p} : Finset (Fin 2 → ℤ)) => M) =
    -opMatrix (d := fun _ => 2) (productOp fun _ : ({p} : Finset (Fin 2 → ℤ)) => M) by
      simp [opMatrix],
    Matrix.neg_apply, Matrix.neg_apply, opMatrix_site]

/-- Operators at one site multiply as matrices. -/
theorem atSite_mul (p : Fin 2 → ℤ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    atSite ι p M * atSite ι p N = atSite ι p (M * N) := by
  rw [atSite, atSite, ← map_mul, productOp_mul, atSite]

/-- Adjoints at one site are those of matrices. -/
theorem star_atSite (p : Fin 2 → ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    star (atSite ι p M) = atSite ι p (star M) := by
  rw [atSite, ← map_star, star_productOp, atSite]

/-- The identity at a site is the identity. -/
theorem atSite_one (p : Fin 2 → ℤ) : atSite ι p 1 = 1 := by
  rw [atSite, productOp_one, map_one]

/-- Negatives at one site are those of matrices. -/
theorem atSite_neg (p : Fin 2 → ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    atSite ι p (-M) = -atSite ι p M := by
  rw [atSite, productOp_site_neg, map_neg, atSite]

/-- One of the algebra's elements is not zero. -/
theorem nontrivial (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) : Nontrivial A := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  exact ⟨1, 0, fun h => one_ne_zero
    (hω.isState.apply_one.symm.trans ((congrArg ω h).trans (map_zero ω)))⟩

/-- `σ^z` at a site has norm one. -/
theorem norm_sz (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (p : Fin 2 → ℤ) :
    ‖atSite ι p sz‖ = 1 := by
  have := nontrivial hι
  refine CStarRing.norm_of_mem_unitary (Unitary.mem_iff.2 ?_)
  simp [star_atSite, sz_mul, atSite_mul, atSite_one]

/-- The energy of a bond `{p, p + ![1, 0]}`: one unless its two spins agree. -/
noncomputable def bondEnergy (Z : Finset (Fin 2 → ℤ)) (u : ∀ _ : Z, Fin 2) : ℝ :=
  open scoped Classical in
  if (∃ p : Fin 2 → ℤ, Z = {p, ![p 0 + 1, p 1]}) ∧ ∃ i j, u i ≠ u j then 1 else 0

/-- The classical Ising interaction along the first axis. -/
noncomputable def ising (Z : Finset (Fin 2 → ℤ)) : VolumeOp (fun _ => 2) Z :=
  diagonalOp Z (bondEnergy Z)

/-- The sites next to a volume along the first axis. -/
noncomputable def nearby (X : Finset (Fin 2 → ℤ)) : Finset (Fin 2 → ℤ) :=
  X ∪ (X.image (fun p => ![p 0 + 1, p 1]) ∪ X.image fun p => ![p 0 - 1, p 1])

/-- The all-zero state is a ground state of it with the gap inequality at one. -/
theorem ising_vacuum (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {ω : A →ₗ[ℂ] ℂ}
    (hω : IsVacuum ι ω) : IsGroundState ι ising ω ∧
      ∀ (X : Finset (Fin 2 → ℤ)) (a : VolumeOp (fun _ => 2) X) (b : A),
        Tendsto (fun Λ => ι Λ (volumeHamiltonian ising Λ) * ι X a -
          ι X a * ι Λ (volumeHamiltonian ising Λ)) atTop (𝓝 b) →
        1 * ((ω (star (ι X a) * ι X a)).re - ‖ω (ι X a)‖ ^ 2) ≤ (ω (star (ι X a) * b)).re := by
  classical
  refine hω.isGroundState_and_gap hι bondEnergy (fun _ => rfl) one_pos nearby
    (fun X => Finset.subset_union_left) (fun X Z hZ hd => ?_) fun X u hX hu => ?_
  · have hp : ∃ p : Fin 2 → ℤ, Z = {p, ![p 0 + 1, p 1]} := by
      by_contra hn
      refine hZ (opMatrix_injective ?_)
      show opMatrix (diagonalOp Z (bondEnergy Z)) = _
      rw [opMatrix_diagonalOp]
      ext a b
      simp [bondEnergy, hn, opMatrix]
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨x, hxZ, hxX⟩ := Finset.not_disjoint_iff.1 hd
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ hy
    simp only [nearby, Finset.mem_union, Finset.mem_image]
    rcases hxZ with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl hxX
    · exact Or.inr (Or.inl ⟨_, hxX, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, hxX, by ext k; fin_cases k <;> simp⟩)
    · exact Or.inl hxX
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun i : nearby X => u i ≠ 0) (fun i => (i : Fin 2 → ℤ) 0)
      ⟨i₀, by simpa using hi₀⟩
    have hu0 : u i ≠ 0 := (Finset.mem_filter.1 hi).2
    have hiX : (i : Fin 2 → ℤ) ∈ X := by
      by_contra h
      exact hu0 (hX i h)
    have hj : ![(i : Fin 2 → ℤ) 0 + 1, (i : Fin 2 → ℤ) 1] ∈ nearby X :=
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiX))
    have hj0 : u ⟨_, hj⟩ = 0 := by
      by_contra h
      have := hmax ⟨_, hj⟩ (by simpa using h)
      simp at this
    have hZ :
        ({(i : Fin 2 → ℤ), ![(i : Fin 2 → ℤ) 0 + 1, (i : Fin 2 → ℤ) 1]} : Finset (Fin 2 → ℤ)) ∈
        (nearby X).powerset := by
      simp [Finset.insert_subset_iff, hj]
    refine le_trans ?_ (Finset.single_le_sum (fun Z _ => ?_) (Finset.mem_univ ⟨_, hZ⟩))
    · simp only [bondEnergy]
      rw [if_pos ⟨⟨_, rfl⟩, ⟨_, Finset.mem_insert_self _ _⟩,
        ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, by simpa [hj0] using hu0⟩,
        if_neg (fun h => by simpa using h.2)]
      norm_num
    · simp only [bondEnergy, ne_eq, not_true_eq_false, exists_false, and_false, if_false, sub_zero]
      split_ifs <;> norm_num

/-- The product of flips is the matrix that exchanges `0` and `1` at every site. -/
theorem prod_sx {X : Finset (Fin 2 → ℤ)} (u v : ∀ _ : X, Fin 2) :
    ∏ i, sx (u i) (v i) = if v = (fun i => 1 - u i) then 1 else 0 := by
  have h : ∀ a b : Fin 2, sx a b = if b = 1 - a then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [sx]
  simp only [h, Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff]

/-- It has a second ground state, all spins one. -/
theorem ising_two_groundStates (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ω φ : A →ₗ[ℂ] ℂ, ω ≠ φ ∧ IsVacuum ι ω ∧ IsGroundState ι ising ω ∧
      IsGroundState ι ising φ := by
  classical
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  obtain ⟨hs, hst, -⟩ := sx_mul
  obtain ⟨e, he⟩ := hι.exists_siteAut fun _ =>
    ⟨sx, Unitary.mem_iff.2 ⟨by rw [hst, hs], by rw [hst, hs]⟩⟩
  have hsymm : ∀ (X : Finset (Fin 2 → ℤ)) (a : VolumeOp (fun _ => 2) X),
      e.symm (ι X a) = ι X (productOp (fun _ : X => sx) * a * productOp (fun _ : X => sx)) :=
    fun X a => EquivLike.injective e (by
      rw [StarAlgEquiv.apply_symm_apply, he, star_productOp]
      simp only [hst, ← mul_assoc, productOp_mul, hs, productOp_one, one_mul]
      simp only [mul_assoc, productOp_mul, hs, productOp_one, mul_one])
  refine ⟨ω, ω.comp e.symm.toAlgEquiv.toLinearMap, fun h => ?_, hω, (ising_vacuum hι hω).1,
    (ising_vacuum hι hω).1.map e (fun Z => isSelfAdjoint_diagonalOp Z _) (fun Z => ?_)
      fun X a => ⟨X, _, hsymm X a⟩⟩
  · have h1 := LinearMap.congr_fun h (atSite ι ![0, 0] sz)
    change ω (atSite ι ![0, 0] sz) = ω (e.symm (atSite ι ![0, 0] sz)) at h1
    rw [atSite, hsymm, productOp_mul, productOp_mul, sx_mul.2.2, hω.apply_local, hω.apply_local,
      opMatrix_site, opMatrix_site] at h1
    norm_num [sz] at h1
  · rw [he, star_productOp]
    simp only [hst]
    congr 1
    refine opMatrix_injective (Matrix.ext fun u v => ?_)
    simp only [opMatrix, map_mul]
    change (opMatrix (d := fun _ => 2) (productOp fun _ : Z => sx) * opMatrix (ising Z) *
      opMatrix (d := fun _ => 2) (productOp fun _ : Z => sx) :
      Matrix (∀ _ : Z, Fin 2) (∀ _ : Z, Fin 2) ℂ) u v = opMatrix (ising Z) u v
    rw [ising, opMatrix_diagonalOp, Matrix.mul_apply,
      Finset.sum_eq_single (fun i => 1 - u i) (fun w _ hw => ?_) (by simp)]
    · simp only [Matrix.mul_diagonal, opMatrix_productOp, prod_sx, if_true, one_mul]
      have hflip : (fun i : Z => 1 - (1 - u i)) = u := funext fun i => sub_sub_cancel 1 (u i)
      rw [hflip, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv
        simp [bondEnergy]
      · rw [if_neg (Ne.symm huv), if_neg huv, mul_zero]
    · rw [Matrix.mul_diagonal, opMatrix_productOp, prod_sx, if_neg hw, zero_mul, zero_mul]

end Quantum.Lattice.PlanarModel
