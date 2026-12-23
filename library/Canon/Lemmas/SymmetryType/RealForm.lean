/-
The standard Lorentzian real form of a faithful representation whose image contains `SO(n)`.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.LorentzianRealForm
import Canon.Lemmas.SymmetryType.Lorentz

/-!
# The standard Lorentzian real form

Let `ρ : H → O(n)` be a continuous injective homomorphism from a compact group whose image
contains `SO(n)`: up to isomorphism `H` is `SO(n)` or `O(n)`.  This file constructs a Lorentzian
real form of `ρ`.  The complex group is the complex orthogonal group `O(n, ℂ)`, the homomorphism
`ρ(ℂ)` is the identity, and the Lorentz group is the group `W O↑(1, n - 1) W⁻¹` of the Wick
rotations of the orthochronous Lorentz matrices.

## Main results

* `SymmetryType.mem_matrixLieAlgebra_complexOrthogonalGroup_iff`: the Lie algebra of `O(n, ℂ)` is
  the space of skew-symmetric complex matrices.
* `SymmetryType.isRealForm_wickLorentzSubgroup`: the Wick rotation of the orthochronous Lorentz
  group is a real form of `O(n, ℂ)`.
* `SymmetryType.isRealForm_of_real`: a closed group of real orthogonal matrices that contains
  `SO(n)` is a real form of `O(n, ℂ)`.
* `SymmetryType.isConjugation_conjEnd`: the endomorphism `g ↦ R ḡ R⁻¹` is a complex conjugation.
* `SymmetryType.wickConj_eq_of_mem`: the Wick rotations of the orthochronous Lorentz matrices are
  real points of the complex orthogonal group.
* `SymmetryType.LorentzianRealForm.standard`: the Lorentzian real form.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SymmetryType

variable {N n : ℕ}

/-- The matrix `W` is `diag(i, 1, …, 1)`. -/
theorem wickRotation_eq (n : ℕ) :
    wickRotation n = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1 :=
  rfl

/-- The matrix of the Lorentz form is `diag(1, -1, …, -1)`. -/
theorem lorentzForm_eq (n : ℕ) :
    lorentzForm n = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1 :=
  rfl

/-- A matrix is in the Lie algebra of a group of matrices when its one-parameter group lies in
the group. -/
theorem mem_matrixLieAlgebra_iff (S : Subgroup (GL (Fin N) ℂ)) (X : Matrix (Fin N) (Fin N) ℂ) :
    X ∈ matrixLieAlgebra S ↔
      ∀ t : ℝ, ∃ g ∈ S, (g : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (t • X) := by
  simp only [matrixLieAlgebra, Gauge.lieAlgebra, Set.mem_ofPred_eq, Submonoid.mem_map,
    Subgroup.mem_toSubmonoid, Units.coeHom_apply]

/-- A matrix is in the Lie algebra of a subgroup of a group of matrices when its one-parameter
group lies in the subgroup. -/
theorem mem_matrixLieAlgebra_map_subtype_iff {G : Subgroup (GL (Fin N) ℂ)} (S : Subgroup G)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    X ∈ matrixLieAlgebra (S.map G.subtype) ↔
      ∀ t : ℝ, ∃ g ∈ S, ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        NormedSpace.exp (t • X) := by
  rw [mem_matrixLieAlgebra_iff]
  refine forall_congr' fun t => ?_
  constructor
  · rintro ⟨g, hg, hgt⟩
    obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨g', hg', hgt⟩
  · rintro ⟨g, hg, hgt⟩
    exact ⟨g, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩, hgt⟩

/-- The Lie algebra of a subgroup is contained in the Lie algebra of the group. -/
theorem matrixLieAlgebra_map_subtype_subset {G : Subgroup (GL (Fin N) ℂ)} (S : Subgroup G) :
    matrixLieAlgebra (S.map G.subtype) ⊆ matrixLieAlgebra G := by
  intro X hX
  rw [mem_matrixLieAlgebra_map_subtype_iff] at hX
  rw [mem_matrixLieAlgebra_iff]
  intro t
  obtain ⟨g, -, hgt⟩ := hX t
  exact ⟨g, g.2, hgt⟩

/-- The Lie algebra of a group of matrices is stable under multiplication by `-1`. -/
theorem neg_mem_matrixLieAlgebra {S : Subgroup (GL (Fin N) ℂ)} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ matrixLieAlgebra S) : -X ∈ matrixLieAlgebra S := by
  rw [mem_matrixLieAlgebra_iff] at hX ⊢
  intro t
  obtain ⟨g, hg, hgt⟩ := hX (-t)
  exact ⟨g, hg, by rw [hgt, smul_neg, neg_smul]⟩

/-- If a group of matrices has a real form, then its Lie algebra is stable under multiplication
by `i`. -/
theorem IsRealForm.smul_I_mem {G : Subgroup (GL (Fin N) ℂ)} {S : Subgroup G} (hS : IsRealForm S)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ matrixLieAlgebra G) :
    Complex.I • X ∈ matrixLieAlgebra G := by
  obtain ⟨X₁, hX₁, X₂, hX₂, rfl⟩ := (hS.2.2 X).mp hX
  refine (hS.2.2 _).mpr ⟨-X₂, neg_mem_matrixLieAlgebra hX₂, X₁, hX₁, ?_⟩
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]

/-- An invertible matrix is in the complex orthogonal group when `g gᵀ = 1`. -/
theorem mem_complexOrthogonalGroup_iff (g : GL (Fin n) ℂ) :
    g ∈ complexOrthogonalGroup n ↔
      (g : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1 :=
  Iff.rfl

/-- The complex orthogonal group is closed in `GL(n, ℂ)`. -/
theorem isClosed_complexOrthogonalGroup (n : ℕ) :
    IsClosed (complexOrthogonalGroup n : Set (GL (Fin n) ℂ)) := by
  have h : (complexOrthogonalGroup n : Set (GL (Fin n) ℂ)) =
      {g : GL (Fin n) ℂ |
        (g : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1} := rfl
  rw [h]
  exact isClosed_eq (Units.continuous_val.matrix_mul Units.continuous_val.matrix_transpose)
    continuous_const

/-- The Lie algebra of the complex orthogonal group is the space of the skew-symmetric complex
matrices. -/
theorem mem_matrixLieAlgebra_complexOrthogonalGroup_iff (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ matrixLieAlgebra (complexOrthogonalGroup n) ↔ Xᵀ = -X := by
  rw [mem_matrixLieAlgebra_iff]
  constructor
  · intro h
    refine LorentzMatrix.transpose_eq_neg_of_exp fun t => ?_
    obtain ⟨g, hg, hgt⟩ := h t
    rw [← hgt]
    exact hg
  · intro h t
    refine ⟨(Matrix.isUnit_exp (t • X)).unit, ?_, IsUnit.unit_spec _⟩
    rw [mem_complexOrthogonalGroup_iff, IsUnit.unit_spec]
    exact LorentzMatrix.exp_smul_mul_transpose h t

/-- The complex orthogonal matrix with a given one-parameter value `exp (t X)`, for a
skew-symmetric matrix `X`. -/
theorem exists_mem_complexOrthogonalGroup_eq_exp {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᵀ = -X)
    (t : ℝ) : ∃ g : complexOrthogonalGroup n,
      ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = NormedSpace.exp (t • X) := by
  obtain ⟨g, hg, hgt⟩ := (mem_matrixLieAlgebra_iff _ _).mp
    ((mem_matrixLieAlgebra_complexOrthogonalGroup_iff X).mpr hX) t
  exact ⟨⟨g, hg⟩, hgt⟩

/-! ### Orthochronous Lorentz matrices and Wick rotation -/

/-- The identity matrix is an orthochronous Lorentz matrix. -/
theorem one_mem_orthochronousLorentz (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ orthochronousLorentz n := by
  refine ⟨by rw [transpose_one, Matrix.one_mul, Matrix.mul_one], fun i _ => ?_⟩
  rw [one_apply_eq]
  exact one_pos

/-- The product of two orthochronous Lorentz matrices is an orthochronous Lorentz matrix. -/
theorem mul_mem_orthochronousLorentz {Λ Λ' : Matrix (Fin n) (Fin n) ℝ}
    (h : Λ ∈ orthochronousLorentz n) (h' : Λ' ∈ orthochronousLorentz n) :
    Λ * Λ' ∈ orthochronousLorentz n :=
  ⟨LorentzMatrix.transpose_mul_form_mul_of_mul h.1 h'.1, fun i hi =>
    LorentzMatrix.mul_apply_zero_pos (lorentzForm_eq n) h.1 h'.1 hi
      (mul_pos (h.2 i hi) (h'.2 i hi))⟩

/-- The inverse `η Λᵀ η` of an orthochronous Lorentz matrix `Λ` is an orthochronous Lorentz
matrix. -/
theorem inv_mem_orthochronousLorentz {Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : Λ ∈ orthochronousLorentz n) :
    lorentzForm n * Λᵀ * lorentzForm n ∈ orthochronousLorentz n := by
  refine ⟨LorentzMatrix.transpose_mul_form_mul_of_inv
    (LorentzMatrix.form_mul_form (lorentzForm_eq n))
    (LorentzMatrix.form_transpose (lorentzForm_eq n)) h.1, fun i hi => ?_⟩
  have h1 : (lorentzForm n * Λᵀ * lorentzForm n) i i = Λ i i := by
    rw [lorentzForm_eq, mul_diagonal, diagonal_mul, transpose_apply, if_pos hi, one_mul, mul_one]
  rw [h1]
  exact h.2 i hi

/-- An orthochronous Lorentz matrix `Λ` has the right inverse `η Λᵀ η`. -/
theorem mul_inv_of_mem_orthochronousLorentz {Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : Λ ∈ orthochronousLorentz n) : Λ * (lorentzForm n * Λᵀ * lorentzForm n) = 1 :=
  LorentzMatrix.mul_form_transpose_form (LorentzMatrix.form_mul_form (lorentzForm_eq n)) h.1

/-- The orthochronous Lorentz matrices form a closed set of matrices. -/
theorem isClosed_orthochronousLorentz (n : ℕ) : IsClosed (orthochronousLorentz n) :=
  LorentzMatrix.isClosed_orthochronous (lorentzForm_eq n)

/-- The Wick rotation of the identity matrix is the identity matrix. -/
theorem wickRotate_one (n : ℕ) : wickRotate n 1 = 1 := by
  rw [wickRotate, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
    LorentzMatrix.wick_mul_inv (wickRotation_eq n)]

/-- The Wick rotation is multiplicative. -/
theorem wickRotate_mul (Λ Λ' : Matrix (Fin n) (Fin n) ℝ) :
    wickRotate n (Λ * Λ') = wickRotate n Λ * wickRotate n Λ' := by
  rw [wickRotate, wickRotate, wickRotate, Matrix.map_mul,
    LorentzMatrix.wick_conj_mul (wickRotation_eq n)]

/-- The Wick rotation is injective. -/
theorem wickRotate_injective (n : ℕ) : Function.Injective (wickRotate n) := by
  intro Λ Λ' h
  exact Matrix.map_injective (algebraMap ℝ ℂ).injective
    (LorentzMatrix.wick_conj_injective (wickRotation_eq n) h)

/-- The Wick rotation of an orthochronous Lorentz matrix is a complex orthogonal matrix. -/
theorem wickRotate_mul_transpose {Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : Λ ∈ orthochronousLorentz n) : wickRotate n Λ * (wickRotate n Λ)ᵀ = 1 :=
  LorentzMatrix.wick_conj_map_mul_transpose (wickRotation_eq n) (lorentzForm_eq n)
    (LorentzMatrix.mul_form_mul_transpose (LorentzMatrix.form_mul_form (lorentzForm_eq n)) h.1)

/-- The Wick rotation undoes the conjugation `W⁻¹ · W`. -/
theorem wickRotation_mul_inv_mul_mul (X : Matrix (Fin n) (Fin n) ℂ) :
    wickRotation n * ((wickRotation n)⁻¹ * X * wickRotation n) * (wickRotation n)⁻¹ = X := by
  calc wickRotation n * ((wickRotation n)⁻¹ * X * wickRotation n) * (wickRotation n)⁻¹
      = (wickRotation n * (wickRotation n)⁻¹) * X * (wickRotation n * (wickRotation n)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = X := by
        rw [LorentzMatrix.wick_mul_inv (wickRotation_eq n), Matrix.one_mul, Matrix.mul_one]

/-- The conjugation `W⁻¹ · W` undoes the Wick rotation. -/
theorem wickRotation_inv_mul_mul_mul (X : Matrix (Fin n) (Fin n) ℂ) :
    (wickRotation n)⁻¹ * (wickRotation n * X * (wickRotation n)⁻¹) * wickRotation n = X := by
  calc (wickRotation n)⁻¹ * (wickRotation n * X * (wickRotation n)⁻¹) * wickRotation n
      = ((wickRotation n)⁻¹ * wickRotation n) * X * ((wickRotation n)⁻¹ * wickRotation n) := by
        simp only [Matrix.mul_assoc]
    _ = X := by
        rw [LorentzMatrix.wick_inv_mul (wickRotation_eq n), Matrix.one_mul, Matrix.mul_one]

/-! ### The compact real form -/

/-- The Lie algebra of a group of real orthogonal matrices that contains `SO(n)`, as a subgroup
of the complex orthogonal group: the skew-symmetric matrices with real entries. -/
theorem mem_matrixLieAlgebra_of_real {S : Subgroup (complexOrthogonalGroup n)}
    (hreal : ∀ g ∈ S, ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) =
      ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ g ∈ S,
      ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = A.map (algebraMap ℝ ℂ))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ matrixLieAlgebra (S.map (complexOrthogonalGroup n).subtype) ↔
      Xᵀ = -X ∧ X.map (starRingEnd ℂ) = X := by
  constructor
  · intro hX
    refine ⟨(mem_matrixLieAlgebra_complexOrthogonalGroup_iff X).mp
      (matrixLieAlgebra_map_subtype_subset S hX), ?_⟩
    rw [mem_matrixLieAlgebra_map_subtype_iff] at hX
    refine LorentzMatrix.map_conj_eq_of_exp fun t => ?_
    obtain ⟨g, hg, hgt⟩ := hX t
    rw [← hgt]
    exact hreal g hg
  · rintro ⟨hX, hXr⟩
    rw [mem_matrixLieAlgebra_map_subtype_iff]
    intro t
    obtain ⟨A, hA, hAt⟩ := LorentzMatrix.exists_mem_specialOrthogonalGroup_of_exp hX hXr t
    obtain ⟨g, hg, hgA⟩ := hSO A hA
    exact ⟨g, hg, hgA.trans hAt⟩

/-- The skew-symmetric complex matrices are stable under complex linear combinations. -/
theorem transpose_smul_add_smul_eq_neg (a b : ℂ) {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : Xᵀ = -X)
    (hY : Yᵀ = -Y) : (a • X + b • Y)ᵀ = -(a • X + b • Y) := by
  rw [transpose_add, transpose_smul, transpose_smul, hX, hY, smul_neg, smul_neg, neg_add]

/-- The skew-symmetric complex matrices are stable under the conjugation of the entries. -/
theorem transpose_map_conj_eq_neg {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᵀ = -X) :
    (X.map (starRingEnd ℂ))ᵀ = -X.map (starRingEnd ℂ) := by
  rw [← transpose_map, hX]
  ext i j
  simp

/-- A closed group of real orthogonal matrices that contains `SO(n)` is a real form of the
complex orthogonal group. -/
theorem isRealForm_of_real {S : Subgroup (complexOrthogonalGroup n)}
    (hclosed : IsClosed (S : Set (complexOrthogonalGroup n)))
    (hreal : ∀ g ∈ S, ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) =
      ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ g ∈ S,
      ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = A.map (algebraMap ℝ ℂ)) :
    IsRealForm S := by
  refine ⟨hclosed, ?_, ?_⟩
  · intro X hX hIX
    rw [mem_matrixLieAlgebra_of_real hreal hSO] at hX hIX
    exact LorentzMatrix.eq_zero_of_map_conj hX.2 hIX.2
  · intro X
    rw [mem_matrixLieAlgebra_complexOrthogonalGroup_iff]
    constructor
    · intro hX
      obtain ⟨X₁, hX₁, X₂, hX₂, h1, h2, h3⟩ :=
        LorentzMatrix.exists_real_add_I_smul_real (P := {Y : Matrix (Fin n) (Fin n) ℂ | Yᵀ = -Y})
          (fun a b Y Y' hY hY' => transpose_smul_add_smul_eq_neg a b hY hY')
          (fun Y hY => transpose_map_conj_eq_neg hY) hX
      exact ⟨X₁, (mem_matrixLieAlgebra_of_real hreal hSO X₁).mpr ⟨hX₁, h1⟩, X₂,
        (mem_matrixLieAlgebra_of_real hreal hSO X₂).mpr ⟨hX₂, h2⟩, h3⟩
    · rintro ⟨X₁, hX₁, X₂, hX₂, rfl⟩
      rw [mem_matrixLieAlgebra_of_real hreal hSO] at hX₁ hX₂
      have h := transpose_smul_add_smul_eq_neg 1 Complex.I hX₁.1 hX₂.1
      rwa [one_smul] at h

/-! ### The Lorentzian real form -/

/-- The Wick rotation of the orthochronous Lorentz group, as a subgroup of the complex orthogonal
group: the complex orthogonal matrices `W Λ W⁻¹` for the orthochronous Lorentz matrices `Λ`. -/
def wickLorentzSubgroup (n : ℕ) : Subgroup (complexOrthogonalGroup n) where
  carrier := {g | ∃ Λ ∈ orthochronousLorentz n,
    ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = wickRotate n Λ}
  mul_mem' := by
    rintro a b ⟨Λ, hΛ, ha⟩ ⟨Λ', hΛ', hb⟩
    refine ⟨Λ * Λ', mul_mem_orthochronousLorentz hΛ hΛ', ?_⟩
    rw [wickRotate_mul, ← ha, ← hb]
    rfl
  one_mem' := ⟨1, one_mem_orthochronousLorentz n, by rw [wickRotate_one]; rfl⟩
  inv_mem' := by
    rintro a ⟨Λ, hΛ, ha⟩
    refine ⟨lorentzForm n * Λᵀ * lorentzForm n, inv_mem_orthochronousLorentz hΛ, ?_⟩
    have h1 : wickRotate n Λ * wickRotate n (lorentzForm n * Λᵀ * lorentzForm n) = 1 := by
      rw [← wickRotate_mul, mul_inv_of_mem_orthochronousLorentz hΛ, wickRotate_one]
    rw [Subgroup.coe_inv, Matrix.coe_units_inv, ha]
    exact Matrix.inv_eq_right_inv h1

/-- Membership in the Wick rotation of the orthochronous Lorentz group. -/
theorem mem_wickLorentzSubgroup_iff (g : complexOrthogonalGroup n) :
    g ∈ wickLorentzSubgroup n ↔ ∃ Λ ∈ orthochronousLorentz n,
      ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = wickRotate n Λ :=
  Iff.rfl

/-- The Wick rotation of the orthochronous Lorentz group is closed in the complex orthogonal
group. -/
theorem isClosed_wickLorentzSubgroup (n : ℕ) :
    IsClosed (wickLorentzSubgroup n : Set (complexOrthogonalGroup n)) := by
  have hset : (wickLorentzSubgroup n : Set (complexOrthogonalGroup n)) =
      (fun g : complexOrthogonalGroup n => (wickRotation n)⁻¹ *
        ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * wickRotation n) ⁻¹'
      ({M : Matrix (Fin n) (Fin n) ℂ | M.map (starRingEnd ℂ) = M} ∩
        (fun M : Matrix (Fin n) (Fin n) ℂ => M.map Complex.re) ⁻¹' orthochronousLorentz n) := by
    ext g
    simp only [SetLike.mem_coe, mem_wickLorentzSubgroup_iff, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Λ, hΛ, hg⟩
      have h1 : (wickRotation n)⁻¹ * ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          wickRotation n = Λ.map (algebraMap ℝ ℂ) := by
        rw [hg, wickRotate, wickRotation_inv_mul_mul_mul]
      rw [h1]
      refine ⟨LorentzMatrix.map_conj_map_ofReal Λ, ?_⟩
      have h2 : (Λ.map (algebraMap ℝ ℂ)).map Complex.re = Λ := by
        ext i j
        simp
      rw [h2]
      exact hΛ
    · rintro ⟨h1, h2⟩
      refine ⟨_, h2, ?_⟩
      rw [wickRotate, LorentzMatrix.map_ofReal_map_re h1, wickRotation_mul_inv_mul_mul]
  rw [hset]
  refine IsClosed.preimage ?_ ?_
  · exact (continuous_const.matrix_mul
      (Units.continuous_val.comp continuous_subtype_val)).matrix_mul continuous_const
  · exact (isClosed_eq (continuous_id.matrix_map Complex.continuous_conj) continuous_id).inter
      ((isClosed_orthochronousLorentz n).preimage
        (continuous_id.matrix_map Complex.continuous_re))

/-- The Lie algebra of the Wick rotation of the orthochronous Lorentz group: the skew-symmetric
complex matrices `X` such that `W⁻¹ X W` has real entries. -/
theorem mem_matrixLieAlgebra_wickLorentzSubgroup_iff (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ matrixLieAlgebra ((wickLorentzSubgroup n).map (complexOrthogonalGroup n).subtype) ↔
      Xᵀ = -X ∧ ((wickRotation n)⁻¹ * X * wickRotation n).map (starRingEnd ℂ) =
        (wickRotation n)⁻¹ * X * wickRotation n := by
  have hW := wickRotation_eq n
  constructor
  · intro hX
    refine ⟨(mem_matrixLieAlgebra_complexOrthogonalGroup_iff X).mp
      (matrixLieAlgebra_map_subtype_subset _ hX), ?_⟩
    rw [mem_matrixLieAlgebra_map_subtype_iff] at hX
    refine LorentzMatrix.map_conj_eq_of_exp fun t => ?_
    obtain ⟨g, ⟨Λ, -, hg⟩, hgt⟩ := hX t
    rw [LorentzMatrix.exp_smul_conj' (LorentzMatrix.isUnit_wick hW), ← hgt, hg, wickRotate,
      wickRotation_inv_mul_mul_mul]
    exact LorentzMatrix.map_conj_map_ofReal Λ
  · rintro ⟨hX, hXr⟩
    rw [mem_matrixLieAlgebra_map_subtype_iff]
    intro t
    have hX' : (wickRotation n * ((wickRotation n)⁻¹ * X * wickRotation n) *
        (wickRotation n)⁻¹)ᵀ = -(wickRotation n * ((wickRotation n)⁻¹ * X * wickRotation n) *
        (wickRotation n)⁻¹) := by
      rw [wickRotation_mul_inv_mul_mul]
      exact hX
    have hZ := (LorentzMatrix.wick_conj_transpose_eq_neg_iff hW (lorentzForm_eq n) _).mp hX'
    obtain ⟨Λ, hΛ, hΛt⟩ := LorentzMatrix.exists_orthochronous_of_exp (lorentzForm_eq n) hXr hZ t
    obtain ⟨g, hg⟩ := exists_mem_complexOrthogonalGroup_eq_exp hX t
    refine ⟨g, ⟨Λ, hΛ, ?_⟩, hg⟩
    rw [hg, wickRotate, hΛt, ← LorentzMatrix.exp_smul_conj (LorentzMatrix.isUnit_wick hW),
      wickRotation_mul_inv_mul_mul]

/-- The Wick rotation of the orthochronous Lorentz group is a real form of the complex orthogonal
group. -/
theorem isRealForm_wickLorentzSubgroup (n : ℕ) : IsRealForm (wickLorentzSubgroup n) := by
  have hW := wickRotation_eq n
  refine ⟨isClosed_wickLorentzSubgroup n, ?_, ?_⟩
  · intro X hX hIX
    rw [mem_matrixLieAlgebra_wickLorentzSubgroup_iff] at hX hIX
    have h1 : (wickRotation n)⁻¹ * (Complex.I • X) * wickRotation n =
        Complex.I • ((wickRotation n)⁻¹ * X * wickRotation n) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have h2 := hIX.2
    rw [h1] at h2
    have h3 := LorentzMatrix.eq_zero_of_map_conj hX.2 h2
    rw [← wickRotation_mul_inv_mul_mul X, h3, Matrix.mul_zero, Matrix.zero_mul]
  · intro X
    rw [mem_matrixLieAlgebra_complexOrthogonalGroup_iff]
    constructor
    · intro hX
      have hX' : (wickRotation n * ((wickRotation n)⁻¹ * X * wickRotation n) *
          (wickRotation n)⁻¹)ᵀ = -(wickRotation n * ((wickRotation n)⁻¹ * X * wickRotation n) *
          (wickRotation n)⁻¹) := by
        rw [wickRotation_mul_inv_mul_mul]
        exact hX
      have hZ := (LorentzMatrix.wick_conj_transpose_eq_neg_iff hW (lorentzForm_eq n) _).mp hX'
      obtain ⟨Z₁, hZ₁, Z₂, hZ₂, h1, h2, h3⟩ :=
        LorentzMatrix.exists_real_add_I_smul_real
          (P := {Y : Matrix (Fin n) (Fin n) ℂ | Yᵀ = -((lorentzForm n).map (algebraMap ℝ ℂ) * Y *
            (lorentzForm n).map (algebraMap ℝ ℂ))})
          (fun a b Y Y' hY hY' => by
            simp only [Set.mem_ofPred_eq] at hY hY' ⊢
            rw [transpose_add, transpose_smul, transpose_smul, hY, hY']
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg,
              neg_add])
          (fun Y hY => by
            simp only [Set.mem_ofPred_eq] at hY ⊢
            rw [← transpose_map, hY, Matrix.map_neg _ (map_neg _), Matrix.map_mul, Matrix.map_mul,
              LorentzMatrix.map_conj_map_ofReal]) hZ
      have key : ∀ Z : Matrix (Fin n) (Fin n) ℂ,
          Zᵀ = -((lorentzForm n).map (algebraMap ℝ ℂ) * Z * (lorentzForm n).map (algebraMap ℝ ℂ)) →
          Z.map (starRingEnd ℂ) = Z →
          wickRotation n * Z * (wickRotation n)⁻¹ ∈ matrixLieAlgebra
            ((wickLorentzSubgroup n).map (complexOrthogonalGroup n).subtype) := by
        intro Z hZ hZr
        rw [mem_matrixLieAlgebra_wickLorentzSubgroup_iff, wickRotation_inv_mul_mul_mul]
        exact ⟨(LorentzMatrix.wick_conj_transpose_eq_neg_iff hW (lorentzForm_eq n) Z).mpr hZ, hZr⟩
      refine ⟨_, key Z₁ hZ₁ h1, _, key Z₂ hZ₂ h2, ?_⟩
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add, ← h3,
        wickRotation_mul_inv_mul_mul]
    · rintro ⟨X₁, hX₁, X₂, hX₂, rfl⟩
      rw [mem_matrixLieAlgebra_wickLorentzSubgroup_iff] at hX₁ hX₂
      have h := transpose_smul_add_smul_eq_neg 1 Complex.I hX₁.1 hX₂.1
      rwa [one_smul] at h

/-! ### Complex conjugations -/

/-- The endomorphism `g ↦ R ḡ R⁻¹` of a group of invertible complex matrices that is stable under
it, where `ḡ` has the complex conjugates of the entries of `g`. -/
def conjEnd {G : Subgroup (GL (Fin N) ℂ)} (R : GL (Fin N) ℂ)
    (hG : ∀ g ∈ G, R * GeneralLinearGroup.map (starRingEnd ℂ) g * R⁻¹ ∈ G) : G →* G :=
  (((MulAut.conj R).toMonoidHom.comp (GeneralLinearGroup.map (starRingEnd ℂ))).comp
    G.subtype).codRestrict G fun g => hG g g.2

/-- The value of the endomorphism `g ↦ R ḡ R⁻¹`. -/
theorem coe_conjEnd {G : Subgroup (GL (Fin N) ℂ)} (R : GL (Fin N) ℂ)
    (hG : ∀ g ∈ G, R * GeneralLinearGroup.map (starRingEnd ℂ) g * R⁻¹ ∈ G) (g : G) :
    (conjEnd R hG g : GL (Fin N) ℂ) =
      R * GeneralLinearGroup.map (starRingEnd ℂ) (g : GL (Fin N) ℂ) * R⁻¹ :=
  rfl

/-- The complex conjugation of the entries of an invertible matrix is an involution. -/
theorem map_conj_map_conj (g : GL (Fin N) ℂ) :
    GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map (starRingEnd ℂ) g) = g := by
  ext i j
  simp

/-- The endomorphism `g ↦ R ḡ R⁻¹` is a complex conjugation if `R R̄` commutes with the matrices of
the group. -/
theorem isConjugation_conjEnd {G : Subgroup (GL (Fin N) ℂ)} (R : GL (Fin N) ℂ)
    (hG : ∀ g ∈ G, R * GeneralLinearGroup.map (starRingEnd ℂ) g * R⁻¹ ∈ G)
    (hR : ∀ g ∈ G, Commute (R * GeneralLinearGroup.map (starRingEnd ℂ) R) g) :
    IsConjugation (conjEnd R hG) := by
  refine ⟨fun g => Subtype.ext ?_, Set.univ, fun A =>
    (GeneralLinearGroup.map (starRingEnd ℂ) R : Matrix (Fin N) (Fin N) ℂ) * A *
      (GeneralLinearGroup.map (starRingEnd ℂ) R⁻¹ : Matrix (Fin N) (Fin N) ℂ), isOpen_univ,
    ((differentiable_id.const_mul _).mul_const _).differentiableOn, fun g => ⟨trivial, ?_⟩⟩
  · rw [coe_conjEnd, coe_conjEnd, map_mul, map_mul, map_conj_map_conj, map_inv]
    have h := hR g g.2
    calc R * (GeneralLinearGroup.map (starRingEnd ℂ) R * g *
          (GeneralLinearGroup.map (starRingEnd ℂ) R)⁻¹) * R⁻¹
        = R * GeneralLinearGroup.map (starRingEnd ℂ) R * g *
          (R * GeneralLinearGroup.map (starRingEnd ℂ) R)⁻¹ := by group
      _ = g := by rw [h.eq, mul_inv_cancel_right]
  · have h : GeneralLinearGroup.map (starRingEnd ℂ) (conjEnd R hG g : GL (Fin N) ℂ) =
        GeneralLinearGroup.map (starRingEnd ℂ) R * g *
          GeneralLinearGroup.map (starRingEnd ℂ) R⁻¹ := by
      rw [coe_conjEnd, map_mul, map_mul, map_conj_map_conj]
    exact (congrArg Units.val h).symm

/-- The Wick rotation exchanges the complex conjugation of the entries and the map `X ↦ η X̄ η`, for
the Lorentz form `η`. -/
theorem lorentzForm_mul_map_conj_mul (X : Matrix (Fin n) (Fin n) ℂ) :
    (lorentzForm n).map (algebraMap ℝ ℂ) * X.map (starRingEnd ℂ) *
        (lorentzForm n).map (algebraMap ℝ ℂ) =
      wickRotation n * ((wickRotation n)⁻¹ * X * wickRotation n).map (starRingEnd ℂ) *
        (wickRotation n)⁻¹ := by
  ext i j
  rw [LorentzMatrix.wick_inv (wickRotation_eq n), wickRotation_eq, lorentzForm_eq,
    diagonal_map (map_zero _)]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, map_mul]
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj] <;> ring_nf <;> simp

/-- The map `X ↦ η X̄ η` fixes the Wick rotation of a real matrix. -/
theorem lorentzForm_mul_map_conj_wickRotate_mul (Λ : Matrix (Fin n) (Fin n) ℝ) :
    (lorentzForm n).map (algebraMap ℝ ℂ) * (wickRotate n Λ).map (starRingEnd ℂ) *
      (lorentzForm n).map (algebraMap ℝ ℂ) = wickRotate n Λ := by
  rw [lorentzForm_mul_map_conj_mul, wickRotate, wickRotation_inv_mul_mul_mul,
    LorentzMatrix.map_conj_map_ofReal]

variable (n) in
/-- The Lorentz form as an invertible complex matrix. -/
def lorentzFormUnit : GL (Fin n) ℂ :=
  have h := LorentzMatrix.form_map_mul_form_map (lorentzForm_eq n)
  ⟨(lorentzForm n).map (algebraMap ℝ ℂ), (lorentzForm n).map (algebraMap ℝ ℂ), h, h⟩

variable (n) in
/-- The product of the Lorentz form and its complex conjugate is the identity. -/
theorem lorentzFormUnit_mul_map_conj :
    lorentzFormUnit n * GeneralLinearGroup.map (starRingEnd ℂ) (lorentzFormUnit n) = 1 := by
  refine Units.ext ?_
  change (lorentzForm n).map (algebraMap ℝ ℂ) *
    ((lorentzForm n).map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = 1
  rw [LorentzMatrix.map_conj_map_ofReal, LorentzMatrix.form_map_mul_form_map (lorentzForm_eq n)]

/-- The map `g ↦ η ḡ η` fixes the Wick rotation of a real matrix. -/
theorem lorentzFormUnit_mul_map_conj_mul_eq {g : GL (Fin n) ℂ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : (g : Matrix (Fin n) (Fin n) ℂ) = wickRotate n Λ) :
    lorentzFormUnit n * GeneralLinearGroup.map (starRingEnd ℂ) g * (lorentzFormUnit n)⁻¹ = g := by
  refine Units.ext ?_
  change (lorentzForm n).map (algebraMap ℝ ℂ) * (g : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
    (lorentzForm n).map (algebraMap ℝ ℂ) = _
  rw [h, lorentzForm_mul_map_conj_wickRotate_mul]

/-- The complex orthogonal group is stable under `g ↦ η ḡ η`. -/
theorem lorentzFormUnit_mul_map_conj_mul_mem {g : GL (Fin n) ℂ}
    (hg : g ∈ complexOrthogonalGroup n) :
    lorentzFormUnit n * GeneralLinearGroup.map (starRingEnd ℂ) g * (lorentzFormUnit n)⁻¹ ∈
      complexOrthogonalGroup n := by
  have hη : lorentzFormUnit n ∈ complexOrthogonalGroup n := by
    have h : ((lorentzForm n).map (algebraMap ℝ ℂ))ᵀ = (lorentzForm n).map (algebraMap ℝ ℂ) := by
      rw [← transpose_map, LorentzMatrix.form_transpose (lorentzForm_eq n)]
    rw [mem_complexOrthogonalGroup_iff]
    change (lorentzForm n).map (algebraMap ℝ ℂ) * ((lorentzForm n).map (algebraMap ℝ ℂ))ᵀ = 1
    rw [h, LorentzMatrix.form_map_mul_form_map (lorentzForm_eq n)]
  refine mul_mem (mul_mem hη ?_) (inv_mem hη)
  rw [mem_complexOrthogonalGroup_iff] at hg ⊢
  change (g : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
    ((g : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ))ᵀ = 1
  rw [← transpose_map, ← Matrix.map_mul, hg, Matrix.map_one _ (map_zero _) (map_one _)]

variable (n) in
/-- The complex conjugation `g ↦ η ḡ η` of the complex orthogonal group, for the Lorentz
form `η`. -/
def wickConj : complexOrthogonalGroup n →* complexOrthogonalGroup n :=
  conjEnd (lorentzFormUnit n) fun _ hg => lorentzFormUnit_mul_map_conj_mul_mem hg

variable (n) in
/-- The map `g ↦ η ḡ η` is a complex conjugation of the complex orthogonal group. -/
theorem isConjugation_wickConj : IsConjugation (wickConj n) :=
  isConjugation_conjEnd _ _ fun g _ => lorentzFormUnit_mul_map_conj n ▸ Commute.one_left g

/-- The Wick rotations of the orthochronous Lorentz matrices are real points of the complex
orthogonal group: they are fixed by the complex conjugation `g ↦ η ḡ η`. -/
theorem wickConj_eq_of_mem {g : complexOrthogonalGroup n} (hg : g ∈ wickLorentzSubgroup n) :
    wickConj n g = g :=
  let ⟨_, _, h⟩ := hg
  Subtype.ext (lorentzFormUnit_mul_map_conj_mul_eq h)

/-! ### The standard Lorentzian real form -/

/-- The inverse of a complex orthogonal matrix is its transpose. -/
theorem coe_inv_of_mem_complexOrthogonalGroup {g : GL (Fin n) ℂ}
    (hg : g ∈ complexOrthogonalGroup n) :
    ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (g : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
  rw [Matrix.coe_units_inv]
  exact Matrix.inv_eq_right_inv hg

/-- The complexification of a homomorphism to the real orthogonal group: the homomorphism to the
complex orthogonal group that sends `h` to the matrix `ρ h`, read as a complex matrix. -/
def complexify {H : Type*} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ) :
    H →* complexOrthogonalGroup n :=
  ((Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)).comp
    ((Unitary.toUnits (R := Matrix (Fin n) (Fin n) ℝ)).comp ρ)).codRestrict
      (complexOrthogonalGroup n) fun h => by
    have h1 : (ρ h : Matrix (Fin n) (Fin n) ℝ) * (ρ h : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (A := (ρ h : Matrix (Fin n) (Fin n) ℝ))).mp (ρ h).2
    change (ρ h : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ) *
      ((ρ h : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ))ᵀ = 1
    rw [← transpose_map, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The matrix of the complexification of `ρ` at `h` is the matrix `ρ h`, read as a complex
matrix. -/
theorem coe_complexify {H : Type*} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ) (h : H) :
    ((complexify ρ h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (ρ h : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ) :=
  rfl

/-- The complexification of an injective homomorphism is injective. -/
theorem complexify_injective {H : Type*} [Group H] {ρ : H →* orthogonalGroup (Fin n) ℝ}
    (hinj : Function.Injective ρ) : Function.Injective (complexify ρ) := by
  intro h h' hh
  have h1 := congrArg (fun g : complexOrthogonalGroup n =>
    ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) hh
  simp only [coe_complexify] at h1
  exact hinj (Subtype.ext (Matrix.map_injective (algebraMap ℝ ℂ).injective h1))

/-- The complexification of a continuous homomorphism is continuous. -/
theorem continuous_complexify {H : Type*} [Group H] [TopologicalSpace H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} (hρ : Continuous ρ) : Continuous (complexify ρ) := by
  have h1 : Continuous fun h : H => (ρ h : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ) :=
    (continuous_subtype_val.comp hρ).matrix_map Complex.continuous_ofReal
  refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨h1, ?_⟩) _
  have h2 : (fun h : H => ((((complexify ρ h : complexOrthogonalGroup n) : GL (Fin n) ℂ)⁻¹ :
      GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) =
      fun h : H => ((ρ h : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ))ᵀ := by
    funext h
    rw [coe_inv_of_mem_complexOrthogonalGroup (complexify ρ h).2, coe_complexify]
  exact h2 ▸ h1.matrix_transpose

/-- The standard Lorentzian real form of a continuous injective homomorphism `ρ : H → O(n)`
from a compact group whose image contains `SO(n)`.  The complex group is the complex orthogonal
group, the homomorphism `ρ(ℂ)` is the identity, and the Lorentz group is the Wick rotation
`W O↑(1, n - 1) W⁻¹` of the orthochronous Lorentz group. -/
def LorentzianRealForm.standard {H : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) (hinj : Function.Injective ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix (Fin n) (Fin n) ℝ) = A) :
    LorentzianRealForm ρ where
  N := n
  complexGroup := ⟨complexOrthogonalGroup n, isClosed_complexOrthogonalGroup n⟩
  smul_I_mem_matrixLieAlgebra := fun X hX => by
    change X ∈ matrixLieAlgebra (complexOrthogonalGroup n) at hX
    change Complex.I • X ∈ matrixLieAlgebra (complexOrthogonalGroup n)
    rw [mem_matrixLieAlgebra_complexOrthogonalGroup_iff] at hX ⊢
    rw [transpose_smul, hX, smul_neg]
  incl := complexify ρ
  isEmbedding_incl :=
    ((continuous_complexify hρ).isClosedEmbedding (complexify_injective hinj)).isEmbedding
  isRealForm_range_incl := by
    refine isRealForm_of_real ?_ ?_ ?_
    · rw [MonoidHom.coe_range]
      exact ((continuous_complexify hρ).isClosedEmbedding
        (complexify_injective hinj)).isClosed_range
    · rintro g ⟨h, rfl⟩
      rw [coe_complexify]
      exact LorentzMatrix.map_conj_map_ofReal _
    · intro A hA
      obtain ⟨h, hh⟩ := hSO A hA
      exact ⟨complexify ρ h, ⟨h, rfl⟩, by rw [coe_complexify, hh]⟩
  ρC := MonoidHom.id _
  isHolomorphic_ρC := ⟨Set.univ, id, isOpen_univ, differentiableOn_id, fun _ =>
    ⟨Set.mem_univ _, rfl⟩⟩
  ρC_incl := fun _ => rfl
  lorentzGroup := wickLorentzSubgroup n
  isRealForm_lorentzGroup := isRealForm_wickLorentzSubgroup n
  exists_isConjugation := ⟨wickConj n, isConjugation_wickConj n, fun _ => wickConj_eq_of_mem⟩
  exists_ρC_eq_wickRotate := fun _ hg => hg
  exists_mem_lorentzGroup := fun Λ hΛ => by
    have hΛ' := connectedComponentIn_subset _ _ hΛ
    have h1 := wickRotate_mul_transpose hΛ'
    exact ⟨⟨⟨wickRotate n Λ, (wickRotate n Λ)ᵀ, h1, mul_eq_one_comm.mp h1⟩, h1⟩,
      ⟨Λ, hΛ', rfl⟩, rfl⟩
  ρC_eq_one_iff := fun g => by
    constructor
    · rintro ⟨-, hg⟩
      exact ⟨1, map_one ρ, (map_one (complexify ρ)).trans hg.symm⟩
    · rintro ⟨k, hk, rfl⟩
      have hk1 : k = 1 := hinj (hk.trans (map_one ρ).symm)
      rw [hk1, map_one]
      exact ⟨one_mem _, rfl⟩
  isCompact_ker := by
    have hset : {g : complexOrthogonalGroup n | g ∈ wickLorentzSubgroup n ∧
        MonoidHom.id (complexOrthogonalGroup n) g = 1} = {1} := by
      ext g
      simp only [Set.mem_ofPred_eq, MonoidHom.id_apply, Set.mem_singleton_iff]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ one_mem _, h⟩⟩
    exact hset ▸ isCompact_singleton

/-- A group with an injective continuous homomorphism to `O(n)` has a faithful continuous complex
representation of finite dimension: the complexification of that homomorphism. -/
theorem exists_injective_continuous_of_injective {H : Type*} [Group H] [TopologicalSpace H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) (hinj : Function.Injective ρ) :
    ∃ (N : ℕ) (f : H →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f :=
  ⟨n, (complexOrthogonalGroup n).subtype.comp (complexify ρ),
    continuous_subtype_val.comp (continuous_complexify hρ),
    Subtype.val_injective.comp (complexify_injective hinj)⟩

/-- A continuous injective homomorphism `ρ : H → O(n)` from a compact group whose image contains
`SO(n)` has a Lorentzian real form. -/
theorem nonempty_lorentzianRealForm {H : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) (hinj : Function.Injective ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix (Fin n) (Fin n) ℝ) = A) :
    Nonempty (LorentzianRealForm ρ) :=
  ⟨LorentzianRealForm.standard ρ hρ hinj hSO⟩

end SymmetryType
