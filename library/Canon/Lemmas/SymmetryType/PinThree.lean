/-
The group `Pin⁺ₙ` inside the group `Spinₙ₊₃`.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.ExtendedSymmetry
import Canon.Lemmas.CliffordAlgebra.Supercentre
import Canon.Lemmas.SymmetryType.SpinLift
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The group `Pin⁺ₙ` inside the group `Spinₙ₊₃`

For the three further coordinate vectors `a₁, a₂, a₃` of `ℝⁿ⁺³`, the product `a₁ a₂ a₃` has square
`-1` and anticommutes with the vectors of `ℝⁿ`. So `v ↦ v a₁ a₂ a₃` extends to the Clifford algebra
and gives a homomorphism `Pin⁺ₙ → Spinₙ₊₃` over `A ↦ diag(A, det A · I₃)`.
-/

open Matrix

noncomputable section

namespace CliffordAlgebra

variable {n : ℕ}

/-- An element of `Pin⁺ₙ` is a product of elements `-1` and unit vectors. -/
theorem pinPlus_induction {p : pinPlus n → Prop} (neg : p (pinPlusNegOne n))
    (vec : ∀ v hv, p (pinVector v hv)) (one : p 1) (mul : ∀ u w, p u → p w → p (u * w))
    (u : pinPlus n) : p u := by
  have hsq : ∀ x : (CliffordAlgebra (sumSquaresForm n))ˣ, (x = -1 ∨ ∃ v : Fin n → ℝ,
      (x : CliffordAlgebra (sumSquaresForm n)) = ι _ v ∧
        (sumSquaresForm n v = 1 ∨ sumSquaresForm n v = -1)) → ∀ hx : x ∈ pinPlus n,
      p ⟨x, hx⟩ ∧ x⁻¹ = x := by
    rintro x (rfl | ⟨v, hxv, hv⟩) hx
    · exact ⟨neg, by rw [inv_neg, inv_one]⟩
    · have hvv : v ⬝ᵥ v = 1 := by
        have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
        rw [sumSquaresForm_apply] at hv
        exact hv.resolve_right fun h => by linarith
      obtain rfl : x = pinVector v hvv := Units.ext hxv
      exact ⟨vec v hvv, rfl⟩
  obtain ⟨x, hx⟩ := u
  induction hx using Subgroup.closure_induction'' with
  | mem x hx => exact (hsq x hx _).1
  | inv_mem x hx =>
    have h := (hsq x hx (Subgroup.subset_closure hx))
    simp only [h.2]
    exact h.1
  | one => exact one
  | mul x y hx hy ihx ihy => exact mul ⟨x, hx⟩ ⟨y, hy⟩ ihx ihy

/-- The reverse of an element of `Pin⁺ₙ` is its inverse. -/
theorem reverse_mul_pinValue (u : pinPlus n) : reverse (pinValue u) * pinValue u = 1 := by
  induction u using pinPlus_induction with
  | neg =>
    show reverse (-1 : CliffordAlgebra (sumSquaresForm n)) * -1 = 1
    rw [map_neg, reverse.map_one, neg_mul_neg, one_mul]
  | vec v hv =>
    show reverse (ι (sumSquaresForm n) v) * ι (sumSquaresForm n) v = 1
    rw [reverse_ι, ι_sq_scalar, sumSquaresForm_apply, hv, map_one]
  | one =>
    show reverse (1 : CliffordAlgebra (sumSquaresForm n)) * 1 = 1
    rw [reverse.map_one, one_mul]
  | mul u w hu hw =>
    show reverse (pinValue u * pinValue w) * (pinValue u * pinValue w) = 1
    rw [reverse.map_mul, mul_assoc, ← mul_assoc _ (pinValue u), hu, one_mul, hw]

/-- The kernel of the covering `Pin⁺ₙ → O(n)` is `{1, -1}`. -/
theorem eq_one_or_eq_neg_one_of_pinPlusCover_eq_one {u : pinPlus n} (hu : pinPlusCover n u = 1) :
    u = 1 ∨ u = pinPlusNegOne n := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hcomm : ∀ w : Fin n → ℝ, involute (pinValue u) * ι (sumSquaresForm n) w =
      ι (sumSquaresForm n) w * pinValue u := fun w => by
    have h := involute_mul_ι_mul_inv u w
    rw [hu, OneMemClass.coe_one, one_mulVec] at h
    have hi : pinValue u⁻¹ * pinValue u = 1 := Units.inv_mul _
    nth_rewrite 2 [← h]
    rw [mul_assoc, hi, mul_one]
  obtain ⟨r, hr⟩ := mem_range_algebraMap_of_contractLeft_eq_zero (sumSquaresForm n) (pinValue u)
    fun j => by
      have h := ι_mul_sub_involute_mul_ι (Q := sumSquaresForm n) (Pi.single j 1) (pinValue u)
      have hd : QuadraticMap.polarBilin (sumSquaresForm n) (Pi.single j 1) =
          (2 : ℝ) • (LinearMap.proj j : Module.Dual ℝ (Fin n → ℝ)) := LinearMap.ext fun w => by
        rw [QuadraticMap.polarBilin_apply_apply, polar_sumSquaresForm, single_dotProduct, one_mul]
        rfl
      rw [hcomm, sub_self, hd, map_smul, LinearMap.smul_apply] at h
      exact (smul_eq_zero.1 h.symm).resolve_left two_ne_zero
  have h1 := reverse_mul_pinValue u
  rw [← hr, reverse.commutes, ← map_mul, ← map_one (algebraMap ℝ _)] at h1
  refine (mul_self_eq_one_iff.1 ((algebraMap ℝ _).injective h1)).imp (fun h => ?_) fun h => ?_
  · exact pinPlus_ext (by rw [← hr, h, map_one]; rfl)
  · exact pinPlus_ext (by rw [← hr, h, map_neg, map_one]; rfl)

/-- The covering `Pin⁺ₙ → O(n)` is surjective, by the Cartan–Dieudonné theorem. -/
theorem exists_pinPlusCover_eq (A : orthogonalGroup (Fin n) ℝ) : ∃ u, pinPlusCover n u = A := by
  have key : ∀ l : List (EuclideanSpace ℝ (Fin n)), ∃ u : pinPlus n, ∀ w,
      (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod (WithLp.toLp 2 w) =
        WithLp.toLp 2 ((pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := by
    intro l
    induction l with
    | nil => exact ⟨1, fun w => by simp⟩
    | cons a l ih =>
      obtain ⟨u, hu⟩ := ih
      rcases eq_or_ne a 0 with rfl | ha
      · refine ⟨u, fun w => ?_⟩
        rw [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply, hu,
          Submodule.reflection_mem_subspace_eq_self (by simp)]
      · have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
        have hin : ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := fun x y => by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        have hb : (‖a‖⁻¹ • a.ofLp) ⬝ᵥ (‖a‖⁻¹ • a.ofLp) = 1 := by
          rw [smul_dotProduct, dotProduct_smul, ← hin, real_inner_self_eq_norm_sq]
          simp only [smul_eq_mul]
          field_simp
        refine ⟨pinVector _ hb * u, fun w => ?_⟩
        rw [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply, hu,
          map_mul, Submonoid.coe_mul, coe_pinPlusCover_pinVector, ← mulVec_mulVec,
          reflectionIn_mulVec, Submodule.reflection_orthogonal_apply,
          Submodule.reflection_singleton_apply, hin]
        refine WithLp.ofLp_injective 2 ?_
        simp only [WithLp.ofLp_neg, WithLp.ofLp_sub, WithLp.ofLp_smul, smul_dotProduct,
          RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
        match_scalars <;> field_simp
  have hA : toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A ∈ unitary _ := by
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, (Unitary.mem_iff.1 A.2).1,
      (Unitary.mem_iff.1 A.2).2, map_one]
    exact ⟨rfl, rfl⟩
  obtain ⟨l, -, hl⟩ := (Unitary.linearIsometryEquiv ⟨_, hA⟩).reflections_generate_dim
  obtain ⟨u, hu⟩ := key l
  refine ⟨u, Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun w => ?_))⟩
  have h := hu w
  rw [← hl] at h
  exact (WithLp.toLp_injective 2 h).symm

/-- The inclusion of `ℝⁿ` in `ℝⁿ⁺³` by the first `n` coordinates. -/
def firstCoords (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 3) → ℝ) :=
  LinearMap.pi (Fin.addCases LinearMap.proj fun _ => 0)

theorem firstCoords_castAdd (v : Fin n → ℝ) (i : Fin n) :
    firstCoords n v (Fin.castAdd 3 i) = v i := by
  simp [firstCoords]

theorem firstCoords_natAdd (v : Fin n → ℝ) (t : Fin 3) : firstCoords n v (Fin.natAdd n t) = 0 := by
  simp [firstCoords]

/-- The last three coordinate vectors of `ℝⁿ⁺³`. -/
def lastCoord (n : ℕ) (t : Fin 3) : Fin (n + 3) → ℝ := Pi.single (Fin.natAdd n t) 1

theorem firstCoords_dotProduct (v w : Fin n → ℝ) : firstCoords n v ⬝ᵥ firstCoords n w = v ⬝ᵥ w := by
  simp [dotProduct, Fin.sum_univ_add, firstCoords_castAdd, firstCoords_natAdd]

theorem firstCoords_dotProduct_lastCoord (v : Fin n → ℝ) (t : Fin 3) :
    firstCoords n v ⬝ᵥ lastCoord n t = 0 := by
  simp [lastCoord, firstCoords_natAdd]

theorem lastCoord_dotProduct (s t : Fin 3) :
    lastCoord n s ⬝ᵥ lastCoord n t = if s = t then 1 else 0 := by
  simp [lastCoord, Pi.single_apply, eq_comm]

/-- Orthogonal vectors anticommute. -/
theorem ι_mul_ι_of_dotProduct_eq_zero {N : ℕ} {v w : Fin N → ℝ} (h : v ⬝ᵥ w = 0) :
    ι (sumSquaresForm N) v * ι (sumSquaresForm N) w =
      -(ι (sumSquaresForm N) w * ι (sumSquaresForm N) v) := by
  have h1 := ι_mul_ι_add_swap (Q := sumSquaresForm N) v w
  rw [polar_sumSquaresForm, h, mul_zero, map_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The product `a₁ a₂ a₃` of the last three coordinate vectors. -/
def lastProduct (n : ℕ) : CliffordAlgebra (sumSquaresForm (n + 3)) :=
  ι _ (lastCoord n 0) * ι _ (lastCoord n 1) * ι _ (lastCoord n 2)

theorem lastProduct_mul_self : lastProduct n * lastProduct n = -1 := by
  have hsq : ∀ t, ι (sumSquaresForm (n + 3)) (lastCoord n t) * ι _ (lastCoord n t) = 1 := by
    intro t
    rw [ι_sq_scalar, sumSquaresForm_apply, lastCoord_dotProduct, if_pos rfl, map_one]
  have hac : ∀ s t, s ≠ t → ι (sumSquaresForm (n + 3)) (lastCoord n s) * ι _ (lastCoord n t) =
      -(ι _ (lastCoord n t) * ι _ (lastCoord n s)) := fun s t h =>
    ι_mul_ι_of_dotProduct_eq_zero (by rw [lastCoord_dotProduct, if_neg h])
  have h0 := hsq 0
  have h1 := hsq 1
  have h2 := hsq 2
  have h20 := hac 2 0 (by decide)
  have h10 := hac 1 0 (by decide)
  have h21 := hac 2 1 (by decide)
  rw [lastProduct]
  generalize ι (sumSquaresForm (n + 3)) (lastCoord n 0) = a at *
  generalize ι (sumSquaresForm (n + 3)) (lastCoord n 1) = b at *
  generalize ι (sumSquaresForm (n + 3)) (lastCoord n 2) = c at *
  calc a * b * c * (a * b * c) = a * b * (c * a) * b * c := by simp only [mul_assoc]
    _ = -(a * (b * a) * (c * b) * c) := by rw [h20]; simp only [mul_assoc, neg_mul, mul_neg]
    _ = -(a * a * (b * b) * (c * c)) := by
      rw [h10, h21]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg]
    _ = -1 := by rw [h0, h1, h2, one_mul, one_mul]

theorem lastProduct_mul_ι (v : Fin n → ℝ) :
    lastProduct n * ι _ (firstCoords n v) = -(ι _ (firstCoords n v) * lastProduct n) := by
  have h : ∀ t, ι (sumSquaresForm (n + 3)) (lastCoord n t) * ι _ (firstCoords n v) =
      -(ι _ (firstCoords n v) * ι _ (lastCoord n t)) := fun t =>
    ι_mul_ι_of_dotProduct_eq_zero (by rw [dotProduct_comm, firstCoords_dotProduct_lastCoord])
  rw [lastProduct, mul_assoc, h, mul_neg, ← mul_assoc, mul_assoc _ (ι _ (lastCoord n 1)), h,
    mul_neg, ← mul_assoc, h]
  simp only [neg_mul, neg_neg, mul_assoc]

/-- The homomorphism of Clifford algebras with `v ↦ v a₁ a₂ a₃`. -/
def cliffordThree (n : ℕ) :
    CliffordAlgebra (sumSquaresForm n) →ₐ[ℝ] CliffordAlgebra (sumSquaresForm (n + 3)) :=
  CliffordAlgebra.lift _ ⟨LinearMap.mulRight ℝ (lastProduct n) ∘ₗ ι _ ∘ₗ firstCoords n, fun v => by
    show ι _ (firstCoords n v) * lastProduct n * (ι _ (firstCoords n v) * lastProduct n) = _
    rw [mul_assoc, ← mul_assoc (lastProduct n), lastProduct_mul_ι, neg_mul, mul_assoc,
      lastProduct_mul_self, mul_neg_one, neg_neg, ι_sq_scalar, sumSquaresForm_apply,
      firstCoords_dotProduct, sumSquaresForm_apply]⟩

theorem cliffordThree_ι (v : Fin n → ℝ) :
    cliffordThree n (ι _ v) = ι _ (firstCoords n v) * lastProduct n :=
  CliffordAlgebra.lift_ι_apply _ _ _

theorem lastCoord_dotProduct_self (t : Fin 3) : lastCoord n t ⬝ᵥ lastCoord n t = 1 := by
  rw [lastCoord_dotProduct, if_pos rfl]

/-- The element `v a₁ a₂ a₃` of `Pin⁺ₙ₊₃`, for a unit vector `v` of `ℝⁿ`. -/
def fourVectors (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) : pinPlus (n + 3) :=
  pinVector (firstCoords n v) ((firstCoords_dotProduct v v).trans hv) *
    (pinVector _ (lastCoord_dotProduct_self 0) * pinVector _ (lastCoord_dotProduct_self 1) *
      pinVector _ (lastCoord_dotProduct_self 2))

/-- The homomorphism of groups of units with `v ↦ v a₁ a₂ a₃`. -/
def unitsThree (n : ℕ) :
    (CliffordAlgebra (sumSquaresForm n))ˣ →* (CliffordAlgebra (sumSquaresForm (n + 3)))ˣ :=
  Units.map (cliffordThree n).toMonoidHom

theorem unitsThree_pinVector (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) :
    unitsThree n (pinVector v hv : pinPlus n) = (fourVectors v hv : pinPlus (n + 3)) :=
  Units.ext (cliffordThree_ι v)

theorem unitsThree_mem (u : pinPlus n) : unitsThree n u ∈ pinPlus (n + 3) := by
  induction u using pinPlus_induction with
  | neg =>
    have h : unitsThree n (-1) = -1 := Units.ext (by
      show cliffordThree n (-1) = -1
      rw [map_neg, map_one])
    exact h ▸ (pinPlusNegOne (n + 3)).1.2
  | vec v hv => exact unitsThree_pinVector v hv ▸ (fourVectors v hv).2
  | one => exact (map_one (unitsThree n)).symm ▸ one_mem _
  | mul u w hu hw =>
    exact (map_mul (unitsThree n) (u : (CliffordAlgebra _)ˣ) w).symm ▸ mul_mem hu hw

/-- The homomorphism `Pin⁺ₙ → Pin⁺ₙ₊₃` with `v ↦ v a₁ a₂ a₃` for the unit vectors `v` of `ℝⁿ`. -/
def pinThree (n : ℕ) : pinPlus n →* pinPlus (n + 3) :=
  ((unitsThree n).comp (pinPlus n).subtype).codRestrict _ unitsThree_mem

theorem pinThree_pinVector (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) :
    pinThree n (pinVector v hv) = fourVectors v hv :=
  Subtype.ext (unitsThree_pinVector v hv)

theorem pinThree_neg_one : pinThree n (pinPlusNegOne n) = pinPlusNegOne (n + 3) :=
  pinPlus_ext (by
    show cliffordThree n (-1) = -1
    rw [map_neg, map_one])

theorem firstCoords_dotProduct_eq (v : Fin n → ℝ) (w : Fin (n + 3) → ℝ) :
    firstCoords n v ⬝ᵥ w = v ⬝ᵥ fun i => w (Fin.castAdd 3 i) := by
  simp [dotProduct, Fin.sum_univ_add, firstCoords_castAdd, firstCoords_natAdd]

theorem blockDiagThree_mulVec_castAdd (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (w : Fin (n + 3) → ℝ)
    (i : Fin n) : (blockDiagThree A c *ᵥ w) (Fin.castAdd 3 i) =
      (A *ᵥ fun i => w (Fin.castAdd 3 i)) i := by
  simp [mulVec, dotProduct, Fin.sum_univ_add, blockDiagThree_castAdd_castAdd,
    blockDiagThree_castAdd_natAdd]

theorem blockDiagThree_mulVec_natAdd (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (w : Fin (n + 3) → ℝ)
    (t : Fin 3) : (blockDiagThree A c *ᵥ w) (Fin.natAdd n t) = c * w (Fin.natAdd n t) := by
  simp [mulVec, dotProduct, Fin.sum_univ_add, blockDiagThree_natAdd_castAdd,
    blockDiagThree_natAdd_natAdd]

/-- The homomorphism lies over `A ↦ diag(A, det A · I₃)`. -/
theorem pinPlusCover_pinThree (u : pinPlus n) :
    pinPlusCover (n + 3) (pinThree n u) = SymmetryType.signBlock n
      (SymmetryType.IsExtendedSymmetryGroup.detSign n (pinPlusCover n u), pinPlusCover n u) := by
  induction u using pinPlus_induction with
  | neg =>
    rw [pinThree_neg_one, MonoidHom.mem_ker.1 (pinPlusNegOne n).2,
      MonoidHom.mem_ker.1 (pinPlusNegOne (n + 3)).2, map_one, Prod.mk_one_one, map_one]
  | vec v hv =>
    have hd : SymmetryType.IsExtendedSymmetryGroup.detSign n (pinPlusCover n (pinVector v hv)) =
        -1 := if_neg (by rw [coe_pinPlusCover_pinVector, det_reflectionIn hv]; norm_num)
    rw [pinThree_pinVector, fourVectors, hd]
    refine Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun w => funext fun i => ?_))
    have hl : ∀ t, lastCoord n t ⬝ᵥ w = w (Fin.natAdd n t) := fun t => single_one_dotProduct _ _
    simp only [map_mul, Submonoid.coe_mul, coe_pinPlusCover_pinVector, Matrix.toLin'_apply,
      SymmetryType.coe_signBlock, ← mulVec_mulVec, reflectionIn_mulVec, dotProduct_sub,
      dotProduct_smul, firstCoords_dotProduct_lastCoord, lastCoord_dotProduct, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_zero, sub_zero, Fin.reduceEq, if_false, hl]
    induction i using Fin.addCases with
    | left i =>
      have h0 : ∀ t, lastCoord n t (Fin.castAdd 3 i) = 0 := fun t =>
        Pi.single_eq_of_ne (fun h => by
          have := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega) _
      simp only [blockDiagThree_mulVec_castAdd, reflectionIn_mulVec, h0, firstCoords_castAdd,
        firstCoords_dotProduct_eq, mul_zero, sub_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    | right t =>
      rw [blockDiagThree_mulVec_natAdd, firstCoords_natAdd]
      fin_cases t <;> simp [lastCoord] <;> ring
  | one => simp only [map_one, Prod.mk_one_one]
  | mul u w hu hw => simp only [map_mul, ← Prod.mk_mul_mk, hu, hw]

end CliffordAlgebra

end
