/-
Unitary frames over a square and Lagrangian subspaces on its sides.
-/
import Canon.Lemmas.Walker.Frames.HermitianFamily
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Topology.UnitInterval

/-!
# Unitary frames over a square and Lagrangian subspaces on its sides

Let `M` be a continuous family of non-degenerate hermitian forms with `n` positive and `n` negative
directions, over the unit square, and let continuous families of Lagrangian subspaces be given on
the four sides.  There is a continuous family of unitary frames in which the subspaces on the sides
`s = 0` and `s = 1` are the graph of `1`; those on the other two sides are then the graphs of
continuous families of unitary matrices, and the frames may be chosen such that these matrices are
involutions at the four corners.

## Main definitions

* `ComparisonTheorems.Walker.splitForm n`: the matrix of the form in a unitary frame.
* `ComparisonTheorems.Walker.cayleyShift k`: the unitary transformations which fix the graph of `1`
  pointwise.

## Main results

* `ComparisonTheorems.Walker.joined_one_unitary`: every unitary matrix is joined to `1`.
* `ComparisonTheorems.Walker.exists_graph_in_frame`: Lagrangian subspaces are graphs of unitary matrices.
* `ComparisonTheorems.Walker.exists_cayleyShift`: every unitary matrix is an involution up to a shift.
* `ComparisonTheorems.Walker.exists_lagrangian_frame`: the frames over the square.
-/

open Matrix
open scoped unitInterval ComplexOrder

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A family of invertible matrices and that of the inverses are continuous together. -/
theorem continuous_matrix_inv {X : Type*} [TopologicalSpace X] {A : X → Matrix n n ℂ}
    (hA : Continuous A) (hu : ∀ x, IsUnit (A x)) : Continuous fun x => (A x)⁻¹ := by
  have h : ∀ x, (A x)⁻¹ = (A x).det⁻¹ • (A x).adjugate := fun x => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [h]
  exact (hA.matrix_det.inv₀ fun x => ((Matrix.isUnit_iff_isUnit_det _).1 (hu x)).ne_zero).smul
    hA.matrix_adjugate

/-- If `A y` and `B y` have the same norm for all `y` and vanish together only for `y = 0`, then `A`
is invertible. -/
theorem isUnit_of_conjTranspose_mul_eq {A B : Matrix n n ℂ} (h : Aᴴ * A = Bᴴ * B)
    (hinj : ∀ y, A *ᵥ y = 0 → B *ᵥ y = 0 → y = 0) : IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin A)).2 fun y hy => ?_
  have hy' : A *ᵥ y = 0 := hy
  refine hinj y hy' ?_
  have : (Bᴴ * B) *ᵥ y = 0 := by rw [← h, ← Matrix.mulVec_mulVec, hy', Matrix.mulVec_zero]
  exact Matrix.conjTranspose_mul_self_mulVec_eq_zero B y |>.1 this

/-- If `A` is invertible and `A y`, `B y` have the same norm for all `y`, then `B A⁻¹` is
unitary. -/
theorem mul_inv_mem_unitaryGroup {A B : Matrix n n ℂ} (h : Aᴴ * A = Bᴴ * B) (hA : IsUnit A) :
    B * A⁻¹ ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff']
  have hd := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hd' : IsUnit (Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).1 hA.star
  calc star (B * A⁻¹) * (B * A⁻¹) = (Aᴴ)⁻¹ * (Bᴴ * B) * A⁻¹ := by
        rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv]
        noncomm_ring
    _ = 1 := by
      rw [← h, ← mul_assoc, Matrix.nonsing_inv_mul _ hd', one_mul, Matrix.mul_nonsing_inv _ hd]

open scoped Matrix.Norms.L2Operator in
/-- For a unitary matrix `U` there are a Hermitian matrix `k` and a Hermitian involution `E` such
that `k` gives the Cayley transform of `U` where `E` is `-1`, and `U = 1` where `E` is `1`. -/
theorem exists_cayley (U : unitaryGroup n ℂ) :
    ∃ k E : Matrix n n ℂ, k.IsHermitian ∧ E.IsHermitian ∧ E * E = 1 ∧
      (U.1 - 1) * (Complex.I • k) * (1 - E) = E - U.1 := by
  classical
  have hfin : (spectrum ℂ U.1).Finite := Matrix.finite_spectrum U.1
  have hc : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ U.1) := fun f => hfin.continuousOn f
  have hU : IsStarNormal U.1 := inferInstance
  have hn : ∀ z ∈ spectrum ℂ U.1, z * (starRingEnd ℂ) z = 1 := fun z hz => by
    have := spectrum.norm_eq_one_of_unitary U.2 hz
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, this]; simp
  let f : ℂ → ℂ := fun z => if z = 1 then 0 else Complex.I / 2 * ((z + 1) / (z - 1))
  let e : ℂ → ℂ := fun z => if z = 1 then 1 else -1
  refine ⟨cfc f U.1, cfc e U.1, ?_, ?_, ?_, ?_⟩
  · change star (cfc f U.1) = cfc f U.1
    rw [← cfc_star]
    refine cfc_congr fun z hz => ?_
    by_cases h : z = 1
    · simp [f, h]
    · have h1 : z - 1 ≠ 0 := sub_ne_zero.2 h
      have h2 : (starRingEnd ℂ) z - 1 ≠ 0 := fun h3 => h (by
        have := congrArg (starRingEnd ℂ) (sub_eq_zero.1 h3)
        simpa using this)
      have h4 := hn z hz
      simp only [f, if_neg h, RCLike.star_def, map_mul, map_div₀, Complex.conj_I, map_add, map_one,
        map_sub, map_ofNat]
      field_simp
      linear_combination (-2 : ℂ) * h4
  · change star (cfc e U.1) = cfc e U.1
    rw [← cfc_star]
    refine cfc_congr fun z hz => ?_
    by_cases h : z = 1 <;> simp [e, h]
  · rw [← cfc_mul e e U.1 (hc _) (hc _), ← cfc_one ℂ U.1]
    refine cfc_congr fun z hz => ?_
    by_cases h : z = 1 <;> simp [e, h]
  · have h1 : U.1 - 1 = cfc (fun z : ℂ => z - 1) U.1 := by
      rw [cfc_sub (fun z => z) (fun _ => 1) U.1 (hc _) (hc _), cfc_id' ℂ U.1, cfc_const_one ℂ U.1]
    have h2 : 1 - cfc e U.1 = cfc (fun z => 1 - e z) U.1 := by
      rw [cfc_sub (fun _ => 1) e U.1 (hc _) (hc _), cfc_const_one ℂ U.1]
    have h3 : cfc e U.1 - U.1 = cfc (fun z => e z - z) U.1 := by
      rw [cfc_sub e (fun z => z) U.1 (hc _) (hc _), cfc_id' ℂ U.1]
    rw [h1, h2, h3, ← cfc_smul Complex.I f U.1 (hc _), ← cfc_mul _ _ U.1 (hc _) (hc _),
      ← cfc_mul _ _ U.1 (hc _) (hc _)]
    refine cfc_congr fun z hz => ?_
    by_cases h : z = 1
    · simp [e, h]
    · have h1 : z - 1 ≠ 0 := sub_ne_zero.2 h
      simp only [f, e, if_neg h, smul_eq_mul]
      field_simp
      linear_combination (2 * (z + 1)) * Complex.I_sq

open scoped Matrix.Norms.L2Operator in
/-- Every unitary matrix is joined to `1` by a path of unitary matrices. -/
theorem joined_one_unitary (U : unitaryGroup n ℂ) : Joined (1 : unitaryGroup n ℂ) U := by
  have hfin : (spectrum ℂ U.1).Finite := Matrix.finite_spectrum U.1
  -- a number on the circle that is not minus an eigenvalue
  obtain ⟨θ, hc⟩ : ∃ θ : ℝ, -(Circle.exp θ : ℂ) ∉ spectrum ℂ U.1 := by
    by_contra h
    push Not at h
    have hf : ((fun θ : ℝ => -(Circle.exp θ : ℂ)) '' Set.Ioc (-Real.pi) Real.pi).Finite :=
      hfin.subset (by rintro _ ⟨θ, -, rfl⟩; exact h θ)
    refine Set.Ioc_infinite (by linarith [Real.pi_pos] : -Real.pi < Real.pi)
      (hf.of_finite_image ?_)
    intro x hx y hy hxy
    have := Circle.ext (neg_injective hxy)
    rw [← Circle.arg_exp hx.1 hx.2, ← Circle.arg_exp hy.1 hy.2, this]
  have hmul : ∀ t : ℝ, (Circle.exp t : ℂ) * star (Circle.exp t : ℂ) = 1 := fun t => by
    rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  let s : ℝ → unitaryGroup n ℂ := fun t => ⟨(Circle.exp t : ℂ) • 1, by
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul, hmul, one_smul]⟩
  have hs : Continuous s := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h1 : Joined (1 : unitaryGroup n ℂ) (s θ) := by
    refine ⟨⟨⟨fun t => s (t * θ), by fun_prop⟩, ?_, ?_⟩⟩
    · apply Subtype.ext
      simp [s]
    · simp
  have h2 : Joined (1 : unitaryGroup n ℂ) ((s θ)⁻¹ * U) := by
    refine Unitary.joined _ _ ?_
    rw [OneMemClass.coe_one, Unitary.norm_sub_one_lt_two_iff ((s θ)⁻¹ * U).2]
    intro h
    apply hc
    have e : ((s θ)⁻¹ * U).1 = (Units.mk0 (Circle.exp θ : ℂ) (Circle.coe_ne_zero _))⁻¹ • U.1 := by
      change star ((Circle.exp θ : ℂ) • (1 : Matrix n n ℂ)) * U.1 = _
      rw [star_smul, star_one, smul_mul_assoc, one_mul, Units.smul_def]
      congr 1
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact eq_inv_of_mul_eq_one_right (hmul θ)
    rw [e, spectrum.unit_smul_eq_smul, Set.mem_inv_smul_set_iff] at h
    simpa [Units.smul_def] using h
  have h3 := h1.mul h2
  rwa [mul_inv_cancel_left, one_mul] at h3

/-- The matrix of a hermitian form in a unitary frame with `n` positive and `n` negative members. -/
abbrev splitForm (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 1 0 0 (-1)

/-- If the columns of `N x` are continuous families of bases of Lagrangian subspaces for
`splitForm n`, these subspaces are the graphs of a continuous family of unitary matrices. -/
theorem exists_unitary_graph {X : Type*} [TopologicalSpace X] {N : X → Matrix (n ⊕ n) n ℂ}
    (hN : Continuous N) (h : ∀ x, (N x)ᴴ * splitForm n * N x = 0)
    (hinj : ∀ x y, N x *ᵥ y = 0 → y = 0) :
    ∃ U : C(X, unitaryGroup n ℂ), ∀ x, (Set.range fun y => N x *ᵥ y) =
      Set.range fun y => Sum.elim y ((U x).1 *ᵥ y) := by
  have hb : ∀ x, N x = fromRows (N x).toRows₁ (N x).toRows₂ := fun x => (fromRows_toRows _).symm
  have h' : ∀ x, ((N x).toRows₁)ᴴ * (N x).toRows₁ = ((N x).toRows₂)ᴴ * (N x).toRows₂ := fun x => by
    have := h x
    rw [hb x, conjTranspose_fromRows_eq_fromCols_conjTranspose, splitForm, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows] at this
    simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_mul] at this
    exact add_neg_eq_zero.1 this
  have hm : ∀ x y, N x *ᵥ y = Sum.elim ((N x).toRows₁ *ᵥ y) ((N x).toRows₂ *ᵥ y) := fun x y => by
    conv_lhs => rw [hb x]
    exact fromRows_mulVec _ _ _
  have hu : ∀ x, IsUnit (N x).toRows₁ := fun x =>
    isUnit_of_conjTranspose_mul_eq (h' x) fun y h1 h2 => hinj x y (by
      rw [hm, h1, h2]; exact Sum.elim_zero_zero)
  have hc1 : Continuous fun x => (N x).toRows₁ := by
    refine continuous_matrix fun i j => ?_
    exact hN.matrix_elem (Sum.inl i) j
  have hc2 : Continuous fun x => (N x).toRows₂ := by
    refine continuous_matrix fun i j => ?_
    exact hN.matrix_elem (Sum.inr i) j
  refine ⟨⟨fun x => ⟨(N x).toRows₂ * ((N x).toRows₁)⁻¹, mul_inv_mem_unitaryGroup (h' x) (hu x)⟩,
    Continuous.subtype_mk (hc2.mul (continuous_matrix_inv hc1 hu)) _⟩, fun x => ?_⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 (hu x)
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(N x).toRows₁ *ᵥ y, ?_⟩
    simp only [ContinuousMap.coe_mk, hm]
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, mul_one]
  · rintro ⟨y, rfl⟩
    refine ⟨((N x).toRows₁)⁻¹ *ᵥ y, ?_⟩
    simp only [ContinuousMap.coe_mk, hm]
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]

/-- A frame in which the form has the matrix `splitForm n` is invertible. -/
theorem isUnit_of_splitForm {M E : Matrix (n ⊕ n) (n ⊕ n) ℂ} (h : Eᴴ * M * E = splitForm n) :
    IsUnit E := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h1 : (Eᴴ * M * E).det ≠ 0 := by
    rw [h, splitForm, det_fromBlocks_zero₂₁, det_one, one_mul, det_neg, det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  rw [det_mul] at h1
  exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h1)

/-- Lagrangian subspaces are graphs of unitary matrices in every unitary frame. -/
theorem exists_graph_in_frame {X : Type*} [TopologicalSpace X] {N : X → Matrix (n ⊕ n) n ℂ}
    {M E : X → Matrix (n ⊕ n) (n ⊕ n) ℂ} (hN : Continuous N) (hE : Continuous E)
    (hM : ∀ x, (E x)ᴴ * M x * E x = splitForm n) (h : ∀ x, (N x)ᴴ * M x * N x = 0)
    (hinj : ∀ x y, N x *ᵥ y = 0 → y = 0) :
    ∃ U : C(X, unitaryGroup n ℂ), ∀ x, (Set.range fun y => N x *ᵥ y) =
      Set.range fun y => E x *ᵥ Sum.elim y ((U x).1 *ᵥ y) := by
  have hu : ∀ x, IsUnit (E x) := fun x => isUnit_of_splitForm (hM x)
  have hd : ∀ x, IsUnit (E x).det := fun x => (Matrix.isUnit_iff_isUnit_det _).1 (hu x)
  have hdt : ∀ x, IsUnit ((E x)ᴴ).det := fun x =>
    (Matrix.isUnit_iff_isUnit_det _).1 (hu x).star
  obtain ⟨U, hU⟩ := exists_unitary_graph (N := fun x => (E x)⁻¹ * N x)
    ((continuous_matrix_inv hE hu).matrix_mul hN) (fun x => by
      rw [← hM x, conjTranspose_mul, conjTranspose_nonsing_inv]
      calc (N x)ᴴ * ((E x)ᴴ)⁻¹ * ((E x)ᴴ * M x * E x) * ((E x)⁻¹ * N x)
          = (N x)ᴴ * (((E x)ᴴ)⁻¹ * (E x)ᴴ) * M x * (E x * (E x)⁻¹) * N x := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by
          rw [Matrix.nonsing_inv_mul _ (hdt x), Matrix.mul_nonsing_inv _ (hd x), Matrix.mul_one,
            Matrix.mul_one, h]) fun x y hy => by
      refine hinj x y ?_
      have := congrArg (fun v => E x *ᵥ v) hy
      simpa [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hd x)] using this
  refine ⟨U, fun x => ?_⟩
  have e1 : (Set.range fun y => N x *ᵥ y) =
      (fun v => E x *ᵥ v) '' Set.range fun y => ((E x)⁻¹ * N x) *ᵥ y := by
    rw [← Set.range_comp]
    congr 1
    funext y
    simp [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hd x)]
  rw [e1, hU, ← Set.range_comp]
  rfl

/-- The matrix that fixes the vectors of the graph of `1` and shifts the other vectors along this
graph, by the matrix `k`. -/
def cayleyShift (k : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (1 + Complex.I • k) (-(Complex.I • k)) (Complex.I • k) (1 - Complex.I • k)

/-- The shift by a Hermitian matrix preserves the form. -/
theorem cayleyShift_splitForm {k : Matrix n n ℂ} (hk : k.IsHermitian) :
    (cayleyShift k)ᴴ * splitForm n * cayleyShift k = splitForm n := by
  have hI : (Complex.I • k)ᴴ = -(Complex.I • k) := by
    rw [conjTranspose_smul, hk.eq]; simp
  rw [cayleyShift]
  generalize Complex.I • k = K at hI
  simp only [splitForm, fromBlocks_conjTranspose, fromBlocks_multiply,
    conjTranspose_add, conjTranspose_sub, conjTranspose_neg, conjTranspose_one, hI]
  congr 1 <;> noncomm_ring

/-- The shift adds the same vector to both components. -/
theorem cayleyShift_mulVec (k : Matrix n n ℂ) (x y : n → ℂ) :
    cayleyShift k *ᵥ Sum.elim x y =
      Sum.elim (x + (Complex.I • k) *ᵥ (x - y)) (y + (Complex.I • k) *ᵥ (x - y)) := by
  rw [cayleyShift, fromBlocks_mulVec]
  congr 1
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, one_mulVec, neg_mulVec, mulVec_sub]
    abel
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sub_mulVec, one_mulVec, mulVec_sub]
    abel

/-- Every unitary matrix is an involution up to a shift. -/
theorem exists_cayleyShift (U : unitaryGroup n ℂ) :
    ∃ (k : Matrix n n ℂ) (E : unitaryGroup n ℂ), k.IsHermitian ∧ E ^ 2 = 1 ∧
      (Set.range fun y => cayleyShift k *ᵥ Sum.elim y (E.1 *ᵥ y)) =
        Set.range fun y => Sum.elim y (U.1 *ᵥ y) := by
  obtain ⟨k, E, hk, hE, hE2, h⟩ := exists_cayley U
  refine ⟨k, ⟨E, by rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hE.eq, hE2]⟩, hk,
    Subtype.ext (by simpa [pow_two] using hE2), ?_⟩
  have e : ∀ y : n → ℂ, cayleyShift k *ᵥ Sum.elim y (E *ᵥ y) =
      Sum.elim ((1 + (Complex.I • k) * (1 - E)) *ᵥ y)
        (U.1 *ᵥ ((1 + (Complex.I • k) * (1 - E)) *ᵥ y)) := fun y => by
    rw [cayleyShift_mulVec]
    congr 1
    · rw [add_mulVec, one_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
    · have h2 : E + (Complex.I • k) * (1 - E) = U.1 * (1 + (Complex.I • k) * (1 - E)) := by
        rw [sub_mul, sub_mul, one_mul, sub_eq_iff_eq_add] at h
        rw [mul_add, mul_one, ← mul_assoc, h]
        abel
      rw [mulVec_mulVec, ← h2, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  have hinj : IsUnit (1 + (Complex.I • k) * (1 - E)) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun y hy => ?_
    have hy' : (1 + (Complex.I • k) * (1 - E)) *ᵥ y = 0 := hy
    have h3 := e y
    rw [hy', mulVec_zero, cayleyShift_mulVec] at h3
    have h4 := congrArg (fun f => f ∘ Sum.inl) h3
    have h5 := congrArg (fun f => f ∘ Sum.inr) h3
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h4 h5
    have h6 : y = E *ᵥ y := add_right_cancel (h4.trans h5.symm)
    rwa [← h6, sub_self, mulVec_zero, add_zero] at h4
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (e y).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(1 + (Complex.I • k) * (1 - E))⁻¹ *ᵥ y, ?_⟩
    change cayleyShift k *ᵥ Sum.elim _ (E *ᵥ _) = _
    rw [e, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hinj),
      one_mulVec]


/-- In a frame, different matrices have different graphs. -/
theorem eq_of_graph_eq {E : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hE : IsUnit E) {U V : unitaryGroup n ℂ}
    (h : (Set.range fun y => E *ᵥ Sum.elim y (U.1 *ᵥ y)) =
      Set.range fun y => E *ᵥ Sum.elim y (V.1 *ᵥ y)) : U = V := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun i => ?_)
  obtain ⟨y, hy⟩ : E *ᵥ Sum.elim (Pi.single i 1) (U.1 *ᵥ Pi.single i 1) ∈
      Set.range fun y => E *ᵥ Sum.elim y (V.1 *ᵥ y) := h ▸ ⟨_, rfl⟩
  have h1 := Matrix.mulVec_injective_iff_isUnit.2 hE hy
  have h2 := congrArg (fun f => f ∘ Sum.inl) h1
  have h3 := congrArg (fun f => f ∘ Sum.inr) h1
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h2 h3
  rw [← h3, h2]

/-- **Unitary frames over a square.**  Let `M` be a continuous family of invertible Hermitian
matrices over the unit square, with a unitary frame `E₀` at the corner `(0, 0)`, and let the columns
of `N₀`, `N₁`, `K₀`, `K₁` be continuous families of bases of Lagrangian subspaces over the sides
`s = 0`, `s = 1`, `t = 0`, `t = 1`.  There are continuous unitary frames `E` over the square in
which the subspaces of `N₀` and `N₁` are the graph of `1`, and those of `K₀` and `K₁` are the graphs
of continuous families `U₀`, `U₁` of unitary matrices which are involutions at the corners. -/
theorem exists_lagrangian_frame {M : I × I → Matrix (n ⊕ n) (n ⊕ n) ℂ} (hM : Continuous M)
    (hh : ∀ p, (M p).IsHermitian) (hu : ∀ p, IsUnit (M p)) {E₀ : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hE₀ : E₀ᴴ * M (0, 0) * E₀ = splitForm n) {N₀ N₁ K₀ K₁ : I → Matrix (n ⊕ n) n ℂ}
    (hN₀ : Continuous N₀) (hN₁ : Continuous N₁) (hK₀ : Continuous K₀) (hK₁ : Continuous K₁)
    (hN₀M : ∀ t, (N₀ t)ᴴ * M (0, t) * N₀ t = 0) (hN₁M : ∀ t, (N₁ t)ᴴ * M (1, t) * N₁ t = 0)
    (hK₀M : ∀ s, (K₀ s)ᴴ * M (s, 0) * K₀ s = 0) (hK₁M : ∀ s, (K₁ s)ᴴ * M (s, 1) * K₁ s = 0)
    (hN₀i : ∀ t y, N₀ t *ᵥ y = 0 → y = 0) (hN₁i : ∀ t y, N₁ t *ᵥ y = 0 → y = 0)
    (hK₀i : ∀ s y, K₀ s *ᵥ y = 0 → y = 0) (hK₁i : ∀ s y, K₁ s *ᵥ y = 0 → y = 0) :
    ∃ (E : C(I × I, Matrix (n ⊕ n) (n ⊕ n) ℂ)) (U₀ U₁ : C(I, unitaryGroup n ℂ)),
      (∀ p, (E p)ᴴ * M p * E p = splitForm n) ∧
      (∀ t, (Set.range fun y => N₀ t *ᵥ y) = Set.range fun y => E (0, t) *ᵥ Sum.elim y y) ∧
      (∀ t, (Set.range fun y => N₁ t *ᵥ y) = Set.range fun y => E (1, t) *ᵥ Sum.elim y y) ∧
      (∀ s, (Set.range fun y => K₀ s *ᵥ y) =
        Set.range fun y => E (s, 0) *ᵥ Sum.elim y ((U₀ s).1 *ᵥ y)) ∧
      (∀ s, (Set.range fun y => K₁ s *ᵥ y) =
        Set.range fun y => E (s, 1) *ᵥ Sum.elim y ((U₁ s).1 *ᵥ y)) ∧
      U₀ 0 ^ 2 = 1 ∧ U₀ 1 ^ 2 = 1 ∧ U₁ 0 ^ 2 = 1 ∧ U₁ 1 ^ 2 = 1 := by
  -- some frame
  obtain ⟨F, hF, hFM⟩ : ∃ F : I × I → Matrix (n ⊕ n) (n ⊕ n) ℂ, Continuous F ∧
      ∀ p, (F p)ᴴ * M p * F p = splitForm n := by
    have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    let π : ℝ → I := Set.projIcc 0 1 zero_le_one
    have hπ : Continuous π := continuous_projIcc
    obtain ⟨E, hE, hEM⟩ := exists_frame (P := ℝ × ℝ) (K := Set.Icc 0 1 ×ˢ Set.Icc 0 1)
      (H := fun p => M (π p.1, π p.2)) (isCompact_Icc.prod isCompact_Icc)
      (((convex_Icc 0 1).prod (convex_Icc 0 1)).starConvex ⟨hz, hz⟩)
      (hM.comp ((hπ.comp continuous_fst).prodMk (hπ.comp continuous_snd))).continuousOn
      (fun p _ => hh _) fun p _ => hu _
    refine ⟨fun p => (E (p.1, p.2))ᴴ * E₀, ?_, fun p => ?_⟩
    · refine Continuous.matrix_mul (Continuous.matrix_conjTranspose ?_) continuous_const
      exact hE.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
    · have h1 := hEM (p.1, p.2) ⟨p.1.2, p.2.2⟩
      have e1 : π p.1 = p.1 := Set.projIcc_val _ _
      have e2 : π p.2 = p.2 := Set.projIcc_val _ _
      have e3 : π 0 = 0 := Set.projIcc_left _
      simp only [e1, e2, Prod.fst_zero, Prod.snd_zero, e3] at h1
      rw [conjTranspose_mul, conjTranspose_conjTranspose, ← hE₀, ← h1]
      simp only [Matrix.mul_assoc]
  -- a frame in which the subspaces of `N₀` and `N₁` are the graph of `1`
  obtain ⟨G, hG, hGM, hG₀, hG₁⟩ : ∃ G : I × I → Matrix (n ⊕ n) (n ⊕ n) ℂ, Continuous G ∧
      (∀ p, (G p)ᴴ * M p * G p = splitForm n) ∧
      (∀ t, (Set.range fun y => N₀ t *ᵥ y) = Set.range fun y => G (0, t) *ᵥ Sum.elim y y) ∧
      ∀ t, (Set.range fun y => N₁ t *ᵥ y) = Set.range fun y => G (1, t) *ᵥ Sum.elim y y := by
    obtain ⟨W₀, hW₀⟩ := exists_graph_in_frame (E := fun t : I => F (0, t)) hN₀
      (hF.comp (by fun_prop)) (fun t => hFM _) hN₀M hN₀i
    obtain ⟨W₁, hW₁⟩ := exists_graph_in_frame (E := fun t : I => F (1, t)) hN₁
      (hF.comp (by fun_prop)) (fun t => hFM _) hN₁M hN₁i
    obtain ⟨γ⟩ := (joined_one_unitary (W₀ 0)).symm.trans (joined_one_unitary (W₁ 0))
    let W : I × I → unitaryGroup n ℂ := fun p =>
      W₀ (unitInterval.symm p.1 * p.2) * (W₀ 0)⁻¹ * γ p.1 * (W₁ 0)⁻¹ * W₁ (p.1 * p.2)
    have hW : Continuous W := by fun_prop
    have hWM : ∀ p, star (W p).1 * (W p).1 = 1 := fun p => (mem_unitaryGroup_iff').1 (W p).2
    refine ⟨fun p => F p * fromBlocks 1 0 0 (W p).1, ?_, fun p => ?_, fun t => ?_, fun t => ?_⟩
    · exact hF.matrix_mul (Continuous.matrix_fromBlocks continuous_const continuous_const
        continuous_const (continuous_subtype_val.comp hW))
    · rw [conjTranspose_mul]
      calc (fromBlocks 1 0 0 (W p).1)ᴴ * (F p)ᴴ * M p * (F p * fromBlocks 1 0 0 (W p).1)
          = (fromBlocks 1 0 0 (W p).1)ᴴ * ((F p)ᴴ * M p * F p) * fromBlocks 1 0 0 (W p).1 := by
            simp only [Matrix.mul_assoc]
        _ = splitForm n := by
          rw [hFM, fromBlocks_conjTranspose, splitForm, fromBlocks_multiply, fromBlocks_multiply]
          have := hWM p
          rw [star_eq_conjTranspose] at this
          simp [this]
    · rw [hW₀]
      congr 1
      funext y
      simp [← mulVec_mulVec, fromBlocks_mulVec, W]
    · rw [hW₁]
      congr 1
      funext y
      simp [← mulVec_mulVec, fromBlocks_mulVec, W]
  have hGu : ∀ p, IsUnit (G p) := fun p => isUnit_of_splitForm (hGM p)
  -- the shifts at the corners
  obtain ⟨V₀, hV₀⟩ := exists_graph_in_frame (E := fun s : I => G (s, 0)) hK₀
    (hG.comp (by fun_prop)) (fun t => hGM _) hK₀M hK₀i
  obtain ⟨V₁, hV₁⟩ := exists_graph_in_frame (E := fun s : I => G (s, 1)) hK₁
    (hG.comp (by fun_prop)) (fun t => hGM _) hK₁M hK₁i
  obtain ⟨k₀₀, E₀₀, hk₀₀, hE₀₀, hV₀₀⟩ := exists_cayleyShift (V₀ 0)
  obtain ⟨k₁₀, E₁₀, hk₁₀, hE₁₀, hV₁₀⟩ := exists_cayleyShift (V₀ 1)
  obtain ⟨k₀₁, E₀₁, hk₀₁, hE₀₁, hV₀₁⟩ := exists_cayleyShift (V₁ 0)
  obtain ⟨k₁₁, E₁₁, hk₁₁, hE₁₁, hV₁₁⟩ := exists_cayleyShift (V₁ 1)
  let k : I × I → Matrix n n ℂ := fun p =>
    ((1 - p.1 : ℝ) * (1 - p.2 : ℝ) : ℝ) • k₀₀ + ((p.1 : ℝ) * (1 - p.2 : ℝ) : ℝ) • k₁₀ +
      ((1 - p.1 : ℝ) * (p.2 : ℝ) : ℝ) • k₀₁ + ((p.1 : ℝ) * (p.2 : ℝ) : ℝ) • k₁₁
  have hkc : Continuous k := by fun_prop
  have hsm : ∀ (r : ℝ) {A : Matrix n n ℂ}, A.IsHermitian → (r • A).IsHermitian := fun r A hA => by
    rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq, star_trivial]
  have hkh : ∀ p, (k p).IsHermitian := fun p =>
    (((hsm _ hk₀₀).add (hsm _ hk₁₀)).add (hsm _ hk₀₁)).add (hsm _ hk₁₁)
  have hSc : Continuous fun p => cayleyShift (k p) := by
    unfold cayleyShift
    exact Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hEc : Continuous fun p => G p * cayleyShift (k p) := hG.matrix_mul hSc
  have hEM : ∀ p, (G p * cayleyShift (k p))ᴴ * M p * (G p * cayleyShift (k p)) = splitForm n :=
    fun p => by
      rw [conjTranspose_mul]
      calc (cayleyShift (k p))ᴴ * (G p)ᴴ * M p * (G p * cayleyShift (k p))
          = (cayleyShift (k p))ᴴ * ((G p)ᴴ * M p * G p) * cayleyShift (k p) := by
            simp only [Matrix.mul_assoc]
        _ = splitForm n := by rw [hGM, cayleyShift_splitForm (hkh p)]
  obtain ⟨U₀, hU₀⟩ := exists_graph_in_frame (E := fun s : I => G (s, 0) * cayleyShift (k (s, 0)))
    hK₀ (hEc.comp (by fun_prop)) (fun t => hEM _) hK₀M hK₀i
  obtain ⟨U₁, hU₁⟩ := exists_graph_in_frame (E := fun s : I => G (s, 1) * cayleyShift (k (s, 1)))
    hK₁ (hEc.comp (by fun_prop)) (fun t => hEM _) hK₁M hK₁i
  have hone : ∀ p (y : n → ℂ), (G p * cayleyShift (k p)) *ᵥ Sum.elim y y = G p *ᵥ Sum.elim y y :=
    fun p y => by rw [← mulVec_mulVec, cayleyShift_mulVec, sub_self, mulVec_zero, add_zero]
  have hcorner : ∀ (p : I × I) (k' : Matrix n n ℂ) (U V E : unitaryGroup n ℂ) (L : Set (n ⊕ n → ℂ)),
      k p = k' → E ^ 2 = 1 →
      (Set.range fun y => cayleyShift k' *ᵥ Sum.elim y (E.1 *ᵥ y)) =
        (Set.range fun y => Sum.elim y (V.1 *ᵥ y)) →
      L = (Set.range fun y => G p *ᵥ Sum.elim y (V.1 *ᵥ y)) →
      L = (Set.range fun y => (G p * cayleyShift (k p)) *ᵥ Sum.elim y (U.1 *ᵥ y)) →
      U ^ 2 = 1 := by
    intro p k' U V E L hk hE2 hV hL hL'
    suffices U = E by rw [this, hE2]
    refine eq_of_graph_eq (isUnit_of_splitForm (hEM p)) (hL'.symm.trans (hL.trans ?_))
    have e1 : (Set.range fun y => G p *ᵥ Sum.elim y (V.1 *ᵥ y)) =
        (fun v => G p *ᵥ v) '' Set.range fun y => Sum.elim y (V.1 *ᵥ y) := by
      rw [← Set.range_comp]; rfl
    rw [e1, ← hV, ← Set.range_comp, hk]
    congr 1
    funext y
    simp [mulVec_mulVec]
  refine ⟨⟨_, hEc⟩, U₀, U₁, hEM, fun t => ?_, fun t => ?_, hU₀, hU₁, ?_, ?_, ?_, ?_⟩
  · rw [hG₀]; simp only [ContinuousMap.coe_mk, hone]
  · rw [hG₁]; simp only [ContinuousMap.coe_mk, hone]
  · exact hcorner (0, 0) k₀₀ _ _ _ _ (by simp [k]) hE₀₀ hV₀₀ (hV₀ 0) (hU₀ 0)
  · exact hcorner (1, 0) k₁₀ _ _ _ _ (by simp [k]) hE₁₀ hV₁₀ (hV₀ 1) (hU₀ 1)
  · exact hcorner (0, 1) k₀₁ _ _ _ _ (by simp [k]) hE₀₁ hV₀₁ (hV₁ 0) (hU₁ 0)
  · exact hcorner (1, 1) k₁₁ _ _ _ _ (by simp [k]) hE₁₁ hV₁₁ (hV₁ 1) (hU₁ 1)

end ComparisonTheorems.Walker

end
