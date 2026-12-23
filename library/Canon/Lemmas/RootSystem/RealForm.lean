/-
The invariant form of a Cartan datum on the real span of the simple roots.
-/
import Canon.RootSystem.RealWeightLattice
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The invariant form on the real span of the simple roots

Let `C` be a Cartan datum on a finite index set.  The form `CartanDatum.realForm` on `I → ℝ`,
the real span of the simple roots, has `(α_i, α_j) = d i * a i j`.  Write
`⟨β, α_i^∨⟩ = ∑ k, a i k * β k` for the pairing with the `i`-th simple coroot and
`s_i β = β - ⟨β, α_i^∨⟩ α_i` for the simple reflection.

## Main results

* `CartanDatum.realForm_comm`, `CartanDatum.realForm_reflection`: the form is symmetric and
  invariant under the simple reflections.
* `CartanDatum.isFiniteType_iff_realForm_pos`: it is positive definite exactly in finite type.
* `CartanDatum.IsIndecomposable.exists_eq_mul_realForm`: on an indecomposable datum every
  symmetric bilinear form invariant under the simple reflections is a multiple of it.
* `CartanDatum.fundamental_iff_coroot`, `CartanDatum.existsUnique_fundamental`: the elements
  `ϖ` with `(ϖ, α_j) = δ_ij d i` are those with `⟨ϖ, α_j^∨⟩ = δ_ij`; there is exactly one when
  the Cartan matrix is invertible.
* `CartanDatum.realForm_sum_zsmul_mul_index`: on integer combinations of these elements the
  form is `CartanDatum.scaledWeightForm` divided by the determinant of the Cartan matrix.
-/

namespace QuantumGroup

namespace CartanDatum

open Matrix

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-! ### Bilinearity and symmetry -/

/-- The form is additive in its first argument. -/
theorem realForm_add_left (β β' γ : I → ℝ) :
    C.realForm (β + β') γ = C.realForm β γ + C.realForm β' γ := by
  simp only [realForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The form is homogeneous in its first argument. -/
theorem realForm_smul_left (c : ℝ) (β γ : I → ℝ) :
    C.realForm (c • β) γ = c * C.realForm β γ := by
  simp only [realForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The form is symmetric. -/
theorem realForm_comm (β γ : I → ℝ) : C.realForm β γ = C.realForm γ β := by
  unfold realForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (C.d j : ℝ) * (C.cartan j i : ℝ) = (C.d i : ℝ) * (C.cartan i j : ℝ) := by
    exact_mod_cast C.symm j i
  rw [h]
  ring

/-- The form is homogeneous in its second argument. -/
theorem realForm_smul_right (c : ℝ) (β γ : I → ℝ) :
    C.realForm β (c • γ) = c * C.realForm β γ := by
  rw [realForm_comm, realForm_smul_left, realForm_comm]

/-- The form and subtraction in the first argument. -/
theorem realForm_sub_left (β β' γ : I → ℝ) :
    C.realForm (β - β') γ = C.realForm β γ - C.realForm β' γ := by
  rw [sub_eq_add_neg, realForm_add_left, ← neg_one_smul ℝ β', realForm_smul_left]
  ring

/-- The form and subtraction in the second argument. -/
theorem realForm_sub_right (β γ γ' : I → ℝ) :
    C.realForm β (γ - γ') = C.realForm β γ - C.realForm β γ' := by
  rw [realForm_comm, realForm_sub_left, realForm_comm C γ, realForm_comm C γ']

/-- The form is the quadratic form of the symmetrised Cartan matrix `d i * a i j`. -/
theorem realForm_eq_dotProduct (β γ : I → ℝ) :
    C.realForm β γ = β ⬝ᵥ ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)) *ᵥ γ := by
  simp only [realForm, dotProduct, mulVec, map_apply, of_apply, pairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The form in terms of the pairings with the simple coroots:
`(β, γ) = ∑ i, β i * d i * ⟨γ, α_i^∨⟩`. -/
theorem realForm_eq_sum_coroot (β γ : I → ℝ) :
    C.realForm β γ = ∑ i, β i * (C.d i : ℝ) * ∑ k, (C.cartan i k : ℝ) * γ k := by
  unfold realForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- On the root lattice the form is the square length `CartanDatum.rootNorm`. -/
theorem realForm_intCast (β : I → ℤ) :
    C.realForm (fun i => (β i : ℝ)) (fun i => (β i : ℝ)) = C.rootNorm β := by
  rw [realForm_eq_sum_coroot, rootNorm, form]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toWeight_apply]
  push_cast
  rw [mul_assoc]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

section Single

variable [DecidableEq I]

/-- The pairing with a simple root: `(β, α_j) = d j * ⟨β, α_j^∨⟩`. -/
theorem realForm_single_right (β : I → ℝ) (j : I) :
    C.realForm β (Pi.single j 1) = (C.d j : ℝ) * ∑ k, (C.cartan j k : ℝ) * β k := by
  unfold realForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]
  have h : (C.d i : ℝ) * (C.cartan i j : ℝ) = (C.d j : ℝ) * (C.cartan j i : ℝ) := by
    exact_mod_cast C.symm i j
  rw [h]
  ring

/-- The pairing of two simple roots: `(α_i, α_j) = d i * a i j`. -/
theorem realForm_single_single (i j : I) :
    C.realForm (Pi.single i 1) (Pi.single j 1) = (C.d i : ℝ) * (C.cartan i j : ℝ) := by
  rw [realForm_single_right, Finset.sum_eq_single i
    (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, mul_one]
  exact_mod_cast (C.symm j i)

/-- The square length of a simple root: `(α_i, α_i) = 2 * d i`. -/
theorem realForm_single_self (i : I) :
    C.realForm (Pi.single i 1) (Pi.single i 1) = 2 * (C.d i : ℝ) := by
  rw [realForm_single_single, C.cartan_diag]
  push_cast
  ring

/-- The form is invariant under the simple reflections `s_i β = β - ⟨β, α_i^∨⟩ α_i`. -/
theorem realForm_reflection (i : I) (β γ : I → ℝ) :
    C.realForm (β - (∑ k, (C.cartan i k : ℝ) * β k) • Pi.single i 1)
        (γ - (∑ k, (C.cartan i k : ℝ) * γ k) • Pi.single i 1) = C.realForm β γ := by
  rw [realForm_sub_left, realForm_sub_right, realForm_sub_right, realForm_smul_left,
    realForm_smul_left, realForm_smul_right, realForm_smul_right, realForm_single_self,
    realForm_single_right, realForm_comm C (Pi.single i 1) γ, realForm_single_right]
  ring

end Single

/-! ### Positivity -/

/-- In finite type the form is positive definite on the real span of the simple roots. -/
theorem IsFiniteType.realForm_pos (hC : C.IsFiniteType) {β : I → ℝ} (hβ : β ≠ 0) :
    0 < C.realForm β β := by
  classical
  have hdet : ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hC.det_pairing_ne_zero
  have hunit : IsUnit ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have h := (hC.posSemidef_pairing.posDef_iff_isUnit.mpr hunit).dotProduct_mulVec_pos hβ
  rwa [star_trivial, ← realForm_eq_dotProduct] at h

/-- A Cartan datum is of finite type exactly when its form is positive definite on the real
span of the simple roots. -/
theorem isFiniteType_iff_realForm_pos :
    C.IsFiniteType ↔ ∀ β : I → ℝ, β ≠ 0 → 0 < C.realForm β β := by
  refine ⟨fun hC β hβ => hC.realForm_pos C hβ, fun h β hβ => ?_⟩
  have h1 : (fun i => (β i : ℝ)) ≠ 0 := fun h0 =>
    hβ (funext fun i => by
      have h := congrFun h0 i
      simpa using h)
  have h2 := h _ h1
  rw [realForm_intCast] at h2
  exact_mod_cast h2

/-! ### Invariant forms -/

/-- On an indecomposable Cartan datum, every symmetric bilinear form on the real span of the
simple roots that is invariant under the simple reflections is a multiple of the form of the
datum. -/
theorem IsIndecomposable.exists_eq_mul_realForm [DecidableEq I] (hC : C.IsIndecomposable)
    (B : LinearMap.BilinForm ℝ (I → ℝ)) (hsymm : ∀ β γ, B β γ = B γ β)
    (hinv : ∀ i β γ, B (β - (∑ k, (C.cartan i k : ℝ) * β k) • Pi.single i 1)
      (γ - (∑ k, (C.cartan i k : ℝ) * γ k) • Pi.single i 1) = B β γ) :
    ∃ c : ℝ, ∀ β γ, B β γ = c * C.realForm β γ := by
  obtain ⟨⟨i₀⟩, hind⟩ := hC
  have hd : ∀ i, (0 : ℝ) < C.d i := fun i => by exact_mod_cast C.d_pos i
  -- `2 B(α_i, α_j) = a i j * B(α_i, α_i)`
  have h1 : ∀ i j, 2 * B (Pi.single i 1) (Pi.single j 1) =
      (C.cartan i j : ℝ) * B (Pi.single i 1) (Pi.single i 1) := by
    intro i j
    have h := hinv i (Pi.single i 1) (Pi.single j 1)
    have e1 : ∑ k, (C.cartan i k : ℝ) * (Pi.single i (1 : ℝ) : I → ℝ) k = 2 := by
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, mul_one, C.cartan_diag]
      norm_num
    have e2 : ∑ k, (C.cartan i k : ℝ) * (Pi.single j (1 : ℝ) : I → ℝ) k = C.cartan i j := by
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]
    rw [e1, e2] at h
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
    linarith
  -- with `c i = B(α_i, α_i) / 2`: `c i * d j = c j * d i` when `a i j ≠ 0`
  have h2 : ∀ i j, C.cartan i j ≠ 0 →
      B (Pi.single i 1) (Pi.single i 1) * C.d j = B (Pi.single j 1) (Pi.single j 1) * C.d i := by
    intro i j hij
    have hs : (C.d i : ℝ) * (C.cartan i j : ℝ) = (C.d j : ℝ) * (C.cartan j i : ℝ) := by
      exact_mod_cast C.symm i j
    have h3 := h1 i j
    have h4 := h1 j i
    rw [hsymm (Pi.single j 1) (Pi.single i 1)] at h4
    have hij' : (C.cartan i j : ℝ) ≠ 0 := by exact_mod_cast hij
    apply mul_left_cancel₀ hij'
    calc (C.cartan i j : ℝ) * (B (Pi.single i 1) (Pi.single i 1) * C.d j)
        = C.d j * ((C.cartan i j : ℝ) * B (Pi.single i 1) (Pi.single i 1)) := by ring
      _ = C.d j * ((C.cartan j i : ℝ) * B (Pi.single j 1) (Pi.single j 1)) := by rw [← h3, h4]
      _ = (C.d j * (C.cartan j i : ℝ)) * B (Pi.single j 1) (Pi.single j 1) := by ring
      _ = (C.cartan i j : ℝ) * (B (Pi.single j 1) (Pi.single j 1) * C.d i) := by rw [← hs]; ring
  -- the proportion is the same at all indices
  have h5 : ∀ k, B (Pi.single k 1) (Pi.single k 1) * C.d i₀ =
      B (Pi.single i₀ 1) (Pi.single i₀ 1) * C.d k := by
    have hS := hind (Finset.univ.filter fun k => B (Pi.single k 1) (Pi.single k 1) * C.d i₀ =
      B (Pi.single i₀ 1) (Pi.single i₀ 1) * C.d k) ⟨i₀, by simp⟩ ?_
    · intro k
      have := Finset.mem_univ k
      rw [← hS] at this
      exact (Finset.mem_filter.mp this).2
    · intro k hk l hl
      by_contra hkl
      apply hl
      have hk' := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
      have h6 := h2 k l hkl
      apply mul_left_cancel₀ (hd k).ne'
      calc (C.d k : ℝ) * (B (Pi.single l 1) (Pi.single l 1) * C.d i₀)
          = (B (Pi.single l 1) (Pi.single l 1) * C.d k) * C.d i₀ := by ring
        _ = (B (Pi.single k 1) (Pi.single k 1) * C.d l) * C.d i₀ := by rw [h6]
        _ = (B (Pi.single k 1) (Pi.single k 1) * C.d i₀) * C.d l := by ring
        _ = (B (Pi.single i₀ 1) (Pi.single i₀ 1) * C.d k) * C.d l := by rw [hk']
        _ = (C.d k : ℝ) * (B (Pi.single i₀ 1) (Pi.single i₀ 1) * C.d l) := by ring
  refine ⟨B (Pi.single i₀ 1) (Pi.single i₀ 1) / (2 * C.d i₀), fun β γ => ?_⟩
  have h7 : ∀ i j, B (Pi.single i 1) (Pi.single j 1) =
      B (Pi.single i₀ 1) (Pi.single i₀ 1) / (2 * C.d i₀) * ((C.d i : ℝ) * (C.cartan i j : ℝ)) := by
    intro i j
    have h8 := h1 i j
    have h9 : B (Pi.single i 1) (Pi.single i 1) =
        B (Pi.single i₀ 1) (Pi.single i₀ 1) * C.d i / C.d i₀ := by
      rw [eq_div_iff (hd i₀).ne']
      exact h5 i
    have h11 : B (Pi.single i 1) (Pi.single j 1) =
        (C.cartan i j : ℝ) * B (Pi.single i 1) (Pi.single i 1) / 2 := by linarith
    rw [h11, h9]
    have hd0 := (hd i₀).ne'
    field_simp
  have h10 : B β γ = ∑ i, ∑ j, β i * B (Pi.single i 1) (Pi.single j 1) * γ j := by
    conv_lhs => rw [← Matrix.toBilin'_toMatrix' B]
    rw [Matrix.toBilin'_apply']
    simp only [dotProduct, mulVec, LinearMap.BilinForm.toMatrix'_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h10, realForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h7]
  ring

/-! ### Fundamental weights -/

section Fundamental

variable [DecidableEq I]

/-- The element `ϖ` has `(ϖ, α_j) = δ_ij d i` for all `j` exactly when its pairings with the
simple coroots are `⟨ϖ, α_j^∨⟩ = δ_ij`. -/
theorem fundamental_iff_coroot (i : I) (ϖ : I → ℝ) :
    (∀ j, C.realForm ϖ (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0) ↔
      ∀ j, ∑ k, (C.cartan j k : ℝ) * ϖ k = if i = j then 1 else 0 := by
  refine forall_congr' fun j => ?_
  rw [realForm_single_right]
  have hd : (C.d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos j).ne'
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
    exact ⟨fun h => mul_left_cancel₀ hd (by rw [h, mul_one]), fun h => by rw [h, mul_one]⟩
  · rw [if_neg h, if_neg h]
    exact ⟨fun h' => (mul_eq_zero.mp h').resolve_left hd, fun h' => by rw [h', mul_zero]⟩

/-- An element of the real span of the simple roots is determined by its pairings with the
simple coroots when the Cartan matrix is invertible. -/
theorem eq_of_coroot_eq (hdet : C.cartan.det ≠ 0) {x y : I → ℝ}
    (h : ∀ j, ∑ k, (C.cartan j k : ℝ) * x k = ∑ k, (C.cartan j k : ℝ) * y k) : x = y := by
  have hdetA : (C.cartan.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  exact Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetA)) (funext h)

/-- When the Cartan matrix is invertible, for each `i` there is exactly one element `ϖ` with
`(ϖ, α_j) = δ_ij d i` for all `j`: the `i`-th fundamental weight. -/
theorem existsUnique_fundamental (hdet : C.cartan.det ≠ 0) (i : I) :
    ∃! ϖ : I → ℝ, ∀ j, C.realForm ϖ (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0 := by
  have hdetA : (C.cartan.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  have hunit : IsUnit (C.cartan.map (Int.cast : ℤ → ℝ)).det := isUnit_iff_ne_zero.mpr hdetA
  have hex : ∀ j, C.realForm ((C.cartan.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ Pi.single i 1)
      (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0 := by
    rw [fundamental_iff_coroot]
    intro j
    have h := congrFun (Matrix.mulVec_mulVec (Pi.single i (1 : ℝ))
      (C.cartan.map (Int.cast : ℤ → ℝ)) (C.cartan.map (Int.cast : ℤ → ℝ))⁻¹) j
    rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, Pi.single_apply] at h
    have h' : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by simp only [eq_comm]
    rw [← h']
    exact h
  refine ⟨_, hex, fun ϖ hϖ => eq_of_coroot_eq C hdet fun j => ?_⟩
  rw [(fundamental_iff_coroot C i ϖ).mp hϖ j, (fundamental_iff_coroot C i _).mp hex j]

/-- The pairings of a combination `∑ i, n i • ϖ_i` of fundamental weights with the simple
coroots are its coefficients. -/
theorem coroot_sum_zsmul {ϖ : I → I → ℝ}
    (hϖ : ∀ i j, C.realForm (ϖ i) (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0)
    (n : I → ℤ) (j : I) : ∑ k, (C.cartan j k : ℝ) * (∑ i, n i • ϖ i) k = n j := by
  have h1 : ∀ k, (∑ i, n i • ϖ i) k = ∑ i, (n i : ℝ) * ϖ i k := fun k => by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, zsmul_eq_mul]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ i, ∑ k, (C.cartan j k : ℝ) * ((n i : ℝ) * ϖ i k) =
      (n i : ℝ) * if i = j then 1 else 0 := fun i => by
    rw [← (fundamental_iff_coroot C i (ϖ i)).mp (hϖ i) j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- On combinations of fundamental weights the form, multiplied by the determinant of the
Cartan matrix, is `CartanDatum.scaledWeightForm` of the coefficients. -/
theorem realForm_sum_zsmul_mul_index {ϖ : I → I → ℝ}
    (hϖ : ∀ i j, C.realForm (ϖ i) (Pi.single j 1) = if i = j then (C.d i : ℝ) else 0)
    (x y : I → ℤ) :
    C.realForm (∑ i, x i • ϖ i) (∑ i, y i • ϖ i) * (C.index : ℝ) = C.scaledWeightForm x y := by
  set u := ∑ i, x i • ϖ i with hu
  set w := ∑ i, y i • ϖ i with hw
  have hadj : ∀ i m, ∑ j, (C.cartan.adjugate i j : ℝ) * (C.cartan j m : ℝ) =
      if i = m then (C.cartan.det : ℝ) else 0 := by
    intro i m
    have h := congrFun (congrFun (Matrix.adjugate_mul C.cartan) i) m
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at h
    exact_mod_cast h
  have hy : ∀ j, (y j : ℝ) = ∑ m, (C.cartan j m : ℝ) * w m := fun j =>
    (coroot_sum_zsmul C hϖ y j).symm
  have hx : ∀ i, (x i : ℝ) = ∑ k, (C.cartan i k : ℝ) * u k := fun i =>
    (coroot_sum_zsmul C hϖ x i).symm
  have hkey : ∀ i, ∑ j, (C.cartan.adjugate i j : ℝ) * (y j : ℝ) = (C.cartan.det : ℝ) * w i := by
    intro i
    simp only [hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m, ∑ j, (C.cartan.adjugate i j : ℝ) * ((C.cartan j m : ℝ) * w m) =
        (if i = m then (C.cartan.det : ℝ) else 0) * w m := fun m => by
      rw [← hadj i m, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hcast : (C.scaledWeightForm x y : ℝ) =
      ∑ i, ∑ j, (x i : ℝ) * ((C.d i : ℝ) * (C.cartan.adjugate i j : ℝ)) * (y j : ℝ) := by
    rw [scaledWeightForm_eq_sum]
    push_cast
    rfl
  rw [hcast, realForm_comm, realForm_eq_sum_coroot, index, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ j, (x i : ℝ) * ((C.d i : ℝ) * (C.cartan.adjugate i j : ℝ)) * (y j : ℝ) =
      (x i : ℝ) * (C.d i : ℝ) * ∑ j, (C.cartan.adjugate i j : ℝ) * (y j : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hkey, hx i]
  ring

end Fundamental

end CartanDatum

end QuantumGroup
