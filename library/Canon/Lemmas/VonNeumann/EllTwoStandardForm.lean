/-
The standard form of all operators on `ℓ²` of an index set.
-/
import Canon.Lemmas.VonNeumann.EllTwoSplit
import Mathlib.Analysis.Matrix.Order

/-!
# The standard form of all operators on `ℓ²(X)`

The bounded operators on `ℓ²(X)` act on the Hilbert–Schmidt operators, written as matrices in
`ℓ²(X × X)`, on the left. The conjugation is the adjoint and the cone consists of the positive
ones. No countability is assumed.

## Main definitions

* `VonNeumannAlgebra.EllTwo.standard`: the standard form, with `standard_rep` and `standard_right`.
-/

open GroupVonNeumann Filter Topology MulOpposite TomitaTakesaki
open scoped InnerProductSpace ComplexOrder MatrixOrder

noncomputable section

namespace VonNeumannAlgebra.EllTwo

variable (X : Type)

/-- The adjoint of a square-summable matrix. -/
def flipConj : GroupL2 (X × X) ≃ₗᵢ⋆[ℂ] GroupL2 (X × X) :=
  (lpReindex (Equiv.prodComm X X)).trans (conj (X × X))

/-- The positive matrices: the quadratic form of the matrix is nonnegative. -/
def positiveCone : Set (GroupL2 (X × X)) :=
  {ξ | ∀ u : GroupL2 X, 0 ≤ ⟪pairing (Equiv.refl _) u (conj X u), ξ⟫_ℂ}

variable {X}

theorem flipConj_apply (ξ : GroupL2 (X × X)) (p : X × X) :
    flipConj X ξ p = starRingEnd ℂ (ξ (p.2, p.1)) := rfl

theorem flipConj_flipConj (ξ : GroupL2 (X × X)) : flipConj X (flipConj X ξ) = ξ :=
  lp.ext (funext fun p => by rw [flipConj_apply, flipConj_apply, Complex.conj_conj])

theorem flipConj_pairing (u v : GroupL2 X) :
    flipConj X (pairing (Equiv.refl _) u v) =
      pairing (Equiv.refl _) (conj X v) (conj X u) :=
  lp.ext (funext fun p => by
    rw [flipConj_apply, pairing_apply, pairing_apply, map_mul, mul_comm]
    rfl)

theorem pairing_prodComm (u v : GroupL2 X) :
    pairing (Equiv.prodComm X X) v u = pairing (Equiv.refl _) u v :=
  lp.ext (funext fun _ => mul_comm _ _)

theorem amp_prodComm_pairing (T : GroupL2 X →L[ℂ] GroupL2 X) (u v : GroupL2 X) :
    amp (Equiv.prodComm X X) T (pairing (Equiv.refl _) u v) = pairing (Equiv.refl _) u (T v) := by
  rw [← pairing_prodComm, amp_pairing, pairing_prodComm]

/-- The action on the second factor is the adjoint of that on the first. -/
theorem amp_prodComm_transpose (a : GroupL2 X →L[ℂ] GroupL2 X) :
    amp (Equiv.prodComm X X) (transpose (conj X) a) =
      transpose (flipConj X) (amp (Equiv.refl _) a) := by
  refine ContinuousLinearMap.ext_on (dense_span_pairing (Equiv.refl (X × X))) ?_
  rintro _ ⟨⟨u, v⟩, rfl⟩
  rw [amp_prodComm_pairing, transpose_apply, transpose_apply, flipConj_pairing, ← map_star,
    amp_pairing, flipConj_pairing, conj_conj]

/-- Matrices in the cone are self-adjoint. -/
theorem apply_swap {ξ : GroupL2 (X × X)} (hξ : ξ ∈ positiveCone X) (p q : X) :
    starRingEnd ℂ (ξ (p, q)) = ξ (q, p) := by
  have h : ∀ b : ℂ, (ξ (p, p) + b * ξ (p, q) + starRingEnd ℂ b * ξ (q, p) +
      starRingEnd ℂ b * b * ξ (q, q)).im = 0 := fun b => by
    convert (Complex.nonneg_iff.1 (hξ (delta p + b • delta q))).2.symm using 2
    simp only [map_add, map_smulₛₗ, conj_delta, LinearMap.add_apply, LinearMap.smul_apply,
      pairing_delta, inner_add_left, inner_smul_left, inner_delta_left, Equiv.refl_apply,
      RingHom.id_apply, Complex.conj_conj]
    ring
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have hi := h Complex.I
  simp at h0 h1 hm hi
  apply Complex.ext <;> simp <;> linarith

/-- Matrices in the cone give positive semidefinite finite blocks. -/
theorem posSemidef_block {ξ : GroupL2 (X × X)} (hξ : ξ ∈ positiveCone X) (F : Finset X) :
    (Matrix.of fun i j : F => ξ (i.1, j.1)).PosSemidef := by
  classical
  have key : ∀ x : F → ℂ, 0 ≤ star x ⬝ᵥ (Matrix.of fun i j : F => ξ (i.1, j.1)).mulVec x := by
    intro x
    convert hξ (∑ i, x i • delta i.1) using 1
    simp only [map_sum, map_smulₛₗ, conj_delta, LinearMap.sum_apply, LinearMap.smul_apply,
      pairing_delta, sum_inner, inner_smul_left, inner_delta_left, Equiv.refl_apply,
      dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
      RingHom.id_apply, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  exact .of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => apply_swap hξ j.1 i.1) key

/-- The cone is self-dual. -/
theorem positiveCone_eq :
    positiveCone X = {ξ | ∀ η ∈ positiveCone X, 0 ≤ ⟪ξ, η⟫_ℂ} := by
  classical
  ext ξ
  refine ⟨fun hξ η hη => ?_, fun h u => ?_⟩
  · have hF : Tendsto (fun F : Finset X => F ×ˢ F) atTop atTop :=
      tendsto_atTop_atTop.2 fun S => ⟨S.image Prod.fst ∪ S.image Prod.snd, fun F hF p hp =>
        Finset.mem_product.2 ⟨hF (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
          hF (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩⟩
    refine ge_of_tendsto (Tendsto.comp (lp.hasSum_inner (𝕜 := ℂ) ξ η) hF)
      (Eventually.of_forall fun F => ?_)
    set A := Matrix.of fun i j : F => ξ (i.1, j.1)
    set B := Matrix.of fun i j : F => η (i.1, j.1)
    have hA : A.PosSemidef := posSemidef_block hξ F
    have hB : B.PosSemidef := posSemidef_block hη F
    have hS : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
    have hpos := (hB.mul_mul_conjTranspose_same (CFC.sqrt A)).trace_nonneg
    rw [hS.isHermitian.eq, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      Matrix.trace_mul_comm] at hpos
    convert hpos using 1
    simp only [Function.comp_apply, Finset.sum_product, Matrix.trace, Matrix.diag,
      Matrix.mul_apply]
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ⟪ξ (i.1, j.1), η (i.1, j.1)⟫_ℂ = η (i.1, j.1) * ξ (j.1, i.1)
    rw [RCLike.inner_apply, apply_swap hξ]
  · have h1 : pairing (Equiv.refl _) u (conj X u) ∈ positiveCone X := fun v => by
      rw [inner_pairing, inner_map_map_antiunitary, ← inner_conj_symm u v, mul_comm]
      exact (Complex.zero_le_real.2 (Complex.normSq_nonneg _)).trans_eq (Complex.normSq_eq_conj_mul_self)
    have h2 := h _ h1
    rw [← inner_conj_symm]
    exact (Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 h2).2.symm).symm ▸ h2

/-- Two operators on different factors commute. -/
theorem amp_mul_amp_prodComm (x y : GroupL2 X →L[ℂ] GroupL2 X) :
    amp (Equiv.prodComm X X) y * amp (Equiv.refl _) x =
      amp (Equiv.refl _) x * amp (Equiv.prodComm X X) y := by
  refine ContinuousLinearMap.ext_on (dense_span_pairing (Equiv.refl (X × X))) ?_
  rintro _ ⟨⟨u, v⟩, rfl⟩
  show amp _ y (amp _ x _) = amp _ x (amp _ y _)
  rw [amp_pairing, amp_prodComm_pairing, amp_prodComm_pairing, amp_pairing]

/-- The left action. -/
def leftAction (X : Type) : (allOperators (GroupL2 X)).toStarSubalgebra →⋆ₐ[ℂ]
    (GroupL2 (X × X) →L[ℂ] GroupL2 (X × X)) :=
  (amp (Equiv.refl (X × X))).comp (allOperators (GroupL2 X)).toStarSubalgebra.subtype

/-- The right action. -/
def rightAction (X : Type) : (allOperators (GroupL2 X)).toStarSubalgebra →⋆ₐ[ℂ]
    (GroupL2 (X × X) →L[ℂ] GroupL2 (X × X))ᵐᵒᵖ where
  toFun y := op (amp (Equiv.prodComm X X) (transpose (conj X) y.1))
  map_one' := by simp [transpose_one conj_conj]
  map_mul' x y := by simp [transpose_mul conj_conj]
  map_zero' := by simp
  map_add' x y := by simp
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, transpose_one conj_conj]
  map_star' x := by simp [transpose_star conj_conj, map_star]

/-- Everything on `ℓ²(∅)` is equal. -/
theorem subsingleton_of_isEmpty {R : Type} [IsEmpty R] :
    Subsingleton (GroupL2 R →L[ℂ] GroupL2 R) :=
  ⟨fun _ _ => ext_delta fun r => isEmptyElim r⟩

variable (X) in
/-- **The standard form of all operators on `ℓ²(X)`**, on the square-summable matrices. -/
def standard : StandardForm (allOperators (GroupL2 X)) where
  space := GroupL2 (X × X)
  rep := leftAction X
  rep_injective := by
    rcases isEmpty_or_nonempty X with h | h
    · exact fun x y _ => Subtype.ext (subsingleton_of_isEmpty.elim _ _)
    · exact fun x y e => Subtype.ext (amp_injective _ e)
  rep_normal := isNormalMap_amp _ _
  mem_range_rep z hz := by
    rcases isEmpty_or_nonempty X with h | h
    · exact ⟨1, subsingleton_of_isEmpty.elim _ _⟩
    · obtain ⟨y, hy⟩ := exists_amp_swap_eq (Equiv.prodComm X X) z fun x => hz _ fun g hg => by
        obtain ⟨w, rfl⟩ := hg
        exact (amp_mul_amp_prodComm w.1 x).symm
      refine ⟨⟨y, mem_allOperators _⟩, ?_⟩
      rw [← hy]
      rfl
  J := flipConj X
  J_J := flipConj_flipConj
  cone := positiveCone X
  cone_eq := positiveCone_eq
  right := rightAction X
  right_apply y ξ := by
    show amp _ (transpose (conj X) y.1) ξ = flipConj X (amp _ (star y.1) (flipConj X ξ))
    rw [amp_prodComm_transpose, transpose_apply, map_star]
  right_normal := by
    classical
    refine isNormalMap_of_entry _ (fun y => (norm_amp_le _ _).trans (norm_transpose_le _))
      fun r s y => ?_
    show Tendsto (fun w : (allOperators (GroupL2 X)).toStarSubalgebra =>
      entry (amp (Equiv.prodComm X X) (transpose (conj X) w.1)) r s) _ _
    simp only [entry_amp, entry_transpose]
    show Tendsto _ _ (𝓝 (entry (amp (Equiv.prodComm X X) (transpose (conj X) y.1)) r s))
    simp only [entry_amp, entry_transpose]
    split_ifs
    exacts [tendsto_entry _ _ y, tendsto_const_nhds]
  mem_commutant z := by
    refine ⟨fun hz => ?_, ?_⟩
    · rcases isEmpty_or_nonempty X with h | h
      · exact ⟨1, subsingleton_of_isEmpty.elim _ _⟩
      · obtain ⟨y, hy⟩ := exists_amp_swap_eq (Equiv.refl (X × X)) z fun x =>
          hz _ ⟨⟨x, mem_allOperators _⟩, rfl⟩
        refine ⟨⟨transpose (conj X) y, mem_allOperators _⟩, ?_⟩
        show amp _ (transpose (conj X) (transpose (conj X) y)) = z
        rw [transpose_transpose conj_conj, ← hy]
        rfl
    · rintro ⟨y, rfl⟩ g ⟨x, rfl⟩
      exact (amp_mul_amp_prodComm x.1 _).symm
  right_of_mem_center c hc := by
    obtain ⟨a, ha⟩ := exists_eq_smul_one_of_commute_rankOne c.1 fun x y =>
      mem_commutant_iff.1 hc _ (mem_allOperators _)
    have hca : c = algebraMap ℂ _ a := Subtype.ext (by
      rw [ha, Algebra.algebraMap_eq_smul_one]
      rfl)
    rw [hca, AlgHomClass.commutes, AlgHomClass.commutes]
    rfl
  J_of_mem_cone ξ hξ := lp.ext (funext fun p => by rw [flipConj_apply, apply_swap hξ])
  mul_right_mem_cone a ξ hξ u := by
    show 0 ≤ ⟪_, amp (Equiv.refl _) a.1
      (amp (Equiv.prodComm X X) (transpose (conj X) (star a.1)) ξ)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star (amp (Equiv.refl (X × X))), ← map_star (amp (Equiv.prodComm X X)),
      ← transpose_star conj_conj, star_star, amp_pairing,
      amp_prodComm_pairing, transpose_apply, conj_conj]
    exact hξ _

/-- The left action of the standard form. -/
@[simp]
theorem standard_rep (x : (allOperators (GroupL2 X)).toStarSubalgebra) :
    (standard X).rep x = amp (Equiv.refl (X × X)) x.1 := rfl

/-- The right action of the standard form. -/
@[simp]
theorem standard_right (y : (allOperators (GroupL2 X)).toStarSubalgebra) :
    (standard X).right y = op (amp (Equiv.prodComm X X) (transpose (conj X) y.1)) := rfl

end VonNeumannAlgebra.EllTwo

end
