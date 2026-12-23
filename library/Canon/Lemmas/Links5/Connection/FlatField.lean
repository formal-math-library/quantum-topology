import Canon.Lemmas.Links5.Connection.BackwardOrbit
import Canon.Lemmas.Links5.Connection.PathMatrix
import Canon.Lemmas.Published5.ConnectionStrings
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Flat fields of two connections

A family of matrices between the parallel vertical edges of two connections may be put before a cell
of the second connection or after a cell of the first one. Both maps multiply the weighted
Hilbert–Schmidt norm by the same constant, so a bounded sequence of such families, each of which
comes from the next one by a pair of cells, consists of flat fields.

## Main definitions

* `Links5.familyCore`: the weighted Hilbert–Schmidt inner product of families of matrices.
* `Links5.beforeCell`, `Links5.afterCell`: the two maps.

## Main results

* `Links5.flat_symm`: flatness may be read from both sides.
* `Links5.inner_beforeCell`, `Links5.inner_afterCell`: the norms.
* `Links5.beforeCell_eq_afterCell`: the terms of a bounded sequence are flat.
-/

open scoped Matrix ComplexConjugate ComplexOrder

noncomputable section

namespace Links5

open Published5

/-- The weighted Hilbert–Schmidt inner product of families of matrices. -/
abbrev familyCore {I J : Type} [Fintype I] [Fintype J] {A B : I → J → Type} [∀ i j, Fintype (A i j)]
    [∀ i j, Fintype (B i j)] (r : I → J → ℝ) (hr : ∀ i j, 0 < r i j) :
    InnerProductSpace.Core ℂ (∀ i j, Matrix (A i j) (B i j) ℂ) where
  inner x y := ∑ i, ∑ j, r i j * ((x i j)ᴴ * y i j).trace
  conj_inner_symm x y := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  re_inner_nonneg x := (Complex.nonneg_iff.1 (Finset.sum_nonneg fun i _ => Finset.sum_nonneg
    fun j _ => mul_nonneg (Complex.zero_le_real.2 (hr i j).le)
      (Matrix.posSemidef_conjTranspose_mul_self (x i j)).trace_nonneg)).1
  add_left x y z := by
    simp only [Pi.add_apply, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, mul_add,
      Finset.sum_add_distrib]
  smul_left x y c := by
    simp only [Pi.smul_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
      Finset.mul_sum, smul_eq_mul, Complex.star_def, mul_left_comm]
  definite x h := by
    have h1 : ∀ i j, 0 ≤ (r i j : ℂ) * ((x i j)ᴴ * x i j).trace := fun i j =>
      mul_nonneg (Complex.zero_le_real.2 (hr i j).le)
        (Matrix.posSemidef_conjTranspose_mul_self (x i j)).trace_nonneg
    funext i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => h1 i j).1 h i (Finset.mem_univ i)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 i j).1 h2 j (Finset.mem_univ j)
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1
      ((mul_eq_zero.1 h3).resolve_left (Complex.ofReal_ne_zero.2 (hr i j).ne'))

variable {K L : PointedGraph} {α β : Connection K L}

/-- **Flatness may be read from both sides.** -/
theorem flat_symm {c c' : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ}
    (h : ∀ x w, whisker (K.Edge x) c' w * α.matrix x w = β.matrix x w * amplify L.Edge (c x) w)
    (y : K.Vertex) (z : L.Vertex) :
    whisker (K.Edge y) c z * α.matrix y z = β.matrix y z * amplify L.Edge (c' y) z := by
  have h' : ∀ x w, (β.matrix x w)ᴴ * whisker (K.Edge x) c' w =
      amplify L.Edge (c x) w * (α.matrix x w)ᴴ := fun x w => by
    rw [← Matrix.mul_one (whisker (K.Edge x) c' w), ← α.matrix_mul_conjTranspose,
      ← Matrix.mul_assoc (whisker (K.Edge x) c' w), h, Matrix.mul_assoc, ← Matrix.mul_assoc,
      β.conjTranspose_mul_matrix, Matrix.one_mul]
  ext ⟨x, k, f⟩ ⟨w, e, l⟩
  have h1 := congrFun (congrFun (h' x w) ⟨z, f, L.rev l⟩) ⟨y, K.rev k, e⟩
  rw [mul_whisker_apply, amplify_mul_apply] at h1
  have h2 : ∀ {γ : Connection K L} (m : γ.Edge y w) (m' : γ.Edge x z),
      (γ.matrix x w)ᴴ ⟨z, m', L.rev l⟩ ⟨y, K.rev k, m⟩ =
        √(K.weight y * L.weight z / (K.weight x * L.weight w)) * γ.val k m m' l :=
    fun {γ} m m' => (congrArg conj (γ.val_rev k m m' l)).trans (by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_conj])
  simp only [h2] at h1
  rw [whisker_mul_apply, mul_amplify_apply]
  have h3 : (√(K.weight y * L.weight z / (K.weight x * L.weight w)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (div_pos (mul_pos (K.weight_pos y) (L.weight_pos z))
      (mul_pos (K.weight_pos x) (L.weight_pos w)))).ne'
  refine mul_left_cancel₀ h3 ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · exact Finset.sum_congr rfl fun e' _ => mul_left_comm _ _ _
  · exact Finset.sum_congr rfl fun f' _ => mul_assoc _ _ _

variable (α β)

/-- The matrices between the vertical edges of two connections, before a cell of the second one. -/
def beforeCell : (∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ) →ₗ[ℂ]
    ∀ x w, Matrix (Prolong (K.Edge x) β.Edge w) (Prolong (α.Edge x) L.Edge w) ℂ where
  toFun c x w := β.matrix x w * amplify L.Edge (c x) w
  map_add' c d := funext fun x => funext fun w => by
    rw [Pi.add_apply, amplify_add, Matrix.mul_add]
    rfl
  map_smul' r c := funext fun x => funext fun w => by
    rw [Pi.smul_apply, amplify_smul, Matrix.mul_smul]
    rfl

/-- The matrices between the vertical edges of two connections, after a cell of the first one. -/
def afterCell : (∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ) →ₗ[ℂ]
    ∀ x w, Matrix (Prolong (K.Edge x) β.Edge w) (Prolong (α.Edge x) L.Edge w) ℂ where
  toFun c x w := whisker (K.Edge x) c w * α.matrix x w
  map_add' c d := funext fun x => funext fun w => by
    rw [whisker_add, Matrix.add_mul]
    rfl
  map_smul' r c := funext fun x => funext fun w => by
    rw [whisker_smul, Matrix.smul_mul]
    rfl

/-- The inner product of families of matrices that belong to pairs of vertices. -/
abbrev core (A B : K.Vertex → L.Vertex → Type) [∀ x z, Fintype (A x z)] [∀ x z, Fintype (B x z)] :
    InnerProductSpace.Core ℂ (∀ x z, Matrix (A x z) (B x z) ℂ) :=
  familyCore (fun x z => K.weight x * L.weight z) fun x z =>
    mul_pos (K.weight_pos x) (L.weight_pos z)

theorem inner_beforeCell (c : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ) :
    (core (fun x w => Prolong (K.Edge x) β.Edge w) fun x w => Prolong (α.Edge x) L.Edge w).inner
      (beforeCell α β c) (beforeCell α β c) = L.norm * (core β.Edge α.Edge).inner c c := by
  have h : ∀ x w, (beforeCell α β c x w)ᴴ * beforeCell α β c x w =
      amplify L.Edge (fun z => (c x z)ᴴ * c x z) w := fun x w => by
    show (β.matrix x w * amplify L.Edge (c x) w)ᴴ * (β.matrix x w * amplify L.Edge (c x) w) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (β.matrix x w)ᴴ,
      β.conjTranspose_mul_matrix, Matrix.one_mul, amplify_conjTranspose, amplify_mul]
  show ∑ x, ∑ w, _ = _ * ∑ x, ∑ z, _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [h, matrix_trace_amplify, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (L.sum_weight z)
  push_cast at h2 ⊢
  calc _ = K.weight x * ((c x z)ᴴ * c x z).trace *
        ∑ w, (Fintype.card (L.Edge z w) : ℂ) * L.weight w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by
        rw [h2]
        ring

theorem inner_afterCell (c : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ) :
    (core (fun x w => Prolong (K.Edge x) β.Edge w) fun x w => Prolong (α.Edge x) L.Edge w).inner
      (afterCell α β c) (afterCell α β c) = K.norm * (core β.Edge α.Edge).inner c c := by
  have h : ∀ x w, ((afterCell α β c x w)ᴴ * afterCell α β c x w).trace =
      ∑ y, Fintype.card (K.Edge x y) * ((c y w)ᴴ * c y w).trace := fun x w => by
    show ((whisker (K.Edge x) c w * α.matrix x w)ᴴ *
      (whisker (K.Edge x) c w * α.matrix x w)).trace = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc, α.matrix_mul_conjTranspose, Matrix.mul_one, whisker_conjTranspose,
      ← whisker_mul, matrix_trace_whisker]
  show ∑ x, ∑ w, _ = _ * ∑ y, ∑ w, _
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := K.Vertex)) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (K.sum_weight y)
  push_cast at h2 ⊢
  calc _ = L.weight w * ((c y w)ᴴ * c y w).trace *
        ∑ x, (Fintype.card (K.Edge y x) : ℂ) * K.weight x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.card_congr (PointedGraph.revEquiv x y)]
        ring
    _ = _ := by
        rw [h2]
        ring

variable {α β}

/-- The matrix of a cell system with a matrix between vertical edges in the middle. -/
theorem inner_beforeCell_afterCell {c d : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ}
    (h : ∀ x z f e, L.norm * L.weight z * c x z f e = ∑ w, L.weight w * ∑ l : L.Edge z w,
      ((β.matrix x w)ᴴ * (whisker (K.Edge x) d w * α.matrix x w)) ⟨z, f, l⟩ ⟨z, e, l⟩)
    (b : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ) :
    (core (fun x w => Prolong (K.Edge x) β.Edge w) fun x w => Prolong (α.Edge x) L.Edge w).inner
      (beforeCell α β b) (afterCell α β d) = L.norm * (core β.Edge α.Edge).inner b c := by
  show ∑ x, ∑ w, _ = _ * ∑ x, ∑ z, _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ w, ((beforeCell α β b x w)ᴴ * afterCell α β d x w).trace =
      ∑ z, ∑ e, ∑ l : L.Edge z w, ∑ f, conj (b x z f e) *
        ((β.matrix x w)ᴴ * (whisker (K.Edge x) d w * α.matrix x w)) ⟨z, f, l⟩ ⟨z, e, l⟩ := by
    intro w
    show ((β.matrix x w * amplify L.Edge (b x) w)ᴴ *
      (whisker (K.Edge x) d w * α.matrix x w)).trace = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, amplify_conjTranspose, Matrix.trace,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun l _ => ?_
    exact amplify_mul_apply (fun z => (b x z)ᴴ) w _ z e l _
  have h2 : ∀ z, ((b x z)ᴴ * c x z).trace = ∑ e, ∑ f, conj (b x z f e) * c x z f e := fun z => rfl
  simp only [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_comm (s := Finset.univ (α := L.Edge z _))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  calc _ = K.weight x * conj (b x z f e) * ∑ w, L.weight w * ∑ l : L.Edge z w,
        ((β.matrix x w)ᴴ * (whisker (K.Edge x) d w * α.matrix x w)) ⟨z, f, l⟩ ⟨z, e, l⟩ := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring
    _ = _ := by
        rw [← h]
        push_cast
        ring

/-- **Bounded matrices between vertical edges that come from each other by cells are flat.** -/
theorem beforeCell_eq_afterCell {c : ℕ → ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ}
    (h : ∀ n x z f e, L.norm * L.weight z * c n x z f e = ∑ w, L.weight w * ∑ l : L.Edge z w,
      ((β.matrix x w)ᴴ * (whisker (K.Edge x) (c (n + 1)) w * α.matrix x w)) ⟨z, f, l⟩ ⟨z, e, l⟩)
    {R : ℝ} (hR : ∀ n x z f e, ‖c n x z f e‖ ≤ R) (n : ℕ) :
    beforeCell α β (c n) = afterCell α β (c (n + 1)) := by
  by_cases he : ∃ x z, Nonempty (α.Edge x z)
  · obtain ⟨x₀, z₀, ⟨e₀⟩⟩ := he
    refine eq_of_backwardOrbit (core β.Edge α.Edge)
      (core (fun x w => Prolong (K.Edge x) β.Edge w) fun x w => Prolong (α.Edge x) L.Edge w)
      (beforeCell α β) (afterCell α β) L.norm_pos (inner_beforeCell α β)
      (fun x => α.norm_eq e₀ ▸ inner_afterCell α β x) (fun n => inner_beforeCell_afterCell (h n))
      (R := ∑ x, ∑ z, K.weight x * L.weight z * ∑ _e : α.Edge x z, ∑ _f : β.Edge x z, R * R)
      (fun n => ?_) n
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (K.weight_pos x) (L.weight_pos z))]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)))
      (mul_pos (K.weight_pos x) (L.weight_pos z)).le
    rw [norm_mul]
    refine (congrArg (· * _) (norm_star (c n x z f e))).trans_le ?_
    exact mul_le_mul (hR n x z f e) (hR n x z f e) (norm_nonneg _)
      ((norm_nonneg _).trans (hR n x z f e))
  · funext x w
    ext p ⟨z, e, l⟩
    exact absurd ⟨x, z, ⟨e⟩⟩ he

end Links5
