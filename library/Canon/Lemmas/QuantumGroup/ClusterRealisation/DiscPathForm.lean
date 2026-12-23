import Canon.Lemmas.QuantumGroup.ClusterTrianglePaths
import Canon.QuantumGroup.ClusterRealisation

/-!
# The form of the `D_n`-quiver on the paths

The exchange form of the `D_n`-quiver pulls back to the two triangles of the punctured disc, where
the exponent of an initial piece of a path is the indicator of a straight segment.  This gives the
values of the form on pieces of two paths on the same side and on opposite sides.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein
open QuantumGroup.ClusterTriangle

variable {n : ℕ}

/-- The coordinates of a vertex of a triangle. -/
def coords {m : ℕ} (p : TriangleVertex m) : ℤ × ℤ := (p.x, p.y)

/-- The exchange matrix of a triangle is the kernel of the triangle in coordinates. -/
theorem triangleMatrix_eq_kernel {m : ℕ} (p r : TriangleVertex m) :
    triangleMatrix m p r = kernel m (coords p) (coords r) := by
  have key : ∀ a b : TriangleVertex m, triangleArrow a b =
      stepA (coords a) (coords b) + stepB m (coords a) (coords b) +
        stepC (coords a) (coords b) := fun a b => by
    have := a.sum_eq
    have := b.sum_eq
    simp only [triangleArrow, coords, stepA_mk, stepB_mk, stepC_mk]
    (repeat' split) <;> omega
  simp only [triangleMatrix_apply, key, kernel]
  ring

/-- The form of the disc is the sum of the forms of its two triangles on the pull-backs. -/
theorem form_discMatrix (a b : DiscVertex n → ℤ) :
    quiverForm (discMatrix n) a b =
      ∑ t : Bool, quiverForm (triangleMatrix (n + 1)) (fun p => a (discLabel n t p))
        (fun p => b (discLabel n t p)) := by
  rw [discMatrix, ← form_amalgamate]
  simp only [quiverForm_apply, Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type, Function.comp_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The form of a triangle on two indicator functions is a double sum of the kernel. -/
theorem form_indicator {m : ℕ} (P Q : TriangleVertex m → Prop) [DecidablePred P]
    [DecidablePred Q] :
    quiverForm (triangleMatrix m) (fun p => if P p then 1 else 0)
        (fun p => if Q p then 1 else 0) =
      ∑ p with P p, ∑ r with Q r, kernel m (coords p) (coords r) := by
  simp only [quiverForm_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, ← Finset.sum_filter, triangleMatrix_eq_kernel]

/-- A sum over an initial segment of the line `y = n - i`. -/
theorem sum_row (i : Fin n) {K : ℕ} (hK : K ≤ i + 1) (g : ℤ × ℤ → ℤ) :
    ∑ p : TriangleVertex (n + 1) with p.y = n - i ∧ p.x ≤ K, g (coords p) =
      ∑ k ∈ Finset.range (K + 1), g (rowPoint (n + 1) (i + 1) k) := by
  have := i.isLt
  refine Finset.sum_bij (fun p _ => p.x) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    (fun k hk => ?_) (fun p hp => ?_)
  · rw [Finset.mem_filter] at hp
    exact Finset.mem_range.2 (by omega)
  · rw [Finset.mem_filter] at hp hp'
    have := p.sum_eq
    have := p'.sum_eq
    ext <;> omega
  · rw [Finset.mem_range] at hk
    exact ⟨.of k (n - i) (i + 1 - k) (by omega), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl,
      show k ≤ K by omega⟩, rfl⟩
  · rw [Finset.mem_filter] at hp
    congr 1
    simp only [coords, rowPoint, Prod.mk.injEq, true_and]
    push_cast
    omega

/-- A sum over an initial segment of the line `z = n - i`. -/
theorem sum_diag (i : Fin n) {K : ℕ} (hK : K ≤ i + 1) (g : ℤ × ℤ → ℤ) :
    ∑ p : TriangleVertex (n + 1) with p.z = n - i ∧ p.y ≤ K, g (coords p) =
      ∑ k ∈ Finset.range (K + 1), g (diagPoint (i + 1) k) := by
  have := i.isLt
  refine Finset.sum_bij (fun p _ => p.y) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    (fun k hk => ?_) (fun p hp => ?_)
  · rw [Finset.mem_filter] at hp
    exact Finset.mem_range.2 (by omega)
  · rw [Finset.mem_filter] at hp hp'
    have := p.sum_eq
    have := p'.sum_eq
    ext <;> omega
  · rw [Finset.mem_range] at hk
    exact ⟨.of (i + 1 - k) k (n - i) (by omega), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl,
      show k ≤ K by omega⟩, rfl⟩
  · rw [Finset.mem_filter] at hp
    have := p.sum_eq
    congr 1
    simp only [coords, diagPoint, Prod.mk.injEq, and_true]
    push_cast
    omega

/-- In its own triangle an initial piece of a path is an initial segment of `y = n - i`. -/
theorem pathExponent_apply_same (s : Bool) (i : Fin n) (J : ℕ) (p : TriangleVertex (n + 1)) :
    pathExponent s i (J + 1) (discLabel n s p) =
      if p.y = n - i ∧ p.x ≤ min J (i + 1) then 1 else 0 := by
  have hi := i.isLt
  have hp := p.sum_eq
  have key : ∀ l : Fin (2 * (i : ℕ) + 3),
      discLabel n s p = pathVertex s i l ↔ p.y = n - i ∧ (l : ℕ) = p.x := fun l => by
    have := l.isLt
    unfold discLabel pathVertex
    cases s <;> split <;> split <;>
      simp [DiscVertex.ext_iff, TriangleVertex.ext_iff] <;>
      omega
  simp only [pathExponent, Finset.sum_apply, Pi.single_apply, key]
  by_cases h : p.y = n - i ∧ p.x ≤ min J (i + 1)
  · rw [if_pos h, Finset.sum_eq_single (⟨p.x, by omega⟩ : Fin (2 * (i : ℕ) + 3))]
    · simp [h.1]
    · intro l _ hl
      exact if_neg fun h' => hl (Fin.ext h'.2)
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨p.x, by omega⟩ : Fin (2 * (i : ℕ) + 3)),
        show p.x < J + 1 by omega⟩) hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun l hl => if_neg fun h' => h ⟨h'.1, ?_⟩
    have hlJ := (Finset.mem_filter.1 hl).2
    omega

/-- In the other triangle an initial piece of a path that reaches the glued side is an initial
segment of `z = n - i`, and a shorter piece is empty. -/
theorem pathExponent_apply_opposite (s : Bool) (i : Fin n) (J : ℕ)
    (p : TriangleVertex (n + 1)) :
    pathExponent s i (J + 1) (discLabel n (!s) p) =
      if i + 1 ≤ J ∧ p.z = n - i ∧ p.y ≤ J - (i + 1) then 1 else 0 := by
  have hi := i.isLt
  have hp := p.sum_eq
  have key : ∀ l : Fin (2 * (i : ℕ) + 3),
      discLabel n (!s) p = pathVertex s i l ↔ p.z = n - i ∧ (l : ℕ) = p.y + (i + 1) := fun l => by
    have := l.isLt
    unfold discLabel pathVertex
    cases s <;> split <;> split <;>
      simp [DiscVertex.ext_iff, TriangleVertex.ext_iff] <;>
      omega
  simp only [pathExponent, Finset.sum_apply, Pi.single_apply, key]
  by_cases h : i + 1 ≤ J ∧ p.z = n - i ∧ p.y ≤ J - (i + 1)
  · rw [if_pos h, Finset.sum_eq_single (⟨p.y + (i + 1), by omega⟩ : Fin (2 * (i : ℕ) + 3))]
    · simp [h.2.1]
    · intro l _ hl
      exact if_neg fun h' => hl (Fin.ext h'.2)
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨p.y + (i + 1), by omega⟩ : Fin (2 * (i : ℕ) + 3)),
        show p.y + (i + 1) < J + 1 by omega⟩)
        hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun l hl => if_neg fun h' => h ⟨?_, h'.1, ?_⟩ <;>
      · have hlJ := (Finset.mem_filter.1 hl).2
        omega

variable (i i' : Fin n)

/-- The form on pieces of two paths of the same side. -/
theorem form_pathExponent_same (s : Bool) (J J' : ℕ) (hJ : J ≤ 2 * i + 2)
    (hJ' : J' ≤ 2 * i' + 2) :
    quiverForm (discMatrix n) (pathExponent s i (J + 1)) (pathExponent s i' (J' + 1)) =
      rowPairing (n + 1) (i + 1) (min J (i + 1)) (i' + 1) (min J' (i' + 1)) +
        if i + 1 ≤ J ∧ i' + 1 ≤ J' then
          rowPairing (n + 1) (i + 1) (J - (i + 1)) (i' + 1) (J' - (i' + 1))
        else 0 := by
  rw [form_discMatrix, Fintype.sum_eq_add s (!s) (by simp) (by rintro x ⟨h₁, h₂⟩; simp_all)]
  simp only [pathExponent_apply_same, pathExponent_apply_opposite s i J,
    pathExponent_apply_opposite s i' J', form_indicator]
  congr 1
  · rw [sum_row i (min_le_right _ _)
      (fun a => ∑ r : TriangleVertex (n + 1) with r.y = n - i' ∧ r.x ≤ min J' (i' + 1),
        kernel (n + 1) a (coords r))]
    simp only [sum_row i' (min_le_right _ _), rowPairing]
  · by_cases h : i + 1 ≤ J ∧ i' + 1 ≤ J'
    · simp only [h.1, h.2, true_and, if_true]
      rw [sum_diag i (by omega)
        (fun a => ∑ r : TriangleVertex (n + 1) with r.z = n - i' ∧ r.y ≤ J' - (i' + 1),
          kernel (n + 1) a (coords r)), ← diagPairing_eq]
      simp only [sum_diag i' (K := J' - (i' + 1)) (by omega), diagPairing]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun r hr => ?_
      exact absurd ⟨(Finset.mem_filter.1 hp).2.1, (Finset.mem_filter.1 hr).2.1⟩ h

/-- The form on pieces of two paths of opposite sides. -/
theorem form_pathExponent_opposite (s : Bool) (J J' : ℕ) (hJ : J ≤ 2 * i + 2)
    (hJ' : J' ≤ 2 * i' + 2) :
    quiverForm (discMatrix n) (pathExponent s i (J + 1)) (pathExponent (!s) i' (J' + 1)) =
      (if i' + 1 ≤ J' then
          crossPairing (n + 1) (i + 1) (min J (i + 1)) (i' + 1) (J' - (i' + 1)) else 0) -
        if i + 1 ≤ J then
          crossPairing (n + 1) (i' + 1) (min J' (i' + 1)) (i + 1) (J - (i + 1)) else 0 := by
  have hopp : ∀ p, pathExponent (!s) i' (J' + 1) (discLabel n s p) =
      if i' + 1 ≤ J' ∧ p.z = n - i' ∧ p.y ≤ J' - (i' + 1) then 1 else 0 := fun p => by
    simpa using pathExponent_apply_opposite (!s) i' J' p
  rw [form_discMatrix, Fintype.sum_eq_add s (!s) (by simp) (by rintro x ⟨h₁, h₂⟩; simp_all)]
  simp only [pathExponent_apply_same, pathExponent_apply_opposite s i J, hopp, form_indicator,
    sub_eq_add_neg]
  congr 1
  · by_cases h : i' + 1 ≤ J'
    · simp only [h, true_and, if_true]
      rw [sum_row i (min_le_right _ _)
        (fun a => ∑ r : TriangleVertex (n + 1) with r.z = n - i' ∧ r.y ≤ J' - (i' + 1),
          kernel (n + 1) a (coords r))]
      simp only [sum_diag i' (K := J' - (i' + 1)) (by omega), crossPairing]
    · simp [h]
  · by_cases h : i + 1 ≤ J
    · simp only [h, true_and, if_true]
      rw [Finset.sum_comm, sum_row i' (min_le_right _ _)
        (fun a => ∑ r : TriangleVertex (n + 1) with r.z = n - i ∧ r.y ≤ J - (i + 1),
          kernel (n + 1) (coords r) a)]
      simp only [crossPairing, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_diag i (by omega)
        (fun a => kernel (n + 1) a (rowPoint (n + 1) (i' + 1) k))]
      exact Finset.sum_congr rfl fun t _ => kernel_swap _ _ _
    · simp [h]

/-- The form of the disc is skew. -/
theorem form_discMatrix_swap (a b : DiscVertex n → ℤ) :
    quiverForm (discMatrix n) b a = -quiverForm (discMatrix n) a b := by
  rw [form_discMatrix, form_discMatrix, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [quiverForm_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib, triangleMatrix_eq_kernel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  rw [kernel_swap _ (coords r) (coords p)]
  ring

end QuantumGroup.ClusterRealisation
