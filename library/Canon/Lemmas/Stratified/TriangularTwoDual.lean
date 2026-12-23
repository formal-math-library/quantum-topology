import Canon.Lemmas.Stratified.TriangularTwoModules
import Canon.RepresentationTheory.Stratified.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duals of modules over the upper triangular `2 × 2` matrices

For the anti-automorphism `TriangularTwo.flip`: the dual of a module on which a matrix acts
through its entry `(1, 1)` is a module on which it acts through its entry `(2, 2)`, and conversely;
the second column is isomorphic to its dual.
-/

namespace TriangularTwo

variable (k : Type*) [Field k]

/-- The dual of a module on which every matrix acts through its entry `(1, 1)`: every matrix acts
on it through its entry `(2, 2)`. -/
theorem smul_twistedDual_of_smul_eq_a {M : Type*} [AddCommGroup M] [Module k M]
    [Module (TriangularTwo k) M] [IsScalarTower k (TriangularTwo k) M]
    (hM : ∀ (x : TriangularTwo k) (m : M), x • m = x.a • m)
    (x : TriangularTwo k) (f : Module.TwistedDual (flip k) M) : x • f = x.c • f := by
  refine LinearMap.ext fun m => ?_
  show (show Module.Dual k M from f) ((flip k x).unop • m) =
    x.c • (show Module.Dual k M from f) m
  rw [hM, flip_apply, map_smul]

/-- The dual of a module on which every matrix acts through its entry `(2, 2)`: every matrix acts
on it through its entry `(1, 1)`. -/
theorem smul_twistedDual_of_smul_eq_c {M : Type*} [AddCommGroup M] [Module k M]
    [Module (TriangularTwo k) M] [IsScalarTower k (TriangularTwo k) M]
    (hM : ∀ (x : TriangularTwo k) (m : M), x • m = x.c • m)
    (x : TriangularTwo k) (f : Module.TwistedDual (flip k) M) : x • f = x.a • f := by
  refine LinearMap.ext fun m => ?_
  show (show Module.Dual k M from f) ((flip k x).unop • m) =
    x.a • (show Module.Dual k M from f) m
  rw [hM, flip_apply, map_smul]

/-- The dual of a nonzero module over a field is not zero. -/
theorem nontrivial_twistedDual {M : Type*} [AddCommGroup M] [Module k M] [Nontrivial M] :
    Nontrivial (Module.TwistedDual (flip k) M) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have h : ¬ ∀ f : Module.Dual k M, f m = 0 := fun h =>
    hm ((Module.forall_dual_apply_eq_zero_iff k m).1 h)
  obtain ⟨f, hf⟩ := not_forall.1 h
  exact ⟨⟨(show Module.TwistedDual (flip k) M from f), 0, fun h0 =>
    hf (by rw [show f = 0 from h0]; rfl)⟩⟩

/-- The matrix unit `e₁₂` as a member of the second column. -/
def colTwoE₁₂ : colTwo k := ⟨e₁₂ k, rfl⟩

/-- The matrix unit `e₂₂` as a member of the second column. -/
def colTwoE₂₂ : colTwo k := ⟨e₂₂ k, rfl⟩

/-- The functional on the second column with the values `v.c` at `e₁₂` and `v.b` at `e₂₂`. -/
def colTwoFunctional (v : colTwo k) : Module.Dual k (colTwo k) where
  toFun m := m.1.b * v.1.c + m.1.c * v.1.b
  map_add' m n := by
    show (m.1 + n.1).b * v.1.c + (m.1 + n.1).c * v.1.b = _
    rw [add_b, add_c]
    ring
  map_smul' t m := by
    show (t • m.1).b * v.1.c + (t • m.1).c * v.1.b = t • (m.1.b * v.1.c + m.1.c * v.1.b)
    rw [smul_b, smul_c, smul_eq_mul]
    ring

/-- The second column is self-dual: the functional `f` goes to the matrix
`[[0, f e₂₂], [0, f e₁₂]]`. -/
noncomputable def twistedDualColTwoEquiv :
    Module.TwistedDual (flip k) (colTwo k) ≃ₗ[TriangularTwo k] colTwo k where
  toFun f :=
    ⟨⟨0, (show Module.Dual k (colTwo k) from f) (colTwoE₂₂ k),
      (show Module.Dual k (colTwo k) from f) (colTwoE₁₂ k)⟩, rfl⟩
  map_add' f g := Subtype.ext (TriangularTwo.ext (zero_add 0).symm rfl rfl)
  map_smul' x f := by
    have h₁ : (flip k x).unop • colTwoE₁₂ k = x.c • colTwoE₁₂ k :=
      Subtype.ext (TriangularTwo.ext (by simp [colTwoE₁₂, e₁₂]) (by simp [colTwoE₁₂, e₁₂])
        (by simp [colTwoE₁₂, e₁₂]))
    have h₂ : (flip k x).unop • colTwoE₂₂ k = x.b • colTwoE₁₂ k + x.a • colTwoE₂₂ k :=
      Subtype.ext (TriangularTwo.ext (by simp [colTwoE₁₂, colTwoE₂₂, e₁₂, e₂₂])
        (by simp [colTwoE₁₂, colTwoE₂₂, e₁₂, e₂₂])
        (by simp [colTwoE₁₂, colTwoE₂₂, e₁₂, e₂₂]))
    refine Subtype.ext (TriangularTwo.ext ?_ ?_ ?_)
    · simp
    · show (show Module.Dual k (colTwo k) from f) ((flip k x).unop • colTwoE₂₂ k) =
        x.a * (show Module.Dual k (colTwo k) from f) (colTwoE₂₂ k) +
          x.b * (show Module.Dual k (colTwo k) from f) (colTwoE₁₂ k)
      rw [h₂, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_comm]
    · show (show Module.Dual k (colTwo k) from f) ((flip k x).unop • colTwoE₁₂ k) =
        x.c * (show Module.Dual k (colTwo k) from f) (colTwoE₁₂ k)
      rw [h₁, map_smul, smul_eq_mul]
  invFun v := colTwoFunctional k v
  left_inv f := by
    refine LinearMap.ext fun m => ?_
    have hm : m = m.1.b • colTwoE₁₂ k + m.1.c • colTwoE₂₂ k :=
      Subtype.ext (TriangularTwo.ext
        (by rw [mem_colTwo.1 m.2]; simp [colTwoE₁₂, colTwoE₂₂, e₁₂, e₂₂])
        (by simp [colTwoE₁₂, colTwoE₂₂, e₁₂, e₂₂])
        (by simp [colTwoE₁₂, colTwoE₂₂, e₁₂, e₂₂]))
    show m.1.b * (show Module.Dual k (colTwo k) from f) (colTwoE₁₂ k) +
        m.1.c * (show Module.Dual k (colTwo k) from f) (colTwoE₂₂ k) =
      (show Module.Dual k (colTwo k) from f) m
    conv_rhs => rw [hm]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  right_inv v := by
    refine Subtype.ext (TriangularTwo.ext ?_ ?_ ?_)
    · exact (mem_colTwo.1 v.2).symm
    · show (e₂₂ k).b * v.1.c + (e₂₂ k).c * v.1.b = v.1.b
      simp [e₂₂]
    · show (e₁₂ k).b * v.1.c + (e₁₂ k).c * v.1.b = v.1.c
      simp [e₁₂]

end TriangularTwo
