/-
The relations of a quiver in braid form.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentReflection
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Braiding

/-!
# The relations of a quiver in braid form

The maps `R P` between the vertex spaces form a braiding, for which the equations of an arrow, of
a loop and between two arrows are exchanges of products `P₁ Ř P'₁`.

* `QuantumGroup.QuiverFrobenius.stdBraiding`: the braiding.
* `QuantumGroup.QuiverFrobenius.dx_iff_braid`, `loop_iff_braid`,
  `isBraidPair_iff_passes`: the three kinds of equations.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {V : Type*} [DecidableEq V]

theorem flipMat_mul_flipMat (m n : ℕ) : flipMat B m n * flipMat B n m = 1 := by
  ext x y
  simp [Matrix.mul_apply, flipMat, Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff, ite_and]

theorem flipMat_cancel {m n : ℕ} {o : Type*} (Z : Matrix (Fin m × Fin n) o B) :
    flipMat B m n * (flipMat B n m * Z) = Z := by
  rw [← Matrix.mul_assoc, flipMat_mul_flipMat, Matrix.one_mul]

theorem legTwo_eq_flip {n a b : ℕ} (P : Matrix (Fin a) (Fin b) B) :
    legTwo n P = flipMat B n a * legOne P n * flipMat B b n := by
  rw [Matrix.mul_assoc, legOne_mul_flipMat, flipMat_cancel]

variable (q : kˣ) (B) (d : V → ℕ)

/-- The braiding `R P` of the vertex spaces. -/
def stdBraiding : Braiding B d where
  hom v w := vertexRMatrix q d v w * flipMat B (d v) (d w)
  inv v w := flipMat B (d v) (d w) * vertexRMatrix q⁻¹ d w v
  hom_inv v w := by
    rw [Matrix.mul_assoc, flipMat_cancel, vertexRMatrix_mul_inv]
  inv_hom v w := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (vertexRMatrix q⁻¹ d w v), vertexRMatrix_inv_mul,
      Matrix.one_mul, flipMat_mul_flipMat]

variable {B} {d}

theorem stdBraiding_hom_ne {v w : V} (h : v ≠ w) :
    (stdBraiding B q d).hom v w = flipMat B (d v) (d w) := by
  simp [stdBraiding, vertexRMatrix_ne q d h]

theorem stdBraiding_inv_ne {v w : V} (h : v ≠ w) :
    (stdBraiding B q d).inv v w = flipMat B (d v) (d w) := by
  simp [stdBraiding, vertexRMatrix_ne q⁻¹ d (Ne.symm h)]

theorem stdBraiding_hom_self (v : V) :
    (stdBraiding B q d).hom v v = rMat q (d v) * flipMat B (d v) (d v) := by
  simp [stdBraiding, vertexRMatrix_self]

theorem stdBraiding_inv_self (v : V) :
    (stdBraiding B q d).inv v v = flipMat B (d v) (d v) * rMat q⁻¹ (d v) := by
  simp [stdBraiding, vertexRMatrix_self]

/-- The Hecke relation: the braiding less its inverse is a scalar. -/
theorem stdBraiding_hom_eq_inv_add (v : V) :
    (stdBraiding B q d).hom v v = (stdBraiding B q d).inv v v + ((q : k) - ↑q⁻¹) • 1 := by
  rw [stdBraiding_hom_self, stdBraiding_inv_self, rMat_eq_inv_add_flip, Matrix.add_mul,
    Matrix.smul_mul, flipMat_mul_self, rMat21_eq_flip_conj, Matrix.mul_assoc, flipMat_mul_self,
    Matrix.mul_one]

theorem stdBraiding_inv_eq_hom_add (v : V) :
    (stdBraiding B q d).inv v v = (stdBraiding B q d).hom v v + (↑q⁻¹ - (q : k)) • 1 := by
  rw [stdBraiding_hom_eq_inv_add, add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul,
    add_zero]

variable {q}

/-- The conjugation by this braiding is that of the exchange relation of two arrows. -/
theorem stdBraiding_conj (v : V) {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) :
    (stdBraiding B q d).conj v P = braidConj q d v P := by
  rw [Braiding.conj, braidConj, legTwo_eq_flip]
  simp only [stdBraiding, Matrix.mul_assoc]

/-- The exchange relation of two arrows in braid form. -/
theorem isBraidPair_iff_passes {r c r' c' : V} (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (P' : Matrix (Fin (d r')) (Fin (d c')) B) :
    IsBraidPair q d P P' ↔ (stdBraiding B q d).Passes P P' := by
  rw [isBraidPair_iff, Braiding.Passes, stdBraiding_conj, stdBraiding_conj]

/-- The relation of two entries of one matrix in braid form. -/
theorem exch_iff_braid {s t : V} (h : s ≠ t) (X : Matrix (Fin (d s)) (Fin (d t)) B) :
    rMat q (d s) * legTwo (d s) X * legOne X (d t) =
        legOne X (d s) * legTwo (d t) X * rMat21 q (d t) ↔
      (stdBraiding B q d).hom s s *
          (legOne X (d s) * (stdBraiding B q d).hom t s * legOne X (d t)) =
        legOne X (d s) * (stdBraiding B q d).hom t s * legOne X (d t) *
          (stdBraiding B q d).hom t t := by
  rw [stdBraiding_hom_self, stdBraiding_hom_self, stdBraiding_hom_ne q (Ne.symm h), legTwo_eq_flip,
    legTwo_eq_flip, rMat21_eq_flip_conj]
  simp only [Matrix.mul_assoc, flipMat_cancel]

/-- The relation between the matrices of an arrow in braid form. -/
theorem dx_iff_braid {s t : V} (h : s ≠ t) (X : Matrix (Fin (d s)) (Fin (d t)) B)
    (D : Matrix (Fin (d t)) (Fin (d s)) B) :
    legTwo (d s) D * rMat q⁻¹ (d s) * legOne X (d s) =
        legOne X (d t) * rMat q (d t) * legTwo (d t) D + flipMat B (d s) (d t) ↔
      legOne D (d s) * (stdBraiding B q d).inv s s * legOne X (d s) =
        (stdBraiding B q d).hom t s * (legOne X (d t) * (stdBraiding B q d).hom t t *
          legOne D (d t)) * (stdBraiding B q d).hom s t + 1 := by
  rw [stdBraiding_inv_self, stdBraiding_hom_self, stdBraiding_hom_ne q (Ne.symm h),
    stdBraiding_hom_ne q h, legTwo_eq_flip, legTwo_eq_flip]
  constructor
  · intro e
    have e' := congrArg (flipMat B (d t) (d s) * ·) e
    simpa only [Matrix.mul_add, Matrix.mul_assoc, flipMat_cancel, flipMat_mul_flipMat] using e'
  · intro e
    have e' := congrArg (flipMat B (d s) (d t) * ·) e
    simpa only [Matrix.mul_add, Matrix.mul_assoc, flipMat_cancel, flipMat_mul_flipMat,
      Matrix.mul_one] using e'

/-- The equations of a loop in braid form. -/
theorem loop_iff_braid (v : V) (A D : Matrix (Fin (d v)) (Fin (d v)) B) :
    IsLoopPair q A D ↔
      (∀ M, M = A ∨ M = D → (stdBraiding B q d).hom v v *
          (legOne M (d v) * (stdBraiding B q d).hom v v * legOne M (d v)) =
        legOne M (d v) * (stdBraiding B q d).hom v v * legOne M (d v) *
          (stdBraiding B q d).hom v v) ∧
        (stdBraiding B q d).hom v v *
            (legOne D (d v) * (stdBraiding B q d).hom v v * legOne A (d v)) =
          legOne A (d v) * (stdBraiding B q d).hom v v * legOne D (d v) *
            (stdBraiding B q d).inv v v := by
  rw [stdBraiding_hom_self, stdBraiding_inv_self]
  have hda : rMat21 q (d v) * legOne D (d v) * rMat q (d v) * legTwo (d v) A =
        legTwo (d v) A * rMat21 q (d v) * legOne D (d v) * rMat21 q⁻¹ (d v) ↔
      rMat q (d v) * flipMat B (d v) (d v) *
          (legOne D (d v) * (rMat q (d v) * flipMat B (d v) (d v)) * legOne A (d v)) =
        legOne A (d v) * (rMat q (d v) * flipMat B (d v) (d v)) * legOne D (d v) *
          (flipMat B (d v) (d v) * rMat q⁻¹ (d v)) := by
    rw [rMat21_eq_flip_conj, rMat21_eq_flip_conj, legTwo_eq_flip]
    constructor <;> intro e <;>
      have e' := congrArg (fun Z => flipMat B (d v) (d v) * Z * flipMat B (d v) (d v)) e <;>
      simpa only [Matrix.mul_assoc, flipMat_cancel, flipMat_mul_flipMat, Matrix.mul_one] using e'
  have hrefl : ∀ M : Matrix (Fin (d v)) (Fin (d v)) B, IsReflection q M ↔
      rMat q (d v) * flipMat B (d v) (d v) *
          (legOne M (d v) * (rMat q (d v) * flipMat B (d v) (d v)) * legOne M (d v)) =
        legOne M (d v) * (rMat q (d v) * flipMat B (d v) (d v)) * legOne M (d v) *
          (rMat q (d v) * flipMat B (d v) (d v)) := fun M => by
    rw [isReflection_iff_braid, braidUnit_val]
    simp only [Matrix.mul_assoc]
  constructor
  · intro h
    exact ⟨fun M hM => hM.elim (fun e => e ▸ (hrefl A).1 h.aa) fun e => e ▸ (hrefl D).1 h.dd,
      hda.1 h.da⟩
  · rintro ⟨h, h'⟩
    exact ⟨(hrefl A).2 (h A (Or.inl rfl)), (hrefl D).2 (h D (Or.inr rfl)), hda.2 h'⟩

end QuantumGroup.QuiverFrobenius

end
