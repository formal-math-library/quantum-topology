import Canon.OblomkovRozansky.FreeHilbert
import Canon.OblomkovRozansky.Space

/-!
# The reduced space and its potential

The space `𝒳̄_2 = 𝔟 × G × 𝔫` for `G = GL_n`, with its action of `B² × T_sc`, and the potential
`Tr (X Ad g Y)` on it.

## Main definitions

* `FurtherTheory.reducedSpace n`: the space.
* `FurtherTheory.reducedPotential n`: the potential.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky

namespace FurtherTheory

/-- The set `𝔟 × G × 𝔫` of the triples of an upper triangular matrix, an invertible matrix and a
strictly upper triangular matrix. -/
def ReducedPoint (n : ℕ) : Type :=
  {X : Matrix (Fin n) (Fin n) ℂ // X.BlockTriangular id} × GL (Fin n) ℂ ×
    {Y : Matrix (Fin n) (Fin n) ℂ // ∀ i j, j ≤ i → Y i j = 0}

variable {n : ℕ}

/-- Conjugation by a matrix of the Borel subgroup preserves the upper triangular matrices. -/
theorem blockTriangular_conj_borel (b : borelSubgroup n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.BlockTriangular id) :
    ((b : GL (Fin n) ℂ).val * A * ((b : GL (Fin n) ℂ)⁻¹).val).BlockTriangular id := by
  have hb : BlockTriangular (((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ)).val id := (b⁻¹).2
  rw [Subgroup.coe_inv] at hb
  exact (BlockTriangular.mul b.2 hA).mul hb

namespace ReducedPoint

/-- The point `(X, g, Y)`. -/
def mk (X : Matrix (Fin n) (Fin n) ℂ) (g : GL (Fin n) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (upper : X.BlockTriangular id) (strictlyUpper : ∀ i j, j ≤ i → Y i j = 0) : ReducedPoint n :=
  (⟨X, upper⟩, g, ⟨Y, strictlyUpper⟩)

/-- The upper triangular matrix. -/
def X (z : ReducedPoint n) : Matrix (Fin n) (Fin n) ℂ :=
  z.1.1

/-- The invertible matrix. -/
def g (z : ReducedPoint n) : GL (Fin n) ℂ :=
  z.2.1

/-- The strictly upper triangular matrix. -/
def Y (z : ReducedPoint n) : Matrix (Fin n) (Fin n) ℂ :=
  z.2.2.1

theorem upper (z : ReducedPoint n) : z.X.BlockTriangular id :=
  z.1.2

theorem strictlyUpper (z : ReducedPoint n) : ∀ i j, j ≤ i → z.Y i j = 0 :=
  z.2.2.2

@[ext]
theorem ext {z w : ReducedPoint n} (hX : z.X = w.X) (hg : z.g = w.g) (hY : z.Y = w.Y) : z = w :=
  Prod.ext (Subtype.ext hX) (Prod.ext hg (Subtype.ext hY))

section

variable {X : Matrix (Fin n) (Fin n) ℂ} {g : GL (Fin n) ℂ} {Y : Matrix (Fin n) (Fin n) ℂ}
  {hX : X.BlockTriangular id} {hY : ∀ i j, j ≤ i → Y i j = 0}

@[simp] theorem X_mk : (mk X g Y hX hY).X = X := rfl
@[simp] theorem g_mk : (mk X g Y hX hY).g = g := rfl
@[simp] theorem Y_mk : (mk X g Y hX hY).Y = Y := rfl

end

variable (s : EquivGroup Unit n 2) (z : ReducedPoint n)

theorem upper_smul : (((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
    ((s.2.1 0 : GL (Fin n) ℂ).val * z.X * ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val)).BlockTriangular id :=
  fun i j h => by
    rw [Matrix.smul_apply, blockTriangular_conj_borel (s.2.1 0) z.upper h, smul_zero]

theorem strictlyUpper_smul (i j : Fin n) (h : j ≤ i) : (((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
    ((s.2.1 1 : GL (Fin n) ℂ).val * z.Y * ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val)) i j = 0 := by
  rw [Matrix.smul_apply, conj_strict (s.2.1 1) z.strictlyUpper i j h, smul_zero]

/-- The action of `B² × T_sc`: the first copy of `B` acts by `(b X b⁻¹, b g, Y)`, the second by
`(X, g b⁻¹, b Y b⁻¹)`, and the torus scales `X` and `Y`. -/
instance instSMul : SMul (EquivGroup Unit n 2) (ReducedPoint n) where
  smul s z :=
    let p := torusScaling s.2.2
      ((s.2.1 0 : GL (Fin n) ℂ).val * z.X * ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val,
        (s.2.1 1 : GL (Fin n) ℂ).val * z.Y * ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val)
    mk p.1 ((s.2.1 0 : GL (Fin n) ℂ) * z.g * (s.2.1 1 : GL (Fin n) ℂ)⁻¹) p.2 (upper_smul s z)
      (strictlyUpper_smul s z)

theorem smul_X : (s • z).X = ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
    ((s.2.1 0 : GL (Fin n) ℂ).val * z.X * ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val) :=
  rfl

theorem smul_g : (s • z).g = (s.2.1 0 : GL (Fin n) ℂ) * z.g * (s.2.1 1 : GL (Fin n) ℂ)⁻¹ :=
  rfl

theorem smul_Y : (s • z).Y = ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
    ((s.2.1 1 : GL (Fin n) ℂ).val * z.Y * ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val) :=
  rfl

protected theorem one_smul : (1 : EquivGroup Unit n 2) • z = z := by
  ext1 <;> simp [smul_X, smul_g, smul_Y]

protected theorem mul_smul (s t : EquivGroup Unit n 2) (z : ReducedPoint n) :
    (s * t) • z = s • t • z := by
  ext1
  · simp only [smul_X, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, Subgroup.coe_mul,
      _root_.mul_inv_rev, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc, mul_pow]
    congr 1
    ring
  · simp [smul_g, mul_assoc]
  · simp only [smul_Y, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, Subgroup.coe_mul,
      _root_.mul_inv_rev, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc, mul_pow]
    congr 1
    ring

instance instMulAction : MulAction (EquivGroup Unit n 2) (ReducedPoint n) where
  one_smul := ReducedPoint.one_smul
  mul_smul := ReducedPoint.mul_smul

end ReducedPoint

/-- The regular functions: the polynomials in the entries of `X`, `g` and `Y` and in the inverse
determinant of `g`. -/
def reducedRing (n : ℕ) : Subalgebra ℂ (ReducedPoint n → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun p : Fin n × Fin n => fun z => z.X p.1 p.2) ∪
    Set.range (fun p : Fin n × Fin n => fun z => z.g.val p.1 p.2) ∪
    {fun z => (z.g.val.det)⁻¹} ∪
    Set.range (fun p : Fin n × Fin n => fun z => z.Y p.1 p.2))

theorem X_mem_reducedRing (i j : Fin n) :
    (fun z : ReducedPoint n => z.X i j) ∈ reducedRing n :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩)))

theorem g_mem_reducedRing (i j : Fin n) :
    (fun z : ReducedPoint n => z.g.val i j) ∈ reducedRing n :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)))

theorem detInv_mem_reducedRing : (fun z : ReducedPoint n => (z.g.val.det)⁻¹) ∈ reducedRing n :=
  Algebra.subset_adjoin (Or.inl (Or.inr rfl))

theorem Y_mem_reducedRing (i j : Fin n) :
    (fun z : ReducedPoint n => z.Y i j) ∈ reducedRing n :=
  Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)

/-- The reduced space is an affine variety. -/
theorem isCoordinateRing_reducedRing : IsCoordinateRing (reducedRing n) := by
  refine isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, (((Set.finite_range _).union
    (Set.finite_range _)).union (Set.finite_singleton _)).union (Set.finite_range _), rfl⟩)
    (fun z z' h => ?_) fun χ => ?_
  · exact Prod.ext (Subtype.ext (Matrix.ext fun i j => h _ (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩)))))
      (Prod.ext (Units.ext (Matrix.ext fun i j => h _ (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)))))
        (Subtype.ext (Matrix.ext fun i j => h _ (Or.inr ⟨(i, j), rfl⟩))))
  · have hg := det_character_mul (g := ReducedPoint.g) g_mem_reducedRing detInv_mem_reducedRing χ
    have h0 {a : ReducedPoint n → ℂ} (ha : a ∈ reducedRing n) (h : ∀ z, a z = 0) : χ ⟨a, ha⟩ = 0 :=
      (congrArg χ (Subtype.ext (funext h))).trans (map_zero χ)
    refine ⟨.mk (Matrix.of fun i j => χ ⟨_, X_mem_reducedRing i j⟩)
      (GeneralLinearGroup.mkOfDetNeZero _ (left_ne_zero_of_mul_eq_one hg))
      (Matrix.of fun i j => χ ⟨_, Y_mem_reducedRing i j⟩)
      (fun i j h => h0 (X_mem_reducedRing i j) fun z => z.upper h)
      fun i j h => h0 (Y_mem_reducedRing i j) fun z => z.strictlyUpper i j h, ?_⟩
    rintro _ (((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl) | ⟨p, rfl⟩)
    · rfl
    · rfl
    · exact eq_inv_of_mul_eq_one_right hg
    · rfl

theorem reducedRing_smul {a : ReducedPoint n → ℂ} (ha : a ∈ reducedRing n) :
    (fun p : EquivGroup Unit n 2 × ReducedPoint n => a (p.1 • p.2)) ∈
      prodRing (equivGroupRing unitFunctions n 2) (reducedRing n) := by
  set P := prodRing (equivGroupRing unitFunctions n 2) (reducedRing n)
  have hb : ∀ k i j, (fun p : EquivGroup Unit n 2 × ReducedPoint n =>
      (p.1.2.1 k : GL (Fin n) ℂ).val i j) ∈ P := fun k i j =>
    fst_mem_prodRing (a := fun h : EquivGroup Unit n 2 => (h.2.1 k : GL (Fin n) ℂ).val i j)
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩))))
  have hbdet : ∀ k, (fun p : EquivGroup Unit n 2 × ReducedPoint n =>
      ((p.1.2.1 k : GL (Fin n) ℂ).val.det)⁻¹) ∈ P := fun k => by
    have : ∀ i, (fun p : EquivGroup Unit n 2 × ReducedPoint n =>
        ((p.1.2.1 k : GL (Fin n) ℂ).val i i)⁻¹) ∈ P := fun i =>
      fst_mem_prodRing (a := fun h : EquivGroup Unit n 2 => ((h.2.1 k : GL (Fin n) ℂ).val i i)⁻¹)
        (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, i), rfl⟩)))
    convert prod_mem (t := Finset.univ) fun i _ => this i using 1
    funext p
    rw [det_of_isUpperTriangular (p.1.2.1 k).2]
    simp
  have hb' : ∀ k i j, (fun p : EquivGroup Unit n 2 × ReducedPoint n =>
      ((p.1.2.1 k : GL (Fin n) ℂ)⁻¹).val i j) ∈ P := fun k i j => by
    simpa [Matrix.coe_units_inv] using matrixInv_mem (hb k) (hbdet k) i j
  have ht : ∀ f : EquivGroup Unit n 2 → ℂ,
      (f = (fun h => (h.2.2.1 : ℂ)) ∨ f = (fun h => (h.2.2.1 : ℂ)⁻¹) ∨
        f = (fun h => (h.2.2.2 : ℂ))) →
        (fun p : EquivGroup Unit n 2 × ReducedPoint n => f p.1) ∈ P := fun f hf =>
    fst_mem_prodRing (Algebra.subset_adjoin (Or.inr (by
      rcases hf with rfl | rfl | rfl <;> simp)))
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | rfl) | ⟨q, rfl⟩
    · convert mul_mem (pow_mem (ht _ (Or.inr (Or.inl rfl))) 2) (matrixMul_mem (matrixMul_mem (hb 0)
        fun i j => snd_mem_prodRing (X_mem_reducedRing i j)) (hb' 0) q.1 q.2) using 1
      funext p
      simp [ReducedPoint.smul_X]
    · convert matrixMul_mem (matrixMul_mem (hb 0) fun i j =>
        snd_mem_prodRing (g_mem_reducedRing i j)) (hb' 1) q.1 q.2 using 1
      funext p
      simp [ReducedPoint.smul_g]
    · convert mul_mem (mul_mem (hbdet 0) (snd_mem_prodRing detInv_mem_reducedRing))
        (matrixDet_mem (hb 1)) using 1
      funext p
      simp [ReducedPoint.smul_g, Matrix.coe_units_inv, Matrix.det_nonsing_inv, mul_comm]
    · convert mul_mem (mul_mem (pow_mem (ht _ (Or.inl rfl)) 2)
        (pow_mem (ht _ (Or.inr (Or.inr rfl))) 2)) (matrixMul_mem (matrixMul_mem (hb 1)
          fun i j => snd_mem_prodRing (Y_mem_reducedRing i j)) (hb' 1) q.1 q.2) using 1
      funext p
      simp [ReducedPoint.smul_Y]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The space `𝒳̄_2 = 𝔟 × G × 𝔫` for `G = GL_n`, with the action of `B² × T_sc` in which the first
copy of `B` acts by conjugation on `X` and on the left of `g`, the second on the right of `g` and
by conjugation on `Y`, and `T_sc` by `(λ⁻² X, g, λ² μ² Y)`.

See more: oblomkov-rozansky-knot-homology-sheaves p.48
See more: oblomkov-rozansky-knot-homology-sheaves p.8, `T_sc`
See more: oblomkov-rozansky-knot-homology-sheaves p.6, the weights of `T_sc`
Convention: `T_sc` gives `X` and `Y` the weights that p.6 gives the two matrices and fixes `g`, so that the potential has weight `t²` as on p.8. -/
def reducedSpace (n : ℕ) : BorelSpace Unit unitFunctions n 2 where
  Point := ReducedPoint n
  ring := reducedRing n
  variety := isCoordinateRing_reducedRing
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul := fun _ => reducedRing_smul

/-- The potential `Tr (X Ad g Y)` of the reduced space.

See more: oblomkov-rozansky-knot-homology-sheaves p.48 -/
def reducedPotential (n : ℕ) : (reducedSpace n).Point → ℂ := fun z =>
  (z.X * (z.g.val * z.Y * (z.g⁻¹).val)).trace

end FurtherTheory
