import Canon.MatrixFactorization.Equivariant.Setting

/-!
# The spaces of Oblomkov and Rozansky and their potential

The space `𝒳_ℓ = 𝔤 × (G × 𝔫)^ℓ` for `G = GL_n`, with its action of `G × B^ℓ × T_sc`, and the
potential of `𝒳_2`.

## Main definitions

* `OblomkovRozansky.torusScaling`: the weights of the torus `T_sc`.
* `OblomkovRozansky.configurationSpace n ℓ`: the space `𝒳_ℓ`.
* `OblomkovRozansky.potential n`: the potential `Tr (X (Ad g₁ Y₁ - Ad g₂ Y₂))` of `𝒳_2`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace MatrixFactorization

/-- The entries of a product of two matrices of functions lie in an algebra of functions with the
entries of the factors. -/
theorem matrixMul_mem {Z : Type*} {S : Subalgebra ℂ (Z → ℂ)} {n : ℕ}
    {A A' : Z → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, (fun z => A z i j) ∈ S)
    (hA' : ∀ i j, (fun z => A' z i j) ∈ S) (i j : Fin n) : (fun z => (A z * A' z) i j) ∈ S := by
  convert S.sum_mem (t := Finset.univ) fun k _ => S.mul_mem (hA i k) (hA' k j) using 1
  funext z
  simp [Matrix.mul_apply]

/-- The determinant of a matrix of functions lies in the algebra of its entries. -/
theorem matrixDet_mem {Z : Type*} {S : Subalgebra ℂ (Z → ℂ)} {n : ℕ}
    {A : Z → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, (fun z => A z i j) ∈ S) :
    (fun z => (A z).det) ∈ S := by
  convert ((Matrix.of fun i j => (⟨_, hA i j⟩ : S)).det).2 using 1
  funext z
  exact ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp S.val).map_det
    (Matrix.of fun i j => (⟨_, hA i j⟩ : S)) |>.symm

/-- The entries of the inverse lie in the algebra of the entries and the inverse determinant. -/
theorem matrixInv_mem {Z : Type*} {S : Subalgebra ℂ (Z → ℂ)} {n : ℕ}
    {A : Z → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, (fun z => A z i j) ∈ S)
    (hdet : (fun z => ((A z).det)⁻¹) ∈ S) (i j : Fin n) : (fun z => (A z)⁻¹ i j) ∈ S := by
  have h : (fun z => (A z).adjugate i j) ∈ S := by
    simp only [adjugate_apply]
    refine matrixDet_mem fun k l => ?_
    by_cases hk : k = j
    · subst hk
      simp only [updateRow_self]
      exact S.algebraMap_mem _
    · simp only [updateRow_ne hk]
      exact hA k l
  convert S.mul_mem hdet h using 1
  funext z
  simp [Matrix.inv_def]

/-- A character takes the entries of an invertible matrix of functions to an invertible matrix. -/
theorem det_character_mul {Z : Type*} {S : Subalgebra ℂ (Z → ℂ)} {n : ℕ} {g : Z → GL (Fin n) ℂ}
    (hg : ∀ i j, (fun z => (g z).val i j) ∈ S) (hdet : (fun z => ((g z).val.det)⁻¹) ∈ S)
    (χ : S →ₐ[ℂ] ℂ) : (Matrix.of fun i j => χ ⟨_, hg i j⟩).det * χ ⟨_, hdet⟩ = 1 := by
  let M : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨_, hg i j⟩
  have h : M.det * ⟨_, hdet⟩ = 1 := Subtype.ext (funext fun z => by
    have hz : (M.det : Z → ℂ) z = (g z).val.det :=
      ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp S.val).map_det M
    show (M.det : Z → ℂ) z * ((g z).val.det)⁻¹ = 1
    rw [hz]
    exact mul_inv_cancel₀ ((g z).val.isUnit_iff_isUnit_det.1 (g z).isUnit).ne_zero)
  have := congrArg χ h
  rwa [map_mul, AlgHom.map_det, map_one] at this

end MatrixFactorization

namespace OblomkovRozansky

/-- A point of `𝒳_ℓ = 𝔤 × (G × 𝔫)^ℓ`.

See more: oblomkov-rozansky-knot-homology-sheaves p.11 -/
@[ext]
structure ConfigPoint (n ℓ : ℕ) where
  /-- The matrix in `𝔤`. -/
  X : Matrix (Fin n) (Fin n) ℂ
  /-- The group element of each copy. -/
  g : Fin ℓ → GL (Fin n) ℂ
  /-- The strictly upper triangular matrix of each copy. -/
  Y : Fin ℓ → Matrix (Fin n) (Fin n) ℂ
  Y_strict : ∀ k i j, j ≤ i → Y k i j = 0

variable {n ℓ : ℕ}

/-- Conjugation by a matrix of the Borel subgroup preserves the strictly upper triangular
matrices. -/
theorem conj_strict (b : borelSubgroup n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, j ≤ i → A i j = 0) (i j : Fin n) (h : j ≤ i) :
    ((b : GL (Fin n) ℂ).val * A * ((b : GL (Fin n) ℂ)⁻¹).val) i j = 0 := by
  have hb : BlockTriangular (b : GL (Fin n) ℂ).val id := b.2
  have hb' : BlockTriangular (((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ)).val id := (b⁻¹).2
  rw [Subgroup.coe_inv] at hb'
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p < i
  · simp [hb hp]
  by_cases hq : q ≤ p
  · simp [hA p q hq]
  have hjq : j < q := lt_of_le_of_lt (h.trans (not_lt.1 hp)) (not_le.1 hq)
  simp [hb' hjq]

/-- The action of `G × B^ℓ × T_sc`: `G` conjugates `X` and multiplies every `g_k` on the left, the
`k`-th copy of `B` acts on `(g_k, Y_k)` by `(g_k b⁻¹, b Y_k b⁻¹)`, and `(λ, μ)` scales `X` by
`λ⁻²` and every `Y_k` by `λ² μ²`. -/
instance instSMulConfigPoint : SMul (EquivGroup (GL (Fin n) ℂ) n ℓ) (ConfigPoint n ℓ) where
  smul s z :=
    { X := ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • (s.1.val * z.X * (s.1⁻¹).val)
      g := fun k => s.1 * z.g k * (s.2.1 k : GL (Fin n) ℂ)⁻¹
      Y := fun k => ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        ((s.2.1 k : GL (Fin n) ℂ).val * z.Y k * ((s.2.1 k : GL (Fin n) ℂ)⁻¹).val)
      Y_strict := fun k i j h => by
        rw [Matrix.smul_apply, conj_strict (s.2.1 k) (z.Y_strict k) i j h, smul_zero] }

variable (s : EquivGroup (GL (Fin n) ℂ) n ℓ) (z : ConfigPoint n ℓ)

theorem smul_X : (s • z).X =
    ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • (s.1.val * z.X * (s.1⁻¹).val) :=
  rfl

theorem smul_g (k : Fin ℓ) : (s • z).g k = s.1 * z.g k * (s.2.1 k : GL (Fin n) ℂ)⁻¹ :=
  rfl

theorem smul_Y (k : Fin ℓ) : (s • z).Y k = ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
    ((s.2.1 k : GL (Fin n) ℂ).val * z.Y k * ((s.2.1 k : GL (Fin n) ℂ)⁻¹).val) :=
  rfl

instance instMulActionConfigPoint : MulAction (EquivGroup (GL (Fin n) ℂ) n ℓ)
    (ConfigPoint n ℓ) where
  one_smul z := by
    ext1 <;> [skip; funext k; funext k] <;> simp [smul_X, smul_g, smul_Y]
  mul_smul s t z := by
    ext1
    · simp only [smul_X, Prod.snd_mul, Prod.fst_mul, _root_.mul_inv_rev, Units.val_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_pow]
      congr 1
      ring
    · funext k
      simp [smul_g, mul_assoc]
    · funext k
      simp only [smul_Y, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, Subgroup.coe_mul, _root_.mul_inv_rev,
        Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_pow]
      congr 1
      ring

/-- The regular functions on `𝒳_ℓ`: the polynomials in the entries of `X`, of the `g_k`, of the
`Y_k` and in the inverse determinants of the `g_k`. -/
def configRing (n ℓ : ℕ) : Subalgebra ℂ (ConfigPoint n ℓ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun p : Fin n × Fin n => fun z => z.X p.1 p.2) ∪
    Set.range (fun p : Fin ℓ × Fin n × Fin n => fun z => (z.g p.1).val p.2.1 p.2.2) ∪
    Set.range (fun k : Fin ℓ => fun z => ((z.g k).val.det)⁻¹) ∪
    Set.range (fun p : Fin ℓ × Fin n × Fin n => fun z => z.Y p.1 p.2.1 p.2.2))

theorem X_mem_configRing (i j : Fin n) : (fun z : ConfigPoint n ℓ => z.X i j) ∈ configRing n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩)))

theorem g_mem_configRing (k : Fin ℓ) (i j : Fin n) :
    (fun z : ConfigPoint n ℓ => (z.g k).val i j) ∈ configRing n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩)))

theorem detInv_mem_configRing (k : Fin ℓ) :
    (fun z : ConfigPoint n ℓ => ((z.g k).val.det)⁻¹) ∈ configRing n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨k, rfl⟩))

theorem Y_mem_configRing (k : Fin ℓ) (i j : Fin n) :
    (fun z : ConfigPoint n ℓ => z.Y k i j) ∈ configRing n ℓ :=
  Algebra.subset_adjoin (Or.inr ⟨(k, i, j), rfl⟩)

/-- The space `𝒳_ℓ` is an affine variety. -/
theorem isCoordinateRing_configRing : IsCoordinateRing (configRing n ℓ) := by
  refine isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, ((((Set.finite_range _).union
    (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)), rfl⟩)
    (fun z z' h => ?_) fun χ => ?_
  · exact ConfigPoint.ext (Matrix.ext fun i j => h _ (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩))))
      (funext fun k => Units.ext (Matrix.ext fun i j =>
        h _ (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩)))))
      (funext fun k => Matrix.ext fun i j => h _ (Or.inr ⟨(k, i, j), rfl⟩))
  · have hg (k : Fin ℓ) := det_character_mul (g_mem_configRing k) (detInv_mem_configRing k) χ
    refine ⟨{
      X := Matrix.of fun i j => χ ⟨_, X_mem_configRing i j⟩
      g := fun k => GeneralLinearGroup.mkOfDetNeZero _ (left_ne_zero_of_mul_eq_one (hg k))
      Y := fun k => Matrix.of fun i j => χ ⟨_, Y_mem_configRing k i j⟩
      Y_strict := fun k i j h => (congrArg χ (Subtype.ext (funext fun z =>
        z.Y_strict k i j h))).trans (map_zero χ) }, ?_⟩
    rintro _ (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩)
    · rfl
    · rfl
    · exact eq_inv_of_mul_eq_one_right (hg k)
    · rfl

open LinearAlgebraicGroup (regularFunctions)

theorem regularFunctions_inv_mem {a : GL (Fin n) ℂ → ℂ} (ha : a ∈ regularFunctions (Fin n) ℂ) :
    (fun g => a g⁻¹) ∈ regularFunctions (Fin n) ℂ := by
  have he : ∀ i j, (fun g : GL (Fin n) ℂ => g.val i j) ∈ regularFunctions (Fin n) ℂ := fun i j =>
    Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩ | rfl
    · simpa [Matrix.coe_units_inv] using
        matrixInv_mem he (Algebra.subset_adjoin (Or.inr rfl)) p.1 p.2
    · convert matrixDet_mem he using 1
      funext g
      simp [Matrix.coe_units_inv, Matrix.det_nonsing_inv]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem configRing_smul {a : ConfigPoint n ℓ → ℂ} (ha : a ∈ configRing n ℓ) :
    (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ => a (p.1 • p.2)) ∈
      prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ) (configRing n ℓ) := by
  set P := prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ) (configRing n ℓ)
  have hG : ∀ a ∈ regularFunctions (Fin n) ℂ,
      (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ => a p.1.1) ∈ P := fun a ha =>
    fst_mem_prodRing (a := fun h : EquivGroup (GL (Fin n) ℂ) n ℓ => a h.1)
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
  have hh : ∀ i j, (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ =>
      p.1.1.val i j) ∈ P := fun i j =>
    hG (fun g => g.val i j) (Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩))
  have hh' : ∀ i j, (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ =>
      (p.1.1⁻¹).val i j) ∈ P := fun i j =>
    hG (fun g => (g⁻¹).val i j) (regularFunctions_inv_mem (a := fun g => g.val i j)
      (Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)))
  have hb : ∀ k i j, (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ =>
      (p.1.2.1 k : GL (Fin n) ℂ).val i j) ∈ P := fun k i j =>
    fst_mem_prodRing (a := fun h : EquivGroup (GL (Fin n) ℂ) n ℓ =>
      (h.2.1 k : GL (Fin n) ℂ).val i j)
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩))))
  have hbdet : ∀ k, (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ =>
      ((p.1.2.1 k : GL (Fin n) ℂ).val.det)⁻¹) ∈ P := fun k => by
    have : ∀ i, (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ =>
        ((p.1.2.1 k : GL (Fin n) ℂ).val i i)⁻¹) ∈ P := fun i =>
      fst_mem_prodRing (a := fun h : EquivGroup (GL (Fin n) ℂ) n ℓ =>
        ((h.2.1 k : GL (Fin n) ℂ).val i i)⁻¹)
        (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, i), rfl⟩)))
    convert prod_mem (t := Finset.univ) fun i _ => this i using 1
    funext p
    rw [det_of_isUpperTriangular (p.1.2.1 k).2]
    simp
  have hb' : ∀ k i j, (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ =>
      ((p.1.2.1 k : GL (Fin n) ℂ)⁻¹).val i j) ∈ P := fun k i j => by
    simpa [Matrix.coe_units_inv] using matrixInv_mem (hb k) (hbdet k) i j
  have ht : ∀ f : EquivGroup (GL (Fin n) ℂ) n ℓ → ℂ,
      (f = (fun h => (h.2.2.1 : ℂ)) ∨ f = (fun h => (h.2.2.1 : ℂ)⁻¹) ∨
        f = (fun h => (h.2.2.2 : ℂ))) →
        (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ => f p.1) ∈ P := fun f hf =>
    fst_mem_prodRing (Algebra.subset_adjoin (Or.inr (by
      rcases hf with rfl | rfl | rfl <;> simp)))
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
    · have hX : ∀ i j, (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ =>
          (p.1.1.val * p.2.X * (p.1.1⁻¹).val) i j) ∈ P :=
        matrixMul_mem (matrixMul_mem hh fun i j => snd_mem_prodRing (X_mem_configRing i j)) hh'
      convert mul_mem (pow_mem (ht _ (Or.inr (Or.inl rfl))) 2) (hX q.1 q.2) using 1
      funext p
      simp [smul_X]
    · convert matrixMul_mem (matrixMul_mem hh fun i j =>
        snd_mem_prodRing (g_mem_configRing q.1 i j)) (hb' q.1) q.2.1 q.2.2 using 1
      funext p
      simp [smul_g]
    · convert mul_mem (mul_mem (hG _ (Algebra.subset_adjoin (Or.inr rfl)))
        (snd_mem_prodRing (detInv_mem_configRing k))) (matrixDet_mem (hb k)) using 1
      funext p
      simp [smul_g, Matrix.coe_units_inv, Matrix.det_nonsing_inv, mul_comm, mul_left_comm]
    · have hY : ∀ i j, (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × ConfigPoint n ℓ =>
          ((p.1.2.1 q.1 : GL (Fin n) ℂ).val * p.2.Y q.1 *
            ((p.1.2.1 q.1 : GL (Fin n) ℂ)⁻¹).val) i j) ∈ P :=
        matrixMul_mem (matrixMul_mem (hb q.1) fun i j =>
          snd_mem_prodRing (Y_mem_configRing q.1 i j)) (hb' q.1)
      convert mul_mem (mul_mem (pow_mem (ht _ (Or.inl rfl)) 2)
        (pow_mem (ht _ (Or.inr (Or.inr rfl))) 2)) (hY q.2.1 q.2.2) using 1
      funext p
      simp [smul_Y]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The torus `T_sc = ℂˣ × ℂˣ` acts on pairs of matrices by scaling: `(λ, μ)` turns `(X, Y)` into
`(λ⁻² X, λ² μ² Y)`.  In place of a matrix there may be a family of matrices, or any other vector.

See more: oblomkov-rozansky-knot-homology-sheaves p.6 -/
def torusScaling {M N : Type*} [SMul ℂ M] [SMul ℂ N] (t : ℂˣ × ℂˣ) (p : M × N) : M × N :=
  (((t.1⁻¹ ^ 2 : ℂˣ) : ℂ) • p.1, ((t.1 ^ 2 * t.2 ^ 2 : ℂˣ) : ℂ) • p.2)

/-- The space `𝒳_ℓ = 𝔤 × (G × 𝔫)^ℓ` for `G = GL_n`, with the action of `G × B^ℓ × T_sc` in which
`G` acts by conjugation on `X` and on the left of every `g_k`, the `k`-th copy of `B` on the right
of `g_k` and by conjugation on `Y_k`, and `T_sc` by `(λ⁻² X, g_k, λ² μ² Y_k)`.

See more: oblomkov-rozansky-knot-homology-sheaves p.11
See more: oblomkov-rozansky-knot-homology-sheaves p.6, the weights of `T_sc`
See more: oblomkov-rozansky-knot-homology-sheaves p.46, `T_sc` on the space and the weight of `W`
Convention: `T_sc` gives `X` and each `Y_k` the weights that p.6 gives the two matrices and fixes each `g_k`, so that the potential has weight `t²` as on p.46. -/
def configurationSpace (n ℓ : ℕ) :
    BorelSpace (GL (Fin n) ℂ) (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n ℓ where
  Point := ConfigPoint n ℓ
  action :=
    { smul := fun s z =>
        let p := torusScaling s.2.2 (s.1.val * z.X * (s.1⁻¹).val, fun k =>
          (s.2.1 k : GL (Fin n) ℂ).val * z.Y k * ((s.2.1 k : GL (Fin n) ℂ)⁻¹).val)
        { X := p.1
          g := fun k => s.1 * z.g k * (s.2.1 k : GL (Fin n) ℂ)⁻¹
          Y := p.2
          Y_strict := (s • z).Y_strict }
      one_smul := one_smul (EquivGroup (GL (Fin n) ℂ) n ℓ)
      mul_smul := mul_smul }
  ring := configRing n ℓ
  variety := isCoordinateRing_configRing
  regular_inv _ := regularFunctions_inv_mem
  regular_smul _ := configRing_smul

/-- The potential `Tr (X (Ad g₁ Y₁ - Ad g₂ Y₂))` of `𝒳_2`.

See more: oblomkov-rozansky-knot-homology-sheaves p.46
See more: oblomkov-rozansky-knot-homology-sheaves p.11, the space
Convention: the `Y_k` are strictly upper triangular, as in the definition of `𝒳_ℓ` on p.11; the coordinates on p.46 write `𝔟` where that definition has `𝔫`. -/
def potential (n : ℕ) : (configurationSpace n 2).Point → ℂ := fun z =>
  (z.X * ((z.g 0).val * z.Y 0 * ((z.g 0)⁻¹).val -
    (z.g 1).val * z.Y 1 * ((z.g 1)⁻¹).val)).trace

theorem potential_mem (n : ℕ) : potential n ∈ (configurationSpace n 2).ring := by
  have hg : ∀ k i j, (fun z : ConfigPoint n 2 => ((z.g k)⁻¹).val i j) ∈ configRing n 2 :=
    fun k i j => by
      simpa [Matrix.coe_units_inv] using
        matrixInv_mem (g_mem_configRing k) (detInv_mem_configRing k) i j
  have hA : ∀ k i j, (fun z : ConfigPoint n 2 =>
      ((z.g k).val * z.Y k * ((z.g k)⁻¹).val) i j) ∈ configRing n 2 := fun k =>
    matrixMul_mem (matrixMul_mem (g_mem_configRing k) (Y_mem_configRing k)) (hg k)
  show (fun z : ConfigPoint n 2 => (z.X * ((z.g 0).val * z.Y 0 * ((z.g 0)⁻¹).val -
    (z.g 1).val * z.Y 1 * ((z.g 1)⁻¹).val)).trace) ∈ configRing n 2
  convert Subalgebra.sum_mem _ (t := Finset.univ) fun i _ =>
    matrixMul_mem X_mem_configRing (fun p q => sub_mem (hA 0 p q) (hA 1 p q)) i i using 1
  funext z
  simp only [Matrix.trace, Matrix.diag, Finset.sum_apply]
  rfl

/-- The potential is invariant under `G × B × B` and has weight `t²`. -/
theorem potential_smul (s : EquivGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2) :
    potential n (s • z) = (s.2.2.2 : ℂ) ^ 2 * potential n z := by
  obtain ⟨h, b, l, m⟩ := s
  have key : ∀ k, ((h * z.g k * (b k : GL (Fin n) ℂ)⁻¹)).val *
      ((b k : GL (Fin n) ℂ).val * z.Y k * ((b k : GL (Fin n) ℂ)⁻¹).val) *
      ((h * z.g k * (b k : GL (Fin n) ℂ)⁻¹)⁻¹).val =
      h.val * ((z.g k).val * z.Y k * ((z.g k)⁻¹).val) * (h⁻¹).val := fun k => by
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc,
      Units.inv_mul_cancel_left]
  have conj : ∀ M : Matrix (Fin n) (Fin n) ℂ, (h.val * z.X * (h⁻¹).val) *
      (h.val * M * (h⁻¹).val) = h.val * (z.X * M) * (h⁻¹).val := fun M => by
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  simp only [potential, smul_X, smul_g, smul_Y, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    key, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.trace_smul, smul_smul, conj,
    Matrix.trace_units_conj]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, smul_eq_mul]
  field_simp

end OblomkovRozansky
