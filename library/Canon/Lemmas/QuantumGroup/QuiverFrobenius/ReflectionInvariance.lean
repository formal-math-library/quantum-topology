/-
Invariance of the matrix `C` of the reflection equation algebra.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentre

/-!
# Invariance of `C`

If `g (A) = S f (A) T'` for exchanged matrices commuting with the entries of `f (A)`, then
`S'^(ℓ) g (C) = f (C) T'^(ℓ)` with entrywise powers.  For the blocks of the R-matrix the powers
are `1`, so `C` is fixed by the three gauge homomorphisms.

* `QuantumGroup.QuiverFrobenius.gauge_reflectionCoeff`: the invariance.
* `QuantumGroup.QuiverFrobenius.map_reflectionCoeff_blocks`: the case of blocks.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

variable (q N) in
/-- The projection from the free algebra to the reflection algebra. -/
def reflectionProj : FreeAlgebra k (Bool × Fin N × Fin N) →ₐ[k] ReflectionAlgebra q N :=
  RingQuot.mkAlgHom k _

/-- A subalgebra with the entries of the generating matrix and of its inverse is everything. -/
theorem reflection_induction {S : Subalgebra k (ReflectionAlgebra q N)}
    (h : ∀ i j, reflGen q N i j ∈ S) (h' : ∀ i j, reflInv q N i j ∈ S)
    (x : ReflectionAlgebra q N) : x ∈ S := by
  obtain ⟨a, rfl⟩ : ∃ a, reflectionProj q N a = x :=
    RingQuot.mkAlgHom_surjective k (ReflectionRel q N) x
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | grade1 e =>
    obtain ⟨σ, i, j⟩ := e
    cases σ
    exacts [h' i j, h i j]
  | mul a b ha hb => rw [map_mul]; exact S.mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb

/-- The image of the generating matrix has the image of its inverse as inverse. -/
theorem reflGen_map_mul {C : Type*} [Ring C] [Algebra k C] (f : ReflectionAlgebra q N →ₐ[k] C) :
    (reflGen q N).map f * (reflInv q N).map f = 1 ∧
      (reflInv q N).map f * (reflGen q N).map f = 1 := by
  obtain ⟨-, h₁, h₂⟩ := isReflection_reflGen (N := N) q
  constructor
  · rw [← Matrix.map_mul, h₁, map_one_matrix]
  · rw [← Matrix.map_mul, h₂, map_one_matrix]

/-- A representation on `plane ⊗ B` that acts on `1 ⊗ B` as `g` on the generating matrix does so
on the whole algebra. -/
theorem apply_one_tmul (G : ReflectionAlgebra q N →ₐ[k] Module.End k (PlaneAlgebra q N ⊗[k] B))
    (g : ReflectionAlgebra q N →ₐ[k] B)
    (h : ∀ a c x,
      G (reflGen q N a c) (1 ⊗ₜ x) = (1 : PlaneAlgebra q N) ⊗ₜ (g (reflGen q N a c) * x))
    (r : ReflectionAlgebra q N) : ∀ x, G r (1 ⊗ₜ x) = (1 : PlaneAlgebra q N) ⊗ₜ (g r * x) := by
  refine reflection_induction (S :=
    { carrier := {r | ∀ x, G r (1 ⊗ₜ x) = (1 : PlaneAlgebra q N) ⊗ₜ (g r * x)}
      mul_mem' := fun {r s} hr hs x => by
        rw [map_mul, Module.End.mul_apply, hs, hr, map_mul, mul_assoc]
      add_mem' := fun {r s} hr hs x => by
        rw [map_add, LinearMap.add_apply, hr, hs, ← tmul_add, map_add, add_mul]
      algebraMap_mem' := fun t x => by
        rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, ← Algebra.smul_def,
          tmul_smul] }) h (fun a d x => ?_) r
  have hg := congrFun (congrFun (reflGen_map_mul g).1 d)
  have hG := congrFun (congrFun (reflGen_map_mul G).2 a)
  have e : ∀ c y, ∑ b, G (reflInv q N a b) ((1 : PlaneAlgebra q N) ⊗ₜ (g (reflGen q N b c) * y)) =
      ((1 : Matrix (Fin N) (Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B))) a c) (1 ⊗ₜ y) :=
    fun c y => by
      rw [← hG c, Matrix.mul_apply, LinearMap.sum_apply]
      simp only [Matrix.map_apply, Module.End.mul_apply, h]
  calc G (reflInv q N a d) (1 ⊗ₜ x)
      = ∑ b, G (reflInv q N a b) ((1 : PlaneAlgebra q N) ⊗ₜ
          (((1 : Matrix (Fin N) (Fin N) B) b d) * x)) := by
        rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb]) (by simp)]
        simp
    _ = ∑ c, ((1 : Matrix (Fin N) (Fin N) (Module.End k (PlaneAlgebra q N ⊗[k] B))) a c)
          ((1 : PlaneAlgebra q N) ⊗ₜ (g (reflInv q N c d) * x)) := by
        simp only [← e, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← map_sum, ← TensorProduct.tmul_sum, ← Finset.sum_mul]
        rw [← (reflGen_map_mul g).1, Matrix.mul_apply]
        rfl
    _ = _ := by
        rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc])
          (by simp)]
        simp

/-- A cross relation is kept by `z ↦ z S'`, `A ↦ S A T'`. -/
theorem IsCross.gauge {z : Matrix (Fin 1) (Fin N) B} {A S S' T T' : Matrix (Fin N) (Fin N) B}
    (h : IsCross q false z A) (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S')
    (hm : Exch (rMat q N) (rMat q⁻¹ N) T T' S S') (hzS : ∀ i j a b, Commute (z i j) (S a b))
    (hzT : ∀ i j a b, Commute (z i j) (T a b)) (hAS : ∀ i j a b, Commute (A i j) (S a b)) :
    IsCross q false (z * S') (S * A * T') := by
  have cT' : ∀ i j a b, Commute (z i j) (T' a b) := fun i j a b =>
    commute_inverse_entry hm.t_mul hm.t'_mul (hzT i j) a b
  have cAS' : ∀ i j a b, Commute (A i j) (S' a b) := fun i j a b =>
    commute_inverse_entry hS.t_mul hS.t'_mul (hAS i j) a b
  have h' : ∀ {p : Type} (Y : Matrix (Fin N × Fin N) p B), legOne A 1 * (legTwo N z * Y) =
      legTwo N z * ((rMat21 q N : Matrix _ _ B) * (legOne A N * ((rMat q N : Matrix _ _ B) * Y))) :=
    fun Y => by
      have := congrArg (· * Y) h
      simp only [crossR, Matrix.mul_assoc] at this
      exact this
  show legOne (S * A * T') 1 * legTwo N (z * S') =
    legTwo N (z * S') * (rMat21 q N : Matrix _ _ B) * legOne (S * A * T') N * rMat q N
  simp only [legOne, legTwo, ← kronecker_one_mul, ← one_kronecker_mul, Matrix.mul_assoc]
  rw [← reassoc (leg_comm T' z fun i j a b => (cT' a b i j).symm), h',
    show (rMat q N : Matrix _ _ B) * (legOne T' N * legTwo N S') =
        legTwo N S' * (legOne T' N * rMat q N) from
      (Matrix.mul_assoc _ _ _).symm.trans (hm.inv.trans (Matrix.mul_assoc _ _ _)),
    ← reassoc (leg_comm A S' cAS'),
    ← reassoc (leg_comm S z fun i j a b => (hzS a b i j).symm),
    (reassoc₃ hS.inv_left_swap _).symm]

/-- Powers of a left multiplication on `plane ⊗ B`. -/
theorem opBase_pow_apply (y : B) (p : PlaneAlgebra q N) (x : B) (n : ℕ) :
    (opBase q N B y ^ n) (p ⊗ₜ x) = p ⊗ₜ (y ^ n * x) := by
  rw [← map_pow]
  exact opBase_tmul _ _ _

/-- Powers of a generator on `plane ⊗ B`. -/
theorem modelGen_pow_apply (l : Fin N) (x : B) (n : ℕ) :
    (modelGen q N B 0 l ^ n) (1 ⊗ₜ x) = (planeGen q N 0 l ^ n) ⊗ₜ x := by
  rw [modelGen, Matrix.map_apply, ← map_pow]
  show (planeGen q N 0 l ^ n * 1) ⊗ₜ x = _
  rw [mul_one]

/-- **Invariance**: if `g A = S (f A) T'` then `S'^(ℓ) (g C) = (f C) T'^(ℓ)`. -/
theorem gauge_reflectionCoeff (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (f g : ReflectionAlgebra q N →ₐ[k] B) {S S' T T' : Matrix (Fin N) (Fin N) B}
    (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S') (hT : Exch (rMat q N) (rMat q⁻¹ N) T T' T T')
    (hm : Exch (rMat q N) (rMat q⁻¹ N) T T' S S')
    (hfS : ∀ i j a b, Commute (f (reflGen q N i j)) (S a b))
    (hfT : ∀ i j a b, Commute (f (reflGen q N i j)) (T a b))
    (hg : (reflGen q N).map g = S * (reflGen q N).map f * T') :
    S'.map (· ^ ℓ) * (reflectionCoeff q N ℓ).map g =
      (reflectionCoeff q N ℓ).map f * T'.map (· ^ ℓ) := by
  set A := (reflGen q N).map f
  have hA : IsReflection q A := (isReflection_reflGen q).1.map q f
  set M := modelMat (q := q) false A
  set Z := modelGen q N B
  have cM : ∀ (Y : Matrix (Fin N) (Fin N) B) (hY : ∀ i j a b, Commute (A i j) (Y a b)),
      ∀ i j a b, Commute (M i j) ((Y.map (opBase q N B)) a b) := fun Y hY i j a b => by
    simp only [M, modelMat, Matrix.mul_apply, Matrix.map_apply]
    refine Commute.sum_left _ _ _ fun c _ => ?_
    refine Commute.mul_left (Commute.sum_left _ _ _ fun e _ => ?_) (commute_opPlane_opBase _ _)
    exact Commute.mul_left (commute_opPlane_opBase _ _) ((hY e c a b).map (opBase q N B))
  have cZ : ∀ (Y : Matrix (Fin N) (Fin N) B), ∀ i j a b,
      Commute (Z i j) ((Y.map (opBase q N B)) a b) := fun Y i j a b => commute_opPlane_opBase _ _
  have hS₂ := hS.map (opBase q N B)
  have hT₂ := hT.map (opBase q N B)
  have hm₂ := hm.map (opBase q N B)
  obtain ⟨h₁, h₂⟩ := reflGen_map_mul f
  set F := reflectionLift M _ (isReflection_modelMat hA) (modelMat_mul_inv h₁) (modelMat_inv_mul h₂)
  have hM₂ : IsReflection q (S.map (opBase q N B) * M * T'.map (opBase q N B)) :=
    reflection_gauge (isReflection_modelMat hA) hS₂ hm₂ hT₂.inv (cM S hfS) (cM S hfS) (cM T hfT)
      (cM T hfT)
  set M' := (planePsi q N true).map (opPlane q N B) * ((reflInv q N).map f).map (opBase q N B) *
    (planePsiInv q N false).map (opPlane q N B)
  set G := reflectionLift (S.map (opBase q N B) * M * T'.map (opBase q N B))
    (T.map (opBase q N B) * M' * S'.map (opBase q N B)) hM₂
    (by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (T'.map _), hT₂.t'_mul, Matrix.one_mul, ← Matrix.mul_assoc M,
        modelMat_mul_inv h₁, Matrix.one_mul, hS₂.t_mul])
    (by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (S'.map _), hS₂.t'_mul, Matrix.one_mul, ← Matrix.mul_assoc M',
        modelMat_inv_mul h₂, Matrix.one_mul, hT₂.t_mul])
  have eF : (reflGen q N).map F = M := Matrix.ext fun a c => reflectionLift_gen _ _ _ a c
  have eG : (reflGen q N).map G = S.map (opBase q N B) * M * T'.map (opBase q N B) :=
    Matrix.ext fun a c => reflectionLift_gen _ _ _ a c
  have vF := apply_one_tmul F f fun a c x => by
    rw [← Matrix.map_apply (f := F), eF]
    exact modelMat_one_tmul false A a c x
  have vG := apply_one_tmul G g fun a c x => by
    rw [← Matrix.map_apply (f := G), eG, ← Matrix.map_apply (f := g), hg]
    simp only [Matrix.mul_apply, Matrix.map_apply, LinearMap.sum_apply, Module.End.mul_apply,
      Finset.sum_mul, tmul_sum, opBase_tmul, modelMat_one_tmul, M, mul_assoc]
  have cW : ∀ i j a b, Commute ((Z * M) i j) ((T'.map (opBase q N B)) a b) := fun i j a b => by
    rw [Matrix.mul_apply]
    refine Commute.sum_left _ _ _ fun c _ => Commute.mul_left (cZ T' i c a b) (cM T' ?_ c j a b)
    exact fun i j a b => commute_inverse_entry hT.t_mul hT.t'_mul (hfT i j) a b
  have hc : IsCross q false Z M := isCross_model false A
  have hzS := (isPlane_modelGen (q := q) (N := N) (B := B)).gauge hS₂ (cZ S)
  have hc' : IsCross q false (Z * S'.map (opBase q N B)) ((reflGen q N).map G) :=
    eG ▸ hc.gauge hS₂ hm₂ (cZ S) (cZ T) (cM S hfS)
  have hW : IsPlane q (Z * M) := hc.isPlane_mul isPlane_modelGen (isReflection_modelMat hA)
  ext m j
  rw [← sub_eq_zero]
  refine eq_zero_of_sum_pow_tmul (ℓ := ℓ) (q := q) (by omega)
    (c := fun m => (S'.map (· ^ ℓ) * (reflectionCoeff q N ℓ).map g) m j -
      ((reflectionCoeff q N ℓ).map f * T'.map (· ^ ℓ)) m j) ?_ m
  simp only [tmul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  have lhs : ((Z * S'.map (opBase q N B) * (reflGen q N).map G) 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ m, (planeGen q N 0 m ^ ℓ) ⊗ₜ[k] (S'.map (· ^ ℓ) * (reflectionCoeff q N ℓ).map g) m j := by
    rw [row_mul_pow hq hℓ hℓ1 hzS G hc' j, LinearMap.sum_apply]
    simp only [Module.End.mul_apply, vG, mul_one,
      (isPlane_modelGen (q := q) (N := N) (B := B)).mul_pow_of_exch hq hℓ hS₂ (cZ S')]
    simp only [LinearMap.sum_apply, Module.End.mul_apply, Matrix.map_apply, opBase_pow_apply,
      modelGen_pow_apply, Matrix.mul_apply, tmul_sum]
    exact Finset.sum_comm
  have rhs : ((Z * M * T'.map (opBase q N B)) 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ m, (planeGen q N 0 m ^ ℓ) ⊗ₜ[k] ((reflectionCoeff q N ℓ).map f * T'.map (· ^ ℓ)) m j := by
    have hrow : ∀ i, (Z * M) 0 i ^ ℓ = ∑ m, Z 0 m ^ ℓ * F (reflectionCoeff q N ℓ m i) := fun i => by
      have := row_mul_pow hq hℓ hℓ1 isPlane_modelGen F (σ := false) (eF ▸ hc) i
      rwa [eF] at this
    rw [hW.mul_pow_of_exch hq hℓ hT₂ cW j, LinearMap.sum_apply]
    simp only [Module.End.mul_apply, hrow]
    simp only [LinearMap.sum_apply, Module.End.mul_apply, Matrix.map_apply, opBase_pow_apply,
      mul_one, vF, modelGen_pow_apply, Z, Matrix.mul_apply, tmul_sum]
    exact Finset.sum_comm
  rw [← lhs, ← rhs, eG]
  congr 2
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (Z) (S'.map _) (S.map _), hS₂.t'_mul, Matrix.mul_one]

section Blocks

/-- The entrywise `ℓ`-th powers of the blocks. -/
theorem glBlock_apply_pow (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : 1 < ℓ) (σ : Bool) (i j : Fin N) :
    glBlock q⁻¹ N σ i j ^ ℓ = (1 : Matrix (Fin N) (Fin N) (Matrix (Fin N) (Fin N) k)) i j := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
  rcases eq_or_ne i j with rfl | hij
  · have hd : glBlock q⁻¹ N σ i i = Matrix.diagonal fun a =>
        if a = i then (if σ then (↑q⁻¹ : k) else (q : k)) else 1 := by
      ext a b
      rcases σ <;>
        simp [glBlock, glRMatrix_apply_eq, glRDiag, glROff, Matrix.diagonal_apply] <;> grind
    rw [hd, Matrix.diagonal_pow, Matrix.one_apply_eq, ← Matrix.diagonal_one]
    congr 1
    funext a
    simp only [Pi.pow_apply]
    split_ifs
    · rw [Units.val_inv_eq_inv_val, inv_pow, hq.pow_eq_one, inv_one]
    · exact hq.pow_eq_one
    · exact one_pow _
  · have h2 : glBlock q⁻¹ N σ i j * glBlock q⁻¹ N σ i j = 0 := by
      ext a b
      rw [Matrix.mul_apply, Finset.sum_eq_zero, Matrix.zero_apply]
      intro c _
      rcases σ <;> simp [glBlock, glRMatrix_apply_eq, glRDiag, glROff] <;> grind
    rw [pow_add, pow_two, h2, mul_zero, Matrix.one_apply_ne hij]

/-- The entrywise `ℓ`-th powers of the blocks over an algebra. -/
theorem scalarBlocks_pow (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : 1 < ℓ) (σ : Bool) :
    (scalarBlocks B (glBlock q⁻¹ N σ)).map (· ^ ℓ) = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, scalarBlocks, Matrix.map_apply, ← map_pow, glBlock_apply_pow hq hℓ]
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]

/-- **Blocks**: `C` is fixed by `A ↦ S^σ A S^τ⁻¹`, for equal signs and for `(true, false)`. -/
theorem map_reflectionCoeff_blocks (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (f : ReflectionAlgebra q N →ₐ[k] B)
    (g : ReflectionAlgebra q N →ₐ[k] Matrix (Fin N) (Fin N) B) {σ τ : Bool}
    (h : σ = τ ∨ σ = true)
    (hg : (reflGen q N).map g = scalarBlocks B (glBlock q N σ) *
      ((reflGen q N).map f).map (Matrix.scalarAlgHom (Fin N) k) *
        scalarBlocks B (glBlock q⁻¹ N τ)) (i j : Fin N) :
    g (reflectionCoeff q N ℓ i j) =
      Matrix.scalarAlgHom (Fin N) k (f (reflectionCoeff q N ℓ i j)) := by
  have e := gauge_reflectionCoeff hq hℓ hℓ1 ((Matrix.scalarAlgHom (Fin N) k).comp f) g
    (exch_scalarBlocks (exch_glBlock q σ σ (Or.inl rfl)))
    (exch_scalarBlocks (exch_glBlock q τ τ (Or.inl rfl)))
    (exch_scalarBlocks (exch_glBlock q τ σ h)) (fun _ _ _ _ => scalarAlgHom_comm _ _)
    (fun _ _ _ _ => scalarAlgHom_comm _ _) hg
  rw [scalarBlocks_pow hq hℓ1, scalarBlocks_pow hq hℓ1, Matrix.one_mul, Matrix.mul_one] at e
  exact congrFun (congrFun e i) j

end Blocks

end QuantumGroup.QuiverFrobenius
