import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.QuantumGroup.Corepresentation
import Canon.QuantumGroup.Woronowicz
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# The Hopf algebra of a basis of matrix coefficients

Let the entries of a family of unitary corepresentations be a basis of a `*`-subalgebra `S`. On this
basis the comultiplication, the counit `v_ij ↦ δ_ij` and the antipode `v_ij ↦ v_ji*` make `S` a Hopf
`*`-algebra.
-/

noncomputable section

open Matrix CStarMinTensor CompactMatrixQuantumGroup
open scoped TensorProduct

universe u

namespace SharedLemmas.Woronowicz

variable {A : Type u} [CStarAlgebra A] {S : StarSubalgebra ℂ A}

/-- The algebraic tensor square of a `*`-subalgebra, as a subalgebra of the minimal one. -/
def squareHom (S : StarSubalgebra ℂ A) : S ⊗[ℂ] S →ₐ[ℂ] CStarMinTensor A A :=
  (ofAlgTensor A A).toAlgHom.comp
    (Algebra.TensorProduct.map S.subtype.toAlgHom S.subtype.toAlgHom)

/-- The embedding of the tensor square on an elementary tensor. -/
theorem squareHom_tmul (x y : S) : squareHom S (x ⊗ₜ y) = tmul (x : A) (y : A) := rfl

/-- The embedding of the tensor square respects the involution. -/
theorem squareHom_star (z : S ⊗[ℂ] S) : squareHom S (star z) = star (squareHom S z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [TensorProduct.star_tmul, squareHom_tmul, squareHom_tmul, star_tmul]; rfl
  | add a b ha hb => rw [star_add, map_add, ha, hb, map_add, star_add]

/-- The algebraic tensor square of a subalgebra embeds. -/
theorem squareHom_injective : Function.Injective (squareHom S) :=
  ofAlgTensor_injective.comp
    (TensorProduct.map_injective_of_flat_flat S.subtype.toAlgHom.toLinearMap
      S.subtype.toAlgHom.toLinearMap Subtype.val_injective Subtype.val_injective)

/-- A `*`-subalgebra with a basis of entries of unitary corepresentations is a Hopf
`*`-algebra. -/
theorem isHopfStarSubalgebra_of_basis {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {Q : Type*}
    {V : Q → UnitaryCorep G} {S : StarSubalgebra ℂ G.carrier}
    (b : Module.Basis (Σ q, Fin (V q).dim × Fin (V q).dim) ℂ S)
    (hb : ∀ q i j, (b ⟨q, i, j⟩ : G.carrier) = (V q).mat i j) :
    IsHopfStarSubalgebra G.comul S := by
  -- the comultiplication on the basis
  set δ : S →ₗ[ℂ] S ⊗[ℂ] S := b.constr ℂ fun p => ∑ k, b ⟨p.1, p.2.1, k⟩ ⊗ₜ b ⟨p.1, k, p.2.2⟩
  have hδ (q i j) : δ (b ⟨q, i, j⟩) = ∑ k, b ⟨q, i, k⟩ ⊗ₜ b ⟨q, k, j⟩ := b.constr_basis ..
  have hδΔ (x : S) : squareHom S (δ x) = G.comul x := by
    refine DFunLike.congr_fun (b.ext (f₁ := (squareHom S).toLinearMap ∘ₗ δ)
      (f₂ := G.comul.toAlgHom.toLinearMap ∘ₗ S.subtype.toAlgHom.toLinearMap) fun ⟨q, i, j⟩ => ?_) x
    simp only [LinearMap.comp_apply, hδ, map_sum, AlgHom.toLinearMap_apply, squareHom_tmul, hb]
    exact ((V q).comul_mat i j).symm.trans (congrArg G.comul (hb q i j).symm)
  let δ' : S →⋆ₐ[ℂ] S ⊗[ℂ] S :=
    { toFun := δ
      map_one' := squareHom_injective (by rw [hδΔ, map_one]; exact map_one G.comul)
      map_mul' := fun x y => squareHom_injective (by
        rw [map_mul (squareHom S), hδΔ, hδΔ, hδΔ]; exact map_mul G.comul _ _)
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun r => squareHom_injective (by
        rw [hδΔ, AlgHom.commutes]; exact AlgHomClass.commutes G.comul r)
      map_star' := fun x => squareHom_injective (by
        rw [squareHom_star, hδΔ, hδΔ]; exact StarHomClass.map_star G.comul _) }
  have hassoc : (TensorProduct.assoc ℂ S S S).toLinearMap ∘ₗ δ.rTensor S ∘ₗ δ =
      δ.lTensor S ∘ₗ δ := b.ext fun ⟨q, i, j⟩ => by
    simp only [LinearMap.comp_apply, hδ, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    exact Finset.sum_comm
  -- the counit
  set ε : S →ₗ[ℂ] ℂ := b.constr ℂ fun p => if p.2.1 = p.2.2 then 1 else 0
  have hε (q i j) : ε (b ⟨q, i, j⟩) = if i = j then 1 else 0 := b.constr_basis ..
  have hεl : ε.rTensor S ∘ₗ δ = TensorProduct.mk ℂ ℂ S 1 := b.ext fun ⟨q, i, j⟩ => by
    simp [hδ, hε, TensorProduct.ite_tmul]
  have hεr : ε.lTensor S ∘ₗ δ = (TensorProduct.mk ℂ S ℂ).flip 1 := b.ext fun ⟨q, i, j⟩ => by
    simp [hδ, hε, TensorProduct.tmul_ite]
  -- it is `δ_ij` on every unitary corepresentation with entries in `S`, so it is multiplicative
  have hεV (W : UnitaryCorep G) (e : Fin W.dim → Fin W.dim → S) (he : ∀ i j, e i j = W.mat i j)
      (i j : Fin W.dim) : ε (e i j) = if i = j then 1 else 0 := by
    have hE : UnitaryCorep.scalarMat (of fun i j => ε (e i j)) * W.mat = W.mat := by
      ext a b
      have h1 : δ (e a b) = ∑ k, e a k ⊗ₜ e k b := squareHom_injective (by
        simp only [hδΔ, map_sum, squareHom_tmul, he, W.comul_mat])
      have h2 := congrArg (fun z => (TensorProduct.lid ℂ S z : G.carrier))
        (DFunLike.congr_fun hεl (e a b))
      simpa [h1, he, Matrix.mul_apply, Algebra.algebraMap_eq_smul_one] using h2
    have h1 : UnitaryCorep.scalarMat (G := G) (of fun i j => ε (e i j)) = 1 := by
      rw [← mul_one (UnitaryCorep.scalarMat _), ← W.mat_mem_unitary.2, ← mul_assoc, hE]
    refine (algebraMap ℂ G.carrier).injective ((congrFun₂ h1 i j).trans ?_)
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hε1 : ε 1 = 1 := hεV (.trivial G) (fun _ _ => 1) (fun i j => by
    rw [show i = j from Subsingleton.elim (α := Fin 1) i j]
    exact (Matrix.one_apply_eq (n := Fin 1) j).symm) (0 : Fin 1) (0 : Fin 1)
  have hεmul (x y : S) : ε (x * y) = ε x * ε y := by
    refine DFunLike.congr_fun (DFunLike.congr_fun (b.ext
      (f₁ := (LinearMap.mul ℂ S).compr₂ ε) (f₂ := (LinearMap.mul ℂ ℂ).compl₁₂ ε ε)
      fun ⟨q, i, j⟩ => b.ext fun ⟨r, k, l⟩ => ?_) x) y
    have := hεV ((V q).tensor (V r)) (fun p s => b ⟨q, (finProdFinEquiv.symm p).1,
      (finProdFinEquiv.symm s).1⟩ * b ⟨r, (finProdFinEquiv.symm p).2, (finProdFinEquiv.symm s).2⟩)
      (fun p s => by simp only [MulMemClass.coe_mul, hb]; rfl) (finProdFinEquiv (i, k))
      (finProdFinEquiv (j, l))
    simp only [Equiv.symm_apply_apply] at this
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', hε]
    refine this.trans ((if_congr (finProdFinEquiv.injective.eq_iff.trans Prod.ext_iff)
      rfl rfl).trans ?_)
    by_cases hij : i = j <;> simp [hij]
  -- the antipode
  set σ : S →ₗ[ℂ] S := b.constr ℂ fun p => star (b ⟨p.1, p.2.2, p.2.1⟩)
  have hσ (q i j) : σ (b ⟨q, i, j⟩) = star (b ⟨q, j, i⟩) := b.constr_basis ..
  have hσl : LinearMap.mul' ℂ S ∘ₗ σ.rTensor S ∘ₗ δ = Algebra.linearMap ℂ S ∘ₗ ε :=
    b.ext fun ⟨q, i, j⟩ => Subtype.ext (by
      have := congrFun₂ (V q).mat_mem_unitary.1 i j
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
      simp only [LinearMap.comp_apply, hδ, hε, map_sum, LinearMap.rTensor_tmul, hσ,
        LinearMap.mul'_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
        StarMemClass.coe_star, hb, this]
      split_ifs <;> simp)
  have hσr : LinearMap.mul' ℂ S ∘ₗ σ.lTensor S ∘ₗ δ = Algebra.linearMap ℂ S ∘ₗ ε :=
    b.ext fun ⟨q, i, j⟩ => Subtype.ext (by
      have := congrFun₂ (V q).mat_mem_unitary.2 i j
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
      simp only [LinearMap.comp_apply, hδ, hε, map_sum, LinearMap.lTensor_tmul, hσ,
        LinearMap.mul'_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
        StarMemClass.coe_star, hb, this]
      split_ifs <;> simp)
  exact ⟨squareHom_injective, δ', AlgHom.ofLinearMap ε hε1 hεmul, σ, hδΔ, hassoc, hεl, hεr, hσl,
    hσr⟩

end SharedLemmas.Woronowicz
