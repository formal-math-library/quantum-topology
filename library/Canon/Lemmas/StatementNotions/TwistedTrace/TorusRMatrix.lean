/-
The torus on products of objects of `Rep_q(G)`.
-/
import Canon.ChainFactorization.ModuliAlgebra
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusScale

/-!
# The torus and the R-matrix

The torus acts on a product of two objects through both factors, and this action commutes with the
R-matrix.

* `StatementNotions.TwistedTrace.torusScale_tensorObj`: the action on a product.
* `StatementNotions.TwistedTrace.commute_map_torusScale_rMatrix`: the R-matrix.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.TwistedTrace

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The torus acts on products through both factors. -/
theorem torusScale_tensorObj (c : Multiplicative Λ →* ℂˣ) (V W : FreeLusztigRep G ℂ q) :
    torusScale c (ModuliGenerators.tensorObj V W) =
      TensorProduct.map (torusScale c V) (torusScale c W) :=
  tensor_ext_homogeneous fun x v hv y w hw => by
    refine (torusScale_of_mem c (V ⊗ W) (Submodule.tmul_mem_tensorGrading hv hw)).trans ?_
    change _ = torusScale c V v ⊗ₜ[ℂ] torusScale c W w
    rw [torusScale_of_mem c V hv, torusScale_of_mem c W hw, TensorProduct.smul_tmul_smul,
      ofAdd_add, map_mul, Units.val_mul]
    rfl

/-- The R-matrix commutes with the torus. -/
theorem commute_map_torusScale_rMatrix (D : RibbonDatum G ℂ q) (c : Multiplicative Λ →* ℂˣ)
    (V W : FreeLusztigRep G ℂ q) :
    Commute (TensorProduct.map (torusScale c V) (torusScale c W)) (rMatrix D V W) := by
  obtain ⟨e, he⟩ := (isRMatrixFamily_rFamily D).exists_iso V W
  have h := comp_torusScale c e.hom
  have h1 : torusScale c (V ⊗ W) = TensorProduct.map (torusScale c V) (torusScale c W) :=
    torusScale_tensorObj c V W
  have h2 : torusScale c (W ⊗ V) = TensorProduct.map (torusScale c W) (torusScale c V) :=
    torusScale_tensorObj c W V
  rw [he, h1, h2] at h
  refine LinearMap.ext fun t => (TensorProduct.comm ℂ V.obj.V W.obj.V).injective ?_
  have h3 := LinearMap.congr_fun h t
  have h4 : ∀ s, TensorProduct.map (torusScale c W) (torusScale c V)
      (TensorProduct.comm ℂ V.obj.V W.obj.V s) = TensorProduct.comm ℂ V.obj.V W.obj.V
        (TensorProduct.map (torusScale c V) (torusScale c W) s) := fun s =>
    TensorProduct.map_comm _ _ _
  exact (h3.trans (h4 _)).symm

end StatementNotions.TwistedTrace

end
