import Canon.Lemmas.QuantumGroup.FunctionAlgebra.Coend
import Canon.Lemmas.QuantumGroup.FunctionAlgebra.Translates
import Canon.Lemmas.QuantumMatrix.FunctionAlgebra
import Canon.QuantumGroup.GenericCategory

/-!
# `O_q(SL_n)` is the coend of the fibre functor

Let `q` be a nonzero complex number that is not a root of unity and let
`F : C_q(SL_n) → Vec` be the fibre functor of the category of the finite direct sums of the simple
modules `V_λ` of `U_q(sl_n)`, `λ` dominant.  The Hopf algebra `OqSL ℂ q n`, given by generators and
relations, is `Coend(F)`: it is universal for the dinatural families of bilinear maps on
`F X × (F X)*`, its product comes from the tensor product of the objects and its coproduct is the
coproduct of matrix coefficients.

* `QuantumGroup.OqSL.exists_coend_forget`: the statement.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory WithConv

universe w

namespace Hopf.FDRep

/-- The value of a matrix coefficient at a product, in a basis of the representation. -/
theorem coeff_mul_eq_sum_basis {k A ι : Type*} [Field k] [Ring A] [Algebra k A] [Fintype ι]
    (M : FDRep k A) (b : Module.Basis ι k M.V) (v : M.V) (φ : Module.Dual k M.V) (x y : A) :
    M.coeff v φ (x * y) = ∑ i, M.coeff (b i) φ x * M.coeff v (b.coord i) y := by
  rw [coeff_apply, map_mul, Module.End.mul_apply]
  conv_lhs => rw [← b.sum_repr (M.ρ y v)]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl

end Hopf.FDRep

namespace QuantumGroup

/-- **`O_q(SL_n)` is the coend of the fibre functor of `C_q(SL_n)`.**  Let `q` be a nonzero complex
number that is not a root of unity.  The objects `X` of `C_q(SL_n)` are the finite direct sums of
the simple modules `V_λ` of `U_q(sl_n)`, `λ` dominant, and the fibre functor sends `X` to its vector
space.  There are bilinear maps `c_X : X × X* → O_q(SL_n)` with
* `c_Y (f v, φ) = c_X (v, φ ∘ f)` for every morphism `f : X → Y`;
* for every vector space `W` and all bilinear maps `β_X : X × X* → W` with
  `β_Y (f v, φ) = β_X (v, φ ∘ f)` there is exactly one linear map `g : O_q(SL_n) → W` with
  `g (c_X (v, φ)) = β_X (v, φ)`;
* `c_X (v, φ) * c_Y (w, ψ) = c_(X ⊗ Y) (v ⊗ w, φ ⊗ ψ)`;
* `Δ (c_X (v, φ)) = ∑ c_X (bᵢ, φ) ⊗ c_X (v, bᵢ*)` for every basis `b` of `X`. -/
theorem OqSL.exists_coend_forget {n : ℕ} (hn : 0 < n) (q : ℂˣ)
    [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :
    ∃ c : ∀ X : genericCategory.category (glCartan n) q,
        X.obj.V →ₗ[ℂ] Module.Dual ℂ X.obj.V →ₗ[ℂ] (OqSL ℂ q n).1,
      (∀ {X Y : genericCategory.category (glCartan n) q} (f : X ⟶ Y) v φ,
        c Y (f.hom.1 v) φ = c X v (φ ∘ₗ f.hom.1)) ∧
      (∀ (W : Type w) [AddCommGroup W] [Module ℂ W]
        (β : ∀ X : genericCategory.category (glCartan n) q,
          X.obj.V →ₗ[ℂ] Module.Dual ℂ X.obj.V →ₗ[ℂ] W),
        (∀ {X Y : genericCategory.category (glCartan n) q} (f : X ⟶ Y) v φ,
          β Y (f.hom.1 v) φ = β X v (φ ∘ₗ f.hom.1)) →
          ∃! g : (OqSL ℂ q n).1 →ₗ[ℂ] W, ∀ X v φ, g (c X v φ) = β X v φ) ∧
      (∀ X Y v w φ ψ, c X v φ * c Y w ψ =
        c (X ⊗ Y) (v ⊗ₜ w) (TensorProduct.dualDistrib ℂ X.obj.V Y.obj.V (φ ⊗ₜ ψ))) ∧
      ∀ X m (b : Module.Basis (Fin m) ℂ X.obj.V) v φ,
        (Coalgebra.comul (c X v φ) : (OqSL ℂ q n).1 ⊗[ℂ] (OqSL ℂ q n).1) =
          ∑ i, c X (b i) φ ⊗ₜ c X v (b.coord i) := by
  obtain ⟨-, e, -⟩ := OqSL.exists_bialgEquiv_functionAlgebra (K := ℂ) two_ne_zero hn q
  have hT : ∀ M, functionAlgebra.isTypeOne (glCartan n) q M ↔
      genericCategory.isSumOfSimples (glCartan n) q M := fun M =>
    (exists_isRepHom_pi_simpleModule_iff two_ne_zero Fact.out hq.out M.ρ).symm
  let a : ∀ X : genericCategory.category (glCartan n) q,
      X.obj.V →ₗ[ℂ] Module.Dual ℂ X.obj.V →ₗ[ℂ] functionAlgebra (glCartan n) q := fun X =>
    LinearMap.mk₂ ℂ (fun v φ => ⟨toConv (X.obj.coeff v φ),
        Hopf.FDRep.toConv_coeff_mem_coeffSpan ((hT X.obj).2 X.property) v φ⟩)
      (fun v w φ => Subtype.ext (LinearMap.map_add₂ (Hopf.FDRep.coeffLin X.obj) v w φ))
      (fun r v φ => Subtype.ext (LinearMap.map_smul₂ (Hopf.FDRep.coeffLin X.obj) r v φ))
      (fun v φ ψ => Subtype.ext (map_add (Hopf.FDRep.coeffLin X.obj v) φ ψ))
      fun r v φ => Subtype.ext (map_smul (Hopf.FDRep.coeffLin X.obj v) r φ)
  refine ⟨fun X => (a X).compr₂ e.symm.toLinearMap, fun {X Y} f v φ => congrArg e.symm
    (Subtype.ext (congrArg toConv (functionAlgebra.coeff_comp f.hom.2 v φ))),
    fun W _ _ β hβ => ?_, fun X Y v w φ ψ => ?_, fun X m b v φ => ?_⟩
  · obtain ⟨g, hg, hg'⟩ := functionAlgebra.existsUnique_desc (glCartan n) q
      (fun M hM => β ⟨M, (hT M).1 hM⟩) fun M N hM hN f hf v φ =>
        hβ (X := ⟨M, (hT M).1 hM⟩) (Y := ⟨N, (hT N).1 hN⟩) (ObjectProperty.homMk ⟨f, hf⟩) v φ
    refine ⟨g ∘ₗ e.toLinearMap, fun X v φ => ?_, fun g₁ h₁ => ?_⟩
    · exact (congrArg g (e.apply_symm_apply _)).trans (hg X.obj ((hT _).2 X.property) v φ)
    · exact LinearMap.ext fun x => (congrArg g₁ (e.symm_apply_apply x)).symm.trans
        (LinearMap.congr_fun (hg' (g₁ ∘ₗ e.symm.toLinearMap) fun M hM => h₁ ⟨M, (hT M).1 hM⟩) (e x))
  · exact (map_mul e.symm _ _).symm.trans (congrArg e.symm
      (Subtype.ext (Hopf.FDRep.toConv_coeff_mul_toConv_coeff X.obj Y.obj v φ w ψ)))
  · have h : Coalgebra.comul (R := ℂ) (a X v φ) = ∑ i, a X (b i) φ ⊗ₜ a X v (b.coord i) :=
      Hopf.DualSubalgebra.comul_eq (functionAlgebra.isClosed_subalgebra (glCartan n) q) fun x y =>
        (functionAlgebra.tensor_sum_tmul (glCartan n) q Finset.univ _ _ x y).trans
          (X.obj.coeff_mul_eq_sum_basis b v φ x y).symm
    refine (CoalgHomClass.map_comp_comul_apply e.symm (a X v φ)).symm.trans ?_
    rw [h, map_sum]
    rfl

end QuantumGroup
