/-
The compatibility of a stellar structure with a symmetric Frobenius form, by the flip bimodule.
-/
import Mathlib.LinearAlgebra.TensorProduct.Opposite
import Mathlib.RingTheory.TensorProduct.Maps
import Canon.Lemmas.Morita.Pairing
import Canon.Morita.Companion
import Canon.Morita.FrobStar

/-!
# The compatibility of a stellar structure with a Frobenius form

Let `(s, σ)` be a stellar structure on an algebra `A`, with the bimodules `M` and `N`, and let `l`
be a linear form on `A` with `l (a * b) = l (b * a)`.  With `M` as a right and `N` as a left module
over `A ⊗ A`, and with the flip bimodule `τ` between them, `σ` gives isomorphisms `M ⊗ τ ≅ M` and
`τ ⊗ N ≅ N`, and `m ⊗ n ↦ l (ε (n ⊗ m))` is a linear form on `M ⊗ N`.  So there are two linear forms
on `M ⊗ τ ⊗ N`; the objects of `Frob*` are the quintuples for which they agree.

## Main results

* `Morita.FrobStar.exists_eq_iff`
-/

universe u

open CategoryTheory MulOpposite

open scoped TensorProduct

noncomputable section

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {X : Type*} [AddCommGroup X] [Module k X]

/-- An `(A, Bᵒᵖ)`-bimodule as a left module over `A ⊗ B`, with `(a ⊗ b) · x = a · x · b`. -/
def toLeft (s : Bimodule k A Bᵐᵒᵖ X) : Bimodule k (A ⊗[k] B) k X where
  lsmul := Algebra.TensorProduct.lift s.lsmul (s.rsmul.comp (AlgEquiv.opOp k B).toAlgHom)
    fun a _ => LinearMap.ext fun x => s.lsmul_rsmul a _ x
  rsmul := (Algebra.ofId k (Module.End k X)).comp (AlgEquiv.toOpposite k k).symm.toAlgHom
  lsmul_rsmul _ c x := map_smul _ c.unop x

/-- A `(Bᵒᵖ, A)`-bimodule as a right module over `A ⊗ B`, with `x · (a ⊗ b) = b · x · a`. -/
def toRight (s : Bimodule k Bᵐᵒᵖ A X) : Bimodule k k (A ⊗[k] B) X where
  lsmul := Algebra.ofId k (Module.End k X)
  rsmul := (Algebra.TensorProduct.lift s.rsmul s.lsmul
    fun _ b => LinearMap.ext fun x => (s.lsmul_rsmul b _ x).symm).comp
      (Algebra.TensorProduct.opAlgEquiv k k A B).symm.toAlgHom
  lsmul_rsmul c a x := by simp only [Algebra.ofId_apply, Module.algebraMap_end_apply, map_smul]

variable (k A) in
/-- The flip bimodule `τ` over `A ⊗ A`: the algebra itself, with the two factors exchanged in the
action on the right. -/
def flipBimodule : Bimodule k (A ⊗[k] A) (A ⊗[k] A) (A ⊗[k] A) :=
  (regular k (A ⊗[k] A)).restrict (AlgHom.id k _)
    (AlgHom.op (Algebra.TensorProduct.comm k A A).toAlgHom)

end Bimodule

open Bimodule

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

namespace Context

variable (s : Context A A.op)

/-- The bimodule `M` of a Morita context between `A` and `Aᵒᵖ` as a right module over `A ⊗ A`. -/
abbrev rightModule : Bimodule k k (A.carrier ⊗[k] A.carrier) s.M.carrier :=
  toRight (A := A.carrier) (B := A.carrier) s.M.str

/-- The bimodule `N` of a Morita context between `A` and `Aᵒᵖ` as a left module over `A ⊗ A`. -/
abbrev leftModule : Bimodule k (A.carrier ⊗[k] A.carrier) k s.N.carrier :=
  toLeft (A := A.carrier) (B := A.carrier) s.N.str

/-- The linear form `m ⊗ n ↦ l (ε (n ⊗ m))` on `M ⊗ N`, for a linear form `l` with
`l (a * b) = l (b * a)`. -/
def tracePairing (l : A.carrier →ₗ[k] k) (hl : ∀ a b : A.carrier, l (a * b) = l (b * a)) :
    Tensor s.rightModule s.leftModule →ₗ[k] k :=
  Tensor.lift ((tmul s.N.str s.M.str).compr₂
    (l ∘ₗ (BimoduleCat.Hom.toLinearMap s.counit.hom : _ →ₗ[k] A.carrier))).flip fun e m n => by
      induction e using TensorProduct.induction_on with
      | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
      | tmul a b =>
        show l (s.pairA n (s.M.str.rsmul (op a) (s.M.str.lsmul (Alg2.opEquiv A b) m))) =
          l (s.pairA (s.N.str.lsmul a (s.N.str.rsmul (op (Alg2.opEquiv A b)) n)) m)
        rw [pairA_rsmul, pairA_lsmul, hl]
        exact congrArg (fun x => l (a * s.counit.hom x)) (tmul_rsmul _ n m).symm
      | add x y hx hy => simp only [op_add, map_add, LinearMap.add_apply, hx, hy]

end Context

namespace Stellar

variable (S : Stellar A)

/-- The structure isomorphism of a stellar structure on the bimodule `M`, as a linear map. -/
def mapM : S.s.M.carrier →ₗ[k] S.s.M.carrier :=
  (BimoduleCat.Hom.toLinearMap S.σ.hom.f : S.s.M.carrier →ₗ[k] S.s.conj.M.carrier)

/-- The structure isomorphism of a stellar structure on the bimodule `N`, as a linear map. -/
def mapN : S.s.N.carrier →ₗ[k] S.s.N.carrier :=
  (BimoduleCat.Hom.toLinearMap S.σ.hom.g : S.s.N.carrier →ₗ[k] S.s.conj.N.carrier)

theorem mapM_rsmul (e : A.carrier ⊗[k] A.carrier) (m : S.s.M.carrier) :
    S.mapM (S.s.rightModule.rsmul (op e) m) =
      S.s.rightModule.rsmul (op (Algebra.TensorProduct.comm k A.carrier A.carrier e))
        (S.mapM m) := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
  | tmul a b =>
    exact (BimoduleCat.Hom.map_rsmul S.σ.hom.f (op a) _).trans
      (congrArg (S.s.M.str.lsmul (Alg2.opEquiv A a))
        (BimoduleCat.Hom.map_lsmul S.σ.hom.f (Alg2.opEquiv A b) m)) |>.trans
          (S.s.M.str.lsmul_rsmul _ _ _)
  | add x y hx hy => simp only [op_add, map_add, LinearMap.add_apply, hx, hy]

theorem mapN_lsmul (e : A.carrier ⊗[k] A.carrier) (n : S.s.N.carrier) :
    S.mapN (S.s.leftModule.lsmul e n) =
      S.s.leftModule.lsmul (Algebra.TensorProduct.comm k A.carrier A.carrier e) (S.mapN n) := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b =>
    exact (BimoduleCat.Hom.map_lsmul S.σ.hom.g a _).trans
      (congrArg (S.s.N.str.rsmul (op (Alg2.opEquiv A a)))
        (BimoduleCat.Hom.map_rsmul S.σ.hom.g (op (Alg2.opEquiv A b)) n)) |>.trans
          (S.s.N.str.lsmul_rsmul _ _ _).symm
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem mapM_mapM (m : S.s.M.carrier) : S.mapM (S.mapM m) = m :=
  congrArg (fun p : S.s ⟶ S.s.conj.conj => p.f m) S.conj_comp

theorem mapN_mapN (n : S.s.N.carrier) : S.mapN (S.mapN n) = n :=
  congrArg (fun p : S.s ⟶ S.s.conj.conj => p.g n) S.conj_comp

/-- The isomorphism `M ⊗ τ ≅ M` of a stellar structure, `m ⊗ t ↦ σ (m · t)`. -/
def tensorFlip : Tensor S.s.rightModule (flipBimodule k A.carrier) ≃ₗ[k] S.s.M.carrier :=
  LinearEquiv.ofLinearMap
    (Tensor.lift
      ((S.s.rightModule.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap).flip.compr₂ S.mapM)
      fun e m t => congrArg S.mapM
        (LinearMap.congr_fun (map_mul S.s.rightModule.rsmul (op t) (op e)) m).symm)
    ((tmul _ _).flip 1 ∘ₗ S.mapM)
    (LinearMap.ext fun m => (congrArg S.mapM
      (LinearMap.congr_fun (map_one S.s.rightModule.rsmul) (S.mapM m))).trans (S.mapM_mapM m))
    (Tensor.ext (LinearMap.ext₂ fun m t => (congrArg (fun x => tmul S.s.rightModule _ x 1)
      (S.mapM_mapM (S.s.rightModule.rsmul (op t) m))).trans ((tmul_rsmul t m 1).trans
        (congrArg (tmul S.s.rightModule (flipBimodule k A.carrier) m) (mul_one t)))))

/-- The isomorphism `τ ⊗ N ≅ N` of a stellar structure, `t ⊗ n ↦ t · σ n`. -/
def flipTensor : Tensor (flipBimodule k A.carrier) S.s.leftModule ≃ₗ[k] S.s.N.carrier :=
  LinearEquiv.ofLinearMap
    (Tensor.lift (S.s.leftModule.lsmul.toLinearMap.compl₂ S.mapN) fun e t n =>
      (LinearMap.congr_fun (map_mul S.s.leftModule.lsmul t _) (S.mapN n)).trans
        (congrArg (S.s.leftModule.lsmul t) (S.mapN_lsmul e n).symm))
    (tmul (flipBimodule k A.carrier) S.s.leftModule 1 ∘ₗ S.mapN)
    (LinearMap.ext fun n =>
      (LinearMap.congr_fun (map_one S.s.leftModule.lsmul) _).trans (S.mapN_mapN n))
    (Tensor.ext (LinearMap.ext₂ fun t n => by
      let c := Algebra.TensorProduct.comm k A.carrier A.carrier
      have h : S.mapN (S.s.leftModule.lsmul t (S.mapN n)) = S.s.leftModule.lsmul (c t) n :=
        (S.mapN_lsmul t _).trans (congrArg (S.s.leftModule.lsmul (c t)) (S.mapN_mapN n))
      have h' : (1 : A.carrier ⊗[k] A.carrier) * c (c t) = t :=
        (one_mul _).trans (TensorProduct.comm_comm _ _ _ t)
      exact (congrArg (tmul (flipBimodule k A.carrier) S.s.leftModule 1) h).trans
        ((tmul_rsmul (c t) 1 n).symm.trans
          (congrArg (fun x => tmul (flipBimodule k A.carrier) S.s.leftModule x n) h'))))

/-- The isomorphism `M ⊗ τ ≅ M` is one of right modules over `A ⊗ A`. -/
theorem tensorFlip_rsmul (e : (A.carrier ⊗[k] A.carrier)ᵐᵒᵖ)
    (z : Tensor S.s.rightModule (flipBimodule k A.carrier)) :
    S.tensorFlip ((S.s.rightModule.tensor (flipBimodule k A.carrier)).rsmul e z) =
      S.s.rightModule.rsmul e (S.tensorFlip z) := by
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero]
  | tmul m t =>
    let c := Algebra.TensorProduct.comm k A.carrier A.carrier
    refine (congrArg S.mapM (LinearMap.congr_fun
      (map_mul S.s.rightModule.rsmul (op (c e.unop)) (op t)) m)).trans ((S.mapM_rsmul _ _).trans ?_)
    exact congrArg (fun x => S.s.rightModule.rsmul (op x) _) (TensorProduct.comm_comm _ _ _ e.unop)
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The isomorphism `τ ⊗ N ≅ N` is one of left modules over `A ⊗ A`. -/
theorem flipTensor_lsmul (e : A.carrier ⊗[k] A.carrier)
    (z : Tensor (flipBimodule k A.carrier) S.s.leftModule) :
    S.flipTensor (((flipBimodule k A.carrier).tensor S.s.leftModule).lsmul e z) =
      S.s.leftModule.lsmul e (S.flipTensor z) := by
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero]
  | tmul t n => exact LinearMap.congr_fun (map_mul S.s.leftModule.lsmul e t) (S.mapN n)
  | add z w hz hw => simp only [map_add, hz, hw]

variable (l : A.carrier →ₗ[k] k) (hl : ∀ a b : A.carrier, l (a * b) = l (b * a))

/-- The linear form on `M ⊗ τ ⊗ N` that uses the isomorphism `M ⊗ τ ≅ M`. -/
def formM : Tensor (S.s.rightModule.tensor (flipBimodule k A.carrier)) S.s.leftModule →ₗ[k] k :=
  S.s.tracePairing l hl ∘ₗ
    Tensor.map S.tensorFlip.toLinearMap LinearMap.id S.tensorFlip_rsmul fun _ _ => rfl

/-- The linear form on `M ⊗ τ ⊗ N` that uses the isomorphism `τ ⊗ N ≅ N`. -/
def formN : Tensor (S.s.rightModule.tensor (flipBimodule k A.carrier)) S.s.leftModule →ₗ[k] k :=
  S.s.tracePairing l hl ∘ₗ
    Tensor.map LinearMap.id S.flipTensor.toLinearMap (fun _ _ => rfl) S.flipTensor_lsmul ∘ₗ
      (Tensor.assoc _ _ _).toLinearMap

theorem formM_eq_formN_iff : S.formM l hl = S.formN l hl ↔
    ∀ (n : S.s.N.carrier) (m : S.s.M.carrier),
      l (S.s.counit.hom (tmul S.s.N.str S.s.M.str (S.σ.hom.g n) m)) =
        l (S.s.counit.hom (tmul S.s.N.str S.s.M.str n (S.σ.hom.f m))) := by
  have hN (m t n) : S.formN l hl (tmul _ _ (tmul _ _ m t) n) =
      l (S.s.pairA (S.mapN n) (S.s.rightModule.rsmul (op t) m)) :=
    congrArg (S.s.tracePairing l hl) (tmul_rsmul t m (S.mapN n)).symm
  have hM (m t n) : S.formM l hl (tmul _ _ (tmul _ _ m t) n) =
      l (S.s.pairA n (S.mapM (S.s.rightModule.rsmul (op t) m))) :=
    rfl
  refine ⟨fun h n m => ?_, fun h => Tensor.ext (LinearMap.ext₂ fun z n => ?_)⟩
  · have h1 : S.s.rightModule.rsmul (op 1) m = m :=
      LinearMap.congr_fun (map_one S.s.rightModule.rsmul) m
    have h2 := hM m 1 n
    rw [h, hN, h1] at h2
    exact h2
  · induction z using Tensor.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul m t => exact (h n (S.s.rightModule.rsmul (op t) m)).symm.trans (hN m t n).symm
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

end Stellar

/-- **The objects of `Frob*`** (schommer-pries-thesis-2d-extended-tqft p. 273, Definition 3.82).  A
quintuple `(A, s, σ, e, l)` is one if and only if `A` is separable, `(A, e, l)` is a symmetric
Frobenius algebra and the two linear forms on `M ⊗ τ ⊗ N` that `σ` gives agree. -/
theorem FrobStar.exists_eq_iff (S : Stellar A) (e : A.carrier ⊗[k] A.carrier)
    (l : A.carrier →ₗ[k] k) :
    (∃ X : FrobStar k, (⟨X.A, X.stellar, X.e, X.form⟩ :
        Σ A : Alg2.{u} k, Stellar A × (A.carrier ⊗[k] A.carrier) × (A.carrier →ₗ[k] k)) =
          ⟨A, S, e, l⟩) ↔
      Frobenius.IsSeparableAlgebra k A.carrier ∧
        ∃ h : Frobenius.IsSymmetricFrobeniusTriple l e,
          S.formM l h.symmetric = S.formN l h.symmetric := by
  simp only [Stellar.formM_eq_formN_iff]
  constructor
  · rintro ⟨X, hX⟩
    cases hX
    exact ⟨X.separable, X.frobenius, X.compatible⟩
  · rintro ⟨hA, h, hc⟩
    exact ⟨⟨A, S, e, l, hA, h, hc⟩, rfl⟩

end Morita
