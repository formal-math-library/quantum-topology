import Canon.Lemmas.RingTheory.RegularQuotientExt.DiagonalRegular
import Canon.Lemmas.RingTheory.RegularQuotientExt.Dimension
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.DualNumber

/-!
# Bimodules with derivations

Let `F` be a flat algebra over the polynomial ring `k[z]`. A bimodule that has derivations along the
coordinates has no larger projective dimension over `F ⊗[k[z]] Fᵐᵒᵖ` than over `F ⊗[k] Fᵐᵒᵖ`.

## Main definitions

* `CentralRegular.deformedAction`: the bimodule of dual numbers that belongs to a derivation.

## Main results

* `CentralRegular.hasProjectiveDimensionLT_of_derivation`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct MulOpposite

namespace CentralRegular

variable {k : Type u} [Field k] {F C : Type u} [Ring F] [Algebra k F] [Ring C] [Algebra k C]

/-- The homomorphism to dual numbers that belongs to a derivation along `φ`. -/
def dualNumberHom (φ : F →ₐ[k] C) (D : F →ₗ[k] C) (hD : ∀ a b, D (a * b) = D a * φ b + φ a * D b) :
    F →ₐ[k] DualNumber C :=
  AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k C C).toLinearMap.comp φ.toLinearMap +
      ((TrivSqZeroExt.inrHom C C).restrictScalars k).comp D)
    (TrivSqZeroExt.ext (by simp) (by simpa using hD 1 1))
    fun a b => TrivSqZeroExt.ext (by simp) (by simp [hD, add_comm])

/-- The action of the enveloping algebra on dual numbers, where the right action is deformed. -/
def deformedAction (φ : F →ₐ[k] C) (D : F →ₗ[k] C)
    (hD : ∀ a b, D (a * b) = D a * φ b + φ a * D b) :
    F ⊗[k] Fᵐᵒᵖ →ₐ[k] Module.End k (DualNumber C) :=
  (AlgHom.mulLeftRight k (DualNumber C)).comp (Algebra.TensorProduct.map
    ((TrivSqZeroExt.inlAlgHom k C C).comp φ) (AlgHom.op (dualNumberHom φ D hD)))

theorem fst_deformedAction (φ : F →ₐ[k] C) (D : F →ₗ[k] C)
    (hD : ∀ a b, D (a * b) = D a * φ b + φ a * D b) (a : F) (b : Fᵐᵒᵖ) (y : DualNumber C) :
    (deformedAction φ D hD (a ⊗ₜ b) y).fst = φ a * y.fst * φ b.unop := by
  simp [deformedAction, dualNumberHom]

theorem snd_deformedAction (φ : F →ₐ[k] C) (D : F →ₗ[k] C)
    (hD : ∀ a b, D (a * b) = D a * φ b + φ a * D b) (a : F) (b : Fᵐᵒᵖ) (y : DualNumber C) :
    (deformedAction φ D hD (a ⊗ₜ b) y).snd =
      φ a * y.fst * D b.unop + φ a * y.snd * φ b.unop := by
  simp [deformedAction, dualNumberHom]

/-- An additive map that respects elementary tensors is a homomorphism. -/
def homOfTmul {M N : ModuleCat.{u} (F ⊗[k] Fᵐᵒᵖ)} (g : M →+ N)
    (hg : ∀ (a : F) (b : Fᵐᵒᵖ) x, g ((a ⊗ₜ[k] b) • x) = (a ⊗ₜ[k] b) • g x) : M ⟶ N :=
  ModuleCat.ofHom
    { g with
      map_smul' := fun t x => by
        show g (t • x) = t • g x
        induction t with
        | zero =>
          exact (congrArg g (zero_smul (F ⊗[k] Fᵐᵒᵖ) x)).trans
            ((map_zero g).trans (zero_smul (F ⊗[k] Fᵐᵒᵖ) (g x)).symm)
        | add s t hs ht => rw [add_smul, add_smul, map_add, hs, ht]
        | tmul a b => exact hg a b x }

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Algebra (MvPolynomial σ k) F]
  [IsScalarTower k (MvPolynomial σ k) F] [Module.Flat (MvPolynomial σ k) F]

/-- **A bimodule with derivations**: let the bimodule `X` be an algebra `C` over `F` such that each
central coordinate has a derivation `F → C` that takes it to one and the others to zero. Then the
projective dimension of `X` over `F ⊗[k[z]] Fᵐᵒᵖ` is at most that over `F ⊗[k] Fᵐᵒᵖ`. -/
theorem hasProjectiveDimensionLT_of_derivation (φ : F →ₐ[k] C) (D : σ → F →ₗ[k] C)
    (hD : ∀ i a b, D i (a * b) = D i a * φ b + φ a * D i b)
    (hDX : ∀ i j, D i (algebraMap (MvPolynomial σ k) F (.X j)) = if i = j then 1 else 0)
    {X : Type u} [AddCommGroup X] [Module (F ⊗[MvPolynomial σ k] Fᵐᵒᵖ) X] (e : X ≃+ C)
    (he : ∀ (a : F) (b : Fᵐᵒᵖ) x, e ((a ⊗ₜ b : F ⊗[MvPolynomial σ k] Fᵐᵒᵖ) • x) =
      φ a * e x * φ b.unop) {n : ℕ}
    (hX : HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (Algebra.TensorProduct.mapOfCompatibleSMul (MvPolynomial σ k) k k F Fᵐᵒᵖ).toRingHom).obj
        (ModuleCat.of _ X)) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of (F ⊗[MvPolynomial σ k] Fᵐᵒᵖ) X) (n + 1) := by
  refine hasProjectiveDimensionLT_of_deformation (isRegularFamily_diagonal k σ F)
    (isQuotientBy_diagonal k σ F) (fun i _ => ?_) hX
  let π := Algebra.TensorProduct.mapOfCompatibleSMul (MvPolynomial σ k) k k F Fᵐᵒᵖ
  let : Module (F ⊗[k] Fᵐᵒᵖ) (DualNumber C) :=
    Module.compHom _ (deformedAction φ (D i) (hD i)).toRingHom
  have hfst : ∀ (a : F) (b : Fᵐᵒᵖ) (y : DualNumber C),
      ((a ⊗ₜ[k] b) • y).fst = φ a * y.fst * φ b.unop := fst_deformedAction φ (D i) (hD i)
  have hsnd : ∀ (a : F) (b : Fᵐᵒᵖ) (y : DualNumber C), ((a ⊗ₜ[k] b) • y).snd =
      φ a * y.fst * D i b.unop + φ a * y.snd * φ b.unop := snd_deformedAction φ (D i) (hD i)
  let X' := (ModuleCat.restrictScalars π.toRingHom).obj (ModuleCat.of _ X)
  let Y := ModuleCat.of (F ⊗[k] Fᵐᵒᵖ) (DualNumber C)
  have hX' : ∀ (a : F) (b : Fᵐᵒᵖ) (x : X'), e ((a ⊗ₜ[k] b) • x) = φ a * e x * φ b.unop := he
  have hY : ∀ (i : σ) (x : C), φ (algebraMap (MvPolynomial σ k) F (.X i)) * x =
      x * φ (algebraMap (MvPolynomial σ k) F (.X i)) := fun i x => by
    have h : algebraMap (MvPolynomial σ k) F (.X i) ⊗ₜ[MvPolynomial σ k] (1 : Fᵐᵒᵖ) =
        1 ⊗ₜ algebraMap (MvPolynomial σ k) Fᵐᵒᵖ (.X i) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
    have h₁ := he (algebraMap (MvPolynomial σ k) F (.X i)) 1 (e.symm x)
    rw [h, he, e.apply_symm_apply, map_one, one_mul, unop_one, map_one, mul_one] at h₁
    exact h₁.symm
  let jA : X →+ DualNumber C := (TrivSqZeroExt.inrHom C C).toAddMonoidHom.comp e.toAddMonoidHom
  let pA : DualNumber C →+ X :=
    -(e.symm.toAddMonoidHom.comp (TrivSqZeroExt.fstHom ℤ C C : DualNumber C →+* C).toAddMonoidHom)
  let j : X' ⟶ Y := homOfTmul (M := X') (N := Y) jA fun a b x => TrivSqZeroExt.ext
    ((hfst a b _).trans (by
      show φ a * 0 * φ b.unop = 0
      rw [mul_zero, zero_mul])).symm
    ((hX' a b x).trans ((hsnd a b _).trans (by
      show φ a * 0 * D i b.unop + φ a * e x * φ b.unop = φ a * e x * φ b.unop
      rw [mul_zero, zero_mul, zero_add])).symm)
  let p : Y ⟶ X' := homOfTmul (M := Y) (N := X') pA fun a b y => e.injective ((hX' a b _).trans (by
    show φ a * e (-e.symm y.fst) * φ b.unop = e (-e.symm (TrivSqZeroExt.fst ((a ⊗ₜ[k] b) • y)))
    rw [hfst, map_neg, map_neg, e.apply_symm_apply, e.apply_symm_apply, mul_neg, neg_mul])).symm
  have hD1 : D i 1 = 0 := by simpa using hD i 1 1
  have hf : ∀ (l : σ) (y : DualNumber C), (diagonal k σ F l : F ⊗[k] Fᵐᵒᵖ) • y =
      TrivSqZeroExt.inr (if i = l then -y.fst else 0) := fun l y => by
    rw [coe_diagonal, sub_smul]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_sub, hfst, hfst, TrivSqZeroExt.fst_inr, unop_one, map_one, mul_one,
        one_mul, hY]
      exact sub_self _
    · rw [TrivSqZeroExt.snd_sub, hsnd, hsnd, TrivSqZeroExt.snd_inr, unop_one, hD1, map_one φ,
        mul_zero, zero_add, mul_one, one_mul, one_mul, hY]
      show _ - (y.fst * D i (algebraMap (MvPolynomial σ k) F (.X l)) + _) = _
      rw [hDX]
      split_ifs
      · rw [mul_one]
        exact sub_add_cancel_right _ _
      · rw [mul_zero, zero_add]
        exact sub_self _
  refine ⟨Y, j, p, ?_, ?_, fun y => ⟨fun hy => ?_, ?_⟩, fun y => ?_, fun l _ hl y => ?_⟩
  · exact fun x y hxy => e.injective (TrivSqZeroExt.inr_injective hxy)
  · refine fun x => ⟨TrivSqZeroExt.inl (-e x), ?_⟩
    show -e.symm (-e x) = x
    rw [map_neg, neg_neg]
    exact e.symm_apply_apply x
  · have h₀ : TrivSqZeroExt.fst (show DualNumber C from y) = 0 :=
      e.symm.map_eq_zero_iff.1 (neg_eq_zero.1 hy)
    exact ⟨e.symm y.snd, TrivSqZeroExt.ext h₀.symm (e.apply_symm_apply _)⟩
  · rintro ⟨x, rfl⟩
    show -e.symm 0 = (0 : X)
    rw [map_zero, neg_zero]
  · refine (hf i y).trans ?_
    rw [if_pos rfl]
    exact congrArg TrivSqZeroExt.inr ((map_neg e _).trans (congrArg _ (e.apply_symm_apply _))).symm
  · exact (hf l y).trans (by rw [if_neg hl.symm]; exact TrivSqZeroExt.inr_zero C)

end CentralRegular
