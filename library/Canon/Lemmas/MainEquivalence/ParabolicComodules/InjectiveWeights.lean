import Canon.Lemmas.Comodule.GradedInjective
import Canon.Lemmas.Comodule.Tannaka.NaturalEndomorphism
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Coinduction
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Positivity
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.MvPolynomial

/-!
# Injective comodules with bounded weights

Let `P` be the attractor of a one-parameter group `l`. A representation of `P` whose weights under
`l` are at most `w` embeds into an injective representation with the same property: the
representation coinduced from `l`. It is injective as all representations of `l` are, and its
weights are bounded as an element of `P` never lowers the weights.

## Main results

* `MainEquivalence.exists_injective_hasWeightsLE`: the embedding.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open WithConv
open scoped TensorProduct

namespace MainEquivalence

section Coinduced

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (ψ : A →ₐc[k] AddMonoidAlgebra k ℤ)

/-- An element of a tensor product is zero if all functionals on one factor kill it. -/
theorem eq_zero_of_forall_lTensor {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {x : V ⊗[k] W}
    (h : ∀ f : W →ₗ[k] k, TensorProduct.rid k V (f.lTensor V x) = 0) : x = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k W
  refine (TensorProduct.equivFinsuppOfBasisRight (M := V) b).map_eq_zero_iff.1
    (Finsupp.ext fun i => ?_)
  have h₁ : Finsupp.lapply i ∘ₗ (TensorProduct.equivFinsuppOfBasisRight (M := V) b).toLinearMap =
      (TensorProduct.rid k V).toLinearMap ∘ₗ (b.coord i).lTensor V :=
    TensorProduct.ext' fun m a => by simp
  exact (LinearMap.congr_fun h₁ x).trans (h _)

/-- The coefficient of a weight after a linear map. -/
theorem coeffAt_rTensor {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (g : V →ₗ[k] W) (m : ℤ) (x : V ⊗[k] A) :
    Comod.coeffAt W m (g.rTensor _ ((ψ : A →ₗ[k] AddMonoidAlgebra k ℤ).lTensor V x)) =
      g (TensorProduct.rid k V ((FDComod.weightFunctional ψ m).lTensor V x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v a =>
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, Comod.coeffAt_tmul, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, map_smul]
    rfl

variable {ψ} in
/-- The weights of a coinduced comodule are bounded if the left weight of a function is at least its
right weight. -/
theorem HasWeightsLE.of_coinduced (hψ : ∀ m n : ℤ, m < n → ∀ f : WithConv (A →ₗ[k] k),
      weightConv ψ k m * f * weightConv ψ k n = 0) {N I : Comod.{u, u, u} k A} (h : I →ₗ[k] N)
    (hh : ∀ v, (ψ : A →ₗ[k] AddMonoidAlgebra k ℤ).lTensor N (N.coact (h v)) =
      h.rTensor _ ((ψ : A →ₗ[k] AddMonoidAlgebra k ℤ).lTensor I (I.coact v)))
    (hinj : Function.Injective (h.rTensor A ∘ₗ I.coact)) {w : ℤ} (hN : HasWeightsLE ψ w N) :
    HasWeightsLE ψ w I := by
  intro n hn v
  obtain ⟨d, i, hi, x, rfl⟩ := Comod.exists_finite_mono_mem I v
  let M : FDComod k A :=
    { Comod.coordComod d with isFinite := inferInstanceAs (Module.Finite k (Fin d.1 → k)) }
  let e : M →ₗ[k] I := Comod.Hom.toLinearMap i
  have he : ∀ y, I.coact (e y) = e.rTensor A (M.coact y) := Comod.Hom.comm_apply i
  let N' := (Comod.restriction ψ).obj N
  have hproj : ∀ m (y : M), Comod.weightProj N' m (h (e y)) =
      h (e (FDComod.act (FDComod.weightFunctional ψ m) M y)) := fun m y => by
    refine (congrArg (Comod.coeffAt N m) ((hh (e y)).trans ?_)).trans
      (coeffAt_rTensor ψ (h ∘ₗ e) m (M.coact y))
    rw [he, LinearMap.rTensor_comp, LinearMap.comp_apply]
    exact congrArg _ (ComoduleComplex.lTensor_rTensor _ e _).symm
  have hproj' : ∀ m, w < m → ∀ z, Comod.weightProj N' m z = 0 := fun m hm z => by
    have h₁ := coeffAt_rTensor ψ (.id : N →ₗ[k] N) m (N.coact z)
    rw [hN m hm z, map_zero, map_zero, LinearMap.rTensor_id] at h₁
    exact h₁
  suffices h₀ : FDComod.act (FDComod.weightFunctional ψ n) M x = 0 by
    change (FDComod.weightFunctional ψ n).lTensor I (I.coact (e x)) = 0
    rw [he, ← ComoduleComplex.lTensor_rTensor]
    exact (congrArg _ ((TensorProduct.rid k M).map_eq_zero_iff.1 h₀)).trans (map_zero _)
  refine (map_eq_zero_iff e hi).1 ((map_eq_zero_iff _ hinj).1
    (eq_zero_of_forall_lTensor fun f => ?_))
  have hf : ∀ t : M ⊗[k] A, TensorProduct.rid k N (f.lTensor N ((h ∘ₗ e).rTensor A t)) =
      h (e (TensorProduct.rid k M (f.lTensor M t))) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v a => simp
  have h₁ := hf (M.coact (FDComod.act (FDComod.weightFunctional ψ n) M x))
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, ← he] at h₁
  refine h₁.trans ?_
  set z := FDComod.act f M (FDComod.act (FDComod.weightFunctional ψ n) M x)
  have h₂ : Comod.weightFamily N' (h (e z)) = 0 := Finsupp.ext fun m => by
    refine (Comod.weightFamily_apply N' _ m).trans ?_
    rcases le_or_gt n m with hm | hm
    · exact hproj' m (hn.trans_le hm) _
    · have h₃ := congrArg (fun f => FDComod.act f.ofConv M x) (hψ m n hm (toConv f))
      simp only [FDComod.act_mul] at h₃
      have h₄ : FDComod.act (FDComod.weightFunctional ψ m) M z = 0 :=
        h₃.trans (LinearMap.congr_fun (FDComod.act_zero M) x)
      refine (hproj m z).trans ?_
      rw [h₄, map_zero, map_zero]
      rfl
  exact (Comod.sum_weightFamily N' (h (e z))).symm.trans (h₂ ▸ map_zero _)

end Coinduced

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ}

/-- An algebra of finite type has countable dimension. -/
theorem rank_le_aleph0 (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
    Module.rank k A ≤ Cardinal.aleph0 := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    ‹Algebra.FiniteType k A›
  refine (LinearMap.rank_le_of_surjective f.toLinearMap hf).trans ?_
  rw [MvPolynomial.rank_eq_lift, Cardinal.lift_le_aleph0]
  exact Cardinal.mk_le_aleph0

/-- A representation of the attractor of `l` whose weights are at most `w` embeds into an injective
one with the same property. -/
theorem exists_injective_hasWeightsLE [Algebra.FiniteType k H]
    (N : Comod.{u, u, u} k (ParabolicFunctions φ l))
    (hN₀ : Module.rank k N ≤ Cardinal.aleph0) {w : ℤ}
    (hN : HasWeightsLE (parabolicCocharacter φ l) w N) :
    ∃ (I : Comod.{u, u, u} k (ParabolicFunctions φ l)) (i : N ⟶ I), Mono i ∧ Injective I ∧
      Module.rank k I ≤ Cardinal.aleph0 ∧ HasWeightsLE (parabolicCocharacter φ l) w I := by
  obtain ⟨I, i, h, hi, hI, hh, hinj⟩ := Comod.exists_coinduced (parabolicCocharacter φ l) N
  have : Algebra.FiniteType k (ParabolicFunctions φ l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  refine ⟨I, i, hi, hI, (LinearMap.rank_le_of_injective _ hinj).trans ?_,
    hN.of_coinduced (fun m n hmn => weightConv_mul_mul_eq_zero φ l hmn) h hh hinj⟩
  rw [rank_tensorProduct', ← Cardinal.aleph0_mul_aleph0]
  exact mul_le_mul' hN₀ (rank_le_aleph0 _)

end MainEquivalence

end
