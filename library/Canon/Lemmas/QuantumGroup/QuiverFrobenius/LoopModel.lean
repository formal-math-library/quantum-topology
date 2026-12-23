/-
A model of a loop with independent central coefficients.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LoopRepresentation
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionIndependence
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.InjectiveArrow
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Flat.Basic

/-!
# The loop model

In the representation on two copies of the reflection algebra the entries of `C (A)` and `C (D)`
commute and send `1 ⊗ 1` to the tensors of their products, so they are algebraically independent
as soon as the entries of `C` are.  Hence the Frobenius map of a loop is injective.

* `QuantumGroup.QuiverFrobenius.exists_loopModel`: the model.
* `QuantumGroup.QuiverFrobenius.injective_loop_of_coeff`: injectivity for a single loop.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

open Matrix TensorProduct SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type w} [Field k] {q : kˣ} {ℓ N : ℕ}

/-- **A loop model**: matrices satisfying the equations of a loop with independent entries of
`C (A)` and `C (D)`. -/
theorem exists_loopModel (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
    (e : MvPolynomial (Fin N × Fin N) k →ₐ[k] ReflectionAlgebra q N)
    (he : ∀ i j, e (MvPolynomial.X (i, j)) = reflectionCoeff q N ℓ i j)
    (hei : Function.Injective e) :
    ∃ (B : Type w) (_ : Ring B) (_ : Algebra k B) (A A' D D' : Matrix (Fin N) (Fin N) B)
      (h : IsLoopPair q A D) (hA₁ : A * A' = 1) (hA₂ : A' * A = 1) (hD₁ : D * D' = 1)
      (hD₂ : D' * D = 1)
      (ψ : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) k →ₐ[k] B),
      (∀ i j, ψ (MvPolynomial.X (.inl (i, j))) =
        reflectionLift A A' h.aa hA₁ hA₂ (reflectionCoeff q N ℓ i j)) ∧
      (∀ i j, ψ (MvPolynomial.X (.inr (i, j))) =
        reflectionLift D D' h.dd hD₁ hD₂ (reflectionCoeff q N ℓ i j)) ∧
      Function.Injective ψ := by
  let B := Module.End k (ReflectionAlgebra q N ⊗[k] ReflectionAlgebra q N)
  have hA : (reflGen q N).map (loopRepLeft q N) = loopMatA q N := rfl
  obtain ⟨hA₁, hA₂⟩ := reflGen_map_mul (loopRepLeft q N)
  have hFA : reflectionLift (loopMatA q N) ((reflInv q N).map (loopRepLeft q N))
      isLoopPair_loopRep.aa hA₁ hA₂ = loopRepLeft q N :=
    reflectionAlgHom_ext fun i j => reflectionLift_gen _ _ _ i j
  have hC : ∀ i j (r : ReflectionAlgebra q N),
      Commute (loopRepLeft q N (reflectionCoeff q N ℓ i j)) (loopRepRight r) := fun i j r => by
    have hgen : ∀ a b, Commute (loopRepLeft q N (reflectionCoeff q N ℓ i j))
        ((reflGen q N).map (loopRepRight (q := q) (N := N)) a b) := fun a b => by
      rw [reflGen_map_loopRepRight]
      exact isLoopPair_loopRep.commute_reflectionCoeff_left hq hℓ h1 _ hA i j a b
    obtain ⟨h₁, h₂⟩ := reflGen_map_mul (loopRepRight (q := q) (N := N))
    exact Subalgebra.mem_centralizer_iff k |>.1 (reflection_induction
      (S := (Subalgebra.centralizer k
        {loopRepLeft q N (reflectionCoeff q N ℓ i j)}).comap (loopRepRight (q := q) (N := N)))
      (fun a b => (Subalgebra.mem_centralizer_iff k).2 fun _ hg => by
        rw [Set.mem_singleton_iff.1 hg]
        exact (hgen a b).eq)
      (fun a b => (Subalgebra.mem_centralizer_iff k).2 fun _ hg => by
        rw [Set.mem_singleton_iff.1 hg]
        exact (commute_inverse_entry h₁ h₂ hgen a b).eq)
      r) _ rfl
  have hcomm : ∀ x y, Commute ((loopRepLeft q N).comp e x) (loopRepRight.comp e y) := fun x y => by
    induction x using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact Algebra.commutes r _
    | add x x' hx hx' => rw [map_add]; exact hx.add_left hx'
    | mul_X x p hx =>
      rw [map_mul]
      refine hx.mul_left ?_
      rw [AlgHom.comp_apply, he]
      exact hC p.1 p.2 _
  let Ψ := Algebra.TensorProduct.lift ((loopRepLeft q N).comp e) (loopRepRight.comp e) hcomm
  let E := MvPolynomial.tensorEquivSum k (Fin N × Fin N) (Fin N × Fin N) k
  refine ⟨B, inferInstance, inferInstance, loopMatA q N, (reflInv q N).map (loopRepLeft q N),
    loopMatD q N, loopMatDInv q N, isLoopPair_loopRep, hA₁, hA₂, loopMatD_mul_inv,
    loopMatDInv_mul, Ψ.comp E.symm.toAlgHom, fun i j => ?_, fun i j => ?_, ?_⟩
  · show Ψ (E.symm (MvPolynomial.X (.inl (i, j)))) = _
    rw [hFA, show E.symm (MvPolynomial.X (.inl (i, j))) = MvPolynomial.X (i, j) ⊗ₜ 1 from
      E.symm_apply_eq.2 (MvPolynomial.tensorEquivSum_X_tmul_one (i, j)).symm,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, AlgHom.comp_apply, he]
  · show Ψ (E.symm (MvPolynomial.X (.inr (i, j)))) = _
    rw [show E.symm (MvPolynomial.X (.inr (i, j))) = 1 ⊗ₜ MvPolynomial.X (i, j) from
      E.symm_apply_eq.2 (MvPolynomial.tensorEquivSum_one_tmul_X (i, j)).symm,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply, he]
    rfl
  · have key : ∀ z, Ψ z (1 ⊗ₜ 1) = TensorProduct.map e.toLinearMap e.toLinearMap z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | tmul x y => exact loopRep_apply_one (e x) (e y)
    intro x y hxy
    refine E.symm.injective ?_
    refine TensorProduct.map_injective_of_flat_flat e.toLinearMap e.toLinearMap hei hei ?_
    rw [← key, ← key]
    exact congrArg (fun T : B => T (1 ⊗ₜ 1)) hxy

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Subsingleton Q.I₁]
  {d : Q.I₀ → ℕ}

/-- The Frobenius map of a single loop is injective if the entries of `C` are independent. -/
theorem injective_loop_of_coeff (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
    (e₀ : Q.I₁) (h : Q.s e₀ = Q.t e₀)
    (e : MvPolynomial (Fin (d (Q.s e₀)) × Fin (d (Q.s e₀))) k →ₐ[k]
      ReflectionAlgebra q (d (Q.s e₀)))
    (he : ∀ i j, e (MvPolynomial.X (i, j)) = reflectionCoeff q (d (Q.s e₀)) ℓ i j)
    (hei : Function.Injective e)
    (φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d)
    (hφ : IsFrobeniusHom ℓ (fun N => reflectionCoeff q N ℓ) φ) : Function.Injective φ := by
  obtain ⟨B, _, _, A, A', D, D', hp, hA₁, hA₂, hD₁, hD₂, ψ, hψA, hψD, hψ⟩ :=
    exists_loopModel hℓ h1 hq e he hei
  exact injective_of_loop_model e₀ h hp hA₁ hA₂ hD₁ hD₂ ψ hψA hψD hψ φ hφ

/-- An algebra map sending the variables to the entries of `C` exists. -/
theorem exists_coeffHom (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ) :
    ∃ e : MvPolynomial (Fin N × Fin N) k →ₐ[k] ReflectionAlgebra q N,
      ∀ i j, e (MvPolynomial.X (i, j)) = reflectionCoeff q N ℓ i j :=
  ⟨(Subalgebra.center k (ReflectionAlgebra q N)).val.comp (MvPolynomial.aeval fun p =>
    ⟨_, reflectionCoeff_mem_center hq hℓ h1 p.1 p.2⟩), fun i j => by simp⟩

/-- **The Frobenius map of a single loop is injective**, given an edge model with independent
powers at the dimension of the loop. -/
theorem injective_loop_of_edgeModel (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
    (e₀ : Q.I₁) (h : Q.s e₀ = Q.t e₀) {B : Type*} [Ring B] [Algebra k B]
    {X D : Matrix (Fin (d (Q.s e₀))) (Fin (d (Q.s e₀))) B} (hp : IsEdgePair q X D)
    {Y : Matrix (Fin (d (Q.s e₀))) (Fin (d (Q.s e₀))) B}
    (hY₁ : (1 + ((q : k) - ↑q⁻¹) • (X * D)) * Y = 1)
    (hY₂ : Y * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1)
    (χ : MvPolynomial ((Fin (d (Q.s e₀)) × Fin (d (Q.s e₀))) ⊕
      (Fin (d (Q.s e₀)) × Fin (d (Q.s e₀)))) k →ₐ[k] B)
    (hχX : ∀ i j, χ (MvPolynomial.X (.inl (i, j))) = X i j ^ ℓ)
    (hχD : ∀ i j, χ (MvPolynomial.X (.inr (i, j))) = D i j ^ ℓ) (hχ : Function.Injective χ)
    (φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d)
    (hφ : IsFrobeniusHom ℓ (fun N => reflectionCoeff q N ℓ) φ) : Function.Injective φ := by
  obtain ⟨e, he⟩ := exists_coeffHom (N := d (Q.s e₀)) hℓ h1 hq
  exact injective_loop_of_coeff hℓ h1 hq e₀ h e he
    (injective_reflectionCoeff hℓ h1 hq hp hY₁ hY₂ χ hχX hχD hχ e he) φ hφ

end QuantumGroup.QuiverFrobenius
