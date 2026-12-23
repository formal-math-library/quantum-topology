/-
The coaction on the reflection algebra.
-/
import Canon.Lemmas.Hopf.Comatrix
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAdjoint

/-!
# The coaction on the reflection algebra

Let `L` and `M` be comatrices over a Hopf algebra with the exchange relations of the L-operators
`(π ⊗ 1) R` and `(π ⊗ 1) R₂₁⁻¹` of a quantum group.  Then `A ↦ M A L⁻¹` makes the reflection algebra
a comodule algebra.

## Main results

* `QuantumGroup.QuiverFrobenius.IsLOperatorPair`: the exchange relations.
* `QuantumGroup.QuiverFrobenius.IsLOperatorPair.coaction`: the coaction, given on the generators by
  `QuantumGroup.QuiverFrobenius.IsLOperatorPair.coactHom_gen`.
-/

noncomputable section

open Matrix
open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

section Antipode

variable {k H n : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Fintype n] [DecidableEq n]
  {h : Matrix n n H} (hh : Hopf.IsComatrix k h)
include hh

/-- The antipodes of the entries of a comatrix form a right inverse. -/
theorem mul_map_antipode : h * h.map (HopfAlgebra.antipode k) = 1 :=
  Matrix.ext fun a b => Matrix.mul_apply.trans (hh.sum_mul_antipode a b)

/-- The antipodes of the entries of a comatrix form a left inverse. -/
theorem map_antipode_mul : h.map (HopfAlgebra.antipode k) * h = 1 :=
  Matrix.ext fun a b => Matrix.mul_apply.trans (hh.sum_antipode_mul a b)

/-- The coproduct of the antipodes. -/
theorem comul_antipode_apply (a b : n) :
    Coalgebra.comul (R := k) (HopfAlgebra.antipode k (h a b)) =
      ∑ m, HopfAlgebra.antipode k (h m b) ⊗ₜ HopfAlgebra.antipode k (h a m) := by
  let i₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let i₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  let Δ := Bialgebra.comulAlgHom k H
  let h' := h.map (HopfAlgebra.antipode k)
  have e : h.map Δ = h.map i₁ * h.map i₂ := by
    ext a b
    rw [Matrix.mul_apply]
    refine (hh.comul_eq a b).trans (Finset.sum_congr rfl fun m _ => ?_)
    simp [i₁, i₂]
  have e₁ : h.map Δ * (h'.map i₂ * h'.map i₁) = 1 := by
    rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (h.map i₂),
      map_mul_map_eq_one i₂ (mul_map_antipode hh), Matrix.one_mul,
      map_mul_map_eq_one i₁ (mul_map_antipode hh)]
  have e₂ := left_inv_eq_right_inv (map_mul_map_eq_one Δ (map_antipode_mul hh)) e₁
  have e₃ := congrFun (congrFun e₂ a) b
  rw [Matrix.mul_apply] at e₃
  refine e₃.trans (Finset.sum_congr rfl fun m _ => ?_)
  simp [i₁, i₂, h']

end Antipode

section Coaction

variable {k : Type*} [CommRing k] (q : kˣ) {H : Type*} [Ring H] [HopfAlgebra k H] {N : ℕ}

/-- Two comatrices with the exchange relations of the L-operators of a quantum group. -/
structure IsLOperatorPair (L M : Matrix (Fin N) (Fin N) H) : Prop where
  left : Hopf.IsComatrix k L
  right : Hopf.IsComatrix k M
  exch_left : rMat q N * legTwo N L * legOne L N = legOne L N * legTwo N L * rMat q N
  exch_right : rMat q N * legTwo N M * legOne M N = legOne M N * legTwo N M * rMat q N
  exch_mixed : rMat q N * legTwo N M * legOne L N = legOne L N * legTwo N M * rMat q N

variable {q} {L M : Matrix (Fin N) (Fin N) H} (h : IsLOperatorPair q L M)
include h

/-- The exchange of the entries of `L` and their antipodes. -/
theorem IsLOperatorPair.exch₁ : Exch (rMat q N) (rMat q⁻¹ N) L (L.map (HopfAlgebra.antipode k)) L
    (L.map (HopfAlgebra.antipode k)) :=
  ⟨h.exch_left, rMat_mul_inv q N, rMat_inv_mul q N, mul_map_antipode h.left,
    map_antipode_mul h.left, mul_map_antipode h.left, map_antipode_mul h.left⟩

/-- The exchange of the entries of `M` and their antipodes. -/
theorem IsLOperatorPair.exch₂ : Exch (rMat q N) (rMat q⁻¹ N) M (M.map (HopfAlgebra.antipode k)) M
    (M.map (HopfAlgebra.antipode k)) :=
  ⟨h.exch_right, rMat_mul_inv q N, rMat_inv_mul q N, mul_map_antipode h.right,
    map_antipode_mul h.right, mul_map_antipode h.right, map_antipode_mul h.right⟩

/-- The exchange of the entries of `L` with those of `M`. -/
theorem IsLOperatorPair.exch₃ : Exch (rMat q N) (rMat q⁻¹ N) L (L.map (HopfAlgebra.antipode k)) M
    (M.map (HopfAlgebra.antipode k)) :=
  ⟨h.exch_mixed, rMat_mul_inv q N, rMat_inv_mul q N, mul_map_antipode h.left,
    map_antipode_mul h.left, mul_map_antipode h.right, map_antipode_mul h.right⟩

/-- `M A L⁻¹` satisfies the reflection equation if `A` does and has entries commuting with those of
`L` and `M`. -/
theorem IsLOperatorPair.isReflection {B : Type*} [Ring B] [Algebra k B] (f : H →ₐ[k] B)
    {A : Matrix (Fin N) (Fin N) B} (hA : IsReflection q A) (hf : ∀ i j x, Commute (A i j) (f x)) :
    IsReflection q (M.map f * A * (L.map (HopfAlgebra.antipode k)).map f) :=
  reflection_gauge hA (h.exch₂.map f) (h.exch₃.map f) (h.exch₁.map f).inv (fun _ _ _ _ => hf _ _ _)
    (fun _ _ _ _ => hf _ _ _) (fun _ _ _ _ => hf _ _ _) (fun _ _ _ _ => hf _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The coaction `A ↦ M A L⁻¹` as an algebra map. -/
def IsLOperatorPair.coactHom : ReflectionAlgebra q N →ₐ[k] H ⊗[k] ReflectionAlgebra q N :=
  letI iH : H →ₐ[k] H ⊗[k] ReflectionAlgebra q N := Algebra.TensorProduct.includeLeft
  letI iO : ReflectionAlgebra q N →ₐ[k] H ⊗[k] ReflectionAlgebra q N :=
    Algebra.TensorProduct.includeRight
  reflectionLift (M.map iH * (reflGen q N).map iO * (L.map (HopfAlgebra.antipode k)).map iH)
    (L.map iH * (reflInv q N).map iO * (M.map (HopfAlgebra.antipode k)).map iH)
    (h.isReflection iH ((isReflection_reflGen q).1.map q iO) fun _ _ _ =>
      (Commute.one_left _).tmul (Commute.one_right _))
    (conj_mul_conj (map_mul_map_eq_one iH (map_antipode_mul h.left))
      (map_mul_map_eq_one iO (isReflection_reflGen q).2.1)
      (map_mul_map_eq_one iH (mul_map_antipode h.right)))
    (conj_mul_conj (map_mul_map_eq_one iH (map_antipode_mul h.right))
      (map_mul_map_eq_one iO (isReflection_reflGen q).2.2)
      (map_mul_map_eq_one iH (mul_map_antipode h.left)))

/-- The image of the generating matrix. -/
theorem IsLOperatorPair.map_coactHom :
    (reflGen q N).map h.coactHom =
      M.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] ReflectionAlgebra q N) *
        (reflGen q N).map (Algebra.TensorProduct.includeRight :
          ReflectionAlgebra q N →ₐ[k] H ⊗[k] ReflectionAlgebra q N) *
        (L.map (HopfAlgebra.antipode k)).map
          (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] ReflectionAlgebra q N) :=
  Matrix.ext fun i j => reflectionLift_gen _ _ _ i j

set_option backward.isDefEq.respectTransparency false in
/-- The image of a generator. -/
theorem IsLOperatorPair.coactHom_gen (i l : Fin N) : h.coactHom (reflGen q N i l) =
    ∑ a, ∑ b, (M i a * HopfAlgebra.antipode k (L b l)) ⊗ₜ reflGen q N a b := by
  have e := congrFun (congrFun h.map_coactHom i) l
  rw [Matrix.map_apply, Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul] at e
  rw [e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine (congrArg (· * _) (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _)).trans
    ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_)
  rw [mul_one, one_mul, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- The coaction `A ↦ M A L⁻¹` on the reflection algebra. -/
def IsLOperatorPair.coaction : Bialgebra.ComoduleAlgebra k H (ReflectionAlgebra q N) where
  coact := h.coactHom
  coassoc := by
    let ψ₁ : ReflectionAlgebra q N →ₐ[k] H ⊗[k] (H ⊗[k] ReflectionAlgebra q N) :=
      (Algebra.TensorProduct.assoc k k k H H (ReflectionAlgebra q N)).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H)
          (AlgHom.id k (ReflectionAlgebra q N))).comp h.coactHom)
    let ψ₂ : ReflectionAlgebra q N →ₐ[k] H ⊗[k] (H ⊗[k] ReflectionAlgebra q N) :=
      (Algebra.TensorProduct.map (AlgHom.id k H) h.coactHom).comp h.coactHom
    have e : ψ₁ = ψ₂ := reflectionAlgHom_ext fun i l => by
      have e₁ : ψ₁ (reflGen q N i l) = ∑ a, ∑ b, ∑ m, ∑ n,
          (M i m * HopfAlgebra.antipode k (L n l)) ⊗ₜ[k]
            ((M m a * HopfAlgebra.antipode k (L b n)) ⊗ₜ[k] reflGen q N a b) := by
        simp only [ψ₁, AlgHom.comp_apply, h.coactHom_gen, map_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hΔ : Coalgebra.comul (R := k) (M i a * HopfAlgebra.antipode k (L b l)) =
            ∑ m, ∑ n, (M i m * HopfAlgebra.antipode k (L n l)) ⊗ₜ[k]
              (M m a * HopfAlgebra.antipode k (L b n)) := by
          rw [Bialgebra.comul_mul, h.right.comul_eq, comul_antipode_apply h.left,
            Finset.sum_mul_sum]
          simp only [Algebra.TensorProduct.tmul_mul_tmul]
        refine (congrArg _ (congrArg (· ⊗ₜ[k] reflGen q N a b) hΔ)).trans ?_
        simp only [TensorProduct.sum_tmul, map_sum]
        rfl
      have e₂ : ψ₂ (reflGen q N i l) = ∑ m, ∑ n, ∑ a, ∑ b,
          (M i m * HopfAlgebra.antipode k (L n l)) ⊗ₜ[k]
            ((M m a * HopfAlgebra.antipode k (L b n)) ⊗ₜ[k] reflGen q N a b) := by
        simp only [ψ₂, AlgHom.comp_apply, h.coactHom_gen, map_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        refine (congrArg ((M i m * HopfAlgebra.antipode k (L n l)) ⊗ₜ[k] ·)
          (h.coactHom_gen m n)).trans ?_
        simp only [TensorProduct.tmul_sum]
      rw [e₁, e₂]
      refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
      refine Finset.sum_congr rfl fun m _ => ?_
      exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    exact congrArg AlgHom.toLinearMap e
  counit_coact := by
    let ψ : ReflectionAlgebra q N →ₐ[k] ReflectionAlgebra q N :=
      (Algebra.TensorProduct.lid k (ReflectionAlgebra q N)).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H)
          (AlgHom.id k (ReflectionAlgebra q N))).comp h.coactHom)
    have e : ψ = AlgHom.id k _ := reflectionAlgHom_ext fun i l => by
      simp only [ψ, AlgHom.comp_apply, h.coactHom_gen, map_sum]
      have e : ∀ a b, (Algebra.TensorProduct.lid k (ReflectionAlgebra q N)).toAlgHom
          ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H)
            (AlgHom.id k (ReflectionAlgebra q N)))
              ((M i a * HopfAlgebra.antipode k (L b l)) ⊗ₜ[k] reflGen q N a b)) =
          if i = a then if b = l then reflGen q N a b else 0 else 0 := fun a b => by
        have hε : Coalgebra.counit (R := k) (M i a * HopfAlgebra.antipode k (L b l)) =
            (if i = a then 1 else 0) * if b = l then 1 else 0 := by
          rw [Bialgebra.counit_mul, HopfAlgebra.counit_antipode, h.right.counit_eq,
            h.left.counit_eq]
        refine (congrArg (· • reflGen q N a b) hε).trans ?_
        split_ifs <;> simp
      refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e a b).trans ?_
      simp
    exact congrArg AlgHom.toLinearMap e

end Coaction

end QuantumGroup.QuiverFrobenius
