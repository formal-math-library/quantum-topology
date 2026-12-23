import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.CanonicalSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.HighestWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.SingularGeneration

/-!
# A characterisation of the quasi-R-matrix of two weight representations

At a parameter that is no root of unity the operator `Canon.WeightRepresentation.quasiOperator` is
the only one that carries the coproduct of every `F i` to its conjugate and fixes the tensors whose
first vector is killed by every `E i`.

## Main results

* `Published3.Links.QuasiOperator.quasiOperator_apply`: it fixes these tensors.
* `Published3.Links.QuasiOperator.eq_quasiOperator`: it is the only such operator.
-/

noncomputable section

open scoped TensorProduct
open Canon Canon.WeightRepresentation RootDatum.TriangularModel

namespace Published3.Links.QuasiOperator

universe u v w

variable {I : Type w} {D : Canon.CartanDatum I} {K : Type u} [Field K] {q : Kˣ} {X : Type v}
  [AddCommGroup X] {R : Canon.RootDatum D X} (V W : WeightRepresentation R q)

/-- The parts of positive degree of the quasi-R-matrix kill the tensors whose first vector is killed
by every `E i`. -/
theorem quasiPart_apply {x : V.space} (hx : ∀ i, V.E i x = 0) {β : I →₀ ℤ} (hβ : β ≠ 0)
    (y : W.space) : V.quasiPart W β (x ⊗ₜ y) = 0 := by
  have hpos : ∀ u ∈ Pos.degreePart D q β, V.posAct u x = 0 := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, rfl, rfl⟩ := hu
      have ha : a ≠ [] := fun h => hβ (by rw [h, Pos.wordDegree_nil])
      rw [← List.dropLast_append_getLast ha, List.map_append, List.prod_append, map_mul,
        Module.End.mul_apply, List.map_singleton, List.prod_singleton, posAct_theta, hx, map_zero]
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  rw [quasiPart, Pos.canonicalSum, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero,
    smul_zero]
  intro b _
  rw [halvesMap_apply, TensorProduct.map_tmul, hpos _ (Pos.rev_mem (Pos.partBasis D q β b).2),
    TensorProduct.zero_tmul]

/-- The quasi-R-matrix fixes the tensors whose first vector is killed by every `E i`. -/
theorem quasiOperator_apply (hinj : Function.Injective R.rootHom) {x : V.space}
    (hx : ∀ i, V.E i x = 0) (y : W.space) : V.quasiOperator W (x ⊗ₜ y) = x ⊗ₜ y := by
  have h := (LinearMap.applyₗ (R := K) (M₂ := V.space ⊗[K] W.space)
    (x ⊗ₜ[K] y)).toAddMonoidHom.map_finsum (V.finite_support_quasiPart W hinj)
  refine h.trans ((finsum_eq_single _ 0 fun β hβ => quasiPart_apply V W hx hβ y).trans ?_)
  rw [quasiPart, Pos.canonicalSum_zero_degree, CartanDatum.degreeScalar_zero, one_smul,
    halvesMap_apply]
  simp

/-- An operator that carries the coproduct of every `F i` to its conjugate and fixes the tensors
whose first vector is killed by every `E i` is the quasi-R-matrix. -/
theorem eq_quasiOperator (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    {Z : Module.End K (V.space ⊗[K] W.space)}
    (hF : ∀ i, Z * (TensorProduct.map (V.Kinv i) (W.F i) + TensorProduct.map (V.F i) 1) =
      (TensorProduct.map (V.K i) (W.F i) + TensorProduct.map (V.F i) 1) * Z)
    (h1 : ∀ x, (∀ i, V.E i x = 0) → ∀ y, Z (x ⊗ₜ y) = x ⊗ₜ y) : Z = V.quasiOperator W := by
  have hinj : Function.Injective R.rootHom := HighestVector.rootHom_injective hD
  let N : Submodule K V.space := ⨅ (μ) (y), LinearMap.eqLocus
    (Z ∘ₗ (TensorProduct.mk K V.space W.space).flip y ∘ₗ V.weightProj μ)
    (V.quasiOperator W ∘ₗ (TensorProduct.mk K V.space W.space).flip y ∘ₗ V.weightProj μ)
  have hN : ∀ {x}, x ∈ N ↔ ∀ μ y, Z (V.weightProj μ x ⊗ₜ y) =
      V.quasiOperator W (V.weightProj μ x ⊗ₜ y) := fun {x} => by
    simp only [N, Submodule.mem_iInf]
    rfl
  have htop : N = ⊤ := by
    rw [eq_top_iff, ← (V.isSingularlyGenerated_of_generic hD hq).eq_top]
    refine lowerSpan_le ?_ fun i x hx => ?_
    · rintro x ⟨ν, -, hx⟩
      refine hN.2 fun μ y => ?_
      rcases eq_or_ne ν μ with rfl | hμ
      · rw [V.weightProj_self (mem_singular.1 hx).1, h1 x (mem_singular.1 hx).2,
          quasiOperator_apply V W hinj (mem_singular.1 hx).2]
      · rw [V.weightProj_ne hμ (mem_singular.1 hx).1, TensorProduct.zero_tmul, map_zero, map_zero]
    · rw [hN] at hx ⊢
      intro μ y
      rw [V.weightProj_F]
      set x' := V.weightProj (μ + R.root i) x with hx'
      have e := LinearMap.congr_fun (hF i) (x' ⊗ₜ y)
      have e' := LinearMap.congr_fun (V.quasiOperator_mul_F W hq hinj i) (x' ⊗ₜ y)
      have hK : ∀ Y : Module.End K (V.space ⊗[K] W.space), Y (V.Kinv i x' ⊗ₜ W.F i y) =
          ((KValue R q i (μ + R.root i))⁻¹ : Kˣ) • Y (x' ⊗ₜ W.F i y) := fun Y => by
        rw [V.Kinv_apply i (V.weightProj_mem (μ + R.root i) x), ← TensorProduct.smul_tmul',
          map_smul, Units.smul_def]
      simp only [Module.End.mul_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add, hK,
        Module.End.one_apply] at e e'
      rw [hx, hx] at e
      exact add_left_cancel (e.trans e'.symm)
  refine TensorProduct.ext (V.ext_weight fun μ x hx => LinearMap.ext fun y => ?_)
  have h := hN.1 (htop.symm ▸ Submodule.mem_top (x := x)) μ y
  rwa [V.weightProj_self hx] at h

end Published3.Links.QuasiOperator
