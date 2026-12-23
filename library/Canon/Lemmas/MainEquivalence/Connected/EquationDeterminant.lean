import Canon.Lemmas.MainEquivalence.Connected.EquationRank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The determinant of the equations for sections

A linear map is completed to a surjection by a finite free module. If its kernel and its cokernel
have the same dimension, the sections of the members of a family are the solutions of as many
linear equations as there are unknowns.

## Main results

* `LinearMap.det_completion_smul`: the determinant kills the kernel.
* `LinearMap.exists_ne_zero_of_det_completion`: if it is zero, there is a kernel.
* `LinearMap.finrank_ker_add_completion`: the number of unknowns.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_basis_ker`: the equations of the members.
-/

noncomputable section

universe u

open HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

/-- **The determinant of the completing part of a kernel kills the kernel.** -/
theorem LinearMap.det_completion_smul {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {d : V →ₗ[R] W} {a : ℕ} {ψ : (Fin a → R) →ₗ[R] W}
    (b : Basis (Fin a) R (LinearMap.ker (d.coprod ψ))) {x : V} (hx : d x = 0) :
    (Matrix.of fun i j ↦ (b j).1.2 i).det • x = 0 := by
  let y : LinearMap.ker (d.coprod ψ) := ⟨(x, 0), by simp [hx]⟩
  have h1 : (Matrix.of fun i j ↦ (b j).1.2 i).mulVec (b.repr y) = 0 := by
    ext i
    let L : LinearMap.ker (d.coprod ψ) →ₗ[R] R :=
      LinearMap.proj i ∘ₗ LinearMap.snd R _ _ ∘ₗ Submodule.subtype _
    have h2 : L y = ∑ j, b.repr y j * (b j).1.2 i := by
      conv_lhs => rw [← b.sum_repr y, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul L _ _
    exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans h2.symm
  have h3 : (Matrix.of fun i j ↦ (b j).1.2 i).det • y = 0 := by
    refine b.repr.injective (Finsupp.ext fun j ↦ ?_)
    have h4 := congrArg (Matrix.of fun i j ↦ (b j).1.2 i).adjugate.mulVec h1
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h4
    rw [map_smul, map_zero]
    exact congrFun h4 j
  exact congrArg (fun z ↦ z.1.1) h3

/-- If the determinant is zero, the map has a kernel. -/
theorem LinearMap.exists_ne_zero_of_det_completion {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {d : V →ₗ[K] W} {a : ℕ} {ψ : (Fin a → K) →ₗ[K] W}
    (b : Basis (Fin a) K (LinearMap.ker (d.coprod ψ)))
    (hb : (Matrix.of fun i j ↦ (b j).1.2 i).det = 0) : ∃ x, x ≠ 0 ∧ d x = 0 := by
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hb
  let y := b.equivFun.symm v
  have hy : y.1.2 = 0 := by
    ext i
    let L : LinearMap.ker (d.coprod ψ) →ₗ[K] K :=
      LinearMap.proj i ∘ₗ LinearMap.snd K _ _ ∘ₗ Submodule.subtype _
    have h2 : L y = ∑ j, v j * (b j).1.2 i := by
      conv_lhs => rw [show y = _ from b.equivFun_symm_apply v, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul L _ _
    exact h2.trans ((Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans (congrFun h i))
  refine ⟨y.1.1, fun h0 ↦ hv (b.equivFun.symm.injective ?_), ?_⟩
  · rw [map_zero]
    exact Subtype.ext (Prod.ext h0 hy)
  · have := LinearMap.mem_ker.1 y.2
    rwa [LinearMap.coprod_apply, hy, map_zero, add_zero] at this

/-- **The Euler characteristic of a linear map completed to a surjection.** -/
theorem LinearMap.finrank_ker_add_completion {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {d : V →ₗ[K] W} {a p : ℕ} {ψ : (Fin a → K) →ₗ[K] W}
    (h : Function.Surjective (d.coprod ψ)) (b : Basis (Fin p) K (LinearMap.ker (d.coprod ψ))) :
    finrank K (LinearMap.ker d) + a = p + finrank K (W ⧸ LinearMap.range d) := by
  have h1 := LinearMap.rank_add_finrank_quotient_range h b
  let L : LinearMap.ker (d.coprod ψ) →ₗ[K] Fin a → K := LinearMap.snd K _ _ ∘ₗ Submodule.subtype _
  have : Module.Finite K (LinearMap.ker (d.coprod ψ)) := Module.Finite.of_basis b
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 : finrank K (LinearMap.range L) = (Matrix.of fun i j ↦ (b j).1.2 i).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, LinearMap.range_eq_map, ← b.span_eq,
      Submodule.map_span, ← Set.range_comp]
    rfl
  have h4 : finrank K (LinearMap.ker L) = finrank K (LinearMap.ker d) := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      ((LinearMap.fst K _ _ ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _).codRestrict _ ?_)
      ⟨?_, ?_⟩)
    · rintro ⟨⟨⟨x, y⟩, hx⟩, hy⟩
      obtain rfl : y = 0 := hy
      simpa using hx
    · rintro ⟨⟨⟨x, y⟩, hx⟩, hy⟩ ⟨⟨⟨x', y'⟩, hx'⟩, hy'⟩ h
      obtain rfl : y = 0 := hy
      obtain rfl : y' = 0 := hy'
      obtain rfl : x = x' := congrArg Subtype.val h
      rfl
    · rintro ⟨x, hx⟩
      exact ⟨⟨⟨(x, 0), by simpa using hx⟩, rfl⟩, rfl⟩
  rw [finrank_eq_card_basis b, Fintype.card_fin] at h2
  omega

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing B] [Algebra k B] {T : TwoChartTorsor H C R} {a n : ℕ}
  {c : Fin n → Fin n → H} {g : C.Aˣ} {φ : (Fin a → R) →ₗ[R] T.P.rows c}

set_option maxHeartbeats 800000 in -- unifying the module structures on the rows is slow
/-- **The equations of the members**: those of the family at the parameter of the member. -/
theorem exists_basis_ker {p : ℕ} (hc : FDComod.IsComatrix (k := k) c)
    (hφ : Function.Surjective ((T.scaledCech c g).coprod φ))
    (w : Basis (Fin p) R (LinearMap.ker ((T.scaledCech c g).coprod φ))) (f : R →ₐ[k] B)
    {T' : TwoChartTorsor H C B} (h : Hom f T T') :
    ∃ (φ' : (Fin a → B) →ₗ[B] T'.P.rows c)
      (w' : Basis (Fin p) B (LinearMap.ker ((T'.scaledCech c g).coprod φ'))),
      Function.Surjective ((T'.scaledCech c g).coprod φ') ∧
        (Matrix.of fun i j ↦ (w' j).1.2 i) = (Matrix.of fun i j ↦ (w j).1.2 i).map f := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have h' : Hom (IsScalarTower.toAlgHom k R B) T T' := h
  obtain ⟨e, he⟩ := h'.exists_scaledKerEquiv hc hφ
  refine ⟨_, (w.baseChange B).map e, h'.surjective_scaledCech_coprod hc hφ, ?_⟩
  ext i j
  rw [Matrix.of_apply, Matrix.map_apply, Matrix.of_apply, Basis.map_apply, Basis.baseChange_apply,
    he]
  exact one_mul _

/-- The determinant of the equations kills the sections of all members. -/
theorem det_smul_eq_zero (hc : FDComod.IsComatrix (k := k) c)
    (hφ : Function.Surjective ((T.scaledCech c g).coprod φ))
    (w : Basis (Fin a) R (LinearMap.ker ((T.scaledCech c g).coprod φ))) (f : R →ₐ[k] B)
    {T' : TwoChartTorsor H C B} (h : Hom f T T') {s : T'.P₀.rows c × T'.P₁.rows c}
    (hs : T'.scaledCech c g s = 0) : f (Matrix.of fun i j ↦ (w j).1.2 i).det • s = 0 := by
  obtain ⟨φ', w', -, hw'⟩ := exists_basis_ker hc hφ w f h
  have h1 := LinearMap.det_completion_smul w' hs
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← hw']
  exact h1

end ClassicalLanglands.BunG.TwoChartTorsor

end
