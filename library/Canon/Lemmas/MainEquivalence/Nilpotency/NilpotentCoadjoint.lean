/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Nilpotency.SemisimplePart
import Canon.Lemmas.FurtherNotions.CoadjointNilpotents

/-!
# Nilpotent tangent vectors as coadjoint vectors

The trace form identifies tangent vectors with nilpotent matrices and nilpotent coadjoint vectors.
Over the ground field this is the theory of the nilpotent cone; over larger fields it follows by the
Nullstellensatz.

## Main results

* `HopfAlgebra.IsNilpotentCoadjoint.of_injective`: larger coefficients.
* `HopfAlgebra.IsReductive.isNilpotentCoadjoint_iff_isNilpotent`: nilpotent matrices.
-/

noncomputable section

universe u

open Matrix TensorProduct Module

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Point derivations are tangent vectors over the field. -/
def toTangent : PointDerivation k H →ₗ[k] tangentSpace k H k where
  toFun ξ := ⟨PointDerivation.toForm k H ξ, fun a b ↦ PointDerivation.toForm_mul ξ a b⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The values of a coadjoint vector after a change of coefficients. -/
theorem coadjointValue_rTensor_eq_comp {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (φ : A →ₐ[k] B) (s : A ⊗[k] Module.Dual k (PointDerivation k H)) :
    coadjointValue (φ.toLinearMap.rTensor _ s) = φ.toLinearMap ∘ₗ coadjointValue s := by
  induction s with
  | zero => simp [coadjointValue]
  | tmul a f => ext ξ; simp [coadjointValue]
  | add s s' h h' =>
    rw [map_add, coadjointValue, map_add, coadjointValue, map_add, LinearMap.comp_add]
    exact congrArg₂ _ h h'

/-- Nilpotency may be tested over a larger algebra. -/
theorem IsNilpotentCoadjoint.of_injective [Algebra.FiniteType k H] {A B : Type*} [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] {φ : A →ₐ[k] B} (hφ : Function.Injective φ)
    {s : A ⊗[k] Module.Dual k (PointDerivation k H)}
    (h : IsNilpotentCoadjoint (φ.toLinearMap.rTensor _ s)) : IsNilpotentCoadjoint s := by
  intro n hn f hf hinv
  have h1 : SymmetricAlgebra.lift (coadjointValue (φ.toLinearMap.rTensor _ s)) =
      φ.comp (SymmetricAlgebra.lift (coadjointValue s)) := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
    simp [coadjointValue_rTensor_eq_comp]
  refine hφ ((AlgHom.congr_fun h1 f).symm.trans ((h n hn f hf hinv).trans (map_zero φ).symm))

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {n : ℕ}

section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

/-- Invariants of positive degree vanish at the linear form of a matrix exactly if the matrix is
nilpotent. -/
theorem IsReductive.forall_lift_eq_zero_iff (hG : IsReductive k H) {X : Type*} [AddCommGroup X]
    {T : H →ₐc[k] AddMonoidAlgebra k X} {V : WeightRep T n}
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {v : tangentSpace k H k} {L : PointDerivation k H →ₗ[k] k}
    (hL : ∀ ξ, L ξ = (V.tangentMat v * V.tangentMat (toTangent ξ)).trace) :
    (∀ m : ℕ, 0 < m → ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ m,
      (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
        SymmetricAlgebra.lift L f = 0) ↔ IsNilpotent (V.tangentMat v) := by
  obtain ⟨M, b, hM⟩ := FDComod.exists_coeff_eq V.isComatrix
  have hM' : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤ := by
    rw [FDComod.coeffSpan_eq_span_of_basis M b _ (FDComod.coact_basis M b), hM,
      Algebra.adjoin_span, hV]
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM')
  obtain ⟨X', _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  have hinj : Function.Injective (LieModule.traceForm k (PointDerivation k H) M) :=
    (injective_iff_map_eq_zero _).2 fun ξ hξ => hG.eq_zero_of_forall_traceForm hφ hM'
      (fun ξ ↦ hG.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax) (LinearMap.congr_fun hξ)
  let κ : PointDerivation k H ≃ₗ[k] Dual k (PointDerivation k H) := .ofBijective _
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj⟩
  let x : PointDerivation k H := PointDerivation.mk (v : H →ₗ[k] k) v.2
  have hx : x ∈ nilpotentCone k H ↔ IsNilpotent (V.tangentMat v) := by
    rw [mem_nilpotentCone_iff_isNilpotent_action hM',
      ← IsNilpotent.map_iff (LinearMap.toMatrixAlgEquiv b).injective]
    have h : LinearMap.toMatrixAlgEquiv b (PointDerivation.differential M x) = V.tangentMat v := by
      refine (FDComod.toMatrix_act M b (PointDerivation.toForm k H x)).trans ?_
      rw [hM]
      rfl
    rw [h]
  have hLκ : L = coadjointValue ((1 : k) ⊗ₜ[k] κ x) := LinearMap.ext fun ξ ↦ by
    refine (hL ξ).trans ((?_ : _ = LieModule.traceForm k (PointDerivation k H) M x ξ).trans
      (mul_one _).symm)
    rw [traceForm_eq_trace M b, hM]
    rfl
  rw [hLκ, ← hx]
  exact isNilpotentCoadjoint_iff_points.symm.trans
    (FurtherNotions.isNilpotentCoadjoint_iff_mem_nilpotentCone hG κ
      (traceForm_lieAdjointRepresentation M) x)

end

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
  {V : WeightRep D.torus n} [Finite ι] [Module.Finite ℤ X] {K : Type u} [Field K] [Algebra k K]

/-- **Nilpotent coadjoint vectors are those of nilpotent tangent vectors**, over every field: the
invariants and the entries of a power of the matrix have the same zeros, by the Nullstellensatz. -/
theorem IsReductive.isNilpotentCoadjoint_iff_isNilpotent (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {s : K ⊗[k] Dual k (PointDerivation k H)} {v : tangentSpace k H K}
    (hs : ∀ ξ, coadjointValue s ξ = (V.tangentMat v *
      V.tangentMat (tangentBaseChange (Algebra.ofId k K) (toTangent ξ))).trace) :
    IsNilpotentCoadjoint s ↔ IsNilpotent (V.tangentMat v) := by
  obtain ⟨p, e, f', h⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) hV K
  -- the invariants and the matrix in coordinates
  let B (i : Fin p) : PointDerivation k H →ₗ[k] k :=
    { toFun := fun ξ ↦ (V.tangentMat (e i) * V.tangentMat (toTangent ξ)).trace
      map_add' := fun ξ η ↦ by simp [mul_add]
      map_smul' := fun a ξ ↦ by simp }
  let P (f : SymmetricAlgebra k (PointDerivation k H)) : MvPolynomial (Fin p) k :=
    SymmetricAlgebra.lift (∑ i, (B i).smulRight (MvPolynomial.X i)) f
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin p) k) :=
    ∑ i, (MvPolynomial.X i : MvPolynomial (Fin p) k) • (V.tangentMat (e i)).map MvPolynomial.C
  have hev {S : Type u} [CommRing S] [Algebra k S] (t : Fin p → S) :
      (A ^ n).map (MvPolynomial.aeval t) =
        (∑ i, t i • (V.tangentMat (e i)).map (algebraMap k S)) ^ n := by
    rw [← AlgHom.mapMatrix_apply, map_pow, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext a b
    simp
  have hPev {S : Type u} [CommRing S] [Algebra k S] (t : Fin p → S) (f) :
      MvPolynomial.aeval t (P f) = SymmetricAlgebra.lift (∑ i, (B i).smulRight (t i)) f := by
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun (SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ ?_)) f
    simp
  let I := Ideal.span (Set.range fun q : Fin n × Fin n ↦ (A ^ n) q.1 q.2)
  let J := Ideal.span (P '' {f | (∃ m, 0 < m ∧
    f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ m) ∧
      ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f})
  have hI {S : Type u} [Field S] [Algebra k S] (t : Fin p → S) :
      I ≤ RingHom.ker (MvPolynomial.aeval t : MvPolynomial (Fin p) k →ₐ[k] S) ↔
        IsNilpotent (∑ i, t i • (V.tangentMat (e i)).map (algebraMap k S)) := by
    refine Ideal.span_le.trans ⟨fun h ↦ ⟨n, ?_⟩, fun h ↦ ?_⟩
    · rw [← hev]
      exact Matrix.ext fun i j ↦ h ⟨(i, j), rfl⟩
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      have h0 := h.matrix_pow_card
      rw [Fintype.card_fin, ← hev] at h0
      exact congrFun₂ h0 i j
  have hJ {S : Type u} [Field S] [Algebra k S] (t : Fin p → S) :
      J ≤ RingHom.ker (MvPolynomial.aeval t : MvPolynomial (Fin p) k →ₐ[k] S) ↔
        ∀ m : ℕ, 0 < m → ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ m,
          (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
            SymmetricAlgebra.lift (∑ i, (B i).smulRight (t i)) f = 0 := by
    refine Ideal.span_le.trans ⟨fun h m hm f hf hinv ↦ ?_, fun h ↦ ?_⟩
    · rw [← hPev]
      exact h ⟨f, ⟨⟨m, hm, hf⟩, hinv⟩, rfl⟩
    · rintro _ ⟨f, ⟨⟨m, hm, hf⟩, hinv⟩, rfl⟩
      exact (hPev t f).trans (h m hm f hf hinv)
  have hIJ : I.radical = J.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k),
      ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
    congr 1
    ext t
    have hv : V.tangentMat (∑ i, t i • e i) =
        ∑ i, t i • (V.tangentMat (e i)).map (algebraMap k k) := by simp [map_sum]
    refine (hI t).trans (.trans (hv ▸ (hG.forall_lift_eq_zero_iff hV fun ξ ↦ ?_).symm) (hJ t).symm)
    simp [B, map_sum, Finset.sum_mul, Matrix.trace_sum, mul_comm]
  let c (i : Fin p) : K :=
    (V.tangentMat (tangentBaseChange (Algebra.ofId k K) (f' i)) * V.tangentMat v).trace
  have hcv : V.tangentMat v = ∑ i, c i • (V.tangentMat (e i)).map (algebraMap k K) := by
    conv_lhs => rw [← h v, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hc : coadjointValue s = ∑ i, (B i).smulRight (c i) := LinearMap.ext fun ξ ↦ by
    have hB (i) : ((V.tangentMat (e i)).map (algebraMap k K) *
        V.tangentMat (tangentBaseChange (Algebra.ofId k K) (toTangent ξ))).trace =
          algebraMap k K (B i ξ) := by
      rw [V.map_tangentMat]
      refine (congrArg Matrix.trace (Matrix.map_mul (f := algebraMap k K)).symm).trans ?_
      exact (AddMonoidHom.map_trace (algebraMap k K : k →+ K) _).symm
    rw [hs, hcv, Finset.sum_mul, Matrix.trace_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, hB, LinearMap.smulRight_apply, smul_eq_mul, mul_comm,
      Algebra.smul_def]
  have hker := RingHom.ker_isPrime (MvPolynomial.aeval c : MvPolynomial (Fin p) k →ₐ[k] K)
  rw [hcv, ← hI c, ← hker.radical_le_iff, hIJ, hker.radical_le_iff, hJ, ← hc]
  exact isNilpotentCoadjoint_iff_points

end HopfAlgebra
