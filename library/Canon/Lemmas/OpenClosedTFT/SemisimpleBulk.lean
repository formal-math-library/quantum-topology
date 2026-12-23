/-
Finite-dimensional commutative semisimple algebras over an algebraically closed field.
-/
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Split semisimple bulk algebras

A finite-dimensional semisimple commutative algebra `C` over an algebraically closed field `k` is
a finite power of `k`, and its primitive idempotents are the unit vectors of that power.

## Main statements

* `OpenClosedTFT.exists_algEquiv_pi`: `C ≃ₐ[k] (Fin n → k)` for some `n`.
* `OpenClosedTFT.primitive_pi_iff`: the primitive idempotents of such a power.
* `OpenClosedTFT.apply_eq_sum_mul`: a linear form in the coordinates.
-/

namespace OpenClosedTFT

variable {k C : Type*} [Field k] [CommRing C] [Algebra k C]

/-- A finite-dimensional semisimple commutative algebra over an algebraically closed field is a
finite power of the field. -/
theorem exists_algEquiv_pi [IsAlgClosed k] [FiniteDimensional k C] [IsSemisimpleRing C] :
    ∃ n, Nonempty (C ≃ₐ[k] (Fin n → k)) := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k C
  have hd1 : ∀ i, Subsingleton (Fin (d i)) := by
    intro i
    refine ⟨fun a b => ?_⟩
    by_contra hab
    have hcomm : ∀ u v : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) k, u * v = v * u := by
      intro u v
      simpa using congrArg e (mul_comm (e.symm u) (e.symm v))
    have h := congrFun (hcomm (Pi.single i (Matrix.single a b (1 : k)))
      (Pi.single i (Matrix.single b a (1 : k)))) i
    simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.single_mul_single_same, mul_one] at h
    have := congrFun (congrFun h a) a
    simp [Ne.symm hab] at this
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩⟩
  have hbij : ∀ i, Function.Bijective (Algebra.ofId k (Matrix (Fin (d i)) (Fin (d i)) k)) :=
    fun i => ⟨(algebraMap k (Matrix (Fin (d i)) (Fin (d i)) k)).injective, fun M => by
      let a := Classical.arbitrary (Fin (d i))
      refine ⟨M a a, Matrix.ext fun p q => ?_⟩
      have := hd1 i
      simp [Algebra.ofId_apply, Matrix.algebraMap_matrix_apply, Subsingleton.elim p a,
        Subsingleton.elim q a]⟩
  exact ⟨n, ⟨e.trans (AlgEquiv.piCongrRight fun i => (AlgEquiv.ofBijective _ (hbij i)).symm)⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- An idempotent of a power of a field is primitive exactly when it is a unit vector. -/
theorem primitive_pi_iff {f : ι → k} :
    (IsIdempotentElem f ∧ f ≠ 0 ∧ ∀ g, IsIdempotentElem g → g * f = g → g = 0 ∨ g = f) ↔
      ∃ i, f = Pi.single i 1 := by
  constructor
  · rintro ⟨hf, hne, hmin⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hfi : f i = 1 :=
      (IsIdempotentElem.iff_eq_zero_or_one.1 (congrFun hf i)).resolve_left (by simpa using hi)
    refine ⟨i, ((hmin (Pi.single i 1) ?_ ?_).resolve_left ?_).symm⟩
    · funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · funext j
      by_cases hj : j = i
      · subst hj; simp [hfi]
      · simp [hj]
    · exact Pi.single_ne_zero_iff.2 one_ne_zero
  · rintro ⟨i, rfl⟩
    refine ⟨?_, Pi.single_ne_zero_iff.2 one_ne_zero, fun g hg hgi => ?_⟩
    · funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hj : ∀ j, j ≠ i → g j = 0 := fun j hj => by
      simpa [hj] using (congrFun hgi j).symm
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (congrFun hg i) with h | h
    · left
      funext j
      by_cases hji : j = i
      · subst hji; exact h
      · exact hj j hji
    · right
      funext j
      by_cases hji : j = i
      · subst hji; simpa using h
      · simp [hj j hji, hji]

/-- A linear form on an algebra isomorphic to a power of the field, in the coordinates. -/
theorem apply_eq_sum_mul (φ : C ≃ₐ[k] (ι → k)) (θ : C →ₗ[k] k) (c : C) :
    θ c = ∑ i, φ c i * θ (φ.symm (Pi.single i 1)) := by
  have h : c = ∑ i, φ c i • φ.symm (Pi.single i 1) := by
    apply φ.injective
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp [map_sum, map_smul]

omit [Fintype ι] in
/-- Multiplying by a unit vector extracts a coordinate. -/
theorem mul_symm_single (φ : C ≃ₐ[k] (ι → k)) (c : C) (i : ι) :
    c * φ.symm (Pi.single i 1) = φ c i • φ.symm (Pi.single i 1) := by
  apply φ.injective
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

omit [Fintype ι] in
/-- If the form `(c, c') ↦ θ (c * c')` is nondegenerate, the weights of the unit vectors are
nonzero. -/
theorem weight_ne_zero (φ : C ≃ₐ[k] (ι → k)) {θ : C →ₗ[k] k}
    (hθ : ∀ c, (∀ c', θ (c * c') = 0) → c = 0) (i : ι) : θ (φ.symm (Pi.single i 1)) ≠ 0 := by
  intro h
  have h0 := hθ (φ.symm (Pi.single i 1)) fun c' => by rw [mul_comm, mul_symm_single, map_smul, h,
    smul_zero]
  exact Pi.single_ne_zero_iff.2 (one_ne_zero (α := k)) (φ.symm.injective (h0.trans (map_zero _).symm))

end OpenClosedTFT
