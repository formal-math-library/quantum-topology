/-
Monopole Floer groups if the gradient has a single reducible zero.
-/
import Canon.Lemmas.MonopoleFloer.Tower.CutTrajectories
import Canon.Lemmas.MonopoleFloer.Tower.Homology
import Canon.Lemmas.MonopoleFloer.Tower.Section
import Canon.MonopoleFloer.Homology

/-!
# The Floer groups of a tower

If the gradient has one zero up to gauge, the differentials of monopole Floer theory vanish, and the
map `U` takes every stable class to the one before.  So the “to” homology is that of a tower.

## Main results

* `MonopoleFloer.HasOneZero.isCheckHomologyModTwo`: the “to” homology modulo two.
* `MonopoleFloer.HasOneZero.isHatCohomologyModTwo`: the “from” cohomology modulo two.
-/

open scoped Manifold ContDiff Quaternion Polynomial
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a)

include h

section Complex

variable {F : DiracBasis he u q a} {N : ℤ ≃ CriticalClass he u q}
  (hN : ∀ n, (N n).IsRepresentedBy he u q ⟨a, 0, F.vector n⟩) {R : Type*} [CommRing R]

include hN

/-- **The “to” complex** without differential, with a map that takes each class to the one before,
has the homology of a tower. -/
theorem HasOneZero.nonempty_checkHomology_equiv
    {n nb m mb : CriticalClass he u q → CriticalClass he u q → R} (h1 : ∀ A B, n A B = 0)
    (h2 : ∀ A B, nb A B = 0) (h3 : ∀ i : ℕ, IsUnit (mb (N (i + 1)) (N i)))
    (h4 : ∀ i j, i ≠ j + 1 → mb (N i) (N j) = 0) : Nonempty (matrixModuleHomology
      (checkMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q) n nb)
      (checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
        n nb m mb) ≃ₗ[R[X]] Module.AEval' (lower R)) := by
  let N' : ℕ ≃ stableClasses he u q := .ofBijective
    (fun n => ⟨N n, (h.mem_stableClasses_iff hN n).2 (Int.natCast_nonneg n)⟩)
    ⟨fun n m hnm => Int.ofNat.inj (N.injective (congrArg Subtype.val hnm)), fun ⟨A, hA⟩ => by
      obtain ⟨n, rfl⟩ := N.surjective A
      lift n to ℕ using (h.mem_stableClasses_iff hN n).1 hA
      exact ⟨n, rfl⟩⟩
  obtain rfl : n = 0 := funext fun A => funext (h1 A)
  obtain rfl : nb = 0 := funext fun A => funext (h2 A)
  rw [h.irreducibleClasses_eq_empty]
  exact MonopoleFloer.nonempty_checkHomology_equiv N' h3 fun i j hij => h4 _ _ (by omega)

/-- **The “from” complex** without differential has the cohomology of a tower. -/
theorem HasOneZero.nonempty_hatCohomology_equiv
    {n nb : CriticalClass he u q → CriticalClass he u q → R} (h1 : ∀ A B, n A B = 0)
    (h2 : ∀ A B, nb A B = 0) : Nonempty (matrixHomology (fun x y =>
    hatMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q) n nb y x)
      ≃ₗ[R] (ℕ →₀ R)) := by
  let N' : ℕ ≃ unstableClasses he u q := .ofBijective
    (fun n => ⟨N (.negSucc n), (h.mem_unstableClasses_iff hN _).2 (Int.negSucc_lt_zero n)⟩)
    ⟨fun n m hnm => Int.negSucc.inj (N.injective (congrArg Subtype.val hnm)), fun ⟨A, hA⟩ => by
      obtain ⟨n, rfl⟩ := N.surjective A
      obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero ((h.mem_unstableClasses_iff hN n).1 hA)
      exact ⟨m, rfl⟩⟩
  obtain rfl : n = 0 := funext fun A => funext (h1 A)
  obtain rfl : nb = 0 := funext fun A => funext (h2 A)
  rw [h.irreducibleClasses_eq_empty]
  exact MonopoleFloer.nonempty_hatCohomology_equiv N'

end Complex

variable [ConnectedSpace Y]

/-- All counts of rigid trajectories modulo two vanish. -/
private theorem HasOneZero.parity_rigidTrajectories (A B : CriticalClass he u q) :
    parity (rigidTrajectories he u q A B) = 0 ∧
      parity (rigidReducibleTrajectories he u q A B) = 0 := by
  simp [h.rigidTrajectories_eq_empty, parity]

variable {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  (hd : IsFloerDatum o s he u q)

include hd

/-- **The “to” homology modulo two** is that of a tower. -/
theorem HasOneZero.isCheckHomologyModTwo :
    IsCheckHomologyModTwo o s (.of _ (Module.AEval' (lower (ZMod 2)))) := by
  obtain ⟨p⟩ : Nonempty Y := inferInstance
  obtain ⟨F⟩ := h.nonempty_diracBasis
  obtain ⟨N, hN⟩ := h.exists_equiv F
  obtain ⟨σ, hσ, hl, h0⟩ := h.exists_linear_section p
  have hσ' := h.isGenericSection hl hσ h0
  have h1 := h.nonempty_checkHomology_equiv hN
    (m := fun A B => parity (cutTrajectories he u q σ A B))
    (mb := fun A B => parity (cutReducibleTrajectories he u q σ A B))
    (fun A B => (h.parity_rigidTrajectories A B).1) (fun A B => (h.parity_rigidTrajectories A B).2)
    (fun n => by simp [(h.cutTrajectories_eq_singleton hl h0 hN hσ n).2, parity])
    fun i j hij => by simp [(h.cutTrajectories_eq_empty (σ := σ) hN hij).2, parity]
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact ⟨‹_›, e, he, u, q, hd, p, σ, hσ', h1⟩

/-- **The “from” cohomology modulo two** is that of a tower. -/
theorem HasOneZero.isHatCohomologyModTwo : IsHatCohomologyModTwo o s (.of _ (ℕ →₀ ZMod 2)) := by
  obtain ⟨F⟩ := h.nonempty_diracBasis
  obtain ⟨N, hN⟩ := h.exists_equiv F
  have h1 := h.nonempty_hatCohomology_equiv hN (fun A B => (h.parity_rigidTrajectories A B).1)
    fun A B => (h.parity_rigidTrajectories A B).2
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact ⟨‹_›, e, he, u, q, hd, h1⟩

end MonopoleFloer
