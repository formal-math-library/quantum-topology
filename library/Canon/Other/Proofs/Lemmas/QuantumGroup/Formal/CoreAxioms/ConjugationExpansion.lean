import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.AdjointConjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CommutatorTwoLegs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Expansion

/-!
# Conjugation of a leg by a bead

For a bead `P = ∑ u ⊗ v` with `(Δ ⊗ id) P = P₁₃ P₂₃` and `(S ⊗ id) P = P⁻¹` conjugation of the
first leg is the adjoint action of `u`: `P (x ⊗ 1) P⁻¹ = ∑ (u ▷ x) ⊗ v`. With the balanced
expansion of the R-matrix this expands the conjugations by both beads on a pair of legs.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.hasAdicSum_conj_of_straight`: the expansion.
* `Canon.FormalQuantumGroup.IsStandardData.exists_bead₁_expansion`: for the two beads.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

/-- An element of the square with straight comultiplication conjugates the first leg by the
adjoint action: a decomposition of the element expands the conjugation. -/
theorem hasAdicSum_conj_of_straight {ι : Type*} (P : (RootPower D.a d 2)ˣ)
    (hΔ : h.rootComulFirst (P : RootPower D.a d 2) =
      rootPlace D.a d (pairLeg (show (0 : Fin 3) ≠ 2 by decide)) P *
        rootPlace D.a d (pairLeg (show (1 : Fin 3) ≠ 2 by decide)) P)
    (hS : rootAntipodeFirst h (P : RootPower D.a d 2) = ↑P⁻¹)
    {c : ι → PowerSeries k} {u v : ι → RootPower D.a d 1}
    (hP : HasAdicSum (X : PowerSeries k)
      (fun i ↦ c i • (rootPlace D.a d (singleLeg 0) (u i) * rootPlace D.a d (singleLeg 1) (v i)))
      (P : RootPower D.a d 2))
    (x : RootPower D.a d 1) :
    HasAdicSum (X : PowerSeries k)
      (fun i ↦ c i • (rootPlace D.a d (singleLeg 0) (sandwichLeg h (0 : Fin 1)
        (h.rootComul (u i)) x) *
        rootPlace D.a d (singleLeg 1) (v i)))
      ((P : RootPower D.a d 2) * rootPlace D.a d (singleLeg 0) x * (↑P⁻¹ : RootPower D.a d 2)) := by
  have := hP.map ((adjointFirst h).toLinearMap.flip (rootPlace D.a d (singleLeg 0) x))
  have hpair : ∀ p q, adjointFirst h
      (rootPlace D.a d (singleLeg 0) p * rootPlace D.a d (singleLeg 1) q)
      (rootPlace D.a d (singleLeg 0) x) =
      rootPlace D.a d (singleLeg 0) (sandwichLeg h (0 : Fin 1) (h.rootComul p) x) *
        rootPlace D.a d (singleLeg 1) q := fun p q ↦ by
    rw [map_mul (adjointFirst h), Module.End.mul_apply, adjointFirst_one,
      (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) q x).eq,
      adjointFirst_zero]
  simp only [map_smul, LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
    hpair] at this
  rwa [adjointFirst_of_straight h P hΔ hS x] at this

variable (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
  x * y ∈ coreTensorPower D d w h 1)

include hmul in
/-- Conjugation of the first leg by either bead on a pair of legs expands, with decay in both
legs, by the adjoint action. -/
theorem exists_bead₁_expansion : ∃ (ι : Bool → Type) (e : ∀ b, ι b → ℕ)
    (u v : ∀ b, ι b → RootPower D.a d 1), (∀ b N, {i | e b i < N}.Finite) ∧
      (∀ b i, (X : PowerSeries k) ^ e b i • u b i ∈ coreTensorPower D d w h 1) ∧
      (∀ b i, (X : PowerSeries k) ^ e b i • v b i ∈ coreTensorPower D d w h 1) ∧
      ∀ b x, HasAdicSum (X : PowerSeries k)
        (fun i ↦ (X : PowerSeries k) ^ (2 * e b i) •
          (rootPlace D.a d (singleLeg 0) (sandwichLeg h (0 : Fin 1) (h.rootComul (u b i)) x) *
            rootPlace D.a d (singleLeg 1) (v b i)))
        ((bead₁ h (0 : Fin 2) 1 b : RootPower D.a d 2) * rootPlace D.a d (singleLeg 0) x *
          (↑(bead₁ h (0 : Fin 2) 1 b)⁻¹ : RootPower D.a d 2)) := by
  have hid : ∀ z : RootPower D.a d 2,
      rootPlace D.a d (pairLeg (show (0 : Fin 2) ≠ 1 by decide)) z = z := fun z ↦
    DFunLike.congr_fun (rootPower_algHom_ext (φ := rootPlace D.a d _) (ψ := AlgHom.id _ _)
      fun i y ↦ by rw [rootPlace_rootLeg, AlgHom.id_apply]; fin_cases i <;> rfl) z
  have htrue : (bead₁ h (0 : Fin 2) 1 true : RootPower D.a d 2) = rootRMatrix h := by
    simp [bead₁, coe_legBead_of_ne, hid]
  have hfalse : bead₁ h (0 : Fin 2) 1 false =
      Units.map (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toMonoidHom
        (rootRMatrix h)⁻¹ := by
    simp [bead₁, legBead, map_inv]
  have key : ∀ b, ∃ (ι : Type) (e : ι → ℕ) (u v : ι → RootPower D.a d 1),
      (∀ N, {i | e i < N}.Finite) ∧
      (∀ i, (X : PowerSeries k) ^ e i • u i ∈ coreTensorPower D d w h 1) ∧
      (∀ i, (X : PowerSeries k) ^ e i • v i ∈ coreTensorPower D d w h 1) ∧
      ∀ x, HasAdicSum (X : PowerSeries k)
        (fun i ↦ (X : PowerSeries k) ^ (2 * e i) •
          (rootPlace D.a d (singleLeg 0) (sandwichLeg h (0 : Fin 1) (h.rootComul (u i)) x) *
            rootPlace D.a d (singleLeg 1) (v i)))
        ((bead₁ h (0 : Fin 2) 1 b : RootPower D.a d 2) * rootPlace D.a d (singleLeg 0) x *
          (↑(bead₁ h (0 : Fin 2) 1 b)⁻¹ : RootPower D.a d 2)) := by
    rintro (_ | _)
    · obtain ⟨ι, e, u, v, he, hu, hv, hs⟩ := exists_balancedFamily
        (flip_mem_balancedSpan (h.rootRMatrix_inv_mem_balancedSpan hmul))
      refine ⟨ι, e, u, v, he, hu, hv, fun x ↦ ?_⟩
      rw [hfalse]
      refine h.hasAdicSum_conj_of_straight _ ?_ ?_ hs x
      · simp only [Units.coe_map]
        refine h.rootComulFirst_flip_rootRMatrix_inv.trans ?_
        change _ = rootPlace D.a d _ (rootPlace D.a d _ _) * rootPlace D.a d _ (rootPlace D.a d _ _)
        rw [rootPlace_rootPlace, rootPlace_rootPlace]
        congr 3 <;> (ext i; fin_cases i <;> rfl)
      · rw [← map_inv, inv_inv, Units.coe_map, Units.coe_map]
        exact h.antipodeLeft_flip_rootRMatrix_inv
    · obtain ⟨ι, e, u, v, he, hu, hv, hs⟩ := exists_balancedFamily
        (h.rootRMatrix_mem_balancedSpan hmul)
      refine ⟨ι, e, u, v, he, hu, hv, fun x ↦ ?_⟩
      rw [show bead₁ h (0 : Fin 2) 1 true = rootRMatrix h from Units.ext htrue]
      refine h.hasAdicSum_conj_of_straight _ ?_ h.antipodeLeft_rootRMatrix hs x
      rw [rootComulFirst_rootRMatrix, coe_legBead_of_ne h (show (0 : Fin 3) ≠ 2 by decide),
        coe_legBead_of_ne h (show (1 : Fin 3) ≠ 2 by decide)]
  choose ι e u v he hu hv hs using key
  exact ⟨ι, e, u, v, he, hu, hv, hs⟩

end Canon.FormalQuantumGroup.IsStandardData

end
