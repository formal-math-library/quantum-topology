import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CycleTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Scaling

/-!
# The torsion of a complex cut along a subcomplex, at two homomorphisms

When a based complex is triangular and two homomorphisms agree on its diagonal parts, the
subcomplex being acyclic, the torsion is the same at both.

## Main results

* `Canon.BasedChainComplex.exists_torsion_eq_of_sub`
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

variable {F : Type*} [Field F] {R : Type*} [CommRing R] {C A B : BasedChainComplex R}

section Sub

variable (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (B.rank i))
  {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (B.rank (i + 1))) R}
  (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
    fromBlocks (A.differential i) (X i) 0 (B.differential i))

include hπ in
/-- Two homomorphisms that agree on the diagonal parts give one torsion when the subcomplex is
acyclic. -/
theorem exists_torsion_eq_of_sub (f g : R →+* F)
    (hA : ∀ i k j, f (A.differential i k j) = g (A.differential i k j))
    (hB : ∀ i k j, f (B.differential i k j) = g (B.differential i k j))
    (hAf : (A.baseChange f).IsAcyclic) (hC : (C.baseChange f).IsAcyclic) :
    ∃ h : (C.baseChange g).IsAcyclic, h.torsion = hC.torsion := by
  have hAe : A.baseChange g = A.baseChange f := by
    have : (fun i => (A.differential i).map g) = fun i => (A.differential i).map f :=
      funext fun i => Matrix.ext fun k j => (hA i k j).symm
    simp [baseChange, this]
  have hBe : B.baseChange g = B.baseChange f := by
    have : (fun i => (B.differential i).map g) = fun i => (B.differential i).map f :=
      funext fun i => Matrix.ext fun k j => (hB i k j).symm
    simp [baseChange, this]
  have hAg : (A.baseChange g).IsAcyclic := hAe ▸ hAf
  have hBf : (B.baseChange f).IsAcyclic :=
    (isAcyclic_iff_of_sub (C := C.baseChange f) (A := A.baseChange f) (B := B.baseChange f) π
      (blockForm_baseChange π hπ f) hAf).1 hC
  have hBg : (B.baseChange g).IsAcyclic := hBe ▸ hBf
  have hCg : (C.baseChange g).IsAcyclic :=
    (isAcyclic_iff_of_sub (C := C.baseChange g) (A := A.baseChange g) (B := B.baseChange g) π
      (blockForm_baseChange π hπ g) hAg).2 hBg
  refine ⟨hCg, ?_⟩
  have tA : hAg.torsion = hAf.torsion := by congr 1
  have tB : hBg.torsion = hBf.torsion := by congr 1
  obtain ⟨L, hL⟩ : ∃ L, C.length ≤ L ∧ A.length ≤ L ∧ B.length ≤ L :=
    ⟨max C.length (max A.length B.length), by omega⟩
  rw [torsion_eq_extensionSign_mul (C := C.baseChange g) (A := A.baseChange g)
      (B := B.baseChange g) π (blockForm_baseChange π hπ g) L hCg hAg hBg hL.1 hL.2.1 hL.2.2,
    torsion_eq_extensionSign_mul (C := C.baseChange f) (A := A.baseChange f)
      (B := B.baseChange f) π (blockForm_baseChange π hπ f) L hC hAf hBf hL.1 hL.2.1 hL.2.2,
    tA, tB]
  rfl

end Sub

section Grid

variable {A' B' : BasedChainComplex R}
  (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (B.rank i))
  {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (B.rank (i + 1))) R}
  (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
    fromBlocks (A.differential i) (X i) 0 (B.differential i))
  (π' : ∀ i, Fin (C.rank i) ≃ Fin (A'.rank i) ⊕ Fin (B'.rank i))
  {X' : ∀ i, Matrix (Fin (A'.rank i)) (Fin (B'.rank (i + 1))) R}
  (hπ' : ∀ i, (C.differential i).submatrix (π' i).symm (π' (i + 1)).symm =
    fromBlocks (A'.differential i) (X' i) 0 (B'.differential i))
  (ψ : Fˣ → Fˣ → (R →+* F))
  (hA₁ : ∀ z z' w i k j, ψ z w (A.differential i k j) = ψ z' w (A.differential i k j))
  (hB₁ : ∀ z z' w i k j, ψ z w (B.differential i k j) = ψ z' w (B.differential i k j))
  (hA₂ : ∀ z w w' i k j, ψ z w (A'.differential i k j) = ψ z w' (A'.differential i k j))
  (hB₂ : ∀ z w w' i k j, ψ z w (B'.differential i k j) = ψ z w' (B'.differential i k j))
  (hacy : ∀ z w, w ≠ 1 → (A.baseChange (ψ z w)).IsAcyclic)
  (hacy' : ∀ z w, z ≠ 1 → (A'.baseChange (ψ z w)).IsAcyclic)

end Grid

section Cores

variable {C A B : BasedChainComplex F} (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (B.rank i))
  {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (B.rank (i + 1))) F}
  (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
    fromBlocks (A.differential i) (X i) 0 (B.differential i))

end Cores

end Canon.BasedChainComplex
