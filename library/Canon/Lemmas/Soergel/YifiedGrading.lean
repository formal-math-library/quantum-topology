import Canon.Lemmas.Soergel.YifiedOperators

/-!
# The grading of the y-ified Hochschild complex

Adjoining variables of tridegree `(-2, 0, 2)` to a triply graded module gives one, and the
differential `d + ∑ i, y [i] ξ i` of the y-ified Hochschild complex has tridegree `(0, 0, 1)`.

## Main results

* `Soergel.isInternal_extensionPiece`.
* `Soergel.TwistedAction.yifiedD_mem`.
-/

open TensorProduct

noncomputable section

namespace Soergel

section Extension

variable {k : Type} [CommRing k] {ι : Type} {V : Type} [AddCommGroup V] [Module k V]

/-- The pieces of a triply graded module with adjoined variables of tridegree `(-2, 0, 2)`
decompose the extension. -/
theorem isInternal_extensionPiece (P : ℤ × ℤ × ℤ → Submodule k V) (h : DirectSum.IsInternal P) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ =>
      extensionPiece (ι := ι) (fun a b => P (a, d.2.1, b)) d.1 d.2.2 := by
  let deg : ℤ × ℤ × ℤ → (ι →₀ ℕ) → ℤ × ℤ × ℤ := fun d m =>
    (d.1 + 2 * m.degree, d.2.1, d.2.2 - 2 * m.degree)
  let π : ℤ × ℤ × ℤ → Module.End k (MvPolynomial ι k ⊗[k] V) := fun d =>
    TensorProduct.lift ((MvPolynomial.basisMonomials ι k).constr k fun m =>
      TensorProduct.mk k (MvPolynomial ι k) V (MvPolynomial.monomial m 1) ∘ₗ
        Internal.proj P h (deg d m))
  have hπ : ∀ d m v, π d (MvPolynomial.monomial m (1 : k) ⊗ₜ[k] v) =
      MvPolynomial.monomial m (1 : k) ⊗ₜ[k] Internal.proj P h (deg d m) v := fun d m v => by
    have hb := (MvPolynomial.basisMonomials ι k).constr_basis k (fun m =>
      TensorProduct.mk k (MvPolynomial ι k) V (MvPolynomial.monomial m 1) ∘ₗ
        Internal.proj P h (deg d m)) m
    rw [MvPolynomial.coe_basisMonomials] at hb
    exact LinearMap.congr_fun hb v
  refine Internal.isInternal_of_proj _ (eq_top_iff.mpr fun t _ => ?_) π (fun d t ht => ?_)
    (fun d d' hd t ht => ?_)
  · induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
    | tmul p v =>
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq =>
        rw [TensorProduct.add_tmul]
        exact add_mem (hp Submodule.mem_top) (hq Submodule.mem_top)
      | monomial m c =>
        rw [show MvPolynomial.monomial m c = c • MvPolynomial.monomial m (1 : k) by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], ← TensorProduct.smul_tmul']
        refine Internal.induction_of_isInternal P h
          (motive := fun v => c • MvPolynomial.monomial m (1 : k) ⊗ₜ[k] v ∈ _)
          (by simp) (fun d w hw => ?_) (fun v w hv hw => ?_) v
        · refine Submodule.smul_mem _ c
            (Submodule.mem_iSup_of_mem (d.1 - 2 * m.degree, d.2.1, d.2.2 + 2 * m.degree) ?_)
          refine monomial_tmul_mem_extensionPiece m ?_
          rwa [sub_add_cancel, add_sub_cancel_right]
        · rw [TensorProduct.tmul_add, smul_add]
          exact add_mem hv hw
  · induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨m, v, hv, rfl⟩ := ht
      rw [hπ, Internal.proj_of_mem P h hv]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  · induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨m, v, hv, rfl⟩ := ht
      rw [hπ, Internal.proj_of_mem_ne P h ?_ hv, TensorProduct.tmul_zero]
      intro he
      simp only [deg, Prod.mk.injEq, add_left_inj, sub_left_inj] at he
      exact hd (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]

end Extension

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n))

/-- An operator of bidegree `(p, q)` commuting with both actions acts on Hochschild cohomology
with tridegree `(p, 0, q)`. -/
theorem hochschildEnd_mem_hochschildPiece {M : BimoduleComplex k n} (S : Finset (Fin n))
    {f : M.biCentralizer} {p q : ℤ}
    (hf : M.HasBidegree f p q) {a j b : ℤ} {z : M.HochschildTotal S}
    (hz : z ∈ M.hochschildPiece S a j b) :
    M.hochschildEnd S f z ∈ M.hochschildPiece S (a + p) j (b + q) := by
  obtain ⟨⟨φ, hφ⟩, hv, rfl⟩ := hz
  refine ⟨⟨M.componentwise S f φ, ?_⟩, M.componentwise_mem_koszulPiece S hf hv, rfl⟩
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← (M.commute_componentwise_koszulOn S f.2).eq,
    Module.End.mul_apply, LinearMap.mem_ker.mp hφ, map_zero]

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  {N : ℕ∞} (T : TwistedAction M σ N)

/-- The differential of the y-ified Hochschild complex has tridegree `(0, 0, 1)`. -/
theorem yifiedD_mem {a j b : ℤ}
    {z : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
      M.HochschildTotal Finset.univ}
    (hz : z ∈ extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b) :
    T.yifiedD z ∈
      extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a (b + 1) := by
  rw [yifiedD, extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem ?_ (sum_mem fun i _ => ?_)
  · have h := scalarEnd_mem_extensionPiece
      (P := fun a b => M.hochschildPiece Finset.univ a j b) (p := 0) (q := 1)
      (fun p q v hv => hochschildEnd_mem_hochschildPiece _
        (f := ⟨M.d, d_mem_biCentralizer M⟩) hasBidegree_d hv) hz
    rwa [add_zero] at h
  · have h := coeffMulX_mem_extensionPiece
      (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i) (scalarEnd_mem_extensionPiece
      (P := fun a b => M.hochschildPiece Finset.univ a j b) (f := T.hochschildXi Finset.univ i)
      (fun p q v hv => hochschildEnd_mem_hochschildPiece _
        (f := ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) (T.hasBidegree_ξ i) hv) hz)
    rw [show a + 2 - 2 = a by ring, show b + -1 + 2 = b + 1 by ring] at h
    exact h

/-- The parts of the y-ified Hochschild complex decompose it. -/
theorem isInternal_yifiedPiece (_T : TwistedAction M σ N) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ =>
      extensionPiece (ι := Quotient (Equiv.Perm.SameCycle.setoid σ))
        (fun a b => M.hochschildPiece Finset.univ a d.2.1 b) d.1 d.2.2 := by
  have h : DirectSum.IsInternal fun d : ℤ × ℤ × ℤ =>
      M.hochschildPiece Finset.univ d.1 d.2.1 d.2.2 := (M.HochschildTotal Finset.univ).isInternal
  exact isInternal_extensionPiece (fun d => M.hochschildPiece Finset.univ d.1 d.2.1 d.2.2) h

end TwistedAction

end Soergel
