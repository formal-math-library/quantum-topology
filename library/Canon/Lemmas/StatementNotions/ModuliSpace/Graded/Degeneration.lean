/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ChartFractions
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Coordinates
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Family
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Idempotents
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Splitting

/-!
# The degeneration of a bundle to the sum of a subbundle and the quotient

Every vector bundle with trivial determinant on a curve is a member of a family over the affine line
whose members away from `0` are isomorphic to it, while the member at `0` is the sum of a given
subbundle and the quotient.

## Main results

* `StatementNotions.exists_degeneration`: the family.
-/

noncomputable section

universe u

open CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix Polynomial

namespace StatementNotions

/-- The idempotent matrix of a subspace over a ring of functions. -/
private theorem exists_idempotent {A F : Type u} [CommRing A] [IsDedekindDomain A] [Field F]
    [Infinite F] {n : ℕ} {f : A →+* F} (hf : Function.Injective f) (h : ∀ z, ∃ a b, z = f a / f b)
    (W : Submodule F (Fin n → F)) : ∃ p : Matrix (Fin n) (Fin n) A, IsIdempotentElem p ∧
      (∀ w, w ∈ W ↔ w ᵥ* p.map f = w) ∧ ∀ {B : Type u} [CommRing B] (φ : A →+* B) (s : B),
        (s • p.map φ + (1 - p.map φ)).det = s ^ finrank F W := by
  let _ : Algebra A F := f.toAlgebra
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 hf
  have : IsFractionRing A F := .of_field A F h
  obtain ⟨p, hp, hW⟩ := exists_isIdempotentElem_forall_mem_iff (A := A) W
  exact ⟨p, hp, hW, fun φ s ↦ det_smul_map_add hp hW φ s⟩

variable {k F : Type u} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {n : ℕ}
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {T : TwoChartTorsor (SpecialLinearFunctions k n) C k}
  {g : Points k (SpecialLinearFunctions k n) (k ⊗[k] C.A)}

/-- **The degeneration of a bundle** to the sum of a subbundle and the quotient. -/
theorem exists_degeneration (hn : n ≠ 0) (hψ : TwoChartCurve.IsFunctionField ψ)
    (hT : T.IsGluedBy g) (W : Submodule F (T.Fibre ψ (dualEntry k n))) :
    ∃ (D : TwoChartTorsor (SpecialLinearFunctions k n) C k[X])
      (U : TwoChartTorsor (SpecialLinearFunctions k n) C (Localization.Away (Polynomial.X : k[X])))
      (T₁ : TwoChartTorsor (SpecialLinearFunctions k n) C k),
      Nonempty (TwoChartTorsor.Hom (Algebra.ofId k _) T U) ∧
      Nonempty (TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k[X] _) D U) ∧
      Nonempty (TwoChartTorsor.Hom (Polynomial.aeval (0 : k)) D T₁) ∧
      ∃ Φ : T₁.Fibre ψ (dualEntry k n) ≃ₗ[F] W × (T.Fibre ψ (dualEntry k n) ⧸ W),
        ∀ x v, v ∈ T₁.lattice ψ (dualEntry k n) x ↔
          (Φ v).1 ∈ restrict (T.lattice ψ (dualEntry k n)) W x ∧
          (Φ v).2 ∈ quotient (T.lattice ψ (dualEntry k n)) W x := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have : Infinite F := .of_injective _ (algebraMap k F).injective
  have hc := isComatrix_dualEntry k n
  obtain ⟨e, he⟩ := exists_fibre_equiv hψ hc hT
  let G := CellDatum.pointMatrix (dualEntry k n) g
  have hG : IsUnit (G.map ψ).det := by
    have h := RingHom.map_det ψ.toRingHom G
    rw [det_pointMatrix_dualEntry, map_one] at h
    exact (h.symm : (G.map ψ).det = 1) ▸ isUnit_one
  -- the idempotent matrices of the subbundle on the charts
  let γ : (Fin n → F) ≃ₗ[F] Fin n → F := Matrix.toLinearEquivRight'OfInv
    (Matrix.nonsing_inv_mul _ hG) (Matrix.mul_nonsing_inv _ hG)
  have hγ (w) : γ w = w ᵥ* G.map ψ := rfl
  let W₀ : Submodule F (Fin n → F) := W.map e.toLinearMap
  let W₁ : Submodule F (Fin n → F) := W₀.map γ.toLinearMap
  obtain ⟨p₀, hp₀, hW₀, h₀⟩ := exists_idempotent (f := (ψ.comp (C.res₀ k)).toRingHom)
    (hψ.injective.comp (C.res₀_injective k)) hψ.exists_eq_div₀ W₀
  obtain ⟨p₁, hp₁, hW₁, h₁⟩ := exists_idempotent (f := (ψ.comp (C.res₁ k)).toRingHom)
    (hψ.injective.comp (C.res₁_injective k)) hψ.exists_eq_div₁ W₁
  let P := p₀.map (C.res₀ k)
  let P' := p₁.map (C.res₁ k)
  have hr : finrank F W₁ = finrank F W₀ := γ.finrank_map_eq W₀
  have hPF : IsIdempotentElem (P.map ψ) := by
    rw [IsIdempotentElem, ← Matrix.map_mul, ← Matrix.map_mul, hp₀.eq]
  have hPF' : IsIdempotentElem (P'.map ψ) := by
    rw [IsIdempotentElem, ← Matrix.map_mul, ← Matrix.map_mul, hp₁.eq]
  have hW (v) : v ∈ W ↔ e v ᵥ* P.map ψ = e v :=
    (e.injective.mem_set_image (s := W)).symm.trans (hW₀ (e v))
  have hWP (w : Fin n → F) : w ᵥ* P.map ψ = w ↔ w ᵥ* G.map ψ ᵥ* P'.map ψ = w ᵥ* G.map ψ :=
    (hW₀ w).symm.trans ((γ.injective.mem_set_image (s := W₀)).symm.trans (hW₁ _))
  have h : P * G * P' = P * G := by
    refine Matrix.map_injective hψ.injective ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul]
    refine Matrix.ext_iff_vecMul.2 fun w ↦ ?_
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    exact (hWP _).1 (by rw [Matrix.vecMul_vecMul, hPF.eq])
  obtain ⟨D, U, g₁, hg₁, hTU, hDU, hD⟩ := exists_scaledFamily hn hT hp₀ rfl rfl rfl h h₀
    (hr ▸ h₁)
  obtain ⟨T₁, hT₁⟩ := TwoChartTorsor.exists_isGluedBy (C := C) g₁
  obtain ⟨e', he'⟩ := exists_fibre_equiv hψ hc hT₁
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_quotient e e' hPF hW
  -- the lattices of the sum
  have hL {x} {M Q : Matrix (Fin n) (Fin n) F} (hQ : IsIdempotentElem Q) (hM : IsUnit M.det)
      (hPQ : ∀ w, w ᵥ* P.map ψ = w ↔ w ᵥ* M ᵥ* Q = w ᵥ* M) (hQx : ∀ i j, Q i j ∈ x.ring)
      (hx : ∀ v, v ∈ T.lattice ψ (dualEntry k n) x ↔ ∀ j, (e v ᵥ* M) j ∈ x.ring) (v) :
      (∀ j, (e' v ᵥ* (P.map ψ * M * Q + (1 - P.map ψ) * M * (1 - Q))) j ∈ x.ring) ↔
        (Φ v).1 ∈ restrict (T.lattice ψ (dualEntry k n)) W x ∧
        (Φ v).2 ∈ quotient (T.lattice ψ (dualEntry k n)) W x := by
    rw [forall_vecMul_mem_iff hPF hQ hM hPQ hQx, ← (hΦ v).1, (hΦ v).2]
    refine and_congr (hx _).symm ((Equiv.exists_congr_left e.symm.toEquiv).trans
      (exists_congr fun z ↦ and_congr (hx z).symm ?_))
    refine Iff.trans ?_ (Submodule.Quotient.eq W).symm
    rw [hW, map_sub, e.apply_symm_apply]
    rfl
  refine ⟨D, U, T₁, hTU, hDU, hD T₁ hT₁, Φ, fun x v ↦ ?_⟩
  rw [he']
  by_cases hx : ψ (C.coord k) ∈ x.ring
  · simp only [hx, true_imp_iff, not_true, false_imp_iff, and_true]
    rw [← hL hPF (M := 1) (by simp) (by simp) (fun i j ↦ (hψ.mem_range_iff₀ _).1 ⟨_, rfl⟩ x hx)
      (by simp [he, hx])]
    simp only [mul_one, hPF.eq, hPF.one_sub.eq, add_sub_cancel, Matrix.vecMul_one]
  · have hx' := (x.ring.mem_or_inv_mem _).resolve_left hx
    simp only [hx, true_imp_iff, not_false_iff, false_imp_iff, true_and]
    rw [← hL hPF' hG hWP (fun i j ↦ (hψ.mem_range_iff₁ _).1 ⟨_, rfl⟩ x hx')
      (by simp [he, hx, G]), hg₁]
    have h1 : (1 : Matrix (Fin n) (Fin n) (k ⊗[k] C.A)).map ψ = 1 :=
      Matrix.map_one ψ (map_zero ψ) (map_one ψ)
    simp only [Matrix.map_add ψ (map_add ψ), Matrix.map_sub ψ (map_sub ψ), Matrix.map_mul, h1]
    rfl

end StatementNotions
