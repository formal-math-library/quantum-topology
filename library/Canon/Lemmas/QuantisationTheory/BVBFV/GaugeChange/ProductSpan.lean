/-
Alternating forms on a product of two spaces as combinations of products of forms on the factors.
-/
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Forms on a product are combinations of products

An alternating form on `E × F` is the combination, with its values on tuples of basis vectors as
coefficients, of fixed products of forms pulled back from `E` and from `F`: the alternatisation of
a product of coordinates is, after the coordinates of `E` are moved in front, such a product.

## Main results

* `QuantisationTheory.BVBFV.exists_wedgeAt_eq_altSum_coord`
* `QuantisationTheory.BVBFV.exists_eq_sum_wedgeAt`
-/

open Module Equiv Finset Manifold Manifold.WedgeAlgebra

noncomputable section

namespace QuantisationTheory.BVBFV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {κ μ : Type*} [Fintype κ] [Fintype μ] (bE : Basis κ ℝ E) (bF : Basis μ ℝ F)

omit [Fintype κ] in
/-- A form whose values are the alternatisation of a product of coordinates. -/
theorem exists_eq_altSum_coord {p : ℕ} (sA : Fin p → κ) :
    ∃ a : E [⋀^Fin p]→L[ℝ] ℝ, ∀ u, a u = altSum (fun u => ∏ i, bE.coord (sA i) (u i)) u := by
  refine ⟨ContinuousMultilinearMap.alternatization
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
      fun i => LinearMap.toContinuousLinearMap (bE.coord (sA i))), fun u => ?_⟩
  simp [altSum, ContinuousMultilinearMap.alternatization_apply_apply, Units.smul_def,
    zsmul_eq_mul]

omit [Fintype κ] [Fintype μ] in
/-- The alternatisation of a product of coordinates of a product space is a product of forms on
the factors. -/
theorem exists_wedgeAt_eq_altSum_coord {m : ℕ} (s : Fin m → κ ⊕ μ) :
    ∃ (p q : ℕ) (h : p + q = m) (a : E [⋀^Fin p]→L[ℝ] ℝ) (b : F [⋀^Fin q]→L[ℝ] ℝ),
      ∀ u : Fin m → E × F, altSum (fun u => ∏ i, (bE.prod bF).coord (s i) (u i)) u =
        wedgeAt (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F))
          (b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F)) (u ∘ Fin.cast h) := by
  classical
  set A := {i : Fin m // (s i).isLeft}
  set B := {i : Fin m // ¬(s i).isLeft}
  set p := Fintype.card A
  set q := Fintype.card B
  let e : Fin (p + q) ≃ Fin m := finSumFinEquiv.symm.trans
    (((Fintype.equivFin A).symm.sumCongr (Fintype.equivFin B).symm).trans
      (Equiv.sumCompl fun i => (s i).isLeft = true))
  have h : p + q = m := by simpa using Fintype.card_congr e
  let e' : Fin (p + q) ≃ Fin m := finCongr h
  let sA : Fin p → κ := fun i => (s ((Fintype.equivFin A).symm i).1).getLeft
    ((Fintype.equivFin A).symm i).2
  let sB : Fin q → μ := fun i => (s ((Fintype.equivFin B).symm i).1).getRight
    (by simpa [Sum.not_isLeft] using ((Fintype.equivFin B).symm i).2)
  have hA : ∀ i, s (e (Fin.castAdd q i)) = Sum.inl (sA i) := fun i => by
    simp only [e, sA, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.inl_getLeft]
    rfl
  have hB : ∀ i, s (e (Fin.natAdd p i)) = Sum.inr (sB i) := fun i => by
    simp only [e, sB, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, Sum.inr_getRight]
    rfl
  obtain ⟨a, ha⟩ := exists_eq_altSum_coord bE sA
  obtain ⟨b, hb⟩ := exists_eq_altSum_coord bF sB
  set τ : Perm (Fin m) := e'.symm.trans e
  refine ⟨p, q, h, ((Perm.sign τ : ℤ) : ℝ) • a, b, fun u => ?_⟩
  have hsa : (((Perm.sign τ : ℤ) : ℝ) • a).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ E F) =
      ((Perm.sign τ : ℤ) : ℝ) • a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) := rfl
  rw [hsa, wedgeAt_smul_left, ContinuousAlternatingMap.smul_apply,
    wedgeAt_eq_altSum (c := 1) (d := 1)
      (G := fun u => ∏ i, bE.coord (sA i) (u i).1) (K := fun u => ∏ i, bF.coord (sB i) (u i).2)
      (fun u => by
        rw [one_smul]
        exact ha _)
      (fun u => by
        rw [one_smul]
        exact hb _), one_mul, one_smul, smul_eq_mul]
  rw [show (u ∘ Fin.cast h) = u ∘ ⇑e' from rfl, altSum_comp_equiv e']
  have hperm := altSum_comp_perm (fun u : Fin m → E × F => ∏ i, (bE.prod bF).coord (s i) (u i)) u
    τ.symm
  have hG : (fun v : Fin m → E × F =>
      (∏ i, bE.coord (sA i) ((v ∘ ⇑e') (Fin.castAdd q i)).1) *
        ∏ i, bF.coord (sB i) ((v ∘ ⇑e') (Fin.natAdd p i)).2) =
      fun v => ∏ i, (bE.prod bF).coord (s i) ((v ∘ ⇑τ.symm) i) := funext fun v => by
    rw [← e.prod_comp, Fin.prod_univ_add]
    simp [hA, hB, τ, e']
  refine Eq.trans ?_ (congrArg (fun z : ℝ => ((Perm.sign τ : ℤ) : ℝ) * z)
    ((congrArg (altSum · u) hG).trans hperm)).symm
  rw [Perm.sign_symm, ← mul_assoc, sign_mul_sign, one_mul]

/-- **A form on a product as a combination of products**, its coefficients its values on tuples of
basis vectors. -/
theorem exists_eq_sum_wedgeAt (m : ℕ) :
    ∃ (p q : (Fin m → κ ⊕ μ) → ℕ) (h : ∀ s, p s + q s = m)
      (a : ∀ s, E [⋀^Fin (p s)]→L[ℝ] ℝ) (b : ∀ s, F [⋀^Fin (q s)]→L[ℝ] ℝ),
      ∀ (A : (E × F) [⋀^Fin m]→L[ℝ] ℝ) (u : Fin m → E × F), A u = ∑ s, A (bE.prod bF ∘ s) *
        wedgeAt ((a s).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F))
          ((b s).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F)) (u ∘ Fin.cast (h s)) := by
  classical
  choose p q h a b hab using fun s : Fin m → κ ⊕ μ => exists_wedgeAt_eq_altSum_coord bE bF s
  refine ⟨p, q, h, fun s => (m.factorial : ℝ)⁻¹ • a s, b, fun A u => ?_⟩
  have hexp : ∀ v : Fin m → E × F,
      A v = ∑ s : Fin m → κ ⊕ μ, (∏ i, (bE.prod bF).coord (s i) (v i)) * A (bE.prod bF ∘ s) :=
    fun v => by
      conv_lhs => rw [show v = fun i => ∑ j, (bE.prod bF).coord j (v i) • (bE.prod bF) j from
        funext fun i => ((bE.prod bF).sum_repr (v i)).symm]
      refine ((A.toAlternatingMap.toMultilinearMap).map_sum _).trans
          (Finset.sum_congr rfl fun s _ => ?_)
      exact ((A.toAlternatingMap.toMultilinearMap).map_smul_univ
        (fun i => (bE.prod bF).coord (s i) (v i)) (fun i => (bE.prod bF) (s i))).trans rfl
  rw [eq_smul_altSum A u, smul_eq_mul, altSum]
  simp only [hexp (u ∘ _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsa : ((m.factorial : ℝ)⁻¹ • a s).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ E F) =
      (m.factorial : ℝ)⁻¹ • (a s).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) := rfl
  rw [hsa, wedgeAt_smul_left, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← hab, altSum,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

end QuantisationTheory.BVBFV
