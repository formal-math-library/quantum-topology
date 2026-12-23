/-
The connection on a cokernel.
-/
import Canon.Lemmas.StatementNotions.GenusOne.LatticeConnection
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# The connection on a cokernel

## Main results

* `StatementNotions.GenusOne.exists_connection_coker`: a connection on the columns over an algebra
  that commutes with a matrix gives one on the cokernels of the matrix on the columns over a left
  ideal
-/

open scoped Matrix Matrix.Module

namespace StatementNotions.GenusOne

/-- **The connection on a cokernel.**  A connection on the columns over an algebra `U` that commutes
with the matrix `X` gives a connection on the cokernel of `X - χ` on the columns over the left ideal
of an idempotent of `D`, the algebra `U` over a larger ring.  It commutes with the matrices with
which the first one does. -/
theorem exists_connection_coker {k A H U D M₀ ι : Type*} [CommRing k] [CommRing A] [CommRing H]
    [Algebra k H] [Algebra A H] [Ring U] [Algebra A U] [Ring D] [Algebra A D] [Algebra H D]
    [IsScalarTower A H D] {ρ : U →ₐ[A] D} (hρ : IsBaseChange H ρ.toLinearMap)
    [Fintype ι] [DecidableEq ι] {ξ : Derivation k H H} {F : (ι → U) →+ (ι → U)} {S : Set A}
    (hS : Subring.closure S = ⊤)
    (h : ∀ a ∈ S, ∃ a', ξ (algebraMap A H a) = algebraMap A H a' ∧
      ∀ w, F (a • w) = a' • w + a • F w)
    {X : Matrix ι ι U} (hX : ∀ w, F (X *ᵥ w) = X *ᵥ F w) {χ : H} (hχ : ξ χ = 0) {e : D}
    (he : IsIdempotentElem e) [AddCommGroup M₀] [Module H M₀]
    {p : (ι → Ideal.span {e}) →ₗ[H] M₀} (hp : Function.Surjective p)
    (hp0 : ∀ w, p w = 0 ↔ ∃ u : ι → Ideal.span {e}, w = X.map ρ • u - χ • u) :
    ∃ F₀ : M₀ →+ M₀, (∀ (c : H) m, F₀ (c • m) = ξ c • m + c • F₀ m) ∧
      ∀ (Y : Matrix ι ι U) (T : M₀ →+ M₀), (∀ w, F (Y *ᵥ w) = Y *ᵥ F w) →
        (∀ w, T (p w) = p (Y.map ρ • w)) → ∀ m, F₀ (T m) = T (F₀ m) := by
  obtain ⟨F', hF', hF, hT⟩ := exists_connection_baseChange_of_closure (hρ.finitePow ι) hS h
  have hmul (d : Ideal.span {e}) : (d : D) * e = d := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 d.2
    rw [← ha, mul_assoc, he.eq]
  let E : (ι → Ideal.span {e}) →+ ι → Ideal.span {e} := AddMonoidHom.mk'
    (fun w i => ⟨F' (fun j => (w j : D)) i * e, Ideal.mem_span_singleton'.2 ⟨_, rfl⟩⟩)
    fun w w' => funext fun i => Subtype.ext <|
      (congrArg (· i * e) (map_add F' (fun j => (w j : D)) fun j => (w' j : D))).trans
        (add_mul _ _ _)
  have hE (c : H) w : E (c • w) = ξ c • w + c • E w := funext fun i => Subtype.ext <| by
    refine (congrArg (· i * e) (hF' c fun j => (w j : D))).trans ?_
    change (ξ c • (w i : D) + c • F' _ i) * e = ξ c • (w i : D) + c • (F' _ i * e)
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, hmul]
  -- the matrices over the larger ring
  have hEY (Y : Matrix ι ι U) (hY : ∀ w, F (Y *ᵥ w) = Y *ᵥ F w) (u : ι → Ideal.span {e}) :
      E (Y.map ρ • u) = Y.map ρ • E u := by
    let T : (ι → U) →ₗ[A] ι → U :=
      { toFun := (Y *ᵥ ·)
        map_add' := Matrix.mulVec_add Y
        map_smul' := fun a w => Matrix.mulVec_smul Y a w }
    let T' : (ι → D) →ₗ[H] ι → D :=
      { toFun := (Y.map ρ *ᵥ ·)
        map_add' := Matrix.mulVec_add _
        map_smul' := fun a w => Matrix.mulVec_smul _ a w }
    have h1 (u : ι → Ideal.span {e}) i : ((Y.map ρ • u) i : D) = T' (fun j => (u j : D)) i := by
      simp [T', Matrix.Module.smul_apply, Matrix.mulVec, dotProduct]
    refine funext fun i => Subtype.ext ((congrArg (F' · i * e) (funext (h1 u))).trans ?_)
    rw [hT T T' (fun w => funext fun i => by simp [T, T', Matrix.mulVec, dotProduct]) hY, h1]
    simp [E, T', Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  let F₀ := p.toAddMonoidHom.liftOfSurjective hp ⟨p.toAddMonoidHom.comp E, fun w hw => by
    obtain ⟨u, rfl⟩ := (hp0 w).1 hw
    exact (hp0 _).2 ⟨E u, by rw [map_sub, hEY X hX, hE, hχ, zero_smul, zero_add]⟩⟩
  have hF₀ w : F₀ (p w) = p (E w) := AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨F₀, fun c m => ?_, fun Y T hY hT m => ?_⟩ <;> obtain ⟨w, rfl⟩ := hp m
  · rw [← map_smul, hF₀, hF₀, hE, map_add, map_smul, map_smul]
  · rw [hT, hF₀, hF₀, hT, hEY Y hY]

end StatementNotions.GenusOne
