import Canon.Other.Proofs.Lemmas.CharacterVariety.ConjugationInvariance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AxGrothendieck

/-!
# Representations pull back through a surjective endomorphism

The representations in `SL(2, ℂ)` of a finitely generated group are the points of an affine
algebraic set, and a surjective endomorphism pulls them back injectively. By the theorem of Ax and
Grothendieck every representation is such a pullback.

## Main results

* `Canon.CharacterVariety.exists_comp_eq_of_surjective`
-/

open MvPolynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G] {n : ℕ}

/-- Every representation in `SL(2, ℂ)` of a finitely generated group is the pullback of another
one by a given surjective endomorphism. -/
theorem exists_comp_eq_of_surjective {a : Fin n → G} (ha : Subgroup.closure (Set.range a) = ⊤)
    {θ : G →* G} (hθ : Function.Surjective θ) (σ : G →* SL(2, ℂ)) :
    ∃ σ' : G →* SL(2, ℂ), σ'.comp θ = σ := by
  classical
  let Φ : MvPolynomial (Fin n × Fin 2 × Fin 2) ℂ →ₐ[ℂ] representationRing G :=
    aeval fun x => universalMatrix G (a x.1) x.2.1 x.2.2
  have hΦ : Function.Surjective Φ := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact adjoin_universalMatrix_eq_top ha
  let pt : (G →* SL(2, ℂ)) → Fin n × Fin 2 × Fin 2 → ℂ := fun τ x => (τ (a x.1)).1 x.2.1 x.2.2
  have haeval : ∀ (τ : G →* SL(2, ℂ)) q, aeval (pt τ) q = evalRepresentation τ (Φ q) := fun τ q =>
    DFunLike.congr_fun (f := aeval (pt τ)) (g := (evalRepresentation τ).comp Φ)
      (algHom_ext fun x => by simp [Φ, pt]) q
  have hmem : ∀ τ, pt τ ∈ zeroLocus ℂ (RingHom.ker Φ) := fun τ q hq => by
    rw [haeval, RingHom.mem_ker.1 hq, map_zero]
  have hpts : ∀ v ∈ zeroLocus ℂ (RingHom.ker Φ), ∃ τ, pt τ = v := fun v hv => by
    let e := Ideal.quotientKerAlgEquivOfSurjective hΦ
    let f : representationRing G →ₐ[ℂ] ℂ :=
      (Ideal.Quotient.liftₐ (RingHom.ker Φ) (aeval v) fun q hq => hv q hq).comp e.symm.toAlgHom
    refine ⟨representationEquiv f, funext fun x => ?_⟩
    show f (universalMatrix G (a x.1) x.2.1 x.2.2) = v x
    have hx : e.symm (universalMatrix G (a x.1) x.2.1 x.2.2) = Ideal.Quotient.mk _ (X x) := by
      rw [AlgEquiv.symm_apply_eq]
      exact (aeval_X (fun y : Fin n × Fin 2 × Fin 2 => universalMatrix G (a y.1) y.2.1 y.2.2)
          x).symm
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hx]
    exact aeval_X v x
  choose P hP using fun x : Fin n × Fin 2 × Fin 2 => hΦ (universalMatrix G (θ (a x.1)) x.2.1 x.2.2)
  have hmap : ∀ τ, (fun x => eval (pt τ) (P x)) = pt (τ.comp θ) := fun τ => funext fun x => by
    rw [← aeval_eq_eval, haeval, hP, evalRepresentation_universalMatrix]
    rfl
  have hinj : ∀ τ τ' : G →* SL(2, ℂ), pt τ = pt τ' → τ = τ' := fun τ τ' h =>
    MonoidHom.eq_of_eqOn_dense ha fun w ⟨i, hi⟩ => hi ▸ Subtype.ext
      (Matrix.ext fun r c => congrFun h (i, r, c))
  obtain ⟨v, hv, hve⟩ := ax_grothendieck_zeroLocus (RingHom.ker Φ) P
    (fun v hv => by
      obtain ⟨τ, rfl⟩ := hpts v hv
      show (fun x => eval (pt τ) (P x)) ∈ _
      rw [hmap]
      exact hmem _)
    (fun v hv v' hv' h => by
      obtain ⟨τ, rfl⟩ := hpts v hv
      obtain ⟨τ', rfl⟩ := hpts v' hv'
      have h' : τ.comp θ = τ'.comp θ := hinj _ _ ((hmap τ).symm.trans (h.trans (hmap τ')))
      exact congrArg pt (MonoidHom.cancel_right hθ |>.1 h'))
    (hmem σ)
  obtain ⟨τ, rfl⟩ := hpts v hv
  exact ⟨τ, hinj _ _ ((hmap τ).symm.trans hve)⟩

end Canon.CharacterVariety
