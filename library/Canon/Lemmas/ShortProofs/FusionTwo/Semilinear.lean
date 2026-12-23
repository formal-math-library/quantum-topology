import Canon.Lemmas.HigherFusion.FusionTwo.ScalarGrayMonoid
import Mathlib.Data.Complex.Basic

/-!
# Semilinear maps of scalar lines are no strict linear 2-functors

Applying an endomorphism `σ` of the field to every scalar keeps identities, composites, sums and
both whiskerings of scalar lines.  It is a strict linear 2-functor only if `σ` is the identity.

## Main results

* `ShortProofs.FusionTwo.Semilinear.exists_map_eq_translate_iff`: the criterion.
* `ShortProofs.FusionTwo.Semilinear.not_exists_map_eq_conj`: conjugation is no such 2-functor.
-/

universe v

open CategoryTheory Bicategory HigherFusion HigherFusion.ScalarTwoCat

namespace ShortProofs.FusionTwo.Semilinear

variable {K : Type v} [Field K] {M A : Type v} [AddCommMonoid A]

/-- A strict linear 2-functor of scalar lines applies `σ` to the scalars only if `σ = id`. -/
theorem eq_id_of_map_eq_translate (σ : K →+* K) (m : M)
    (F : LinearTwoFun (twoCat K M A) (twoCat K M A) fun x => ⟨x.pt⟩)
    (h : ∀ x y, F.map x y = translate (O' := M) (fun o => o) (AddMonoidHom.id A) σ) :
    σ = RingHom.id K := by
  refine RingHom.ext fun r => ?_
  let x : twoCat K M A := ⟨m⟩
  have := (F.linear x x).2
  have e := Functor.map_smul (F.map x x) r (𝟙 (𝟙 x))
  rw [h x x] at e
  have e' : σ (r * 1) = r * σ 1 := congrArg Cell.val e
  simpa using e'

/-- Applying `σ` to the scalars is a strict linear 2-functor exactly when `σ` is the identity. -/
theorem exists_map_eq_translate_iff (σ : K →+* K) [Nonempty M] :
    (∃ F : LinearTwoFun (twoCat K M A) (twoCat K M A) fun x => ⟨x.pt⟩,
        ∀ x y, F.map x y = translate (O' := M) (fun o => o) (AddMonoidHom.id A) σ) ↔
      σ = RingHom.id K := by
  refine ⟨fun ⟨F, h⟩ => eq_id_of_map_eq_translate σ (Classical.arbitrary M) F h, ?_⟩
  rintro rfl
  exact ⟨shift (fun o => o), fun _ _ => rfl⟩

/-- Complex conjugation of scalars is no strict linear 2-functor of complex lines. -/
theorem not_exists_map_eq_conj :
    ¬ ∃ F : LinearTwoFun (twoCat ℂ PUnit.{1} PUnit.{1}) (twoCat ℂ PUnit.{1} PUnit.{1})
        fun x => ⟨x.pt⟩,
      ∀ x y, F.map x y =
        translate (O' := PUnit.{1}) (fun o => o) (AddMonoidHom.id PUnit.{1}) (starRingEnd ℂ) := by
  intro h
  have e := RingHom.congr_fun ((exists_map_eq_translate_iff (starRingEnd ℂ)).1 h) Complex.I
  rw [Complex.conj_I] at e
  have := congrArg Complex.im e
  norm_num at this

end ShortProofs.FusionTwo.Semilinear
