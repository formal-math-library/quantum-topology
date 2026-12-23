import Canon.Other.Proofs.Lemmas.LinkHomology.MovieEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieHalves
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieStack

/-!
# The Euler characteristic of a stack

The part below half time of a stack is the first cobordism. So on top of it a continuous family
of slices leaves the Euler characteristic as it is and a movie adds its degree.

## Main results

* `Canon.LinkCobordism.hasEulerChar_stack_of_sweep`;
* `Canon.LinkCobordism.hasEulerChar_stack_of_movie`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ L₂ : Link} {S : LinkCobordism L₀ L₁} {T : LinkCobordism L₁ L₂}
  (hS : S.IsCollared) (hT : T.IsCollared)

/-- The part of a cobordism up to the last time is all of it. -/
theorem below_one (S : LinkCobordism L₀ L₁) : S.below 1 = S.carrier :=
  Set.ext fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, (S.mem_slab q hq).2⟩⟩

/-- A stack has below half time the Euler characteristic of the first cobordism. -/
theorem hasEulerChar_stack_below_half {c : ℤ} (h : HasEulerChar S.carrier c) :
    HasEulerChar ((stack S T hS hT).below (1 / 2)) c := by
  have hm := (agreesRetimed_stack_lower hS hT).mem
  let e : S.carrier ≃ₜ (stack S T hS hT).below (1 / 2) :=
    { toFun := fun p => ⟨(p.1.1, 1 / 2 * p.1.2 + 0), (hm _ _ (S.mem_slab _ p.2)).2 p.2,
        by simp only; linarith [(S.mem_slab _ p.2).2]⟩
      invFun := fun q => ⟨(q.1.1, 2 * q.1.2), by
        refine (hm q.1.1 (2 * q.1.2) ⟨?_, ?_⟩).1 ?_
        · linarith [((stack S T hS hT).mem_slab _ q.2.1).1]
        · linarith [q.2.2]
        · rw [show 1 / 2 * (2 * q.1.2) + 0 = q.1.2 by ring]
          exact q.2.1⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (by simp only; ring))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (by simp only; ring))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact h.of_homeomorph e

/-- A continuous family of slices on top of a cobordism leaves its Euler characteristic. -/
theorem hasEulerChar_stack_of_sweep {A B : Link} (γ : T.Sweep 0 1 A B) {c : ℤ}
    (h : HasEulerChar S.carrier c) : HasEulerChar (stack S T hS hT).carrier c := by
  have key : ∀ a b : ℝ, a = 1 / 2 → b = 1 → (stack S T hS hT).Sweep a b A B →
      HasEulerChar (stack S T hS hT).carrier c := by
    rintro a b rfl rfl γ'
    exact below_one (stack S T hS hT) ▸
      γ'.hasEulerChar_below (hasEulerChar_stack_below_half hS hT h)
  exact key _ _ (by norm_num) (by norm_num) ((agreesRetimed_stack_upper hS hT).sweep γ)

/-- A movie on top of a cobordism adds its degree to the Euler characteristic. -/
theorem hasEulerChar_stack_of_movie {D₁ D₂ : LinkDiagram} {V₁ : D₁.Drawing L₁}
    {V₂ : D₂.Drawing L₂} (J : LinkHomology.Movie T 0 V₁ 1 V₂) {c : ℤ}
    (h : HasEulerChar S.carrier c) :
    HasEulerChar (stack S T hS hT).carrier (c + J.degree) := by
  have key : ∀ a b : ℝ, a = 1 / 2 → b = 1 →
      ∀ M : LinkHomology.Movie (stack S T hS hT) a V₁ b V₂, M.degree = J.degree →
        HasEulerChar (stack S T hS hT).carrier (c + J.degree) := by
    rintro a b rfl rfl M hM
    exact below_one (stack S T hS hT) ▸ hM ▸
      (M.hasEulerChar_below (by norm_num) (hasEulerChar_stack_below_half hS hT h)).2 le_rfl
  exact key _ _ (by norm_num) (by norm_num) _
    (LinkHomology.Movie.degree_retime J (agreesRetimed_stack_upper hS hT))

/-- Cobordisms isotopic relative to their collars have the same Euler characteristic. -/
theorem IsIsotopicRelCollars.hasEulerChar {S' : LinkCobordism L₀ L₁}
    (hSS : S.IsIsotopicRelCollars S') {c : ℤ} (h : HasEulerChar S.carrier c) :
    HasEulerChar S'.carrier c := by
  obtain ⟨F, hF, hG, -, -, himg, -⟩ := hSS
  let e : SpaceTime ≃ₜ SpaceTime :=
    { toEquiv := F 1
      continuous_toFun := hF.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hG.continuous.comp (continuous_const.prodMk continuous_id) }
  exact h.of_homeomorph ((e.image S.carrier).trans (Homeomorph.setCongr himg))

end Canon.LinkCobordism
