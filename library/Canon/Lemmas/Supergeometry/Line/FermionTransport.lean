import Canon.Lemmas.Supergeometry.Line.ChangeOfTwist
import Canon.Lemmas.Supergeometry.Line.FermionConstant
import Canon.Lemmas.Supergeometry.Line.FermionDuality

/-!
# Isomorphisms of twists of free fermions

Two twists with free fermions of one degree have exactly one isomorphism that carries the insertions
of the first to those of the second.
-/

open TopologicalSpace
open scoped Manifold

noncomputable section

namespace Supermanifold

open ModuleSheaf LineBordism LineBordism.Over

variable {n : ℤ} {T T' : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}}

/-- Exactly one isomorphism of two twists of free fermions sends insertions to insertions. -/
theorem FreeFermions.existsUnique_twistIso (F : FreeFermions n T) (F' : FreeFermions n T') :
    ∃! θ : T.Iso T', ∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S}
      (B : LineBordism.Over A₀ A₁) (U : Opens S.space) L,
        (θ.hom B).app U (F.insert B L) = F'.insert B L := by
  refine ⟨F.twistIso F', fun B U L => F.comparison_insert F' B L, fun θ hθ => ?_⟩
  have h₁ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁) :
      θ.hom B = F.comparison F' B :=
    (F.existsUnique_operator F' B).unique (hθ B) fun _ => F.comparison_insert F' B
  have h₂ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁) :
      θ.inv B = F'.comparison F B :=
    (F'.existsUnique_operator F B).unique (fun U L => by
      rw [← hθ, θ.inv_hom]) fun _ => F'.comparison_insert F B
  cases θ
  congr 1
  · funext _ _ _ B
    exact h₁ B
  · funext _ _ _ B
    exact h₂ B

end Supermanifold

end
