import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GradedSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ShapeMatching

/-!
# Lattices with the graphs of a rigid square

If any two biunitary families of values on a graded square differ by a gauge and a symmetry of the
square, two λ-lattices of the same modulus whose graphs are matched with those of the square are
isomorphic.

## Main results

* `SmallIndexSubfactors.GradedSquare.isomorphic_of_isShapeMatching`.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] [DecidableEq U] (S : GradedSquare X Y Z U)
  {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- **Rigid squares determine the lattices matched with them.** -/
theorem GradedSquare.isomorphic_of_isShapeMatching (hd : L.modulus = L'.modulus)
    (hone : ∀ y y', S.right y S.u₀ → S.right y' S.u₀ → y = y')
    (hrigid : ∀ W W', S.toSquare.IsBiunitary W → S.toSquare.IsBiunitary W' →
      ∃ σ : S.Symmetry, GaugeEq (σ.comp W) W')
    {f : S.topShape.V ≃ L.PrincipalVertex} {g : S.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : S.topShape.V ≃ L'.PrincipalVertex} {g' : S.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L S.topShape S.bottomShape S.sideShape f g)
    (h' : IsShapeMatching L' S.topShape S.bottomShape S.sideShape f' g') :
    L.Isomorphic L' := by
  obtain ⟨F, E, -, -, ⟨V⟩⟩ := h.exists_frames
  obtain ⟨F', E', -, -, ⟨V'⟩⟩ := h'.exists_frames
  obtain ⟨σ, hσ⟩ := hrigid _ _ (S.isBiunitary_values V) (S.isBiunitary_values V')
  exact S.isomorphic_of_gaugeEq hd hone V V' σ hσ

omit [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z] [DecidableEq U] in
/-- A square whose values are unique up to gauge alone is rigid. -/
theorem GradedSquare.exists_symmetry_gaugeEq {W W' : Cells X Y Z U} (h : GaugeEq W W') :
    ∃ σ : S.Symmetry, GaugeEq (σ.comp W) W' :=
  ⟨GradedSquare.Symmetry.refl S, h⟩

end SmallIndexSubfactors

end
