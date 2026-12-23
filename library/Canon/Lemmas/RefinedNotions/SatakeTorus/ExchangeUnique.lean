import Canon.Lemmas.StatementNotions.SatakeTorus.ConvolutionUnique

/-!
# Exactly one map exchanges the factors of a convolution

On the Grassmannian of a torus the convolution `a ⋆ b` of two elements has a counterpart `b ⋆ a` at
the same point, and a map from `A ⋆ B` to `B ⋆ A` is determined by its values at the elements
`a ⋆ b`.

## Main results

* `RefinedNotions.SatakeTorus.exists_isTwistedClass_swap`: the factors can be exchanged at each point.
* `RefinedNotions.SatakeTorus.eq_of_exchange`: one map takes `a ⋆ b` to `b ⋆ a` at most.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement StatementNotions.SatakeTorus

namespace RefinedNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Where an element at `x` can be convolved with one at `y`, one at `y` can be with one at `x`, and
the result lives at the same point. -/
theorem exists_isTwistedClass_swap {R : CommAlgCat.{u} k}
    {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) :
    ∃ g' p', IsTwistedClass g' y x z p' := by
  obtain ⟨g', rfl⟩ := loopQuotientPoint_torus_surjective k M (Red R) y
  obtain ⟨p', hp'⟩ := (bijective_twistedFst_convolutionMul (k := k) (H := AddMonoidAlgebra k M)
    (Red R)).2 (loopQuotientPoint k _ _ g', z)
  refine ⟨g', p', rfl, isTranslate_iff_degree.2 fun q => ?_, Prod.ext_iff.1 hp'⟩
  rw [isTranslate_iff_degree.1 h.2.1, h.1]
  exact add_comm (G := TorusGrassmannianPoints k M) _ _

variable [IsAlgClosed k] [CharZero k] {A B C D : TorusDModule k M}

/-- **At most one map takes `a ⋆ b` to `b ⋆ a` for all elements.** -/
theorem eq_of_exchange (c : ConvolutionProduct A B C) (d : ConvolutionProduct B A D) {φ ψ : C ⟶ D}
    (hφ : ∀ {R : CommAlgCat.{u} k} {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap φ.1 R z (c.mul h a b) = d.mul h' b a)
    (hψ : ∀ {R : CommAlgCat.{u} k} {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : DRPoint k M R} {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap ψ.1 R z (c.mul h a b) = d.mul h' b a) : φ = ψ :=
  c.hom_ext fun h a b =>
    let ⟨_, _, h'⟩ := exists_isTwistedClass_swap h
    (hφ h h' a b).trans (hψ h h' a b).symm

end RefinedNotions.SatakeTorus

end
