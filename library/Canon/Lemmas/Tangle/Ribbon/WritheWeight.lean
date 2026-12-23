/-
A weight of framed tangles that counts crossings and framing turns with their signs.
-/
import Canon.Lemmas.Tangle.Ribbon.UpStrand
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedTwoPow

/-!
# The writhe weight of framed tangles

A ribbon functor from the category of framed tangles to the pointed category of the bicharacter
`(m, n) ↦ 2 ^ (m n)` gives every framed tangle a rational weight, which is multiplicative in
composition, changes by a constant factor when strands are put beside the tangle, and is `2` at
a positive kink and at a positive crossing of upward strands.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TangleB

namespace FT

/-- A weight of framed tangles under which a positive kink and a positive crossing of upward
strands have the weight `2`. -/
theorem exists_writheWeight :
    ∃ ψ : ∀ {a b : FT}, (a ⟶ b) → ℚ,
      (∀ a : FT, ψ (𝟙 a) = 1) ∧
      (∀ {a b c : FT} (f : a ⟶ b) (g : b ⟶ c), ψ (f ≫ g) = ψ f * ψ g) ∧
      (∀ a b c : FT, ∃ s : ℚ, ∀ f : a ⟶ b, ψ (f ▷ c) = s * ψ f) ∧
      (∀ a b c : FT, ∃ s : ℚ, ∀ f : b ⟶ c, ψ (a ◁ f) = s * ψ f) ∧
      ψ (FT.twist.hom.app (of [false])) = 2 ∧
      ψ (β_ (of [false]) (of [false])).hom = 2 := by
  let _ : RigidCategory (Pointed Bicharacter.twoPow) :=
    BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨F, iF, hF, hX⟩ := exists_isRibbonFunctor_up (Pointed.quadraticTwist Bicharacter.twoPow)
    (Pointed.isRibbon_quadraticTwist _) (⟨1⟩ : Pointed Bicharacter.twoPow)
  have hdeg : (F.obj ([false] : List Bool)).deg = 1 := congrArg Pointed.deg hX
  have hq : ((Bicharacter.twoPow.toFun 1 1 : ℚˣ) : ℚ) = 2 := by
    rw [Bicharacter.twoPow_toFun]; norm_num
  refine ⟨fun f => Pointed.scalar (F.map f), fun a => by simp, fun f g => by simp, ?_, ?_, ?_, ?_⟩
  · intro a b c
    refine ⟨Pointed.scalar (Functor.OplaxMonoidal.δ F a c) *
      Pointed.scalar (Functor.LaxMonoidal.μ F b c), fun f => ?_⟩
    simp only [Functor.Monoidal.map_whiskerRight, Pointed.scalar_comp, Pointed.scalar_whiskerRight]
    ring
  · intro a b c
    refine ⟨Pointed.scalar (Functor.OplaxMonoidal.δ F a b) *
      Pointed.scalar (Functor.LaxMonoidal.μ F a c), fun f => ?_⟩
    simp only [Functor.Monoidal.map_whiskerLeft, Pointed.scalar_comp, Pointed.scalar_whiskerLeft]
    ring
  · show Pointed.scalar (F.map (FT.twist.hom.app (of [false]))) = 2
    rw [hF.2.2 (of [false])]
    show Pointed.scalar ((Pointed.quadraticTwist Bicharacter.twoPow).hom.app
      (F.obj ([false] : List Bool))) = 2
    rw [Pointed.quadraticTwist, Pointed.scalar_autOfUnits_hom_app, Bicharacter.quadratic, hdeg,
      hq]
  · show Pointed.scalar (F.map (β_ (of [false]) (of [false])).hom) = 2
    have h1 : Pointed.scalar (Functor.OplaxMonoidal.δ F (of [false]) (of [false])) *
        Pointed.scalar (Functor.LaxMonoidal.μ F (of [false]) (of [false])) = 1 := by
      rw [← Pointed.scalar_comp, Functor.Monoidal.δ_μ, Pointed.scalar_id]
    rw [Functor.map_braiding, Pointed.scalar_comp, Pointed.scalar_comp,
      Pointed.scalar_braiding_hom]
    show _ * (((Bicharacter.twoPow.toFun (F.obj ([false] : List Bool)).deg
      (F.obj ([false] : List Bool)).deg : ℚˣ) : ℚ) * _) = 2
    rw [hdeg, hq]
    linear_combination 2 * h1

end FT

end TangleB
