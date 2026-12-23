import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleAdjunctions
import Canon.Lemmas.Links3.Proofs.TensorCat.FiniteRightConverse
import Canon.Lemmas.Links3.Proofs.TensorCat.FiniteRightZigzag
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence

/-!
# Adjunctions of finite bimodule categories

Adjunctions between finite bimodule categories over finite tensor categories are stated twice.  The
zigzags of the proofs are balanced functors with comparisons, those of the official notion are
composites of the unit, the associativity equivalence and the counit.  The two notions have the same
composites, units and counits.

## Main definition

* `Published3.Links.FiniteAdjunctions.adjunctionEquiv`: the bijection between the adjunctions.
-/

open CategoryTheory TensorCat

noncomputable section

universe w

namespace Published3.Links.FiniteAdjunctions

open BimoduleFunctors (functorEquiv)

attribute [local instance] preservesFiniteColimits_tensorLeft preservesFiniteColimits_tensorRight

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k} {F : FinBimodCat k A B}
  {G : FinBimodCat k B A}

/-- Bimodule functors induce one on composites. -/
theorem exists_isInduced {E : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k A B}
    {N N' : FinBimodCat k B E} {P P' : FinBimodCat k A E} (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N' P') (f : M ⟶ M') (g : N ⟶ N') :
    ∃ h : P ⟶ P', c.IsInduced c' f g h :=
  c.isRelativeDeligneProduct.exists_isInducedFunctor P'.isFiniteAbelian.abelian
    c.isBimoduleBalanced c'.isBimoduleBalanced P.leftAction_bilinear.1 P.rightAction_bilinear.1
    P'.leftAction_bilinear.1 P'.rightAction_bilinear.1 f g

/-- The zigzag at the left adjoint of an adjunction of the proofs holds in the official sense. -/
theorem exists_left_zigzag {GF : FinBimodCat k A A} {FG : FinBimodCat k B B}
    (c : FinBimodCat.Composite F G GF) (d : FinBimodCat.Composite G F FG)
    {η : FinBimodCat.regular A ⟶ GF} {ε : FG ⟶ FinBimodCat.regular B}
    (z : Canon.BimoduleZigzagLeftData c.toOther d.toOther (FinBimodCat.toOtherFunctor η)
      (FinBimodCat.toOtherFunctor ε)) :
    ∃ (X Y : FinBimodCat k A B) (cX : FinBimodCat.Composite GF F X)
      (cY : FinBimodCat.Composite F FG Y) (h₁ : F ⟶ X) (a : X ⟶ Y) (h₂ : Y ⟶ F),
      (FinBimodCat.Composite.leftUnit F).IsInduced cX η (𝟙 F) h₁ ∧
        FinBimodCat.Composite.IsAssociator c cX d cY a ∧
          cY.IsInduced (FinBimodCat.Composite.rightUnit F) (𝟙 F) ε h₂ ∧
            Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 F) := by
  obtain ⟨X, ⟨cX⟩⟩ := FinBimodCat.exists_composite GF F
  obtain ⟨Y, ⟨cY⟩⟩ := FinBimodCat.exists_composite F FG
  obtain ⟨h₁, hh₁⟩ := exists_isInduced (FinBimodCat.Composite.leftUnit F) cX η (𝟙 F)
  obtain ⟨h₂, hh₂⟩ := exists_isInduced cY (FinBimodCat.Composite.rightUnit F) (𝟙 F) ε
  obtain ⟨a, -, ha, -, -⟩ := FinBimodCat.Composite.exists_isAssociator c cX d cY
  exact ⟨X, Y, cX, cY, h₁, a, h₂, hh₁, ha, hh₂, nonempty_left_zigzag z cX cY hh₁ ha hh₂⟩

/-- The zigzag at the right adjoint of an adjunction of the proofs holds in the official sense. -/
theorem exists_right_zigzag {GF : FinBimodCat k A A} {FG : FinBimodCat k B B}
    (c : FinBimodCat.Composite F G GF) (d : FinBimodCat.Composite G F FG)
    {η : FinBimodCat.regular A ⟶ GF} {ε : FG ⟶ FinBimodCat.regular B}
    (z : Canon.BimoduleZigzagRightData c.toOther d.toOther (FinBimodCat.toOtherFunctor η)
      (FinBimodCat.toOtherFunctor ε)) :
    ∃ (X Y : FinBimodCat k B A) (cX : FinBimodCat.Composite G GF X)
      (cY : FinBimodCat.Composite FG G Y) (h₁ : G ⟶ X) (a : Y ⟶ X) (a' : X ⟶ Y) (h₂ : Y ⟶ G),
      (FinBimodCat.Composite.rightUnit G).IsInduced cX (𝟙 G) η h₁ ∧
        FinBimodCat.Composite.IsAssociator d cY c cX a ∧
          Nonempty (a' ≫ a ≅ 𝟙 X) ∧ Nonempty (a ≫ a' ≅ 𝟙 Y) ∧
            cY.IsInduced (FinBimodCat.Composite.leftUnit G) ε (𝟙 G) h₂ ∧
              Nonempty (h₁ ≫ a' ≫ h₂ ≅ 𝟙 G) := by
  obtain ⟨X, ⟨cX⟩⟩ := FinBimodCat.exists_composite G GF
  obtain ⟨Y, ⟨cY⟩⟩ := FinBimodCat.exists_composite FG G
  obtain ⟨h₁, hh₁⟩ := exists_isInduced (FinBimodCat.Composite.rightUnit G) cX (𝟙 G) η
  obtain ⟨h₂, hh₂⟩ := exists_isInduced cY (FinBimodCat.Composite.leftUnit G) ε (𝟙 G)
  obtain ⟨a, a', ha, i, ⟨κ⟩⟩ := FinBimodCat.Composite.exists_isAssociator d cY c cX
  exact ⟨X, Y, cX, cY, h₁, a, a', h₂, hh₁, ha, ⟨κ⟩, i, hh₂,
    nonempty_right_zigzag z cX cY hh₁ ha κ hh₂⟩

variable (F G) in
/-- **Adjunctions between bimodule categories**: those of the proofs are the official ones, with
the same composites, units and counits. -/
def adjunctionEquiv : FinBimodCat.Adjunction F G ≃
    Canon.BimoduleAdjunction F.toOther G.toOther where
  toFun a :=
    { unitTarget := a.GF.toOther
      counitSource := a.FG.toOther
      unitBalanced := a.compGF.toOther
      unitBalanced_isRelativeTensor := a.compGF.isRelativeTensor_toOther
      counitBalanced := a.compFG.toOther
      counitBalanced_isRelativeTensor := a.compFG.isRelativeTensor_toOther
      unit := functorEquiv a.unit
      counit := functorEquiv a.counit
      left_triangle := by
        obtain ⟨X, Y, cX, cY, h₁, a', h₂, hh₁, ha, hh₂, ⟨θ⟩⟩ := a.left_zigzag
        exact (exists_bimoduleZigzagLeftData hh₁ ha hh₂ θ).map fun z =>
          ⟨z.ext, z.iso, z.triangle, z.coherent⟩
      right_triangle := by
        obtain ⟨X, Y, cX, cY, h₁, b, b', h₂, hh₁, hb, ⟨-⟩, ⟨κ⟩, hh₂, ⟨θ⟩⟩ := a.right_zigzag
        exact (exists_bimoduleZigzagRightData hh₁ hb (IsInducedFunctor.of_iso
          ((Bicategory.leftUnitor h₂).symm ≪≫ Bicategory.whiskerRightIso κ.symm h₂ ≪≫
            Bicategory.associator b b' h₂) hh₂) θ).map fun z =>
          ⟨z.ext, z.iso, z.triangle, z.coherent⟩ }
  invFun b :=
    { GF := FinBimodCat.ofOther b.unitTarget
      compGF := FinBimodCat.Composite.ofOther (P := FinBimodCat.ofOther b.unitTarget)
        b.unitBalanced b.unitBalanced_isRelativeTensor
      FG := FinBimodCat.ofOther b.counitSource
      compFG := FinBimodCat.Composite.ofOther (P := FinBimodCat.ofOther b.counitSource)
        b.counitBalanced b.counitBalanced_isRelativeTensor
      unit := FinBimodCat.ofOtherFunctor (N := FinBimodCat.ofOther b.unitTarget) b.unit
      counit := FinBimodCat.ofOtherFunctor (M := FinBimodCat.ofOther b.counitSource) b.counit
      left_zigzag := by
        obtain ⟨z⟩ := b.left_triangle
        exact exists_left_zigzag _ _ ⟨z.ext, z.iso, z.triangle, z.coherent⟩
      right_zigzag := by
        obtain ⟨z⟩ := b.right_triangle
        exact exists_right_zigzag _ _ ⟨z.ext, z.iso, z.triangle, z.coherent⟩ }
  left_inv a := rfl
  right_inv b := rfl

end Published3.Links.FiniteAdjunctions
