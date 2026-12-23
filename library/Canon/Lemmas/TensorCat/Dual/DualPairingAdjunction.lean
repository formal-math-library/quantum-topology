/-
A dual pairing of finite bimodule categories gives an adjunction of 1-morphisms.
-/
import Canon.Lemmas.TensorCat.Dual.DualPairingLeftZigzag
import Canon.Lemmas.TensorCat.Dual.DualPairingRightZigzag
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain

/-!
# The adjunction of a dual pairing

Let `D` be a dual pairing between finite bimodule categories `M`, from `A` to `B`, and `N`,
from `B` to `A` (`TensorCat.FinBimodCat.DualPairing`), over finite tensor categories with `B`
semisimple. Then `N` is a left adjoint of `M` among the 1-morphisms of the 3-category of
finite tensor categories (`TensorCat.FinBimodCat.Adjunction`), with any given composites
`GF = N ⊠ M` and `FG = M ⊠ N`:

* the counit `ε : FG ⟶ A` is the 2-morphism induced by the pairing `hom`, through the
  universal property of the composite `FG`;
* the pairing `cohom` induces a 2-morphism `π : GF ⟶ B` in the same way, and the unit
  `η : B ⟶ GF` is a right adjoint of `π`, which exists because `B` is semisimple;
* the two zigzag identities are `TensorCat.FinBimodCat.DualPairing.exists_left_zigzag` and
  `TensorCat.FinBimodCat.DualPairing.exists_right_zigzag`.

## Main results

* `TensorCat.FinBimodCat.DualPairing.exists_adjunction_unit`: the statement above,
  together with the 2-morphism `π : GF ⟶ B` of which the unit is a right adjoint.
* `TensorCat.FinBimodCat.DualPairing.exists_adjunction`: the adjunction alone.
-/

namespace TensorCat

open CategoryTheory

universe u

namespace FinBimodCat

variable {k : Type u} [Field k] {A B : FinTensorCat.{u, u, u + 1} k}
  {M : FinBimodCat k A B} {N : FinBimodCat k B A}

/-- A dual pairing gives an adjunction whose unit has a left adjoint. Let `D` be a dual
pairing between finite bimodule categories `M`, from `A` to `B`, and `N`, from `B` to `A`,
where `B` is semisimple, and let `GF` be a composite of `N` and `M` and `FG` a composite of
`M` and `N`. Then there is an adjunction `N ⊣ M` of 1-morphisms of the 3-category of finite
tensor categories whose two composites are `GF` and `FG`: its counit is induced by the pairing
`hom` of `D`, and its unit is a right adjoint of a 2-morphism `π : GF ⟶ B`, the one induced
by the pairing `cohom`. -/
theorem DualPairing.exists_adjunction_unit (D : DualPairing M N)
    [IsSemisimple B.carrier] {GF : FinBimodCat k B B} (cGF : Composite N M GF)
    {FG : FinBimodCat k A A} (cFG : Composite M N FG) :
    ∃ (adj : Adjunction N M) (π : adj.GF ⟶ regular B),
      adj.GF = GF ∧ adj.FG = FG ∧ Nonempty (Bicategory.Adjunction π adj.unit) := by
  obtain ⟨ε, eε, hε, hεl, hεr⟩ :=
    cFG.isRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison (R := D.hom)
      (regular A).isFiniteAbelian.abelian cFG.isBimoduleBalanced D.hom_isBimoduleBalanced
      (fun a => FG.leftAction_bilinear.1 a) (fun c => FG.rightAction_bilinear.1 c)
      (fun a => (regular A).leftAction_bilinear.1 a)
      (fun c => (regular A).rightAction_bilinear.1 c)
  obtain ⟨π, eπ, hπ, hπl, hπr⟩ :=
    cGF.isRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison (R := D.cohom)
      (regular B).isFiniteAbelian.abelian cGF.isBimoduleBalanced D.cohom_isBimoduleBalanced
      (fun a => GF.leftAction_bilinear.1 a) (fun c => GF.rightAction_bilinear.1 c)
      (fun a => (regular B).leftAction_bilinear.1 a)
      (fun c => (regular B).rightAction_bilinear.1 c)
  have : IsSemisimple (regular B).carrier := ‹IsSemisimple B.carrier›
  obtain ⟨η, ⟨adj⟩⟩ := exists_rightAdjoint_of_isSemisimple (π : GF ⟶ regular B)
  exact ⟨{ GF := GF
           compGF := cGF
           FG := FG
           compFG := cFG
           unit := η
           counit := ε
           left_zigzag := D.exists_left_zigzag cGF cFG hε hεl hεr hπ hπl hπr adj
           right_zigzag := D.exists_right_zigzag cGF cFG hε hεl hεr hπ hπl hπr adj },
    π, rfl, rfl, ⟨adj⟩⟩

/-- A dual pairing gives an adjunction. Let `D` be a dual pairing between finite bimodule
categories `M`, from `A` to `B`, and `N`, from `B` to `A`, where `B` is semisimple, and let
`GF` be a composite of `N` and `M` and `FG` a composite of `M` and `N`. Then there is an
adjunction `N ⊣ M` of 1-morphisms of the 3-category of finite tensor categories whose two
composites are `GF` and `FG`: its counit is induced by the pairing `hom` of `D`, and its unit
is a right adjoint of the 2-morphism `GF ⟶ B` induced by the pairing `cohom`. -/
theorem DualPairing.exists_adjunction (D : DualPairing M N) [IsSemisimple B.carrier]
    {GF : FinBimodCat k B B} (cGF : Composite N M GF) {FG : FinBimodCat k A A}
    (cFG : Composite M N FG) : ∃ adj : Adjunction N M, adj.GF = GF ∧ adj.FG = FG :=
  let ⟨adj, _, h₁, h₂, _⟩ := D.exists_adjunction_unit cGF cFG
  ⟨adj, h₁, h₂⟩

end FinBimodCat

end TensorCat
