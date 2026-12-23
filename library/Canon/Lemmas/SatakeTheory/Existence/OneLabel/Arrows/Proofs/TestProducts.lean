import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.FaceLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopRoofs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PulledSheaves

/-!
# Products on test chains

Products of sheaves on chains of three bundles pull back to test chains.  Such a product may be
universal there for sheaves on the outer bundles.

## Main definitions and results

* `SatakeTheory.testProduct`: the pullback of a product.
* `SatakeTheory.HasUniversalTest`: one product is universal on test chains and gives all others.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.OneLabel

namespace SatakeTheory

/-- Two of some places. -/
def twoOf {n : ℕ} {i j : Fin n} (h : i < j) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i, j] (Fin.strictMono_iff_lt_succ.2 fun a => by
    obtain rfl := Subsingleton.elim a 0
    exact h)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H)

/-- The loops of faces, on de Rham prestacks. -/
theorem deRhamMap_testLoops {n m : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) :
    deRhamMap (testLoops hH 𝒜 F n) ≫ (deRhamMap (LoopChain.restrict c) :
        (loopPrestack k H (Fin (n + 2))).deRham ⟶ (loopPrestack k H (Fin (m + 2))).deRham) =
      deRhamMap (testFace hH 𝒜 F c) ≫ deRhamMap (testLoops hH 𝒜 F m) :=
  deRhamMap_square (testFace_testLoops hH c).symm

/-- Two of the loops of test chains. -/
theorem testLoops_bundlePair {n : ℕ} {i j : Fin (n + 2)} (h : i < j) :
    deRhamMap (testLoops hH 𝒜 F n) ≫ deRhamMap (bundlePair k H i j) =
      deRhamMap (testFace hH 𝒜 F (m := 0) (twoOf h)) ≫ deRhamMap (testLoops hH 𝒜 F 0) :=
  deRhamMap_testLoops hH 𝒜 F (m := 0) (twoOf h)

/-- The pullback of a product to test chains, as an arrow to a pullback along the outer face. -/
def testProduct {A B C : sheafColours (loopPrestack k H (Fin 2)).deRham} {i j l : Fin 3} (h : i < j)
    (h' : j < l) (x : (colourPullback (deRhamMap (bundlePair k H i j))).obj A ⊗
        (colourPullback (deRhamMap (bundlePair k H j l))).obj B ⟶
      (colourPullback (deRhamMap (bundlePair k H i l))).obj C) :
    (colourPullback (deRhamMap (testFace hH 𝒜 F (n := 1) (m := 0) (twoOf h)) ≫
          deRhamMap (testLoops hH 𝒜 F 0))).obj A ⊗
        (colourPullback (deRhamMap (testFace hH 𝒜 F (n := 1) (m := 0) (twoOf h')) ≫
          deRhamMap (testLoops hH 𝒜 F 0))).obj B ⟶
      (colourPullback (deRhamMap (testFace hH 𝒜 F (n := 1) (m := 0) (twoOf (h.trans h'))))).obj
        ((colourPullback (deRhamMap (testLoops hH 𝒜 F 0))).obj C) :=
  (PullbackComp.sheaves k).pullMul (testLoops_bundlePair hH 𝒜 F h) (testLoops_bundlePair hH 𝒜 F h')
    (testLoops_bundlePair hH 𝒜 F (h.trans h')) x ≫ ((PullbackComp.sheaves k).iso rfl C).inv

/-- One product of the values of two objects on chains of three bundles gives all others and is
universal on test chains. -/
def HasUniversalTest {C : Type v} [Category.{w} C] [MonoidalCategory C]
    (A : C ⥤ sheafColours (loopPrestack k H (Fin 2)).deRham) (V W : C) : Prop :=
  ∃ x : (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj (A.obj V) ⊗
      (colourPullback (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj (A.obj W) ⟶
        (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (A.obj (V ⊗ W)),
    (∀ y, ∃ f : V ⊗ W ⟶ V ⊗ W, x ≫ (colourPullback _).map (A.map f) = y) ∧
      (colourPullback (deRhamMap (testFace hH 𝒜 F (n := 1) (m := 0)
        (twoOf (by decide : (0 : Fin 3) < 2))))).IsUniversalArrowTo
          (testProduct hH 𝒜 F (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2) x)

end SatakeTheory

end
