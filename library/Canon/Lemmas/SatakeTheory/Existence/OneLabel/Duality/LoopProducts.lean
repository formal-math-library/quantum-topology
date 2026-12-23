import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.FamilyProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LoopModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LoopPairing
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LowLoopClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.SmoothDuality

/-!
# Maps out of convolution products as classes on graphs of loops

Over a self-dual realisation the convolution products of the Satake category are seen by classes on
the graphs of loops.  If chosen simple objects have transposed maps, then each map from a product of
two of them to a third is a class from the external product of their lifts to the inverse image of
the lift of the third along the composition of graphs, in least degree, linear in the map and
compatible with associativity up to constants that depend on the levels alone.

## Main results

* `SatakeTheory.IsSelfDual.nonempty_loopDualClasses`
-/

noncomputable section

universe w v u

open CategoryTheory Limits Abelian AlgebraicGeometry ClassicalLanglands LanglandsSatake
  LanglandsSatake.PairingWindows LanglandsStatement MonoidalCategory

namespace SatakeTheory

/-- Vanishing of classes does not depend on the spelling of the abelian category. -/
theorem subsingleton_ext_of_abelian_eq {C : Type u} [Category.{v} C] {i j : Abelian C} (h : i = j)
    {hi : @HasExt.{w} C _ i} {hj : @HasExt.{w} C _ j} {A B : C} {n : ℕ}
    (H : Subsingleton (@Abelian.Ext C _ i hi A B n)) :
    Subsingleton (@Abelian.Ext C _ j hj A B n) := by
  subst h
  exact H

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

variable {k H X : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

instance (a b : ℕ) : (loopLift ρ a b).Additive :=
  inferInstanceAs (graphLift ρ a b ⋙ (smoothPullbackSystem k).pull (loopι ρ a b)).Additive

instance (a b : ℕ) : (loopLift ρ a b).Linear k := by
  have := smooth_graphLattice ρ a b
  have := linear_graphLift ρ a b
  exact ⟨fun f r => (congrArg ((smoothPullbackSystem k).pull (loopι ρ a b)).map
    ((graphLift ρ a b).map_smul r f)).trans
      ((linear_smoothPullbackSystem_pull (loopι ρ a b)).map_smul _ r)⟩

attribute [local instance] isIso_compMap_app isIso_idMap_app isIso_theta isIso_assocM

variable [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
  {psi : PsiFamily (systemMult ρ) (windowObj ρ P)} {I : Type*} {s : I → ρ.SatakeCategory P}
  [∀ i, Simple (s i)] [∀ A B : ρ.SatakeCategory P, Module.Finite k (A.obj ⟶ B.obj)]

/-- **Classes of the maps out of convolution products** on the graphs of loops. -/
theorem IsSelfDual.nonempty_loopDualClasses (hρ : IsSelfDual ρ) (hG : HopfAlgebra.IsReductive k H)
    (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P) (he : IsEvenFamily psi)
    (hn : IsNaturalFamily (windowHom ρ P) psi)
    (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)
    (hψ : IsUniversalPairing ρ P ψ) (hpsi : ∀ A B : ρ.SatakeCategory P,
      ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → HEq (psi A B a b c) (ψ A B a b c))
    (hH : HasTransposedHoms k s) :
    Nonempty (DualProductClasses k (smoothAssociatorSystem k) (loopMult_assoc hρ) (loopDegree ρ) s
      fun i a b => (loopLift ρ a b).obj (StableSystem.obj (s i).obj b)) := by
  obtain ⟨F⟩ := nonempty_loopProductClasses hρ he @hn @ha hψ hpsi
  obtain ⟨D, hD, hc⟩ := exists_smoothProductDuality k
  refine ProductDuality.nonempty_dualProductClasses (smoothAssociatorSystem k) D F
    (fun {a b} hab => hD _ ⟨hρ.irreducibleSpace_loopSpace hab,
      (smoothSeparated_loopSpace ρ a b).2.1, (smoothSeparated_loopSpace ρ a b).2.2⟩)
    (fun i => ?_) (fun i j l => ?_) hH
  · obtain ⟨n, hn⟩ := hρ.exists_isCellModule_loopLift hG (s i)
    exact ⟨n, fun a b hab => hc _ (hn a b hab)⟩
  · exact ⟨max (satakeLevel ρ P (s i)) (max (satakeLevel ρ P (s j)) (satakeLevel ρ P (s l))),
      fun a b c hab hbc q hq => subsingleton_ext_of_abelian_eq rfl
        (hρ.subsingleton_ext_loopPair hG hdec (by omega : a ≤ b) (by omega : b ≤ c)
          (windowModules_member (A := s i) (by omega) (by omega))
          (windowModules_member (A := s j) (by omega) (by omega))
          (isHolonomicDModule_graphLift ρ
            (windowModules_member (A := s l) (by omega : a ≤ c) (by omega)).1.1) hq)⟩

end SatakeTheory

end
