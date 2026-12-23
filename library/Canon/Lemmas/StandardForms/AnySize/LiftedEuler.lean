import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.Bordism.Higher.EulerCharTheory
import Canon.Lemmas.Bordism.Torus.ClosedCell
import Canon.Lemmas.HigherCat.CocycleGamma

/-!
# The Euler field theories on lifted bordisms

For an element `μ` of a commutative group `A` the Euler field theory sends a closed manifold `W` to
the power `μ^χ(W)` of its Euler characteristic, written additively.  Its target is the symmetric
monoidal 2-category of the 2-cocycles with values in `A`, in which all morphisms are invertible and
the 2-morphisms between identities are the elements of `A`.

## Main definitions

* `StandardForms.AnySize.eulerTheory F E n μ`: this theory.

## Main results

* `StandardForms.AnySize.integral_eulerTheory`: its value at a closed manifold.
-/

universe w

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherBord CobordismLurie

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} {A : Type w} [AddCommGroup A]

variable (F E n) in
/-- The Euler field theory of an element `μ` of a commutative group. -/
def eulerTheory (μ : A) :
    (symmMonoidalFun (liftGamma.{w} (PBordStrGamma F E n (1 + 1))) (cocycleGamma (1 + 1) A)).Obj :=
  symmMonoidalFun.ofNatTrans (Functor.whiskerRight
    (PBordStrGamma.forget F E n (1 + 1) ≫ PBordGamma.eulerTrans n (1 + 1)) _ ≫
      barToCocycle (zmultiplesHom A μ))

/-- **The value at a closed manifold** with a structure, as a 2-morphism from the empty manifold to
itself, is the multiple of `μ` by the Euler characteristic. -/
theorem integral_eulerTheory (μ : A) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (N : StructuredSubset F E n V) (hN : IsCompact N.carrier) :
    cocycleGamma.integral
      ((symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordStrGamma F E n (1 + 1)))
        (cocycleGamma (1 + 1) A) (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋1⦌)))
          (ULift.up (N.closedCell hN))).app (op ⦋0⦌) (eulerTheory F E n μ)) =
      AlgebraicTopology.eulerCharacteristic ↥N.carrier • μ := by
  let K : Fin (1 + 1) → SimplexCategory := (cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋1⦌)
  have e : (symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordStrGamma F E n (1 + 1)))
      (cocycleGamma (1 + 1) A) (op K) (ULift.up (N.closedCell hN))).app (op ⦋0⦌)
        (eulerTheory F E n μ) = (((barToCocycle (zmultiplesHom A μ)).app (1 : ℕ)).app (op K)).app
          (op ⦋0⦌) (ULift.up fun β => PBordGamma.eulerBox (K := K)
            (StableStrTuple.forget (N.closedCell hN)) β) :=
    coherentNat.evalAt_ofNatTrans _ _ _
  rw [e, integral_barToCocycle]
  refine congrArg (· • μ) ((PBordGamma.eulerBox_eq_eulerCharacteristic (K := K)
    (StableStrTuple.forget (N.closedCell hN)) 0 ?_).trans ?_)
  · rintro _ ⟨_, ⟨v, s, u, -, rfl⟩, rfl⟩
    exact Fin.forall_fin_two.2
      ⟨show (-1 : ℝ) ≤ 0 by norm_num, show (-1 : ℝ) ≤ 0 by norm_num⟩
  · exact (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (N.nonempty_homeomorph_closedCell hN).some).symm

end StandardForms.AnySize
