import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainSheafClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairDiscs

/-!
# The kernels of convolutions of Hecke colours

Two Hecke colours with several labels act in turn, and some of their labels are equal.  The kernel
of the colour that acts like this is the homology of the product of the kernels of the two colours,
along the first and the last bundle of the chains of two steps.

## Main results

* `SatakeTheory.MainEquivalence.isPushedClass_chainSheaves`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands SSet Simplicial
  LanglandsStatement LanglandsTheory LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open SatakeTheory.LocalHecke (twistedIndex)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

/-- An object carried to another one has a strongly cocartesian arrow to it. -/
theorem exists_isStronglyCocartesian_of_carries {D : Type w} [Category.{0} D] {A : SSet.{w}}
    [Quasicategory A] {p : A ⟶ nerve D} {x y : D} {f : x ⟶ y}
    {a : (fibre p (nerveEquiv.symm x) : SSet) _⦋0⦌} {b : (fibre p (nerveEquiv.symm y) : SSet) _⦋0⦌}
    (h : Carries (K := Δ[0]) p f (SSet.const a) (SSet.const b)) :
    ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj A) a.1 ⟶ HomotopyCategory.mk b.1,
      (indexFunctor p).IsStronglyCocartesian f φ := by
  have h' := Carries.exists_isStronglyCocartesian h (stdSimplex.obj₀Equiv.symm 0)
  rwa [InfinityCat.const_app_zero, InfinityCat.const_app_zero] at h'

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {n r t s : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q)
  (e : Fin (t + 1) → Fin s)
  {d : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (pairObject n r).points) :
    SSet.{u + 1}) _⦋0⦌}
  {c : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌}
  {c' : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject r).points) : SSet.{u + 1}) _⦋0⦌}
  {c'' : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject t).points) : SSet.{u + 1}) _⦋0⦌}
  (hc : Carries (K := Δ[0]) (automorphicFamily.proj k H X) (keepFirst n r)
    (SSet.const d) (SSet.const ((toFullFibre _ _).app _ c)))
  (hc' : Carries (K := Δ[0]) (automorphicFamily.proj k H X) (Hom.points (actFirstMap n r))
    (SSet.const d) (SSet.const ((toFullFibre _ _).app _ c')))
  (hc'' : Carries (K := Δ[0]) (automorphicFamily.proj k H X) (pairJoin q hq)
    (SSet.const d) (SSet.const ((toFullFibre _ _).app _ c'')))

include hH hc hc' hc'' in
/-- **The kernel of a convolution** is the homology, along the chains of two steps with given ends,
of the tensor product of the kernels of its two colours. -/
theorem isPushedClass_chainSheaves : IsPushedClass (deRhamMap (joinOfPair L q hq e))
    (pullbackClass (deRhamMap (firstOfPair L q hq e))
        (sheafClass ((chainSheaves hG (e ∘ q ∘ leftLabel n r)).app _ c)) *
      pullbackClass (deRhamMap (laterOfPair L q hq e))
        (sheafClass ((chainSheaves hG (e ∘ q ∘ rightLabel n r)).app _ c')))
    (sheafClass ((chainSheaves hG e).app _ c'')) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := hA.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  obtain ⟨θ, hθ⟩ := exists_isStronglyCocartesian_of_carries hc
  obtain ⟨θ', hθ'⟩ := exists_isStronglyCocartesian_of_carries hc'
  obtain ⟨θ'', hθ''⟩ := exists_isStronglyCocartesian_of_carries hc''
  obtain ⟨ψ, hψ⟩ := exists_isJointDisc hG hL (pairJoin q hq) e
  have hx := IsHomLift.domain_eq (twistedIndex k H X) (keepFirst n r) θ
  have hy := IsHomLift.codomain_eq (twistedIndex k H X) (keepFirst n r) θ
  have hy' := IsHomLift.codomain_eq (twistedIndex k H X) (Hom.points (actFirstMap n r)) θ'
  have hy'' := IsHomLift.codomain_eq (twistedIndex k H X) (pairJoin q hq) θ''
  have h (a : Fin 2) : InfinityCat.positionMap FactorisationOperad.toFinPtd (pairJoin.{u} q hq) a =
    some (0 : Fin 1) := rfl
  have h₁ := isPushedClass_joint (Y := (pairObject.{u + 1} n r).points) hH hG hL h hψ hθ'' hx hy''
    (a := (0 : Fin 2)) (a' := (1 : Fin 2)) (zero_ne_one (α := Fin 2))
  refine (congrArg₂ (IsPushedClass _) ?_ (sheafClass_chainSheaves hG hL e c'' hy'').symm).mp h₁
  refine (Fin.prod_univ_two _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (pullbackClass_firstOfPair hG hL h hψ hx hH hθ hy).symm.trans
      (congrArg _ (sheafClass_chainSheaves hG hL _ c hy).symm)
  · exact (pullbackClass_laterOfPair hG hL h hψ hx hH hθ' hy').symm.trans
      (congrArg _ (sheafClass_chainSheaves hG hL _ c' hy').symm)

end SatakeTheory.MainEquivalence

end
