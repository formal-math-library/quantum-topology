import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.DerivedPointModel
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ModelsAssembly

/-!
# The local systems of rank one as a product

At a rational point of the curve the local systems of rank one are the product of the universal
extension of the dual Jacobian, the self-intersection of a point of the affine line and the
classifying stack of `𝔾ₘ`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, p. 13.

## Main results

* `FurtherTheory.exists_localSystems_multiplicative_split`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat Simplicial Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsSpectral.RK1
open AlgebraicSet (functionFieldAlgebra)
open CurveField (genus)

namespace FurtherTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The local systems of rank one are a product** of the stack of a smooth scheme, a derived
point with the algebra `k ⊕ k[1]` and the classifying stack. -/
theorem exists_localSystems_multiplicative_split {Z : Prestack k}
    {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) :
    ∃ (S : Over (Spec (CommRingCat.of k))) (W O : Prestack k)
      (θ : (schemeOrdinaryPoints k).obj S ⟶ W.obj)
      (Ψ : Prestack.prod (Prestack.prod W O) Z ⟶ localSystems X Z),
      (IsSeparated S.hom ∧ CompactSpace S.left ∧ Smooth S.hom) ∧
      (SSet.IsUniversalMapTo IsDerivedStack θ ∧
        InfinityCat.IsEquivalence (schemeOnClassicalPoints θ)) ∧
      (Prestack.IsPerfectArtinStack O ∧
        ∃ c : (algebraFibre O.obj (squareZeroShift k k k 1)) _⦋0⦌,
          IsStronglyInitial ((pullback.fst _ _ : _ ⟶ O.obj.left).app _ c)) ∧
      InfinityCat.IsEquivalence (Prestack.Hom.points Ψ) := by
  obtain ⟨p⟩ := nonempty_rationalPoint X
  obtain ⟨e, hv, h⟩ := exists_localSystems_model hζ p
  obtain ⟨C, A, r, iA, iAc, iAs, D, iD, iDa, Pd, Fr, V, iV, P₁, ε, φ₀, E, e₀, Φ, S, P₀, m₀, c, σ,
    ⟨-, -, -, -, -, -, haff, -⟩, -, -, -, hsm, -, hσ, hterm⟩ := exists_universalExtension_curve X p
  let _ := jacobianGrpObj C p r
  obtain ⟨hsep, hcs⟩ := isSeparated_and_compactSpace_of_isAffineHom_point V
  let W := (Over.map D.hom).obj V
  obtain ⟨F, θ, hθ, -, hcl⟩ := exists_schemeStacks_points k
  obtain ⟨-, -, -, -, a, -, -, -, -, -, haw, hd⟩ := exists_moduliModel hσ hterm hζ e hv (hθ W)
  obtain ⟨V', hV, x, o, hx, hxB, hO, hlO, hOd⟩ := exists_deformationModel k
  have := CurveBridge.isIntegral X.hom
  obtain ⟨b, hbk, hne, -⟩ := exists_derivedPointModels Z ζ hζ p e hv hV hx hxB o
  obtain ⟨c₀, hc₀⟩ := exists_generator_pointSelfIntersection hV hx hxB o
  obtain ⟨s₀, L₁, l₀, hL₁, hl₀⟩ := exists_rankOne_shift X Z ζ hζ
  have : Smooth W.hom := by
    let := functionFieldAlgebra X.hom
    have : SmoothOfRelativeDimension (2 * genus k X.left.functionField) W.hom := hsm
    exact SmoothOfRelativeDimension.smooth (n := 2 * genus k X.left.functionField) _
  obtain ⟨Ψ, hΨ, -⟩ := h (isPostnikovLocal_of_isQuasiCompactScheme (isEquivalence_toAnimated k)
      (Prestack.isQuasiCompactScheme_of_schemeOnClassicalPoints (hθ W) (hcl W))) hlO a b haw hd hOd
    (fun T _ _ N _ _ _ _ _ _ n => injectiveOnShift_schemeStack_of_group (hθ W) n T N)
    fun T _ _ N _ _ _ _ _ _ n => positiveComponents_of_linearComponents hζ p e hv
      (F.obj W).property (Prestack.pointSelfIntersection hV o).property a b haw hd hOd hc₀ hbk
      (hne c₀ hc₀) s₀ hL₁ hl₀ T N n
  exact ⟨W, F.obj W, Prestack.pointSelfIntersection hV o, _, Ψ, ⟨hsep, hcs, this⟩,
    ⟨hθ W, hcl W⟩, ⟨hO, c₀, hc₀⟩, hΨ.isEquivalence⟩

end FurtherTheory
