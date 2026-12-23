import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RepeatedPoints
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DirectImageCoefficients

/-!
# Sections at constant tuples of many points

Multiply the functions of degree `n` on a cone of highest weight vectors of the dual group, over its
local systems with tuples of `n` points, with the value of the Langlands functor at a half-twisted
crystal. The direct images on the tuples of points have a universal invariant arrow to the inverse
images of a crystal on the stack of line bundles. Let the half-twisted crystal be zero near those
bundles of a degree linear in `n` that do not come from a Levi subgroup. For large `n` the arrow is
bijective on the sections at a tuple that repeats a point.

## Main result

* `SatakeTheory.MainEquivalence.exists_forall_bijective_constantTuple`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet InfinityCat
open DerivedGeometry LanglandsTheory
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
open ClassicalLanglands HopfAlgebra SatakeTheory.DerivedFoundations SatakeTheory.Parabolic
open SatakeTheory.CoarseFunctor PositiveGradedBialgebra _root_.MainEquivalence
open LanglandsTheory.BunPicard (inducedFunctor)
open SatakeTheory.Tori (entryPoint)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- Classes of lines at the points of a scheme. -/
theorem inverseClass_sheafClass_eq_one {k : Type u} [Field k] [CharZero k]
    {Y S : Over (Spec (CommRingCat.of k))} {M : (QCoh (schemeDeRham Y) : SSet.{u + 1}) _⦋0⦌}
    (hM : IsLineBundle (schemeDeRham Y) M) (y : S ⟶ Y) (p : point k ≅ schemeDeRham S) :
    inverseClass y (sheafClass M) = 1 := by
  have h : pullbackClass p.hom (inverseClass y (sheafClass M)) = 1 :=
    (pullbackClass_pullbackClass _ _ _).trans (RK1.pullbackClass_point_eq_one hM _)
  rw [← pullbackClass_id (inverseClass y (sheafClass M)), ← p.inv_hom_id,
    ← pullbackClass_pullbackClass, h, map_one]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H Λ Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG BL : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hL : IsDetLine L) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {l : Module.Dual ℤ Λ →+ ℤ} {μ : Module.Dual ℤ Λ} {d : Hd}
  {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hl : Pd.toBorelTorus.IsDominant l)
  (hd : IsCellFunction Pd.torus l d g) (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1)
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (hηL : IsClassifyingStack k _ ηL)
  {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t)
  {Z : Prestack k} {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
      g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ prod BG BL}
  (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hd hdμ hηL ht hf

/-- **Sections at constant tuples of many points**: the universal invariant arrow from the direct
images of the functions, times the value at a half-twisted crystal, is bijective on the sections at
a point that is repeated, if the crystal is zero near those bundles of the degree of the tuple that
do not come from the Levi subgroup. -/
theorem exists_forall_bijective_constantTuple {c₀ : (SheafClasses BL)ˣ}
    (hc₀ : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c₀ : SheafClasses BL)) {b : qcohHo.obj (op (ranSpread X (prod BG BL)))}
    {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X Z)}
    (D : FunctionDegrees c₀ β) (π : point k ⟶ BL) (a : ℤ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {U : ObjectProperty (bunStack X (hopfGroup k H)).obj},
      (bunStack X (hopfGroup k H)).IsOpenPart U →
      (∀ {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.toBorelTorus.borel},
        (∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) →
        ∀ {V : BunPoint X P.toBorelTorus.torusGroup}, (∀ χ, HasFibreDegree
          (V.torsor.associatedBundle (FDComod.character k χ)) ((t • ∑ᶠ β ∈
            P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) - n • μ.toAddMonoidHom) χ)) →
        ∀ E : BundlesOfType X (groupMap r) V, Function.Bijective (algebraMap k E.right.algebra) →
          ¬ U ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E.right) →
            ∃ W : BunPoint X (leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom).borelGroup,
              Nonempty (E.right ≅ (inducedFunctor X (groupMap
                (leviBorelInclusion P.toBorelTorus hG μ.toAddMonoidHom))).obj W)) →
      ∀ T, (halfTwistedTStructure hG L).le a T → vanishingHalfTwisted L U T →
        ∀ {N : ∀ i, TupleSheaf X (ULift.{u} (Fin i))}
          {γ : ∀ i, (colourPullback (prod.snd (localSystems X BG) _)).obj (N i).obj ⟶
            (D.timesAtPoint π ((toSheafColours _).obj (hoObj (c.app _ T.as.as))) i).obj}
          (_ : ∀ i, IsDirectImage _ (γ i))
          (_ : ∀ i (σ : Equiv.Perm (ULift.{u} (Fin i))),
            (colourPullback (prod.snd (localSystems X BG) _)).map ((N i).move σ).hom ≫
              pullImage (Prestack.prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) (γ i) =
                γ i ≫ ((D.timesAtPoint π _ i).move σ).hom)
          {Q : sheafColours (bunStack X (lineUnits k)).deRham}
          {τ : ∀ i, (N i).obj ⟶ (colourPullback (divisorOfTuple X _)).obj Q}
          (_ : IsUniversalInvariant (fun i => (N i).onArrows fun σ =>
            colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) τ)
          (_ : point k ≅ schemeDeRham ((algSpec (.of k)).obj (op (.of k k))))
          {x : (algSpec (.of k)).obj (op (.of k k)) ⟶ X}
          (_ : ∀ σ, ∃ h, (colourPullback (_root_.MainEquivalence.tupleMap fun _ => x)).map
            ((N n).move σ).hom = eqToHom h),
          Function.Bijective fun g : 𝟙_ _ ⟶ (colourPullback
              (_root_.MainEquivalence.tupleMap fun _ => x)).obj (N n).obj =>
            g ≫ (colourPullback (_root_.MainEquivalence.tupleMap fun _ => x)).map (τ n) := by
  obtain ⟨M, r, c₁, c₂, rt, i, F₀, ψ₀, q₀, hM, hr, hc₂, hc₁, hcμ, hF₀, hψ₀, h⟩ :=
    exists_isZerosCoefficient_directImage hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hd hdμ hηL
      hf hc₀ D π
  have hμ : P.toBorelTorus.IsDominant μ.toAddMonoidHom := by
    obtain ⟨V, _, -, -, -, hV⟩ := hd.exists_simple_isHighestWeight hGd Pd.toBorelTorus hl hdμ 1
    exact isDominant_of_isHighestWeight hG hGd hdual (one_nsmul μ ▸ hV)
  obtain ⟨N₀, hN₀⟩ := exists_forall_bijective_comp i hG hr hc₂ hc₁ hμ hcμ hF₀ ht hψ₀
  obtain ⟨ν, c₃, hν, hc₃, hcν, h⟩ := h N₀
  obtain ⟨E₁, hE₁, hE₂⟩ := exists_divisorCharacter hηL hM
  obtain ⟨e, he⟩ := RK1.isUnit_sheafClass hE₁
  refine ⟨(2 * curveGenus X + 1) + (a + N₀ + curveGenus X + 2 - q₀).toNat,
    fun n hn U hU hEU T hT hUT N γ hγ hγ' Q τ hτ p x hx => ?_⟩
  have := isEquivalence_toSheafColours (bunStack X (lineUnits k)).deRham
  have hcard (m : ℕ) : Fintype.card (ULift.{u} (Fin m)) = m := by simp
  refine hN₀ hν hc₃ hcν hT hτ ((toSheafColours _).objObjPreimageIso Q) (j := n)
    (fun j' hj => by simpa using hj)
    (by rw [hcard]; omega) (h T n (by omega) _ (hγ _) (hγ' _)) (E := e)
    (by rw [he]; exact hE₂ _) hU hUT (by rw [hcard]; exact hEU hr) ?_
      (inverseClass_sheafClass_eq_one hM x p) hx
  have h₁ : a + N₀ + curveGenus X + 2 - q₀ ≤ n := by omega
  have h₂ : μ.toAddMonoidHom P.toBorelTorus.twoRho = μ P.toBorelTorus.twoRho := rfl
  rw [hcard, h₂]
  linarith

end SatakeTheory.MainEquivalence
