import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LoopCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.UniversalFamilies

/-!
# Kernels have no coefficients off the part

A kernel over the pairs with roots off the divisor, whose values are the products of the values of
convolutions with labels, has no coefficients at the exponential of the character of a push, over a
domain with no points in the part of the second push.

## Main results

* `SatakeTheory.MainEquivalence.exists_isZero_kernelCoefficient`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open Limits DerivedGeometry LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open LanglandsStatement LanglandsSatake MainEquivalence CartesianMonoidalCategory
open LanglandsTheory.BunPicard DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **Vanishing of coefficients of kernels.** Let the second push differ from the first one by a
dominant cocharacter, and let the convolutions with the labels `V n` have no values off the orbits
of its multiples. Then the kernel of these labels has no coefficients at the exponential of the
character of the first push, over a domain with no points in the part of the second push. -/
theorem exists_isZero_kernelCoefficient
    {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) [Algebra.Smooth k H]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Finite ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base} {P : Pinning k H Λ}
    (R : RootDecomposition P.toBorelTorus.torus D.P) (hD : D.torus = P.torus)
    (hb : P.HasBasedRootDatum D.P b) (hroot : D.root = R.rootCurve)
    (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hpos : P.toBorelTorus.positiveRoots = D.P.root '' {i | b.IsPos i})
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {θ : X.left.Modules}
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsRootCharacter P F χ) {c₁ c₂ : Contraction P.toBorelTorus.borelGroup}
    {c₁' c₂' : Contraction P.toBorelTorus.torusGroup} (hc₁' : c₁'.act = snd _ _)
    (hc₂' : c₂'.act = snd _ _) (hc₁ : c₁.IsCompatible c₁' (groupMap r))
    (hc₂ : c₂.IsCompatible c₂' (groupMap r)) {ν₁ ν₂ : Λ →+ ℤ}
    (hcν₁ : c₁.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₁).comp
      P.toBorelTorus.torusRestriction))
    (hcν₂ : c₂.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₂).comp
      P.toBorelTorus.torusRestriction))
    {V₀ V₁ V₂ : BunPoint X P.toBorelTorus.torusGroup} (v : constantType F ⟶ V₁)
    {t₁ : TypePush c₁' V₁ V₀} {t₂ : TypePush c₂' V₂ V₀} [IsIso t₁.base] [IsIso t₂.base]
    {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {m : ℕ} (hs : s.HasDegree m) (r₁ : t₁.SectionMap s) (r₂ : t₂.SectionMap s) [IsIso r₁.base]
    [IsIso r₂.base] {E₀ : BundlesOfType X (groupMap r) V₀} {g : E₀.right.algebra ⟶ S}
    (hg₁ : ∀ {E : BundlesOfType X (groupMap r) V₁} (p : t₁.Push c₁ E E₀),
      g ≫ r₁.base ≫ E.hom.map = p.base)
    (hg₂ : ∀ {E : BundlesOfType X (groupMap r) V₂} (p : t₂.Push c₂ E E₀),
      g ≫ r₂.base ≫ E.hom.map = p.base)
    (hg₁' : E₀.hom.map ≫ g ≫ r₁.base = t₁.base) (hg₂' : E₀.hom.map ≫ g ≫ r₂.base = t₂.base)
    {L : StackLine (bunStack X (hopfGroup k H))}
    {Rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : Rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {z₀ : (t₁.pushPrestack c₁ E₀).obj} (hz₀ : IsFreeAtlas (t₁.pushPrestack c₁ E₀).p z₀)
    {ρ : MatrixRealisation k H}
    {hP : ∀ N M, ρ.IsSatakeModule P.toBorelTorus N M → ρ.IsSatakeModule P.toBorelTorus (N + 1)
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    {C : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {n₀ : ℕ} {x₀ : Fin n₀ → z₀.1.right.algebra}
    (hx₀ : BunUnipotent.IsFreeExtension (r₁.base ≫ z₀.1.hom.map) x₀)
    {l : ℕ} (hl : 0 < l) (hν : ∀ i, D.P.root' i ν₁ = l * b.height i)
    (hν' : ∀ j ∈ b.support, 0 ≤ D.P.root' j (ν₂ - ν₁))
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (SSet.hoObj e)) 0 W)
    {V : ℕ → ρ.SatakeCategory P.toBorelTorus}
    {Φ : ℕ → sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : ∀ n, IsConvolution C (V n) 1 (Φ n))
    (hκ : ∀ n, zeroColours (Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height (n • (ν₂ - ν₁))).obj z ⟶ Q)}) ((Φ n).obj W))
    {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    (hK : HasProductValues C D s V K)
    {a : (s.modifications ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E₀.right) g).obj}
    [Algebra.Smooth k a.fst.fst.algebra] [IsDomain a.fst.fst.algebra]
    (ha : ∀ w, (a ⟶ (r₂.pushedPairs P.toBorelTorus.borelInclusion hg₂).obj w) →
      _root_.IsReduced w.1.right.algebra → ¬ Nontrivial w.1.right.algebra) :
    ∃ (q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
        (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle
          ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E₀.right) g))).obj)
      (μ : a ⟶ (mapFirst (squareRootGerbeProj _)
        (restrictBundles s.partToBase _ s.partToCurve) _).obj q)
      (c : FamilyProduct q (r₁.rootedPair hg₁ i z₀))
      (_ : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj q.fst))
      (_ : Algebra.Smooth k ((fiberProduct _ _).p.obj c.pair)),
        Nontrivial ((squareRootGerbe (lineOver L S)).p.obj q.fst) ∧
          Function.Injective ((fiberProduct _ _).p.map μ).hom ∧ ∀ A, IsZero ((kernelCoefficient K c
            ((i.inv.app z₀.1.right).map (lineValue χ ((constantTypeFunctor hinj hr F).obj
              ((StructuredArrow.map v).obj z₀.1))))).obj A) := by
  have hν₀ : ∀ j ∈ b.support, 0 < D.P.root' j ν₁ := fun j hj => by
    rw [hν, b.height_one_of_mem_support hj, mul_one]
    exact Int.natCast_pos.2 hl
  refine (exists_universalPair hG R hD hb hroot hev hpos hlpos hθω hF hinj hr hχ hc₁' hc₂' hc₁ hc₂
    hcν₁ hcν₂ v hs r₁ r₂ hg₁ hg₂ hg₁' hg₂' i hz₀ hν₀ hx₀ ha).elim fun q h => h.elim fun μ h =>
      h.elim fun c h => h.elim fun J h => h.elim fun _ h => h.elim fun n h => h.elim fun G h =>
        h.elim fun g' h => h.elim fun d h => h.elim fun e' h => h.elim fun φ h => ?_
  have hm (j : J) : (fun i => D.P.root' i (n j • ν₁)) = (n j * l) • b.height := funext fun i => by
    rw [map_nsmul, hν, mul_smul]
    simp
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₀⟩ := h
  exact exists_isZero_kernelCoefficient_of_loops hG R hD hb hroot hev hlpos he hW hΦ
    hν' hκ hK c h₄ hl hm h₆ h₇ e' h₅ h₈ h₉ h₀ (mapFirst _ _ _) μ h₃

end SatakeTheory.MainEquivalence
