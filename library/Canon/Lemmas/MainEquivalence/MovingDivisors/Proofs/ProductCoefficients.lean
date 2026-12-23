import Canon.Lemmas.MainEquivalence.Irregular.WhittakerPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CoefficientOver
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FiniteTypeRoots
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.KernelVanishing
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ModificationCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushNumbers
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SignlessPairs

/-!
# Coefficients of products with kernels

A kernel on pairs of bundles may have the values of products of convolutions at the zeros of a
section of a line.  Products of the kernel with sheaves on the first bundle have direct images in
the second one.  These have coefficients for a type with a push along the section.  They are the
direct images of the coefficients of the products, over the first bundles of another type with the
same push.

## Main result

* `SatakeTheory.MainEquivalence.nonempty_coefficientOver_iso_of_productValues`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open Limits DerivedGeometry LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open LanglandsStatement LanglandsSatake MainEquivalence CartesianMonoidalCategory
open LanglandsTheory.BunPicard DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh SheafClasses qcohHo)
open ClassicalLanglands (pushforwardDModule)
open BunUnipotent (IsFreeExtension)
open SatakeTheory.CoarseFunctor.Joint (directImage)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

section KernelCoefficient

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} {T₁ T₂ B : ClassicalPrestack k}
  {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory}
  {K : sheafColours (fiberProduct τ₁ τ₂).deRham} {g : (fiberProduct τ₁ b).obj}
  {z : (fiberProduct τ₂ b).obj} {c : FamilyProduct g z} [Algebra.Smooth k (T₁.p.obj g.fst)]
  [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj c.pair)] {ψ : T₂.p.obj z.fst}
  {A : sheafColours T₁.deRham} {G : sheafColours (fiberProduct τ₁ τ₂).deRham}

/-- Coefficients of a sheaf that is the product of a kernel with a pullback. -/
theorem isZero_of_kernelCoefficient (h : IsZero ((kernelCoefficient K c ψ).obj A))
    (e : Nonempty (G ≅ (colourPullback (deRhamMap (fiberProductFst _ _)) ⋙ tensorRight K).obj A)) :
    IsZero ((colourCoefficient c.pair c.fromLeft (c.fromRight ψ)).obj G) :=
  h.of_iso ((colourCoefficient _ _ _).mapIso e.some)

end KernelCoefficient

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- The sum of a dominant cocharacter and one that is proportional to the heights is positive on the
positive roots. -/
theorem pos_of_mem_positiveRoots {k H ι Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Finite ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base} {P : BorelTorus k H Λ}
    (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {ν₁ ν₂ : Λ →+ ℤ} {l : ℕ} (hl : 0 < l)
    (hν : ∀ i, D.P.root' i ν₁ = l * b.height i)
    (hν' : ∀ j ∈ b.support, 0 ≤ D.P.root' j (ν₂ - ν₁)) {α : Λ} (hα : α ∈ P.positiveRoots) :
    0 < ν₂ α := by
  rw [hpos] at hα
  obtain ⟨i, hi, rfl⟩ := hα
  rw [← hev]
  refine b.root'_pos_of_isPos (fun j hj => ?_) hi
  have h := hν' j hj
  rw [map_sub, sub_nonneg, hν, b.height_one_of_mem_support hj, mul_one] at h
  exact (Int.natCast_pos.2 hl).trans_le h

/-- A sheaf on pairs of bundles with roots comes from pairs without the root of the first one, if
the change of its sign is trivial. -/
theorem _root_.MainEquivalence.SectionOfLine.exists_iso_mapFirst_of_sign {k H : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} {S : CommAlgCat.{u} k} [Algebra.FiniteType k S]
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} (s : SectionOfLine ℓ)
    {F : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    (h : ∃ M : qcohHo.obj (op (rootedPairsOff L s.partToBase s.partToCurve).deRham),
      (have := Prestack.quasicategory_qcoh (rootedPairsOff L s.partToBase s.partToCurve).deRham;
        ((rootedPairsOff L s.partToBase s.partToCurve).hoCentre
          (pairSign L s.partToBase s.partToCurve)).app M = 𝟙 M) ∧
        Nonempty ((toSheafColours _).obj M ≅ F)) :
    ∃ N, Nonempty (F ≅ (colourPullback (deRhamMap (mapFirst (squareRootGerbeProj (lineOver L S))
      (restrictBundles s.partToBase _ s.partToCurve)
        (restrictRoots L s.partToBase s.partToCurve)))).obj N) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := h
  obtain ⟨N, ⟨f⟩⟩ := exists_iso_mapFirst
    (fun a _ => s.exists_finiteType_rootedPairs hH (lineOver L S) a) hM
  exact ⟨N, ⟨e.symm ≪≫ f⟩⟩

/-- **Coefficients of products with kernels.** -/
theorem nonempty_coefficientOver_iso_of_productValues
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
    (hχ : IsRootCharacter P F χ)
    {c₁ c₂ : Contraction P.toBorelTorus.borelGroup}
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
    {z : (t₂.pushPrestack c₂ E₀).obj} (hz : IsFreeAtlas (t₂.pushPrestack c₂ E₀).p z)
    [hz₀s : Algebra.Smooth k ((squareRootGerbe L).p.obj (Rt.obj z₀.1.right))]
    [Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r₂.root i z.1))] [Nontrivial S]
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
    {J : Type*} [Category* J] {A : J → sheafColours (squareRootGerbe (lineOver L S)).deRham}
    {G : J ⥤ sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    (hGK : ∀ j, Nonempty (G.obj j ≅
      (colourPullback (deRhamMap (fiberProductFst _ _)) ⋙ tensorRight K).obj (A j)))
    (hGs : ∀ j, ∃ M : qcohHo.obj (op (rootedPairsOff L s.partToBase s.partToCurve).deRham),
      (have := Prestack.quasicategory_qcoh (rootedPairsOff L s.partToBase s.partToCurve).deRham;
        ((rootedPairsOff L s.partToBase s.partToCurve).hoCentre
          (pairSign L s.partToBase s.partToCurve)).app M = 𝟙 M) ∧
        Nonempty ((toSheafColours _).obj M ≅ G.obj j))
    {Ψ : J ⥤ sheafColours (squareRootGerbe (lineOver L S)).deRham}
    (η : G ⟶ Ψ ⋙ colourPullback (deRhamMap (fiberProductSnd _ _)))
    (hη : ∀ j, (colourPullback (deRhamMap (fiberProductSnd _ _))).IsUniversalArrowTo (η.app j))
    {n₀ : ℕ} {x₀ : Fin n₀ → z₀.1.right.algebra}
    (hx₀ : IsFreeExtension (r₁.base ≫ z₀.1.hom.map) x₀) {n : ℕ} {x : Fin n → z.1.right.algebra}
    (hx : IsFreeExtension (r₂.base ≫ z.1.hom.map) x)
    (p : FamilyProduct (r₂.rootedPair hg₂ i z) (r₁.rootedPair hg₁ i z₀))
    [Algebra.Smooth k ((fiberProduct _ _).p.obj p.pair)] :
    Nonempty (Ψ ⋙ coefficientOver i r₁.base (fun E => lineValue χ
        ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj E))) z₀.1 ≅
      (G ⋙ colourCoefficient (S := (squareRootGerbe (lineOver L S)).p.obj (r₂.root i z.1)) p.pair
        p.fromLeft (p.fromRight ((i.inv.app z₀.1.right).map (lineValue χ
          ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj z₀.1)))))) ⋙
            directImage (r₂.rootMap i z.1).hom ⋙
              shiftFunctor _ (2 * (m * ν₂ P.toBorelTorus.twoRho))) := by
  have h₀ : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r₁.root i z₀.1)) := hz₀s
  have hν₂ : ∀ α ∈ P.toBorelTorus.positiveRoots, 0 < ν₂ α :=
    fun _ => pos_of_mem_positiveRoots hev hpos hl hν hν'
  refine (hz z).elim fun d h => h.elim fun hd h => h.elim fun a h => h.elim fun y hy => ?_
  have hn := sub_eq_of_isFreeAtlas hG hr hc₂' hc₂ hcν₂ hν₂ hs r₂ hg₂ hg₂' hz hx hd hy
  refine (nonempty_coefficient_iso_of_pushes hG hs hc₂' hc₂ hcν₂ r₁ r₂ hg₁ hg₂ hg₂' i hz η hη
    (fun j => s.exists_iso_mapFirst_of_sign hG (hGs j)) hx₀ hx hd hy ((i.inv.app z₀.1.right).map
      (lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj z₀.1))))
    (fun a ha₁ ha₂ ha => (exists_isZero_kernelCoefficient hG R hD hb hroot hev hpos hlpos hθω hF
      hinj hr hχ hc₁' hc₂' hc₁ hc₂ hcν₁ hcν₂ v hs r₁ r₂ hg₁ hg₂ hg₁' hg₂' i hz₀ hx₀ hl hν hν' he hW
      hΦ hκ hK ha).imp fun q h => h.imp fun μ h => h.imp fun c h => h.imp fun h₁ h => h.imp
        fun h₂ h => ⟨h.1, h.2.1, fun j => isZero_of_kernelCoefficient (h.2.2 (A j)) (hGK j)⟩)
    p).map fun e => e ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (eqToIso
      (congrArg (shiftFunctor _) ?_)))
  rw [← hn, mul_sub]

end SatakeTheory.MainEquivalence

end
