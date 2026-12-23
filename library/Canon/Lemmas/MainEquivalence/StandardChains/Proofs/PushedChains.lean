import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FittedChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.GluedPushes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MovedPushPairs
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.GluedChains
import Canon.Lemmas.MainEquivalence.Zeros.SmoothZeros

/-!
# Chains of bundles and their pushes

A bundle with a reduction to a Borel subgroup and its push along a section of a line are a
modification at the zeros of the section.  Chains of this modification with labels at the zeros are
glued by a cocharacter, smooth locally, and so are the chains of all pairs under it.

## Main results

* `MainEquivalence.FittedChain.exists_isGluedBy`
* `MainEquivalence.isGluedLocally_extensionLabels`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
open LanglandsTheory.BunPicard (inducedFunctor)
open LanglandsTheory.Hecke (forgetCurveRoots)
open SatakeTheory.HeckeKernel SatakeTheory.LocalHecke SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))} {n q : ℕ}
  {l : Fin (n + 1) → Fin q} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **The chain of a bundle and its push along a section** with labels at the zeros is glued by a
cocharacter, smooth locally. -/
theorem FittedChain.exists_isGluedBy {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {π : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ T.borel}
    {c : Contraction T.borelGroup} {c' : Contraction T.torusGroup} {ν : Λ →+ ℤ}
    (hcν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
      T.torusRestriction)) {V V₀ : BunPoint X T.torusGroup} {t : TypePush c' V V₀}
    {r : t.SectionMap s} {R : BunPoint X T.borelGroup ⥤ (squareRootGerbe L).obj}
    {i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X T.borelInclusion}
    {f : S ⟶ V₀.algebra} {hf : f ≫ t.base = r.base}
    {y : (rootedPairsOff L s.partToBase s.partToCurve).obj}
    (hy : r.IsPushPair (groupMap π) i c hf y) {g : H →ₐ[k] k} {w : Λ ≃+ Λ}
    (hg : T.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k (w : Λ →+ Λ)).comp T.torus)
    {x : Fin _ → (testScheme y.fst.point.fst.algebra ⟶ X)}
    (F : FittedChain (isStep_colourAction l) y x)
    (hx : (s.pullback (X ◁ (algSpec (.of k)).map
      (y.fst.point.snd.2 ≫ y.fst.point.iso.inv).op)).HasZeros fun i => x (actionLabels l i))
    (p : PrimeSpectrum ((labelsActionFibre L l).p.obj F.chain)) :
    ∃ (c₁ : (labelsActionFibre L l).obj) (m : F.chain ⟶ c₁),
      ((labelsActionFibre L l).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((labelsActionFibre L l).p.map m).hom.toRingHom) ∧
          IsGluedBy T ((-ν).comp (w : Λ →+ Λ)) ((labelsModification L l).obj c₁) := by
  have e₀ : (labelsActionFibre L l).p.obj F.chain = y.fst.point.fst.algebra := F.algebra_eq.symm
  obtain ⟨C, m, hm, hp, hC⟩ := exists_isGluedBy_of_isPushPair hcν hy hg hx F.part_comp
    (PrimeSpectrum.comap (eqToHom e₀.symm).hom.toRingHom p)
  obtain ⟨c₁, ψ, hψ⟩ := (labelsActionFibre L l).exists_lift F.chain
    (eqToHom e₀ ≫ HeckePoint.Hom.map m)
  have e₁ : C.algebra = (labelsActionFibre L l).p.obj c₁ :=
    (@IsHomLift.codomain_eq _ _ _ _ (labelsActionFibre L l).p _ _ _ _ _ ψ hψ).symm
  have hψ' : (labelsActionFibre L l).p.map ψ = eqToHom e₀ ≫ HeckePoint.Hom.map m ≫ eqToHom e₁ := by
    rw [@IsHomLift.fac' _ _ _ _ (labelsActionFibre L l).p _ _ _ _ _ ψ hψ, eqToHom_refl,
      Category.id_comp]
    exact Category.assoc _ _ _
  have hs := SatakeTheory.smooth_eqToHom_comp e₀ e₁ hm hp
  let F' := stepFunctor X H (isStep_colourAction l)
  let a : offModification y _ F.part F.part_comp ⟶ F'.obj ((forgetCurveRoots L _).obj c₁) :=
    F.point ≫ F'.map ((forgetCurveRoots L _).map ψ)
  have ha : HeckePoint.Hom.map m ≫ eqToHom e₁ = HeckePoint.Hom.map a := by
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) F.map_point hψ').symm
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (eqToHom_trans _ _)).trans
      (Category.id_comp _))).symm
  obtain ⟨χ, -, -⟩ := (heckeStack X (hopfGroup k H) _).existsUnique_factor m a (eqToHom e₁) ha
  exact ⟨c₁, ψ, hψ' ▸ hs.1, hψ' ▸ hs.2, hC.of_hom χ⟩

/-- **Chains over ordered zeros**: the chains of pairs under a push pair are glued by a cocharacter,
smooth locally, if the labels are the zeros of the section. -/
theorem isGluedLocally_extensionLabels {S R : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    [Mono (lift s.partToCurve s.partToBase)] {π : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ T.borel}
    {c : Contraction T.borelGroup} {c' : Contraction T.torusGroup} {ν : Λ →+ ℤ}
    (hcν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
      T.torusRestriction)) {V V₀ : BunPoint X T.torusGroup} {t : TypePush c' V V₀}
    {r : t.SectionMap s} {P : BunPoint X T.borelGroup ⥤ (squareRootGerbe L).obj}
    {i : P ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X T.borelInclusion}
    {f : S ⟶ V₀.algebra} {hf : f ≫ t.base = r.base}
    {y : (rootedPairsOff L s.partToBase s.partToCurve).obj}
    (hy : r.IsPushPair (groupMap π) i c hf y) {g : H →ₐ[k] k} {w : Λ ≃+ Λ}
    (hg : T.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k (w : Λ →+ Λ)).comp T.torus)
    {D : ClassicalPrestack k}
    {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L s.partToBase s.partToCurve).toBasedCategory}
    {Φ : D.toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory}
    {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (hΦ : Φ.comp φ = β.comp (pairsToBase L)) {U : Over (Spec (CommRingCat.of k))}
    {p' : U ⟶ (algSpec (.of k)).obj (op R)} {q' : U ⟶ s.part}
    (hq : IsPullback q' p' s.partToBase ((algSpec (.of k)).map (affineMap φ).op))
    {z : Fin (mapOperation (colourAction.{u + 1} n l)).tgt.size →
      ((algSpec (.of k)).obj (op R) ⟶ X)}
    (d : graphsComplement (fun j => z (actionLabels l j)) ⟶ U)
    (hd : d ≫ lift (q' ≫ s.partToCurve) p' = graphsComplementι fun j => z (actionLabels l j))
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map (affineMap φ).op)).HasZeros
      fun j => z (actionLabels l j)) {a : D.obj} (m : y ⟶ β.obj a) :
    IsGluedLocally (e := l) T ((-ν).comp (w : Λ →+ Λ))
      (((extensionLabels hΦ hq d hd).chains (isStep_colourAction l)).obj a) := by
  let z' := extensionLabels hΦ hq d hd
  refine fun p => FittedChain.exists_isGluedBy hcν (hy.of_hom m) hg
    (z'.fitted (isStep_colourAction l) a) ?_ p
  have h : testHom (labelBase β Φ a) ≫ (algSpec (.of k)).map (affineMap φ).op =
      (algSpec (.of k)).map ((β.obj a).fst.point.snd.2 ≫ (β.obj a).fst.point.iso.inv).op := by
    rw [← comp_labelBase hΦ a]
    exact ((algSpec (.of k)).map_comp (labelBase β Φ a).op (affineMap φ).op).symm
  rw [← h]
  exact (hz.pullback (testHom (labelBase β Φ a))).of_mapOver
    (MonoidalCategory.whiskerLeft_comp X _ _).symm
    ((SchemeTorsor.MapOver.ofPullback _ _).compOver (.ofPullback ℓ _) rfl) (.ofPullback ℓ _)
    (Category.assoc _ _ _) rfl

end MainEquivalence

end
