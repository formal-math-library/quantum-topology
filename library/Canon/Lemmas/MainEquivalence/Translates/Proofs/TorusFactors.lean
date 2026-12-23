import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PointMaps
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.DoubledMaps
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.FactorCoefficients
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductBundles
import Canon.Lemmas.MainEquivalence.Translates.FactorCharacters
import Canon.Lemmas.MainEquivalence.Translates.Proofs.InverseImages
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MapsAlong
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.PulledSupport

/-!
# Translates for the product of a group with a torus

The vacuum coefficient of a torus is the value at the trivial bundle.  So the coefficient in the
torus factor of a product kills the crystals that vanish over the bundles with a trivial line along
a character of the torus.  Hence there are no maps from the vacuum object to translates of values at
sheaves that come from the other factor, for torsors of the kernel without a section.

## Main results

* `SatakeTheory.MainEquivalence.isZero_map_of_lineClassAlong_eq_one`: crystals that the coefficient
  kills.
* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.eq_zero_of_translation`: translates.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement SatakeTheory.CoarseFunctor SSet Simplicial TensorProduct
open LanglandsTheory.BunPicard
open AlgebraicGeometry.Scheme.LineClass (along_one)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open DerivedGeometry.ClassicalPrestack (deRhamMap pointFunctor)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh underlyingPullback)
open SatakeTheory.OneLabel (ZeroOver)
open SatakeTheory.Tori (lineClassAlong)
open _root_.MainEquivalence (IsProduct lineClassAlong_of_hom)
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong)

namespace SatakeTheory.MainEquivalence

/-- **Coefficients of crystals that vanish over an image**: maps from a sheaf to the pullback along
a map of roots are zero for crystals that vanish over the roots in its image. -/
theorem isZero_map_of_isMapsAlong {k : Type u} [Field k] [CharZero k] {T X Y : ClassicalPrestack k}
    {L : StackLine X} {M : StackLine Y}
    {p : T.toBasedCategory ⥤ᵇ (squareRootGerbe M).toBasedCategory}
    {t : T.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    {y : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌} {κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted M}
    (h : IsMapsAlong (deRhamMap p) y ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap t))
      (κ ≫ (halfTwisted M).ι)) {S : Set (squareRootGerbe L).obj} (ht : ∀ a, t.obj a ∈ S)
    {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hN : ZeroOver S ((ofHalfTwisted L).obj N)) :
    IsZero ((StableHomotopy.map _ (isStableCategory_halfTwisted M) κ).obj N) := by
  obtain ⟨Ψ, -, h⟩ := h
  have h := exists_bijective_map_of_isRightAdjointOn (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh _) (isStableCategory_qcoh _) h
  rw [StableHomotopy.map_comp (hD := isStableCategory_halfTwisted M) κ,
    StableHomotopy.map_comp (hD := isStableCategory_qcoh _) (halfTwisted L).ι] at h
  obtain ⟨ε, hε⟩ := h
  have hz : IsZero ((ofHalfTwisted L ⋙ hoPull (deRhamMap t)).obj N) :=
    (Tori.isZero_iff_forall_homologyVanishes _).2 fun z n =>
      (OneLabel.homologyVanishes_crystalPullback_iff t _ z n).2 (hN _
        (Set.mem_of_eq_of_mem (LanglandsTheory.classicalPointAt_dgPointsMap t z) (ht _)) n)
  exact (IsZero.iff_id_eq_zero _).2 ((ofHalfTwisted M).map_injective
    ((hε _ N).1 (hz.eq_of_tgt _ _)))

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

section Products

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {L : StackLine (bunStack X (hopfGroup k (H₁ ⊗[k] H₂)))}
  {F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k (H₁ ⊗[k] H₂))).toBasedCategory}
  (φ : StackLine.Iso ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _)))
    (L.pullback F)) (β : BasedFunctor.id _ ⟶ F.comp (bundlePair H₁ H₂ X))
  {χ : hopfGroup k H₂ ⟶ multiplicativeGroup k} [IsMonHom χ]

include β

/-- **The line of a product of bundles** along a character of the second group is trivial if that
of the second bundle is. -/
theorem lineClassAlong_timesRoot {Z : ClassicalPrestack k}
    (ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L₂).toBasedCategory)
    (P : ((squareRootGerbe L₁).prod Z).obj)
    (h : lineClassAlong χ (BunPoint.torsor (SquareRootPoint.point (L := L₂) (ρ.obj P.snd))) = 1) :
    lineClassAlong (isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) ≫ χ)
      (BunPoint.torsor (SquareRootPoint.point (L := L) ((timesRoot φ ρ).obj P))) = 1 := by
  let Q : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).obj :=
    rootPoints L₁ L₂ ((ClassicalPrestack.prodLift (prodFst (squareRootGerbe L₁) Z)
      ((prodSnd (squareRootGerbe L₁) Z).comp ρ)).obj P)
  let b : BunPoint X (hopfGroup k H₂) := SquareRootPoint.point (L := L₂) (ρ.obj P.snd)
  let E : BunPoint X (hopfGroup k (H₁ ⊗[k] H₂)) := F.obj Q
  let i := isogenyHom (FDComod.includeRightBialgHom k H₁ H₂)
  let f : b ⟶ (inducedFunctor X i).obj E := ClassicalPrestack.FiberProductPoint.Hom.snd (β.app Q)
  exact (Tori.lineClassAlong_of_equivariant rfl (toInducedAlong_proj i E.torsor)
    (act_toInducedAlong i E.torsor)).trans
      ((lineClassAlong_of_hom χ f).trans ((congrArg _ h).trans (along_one _)))

/-- **Coefficients in the second factor** at a bundle with a trivial line are zero for crystals that
vanish over the bundles with a trivial line. -/
theorem isZero_map_of_lineClassAlong_eq_one [CharZero k] {r : (squareRootGerbe L₂).obj}
    (hr : lineClassAlong χ (BunPoint.torsor (SquareRootPoint.point (L := L₂) r)) = 1) {y}
    {κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L₁}
    (hκ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L₁) _)) y
      ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (timesRoot φ
        (pointFunctor (squareRootGerbe L₂)
          (𝟙 (ClassicalPrestack.pointSpec (X := squareRootGerbe L₂) r))))))
      (κ ≫ (halfTwisted L₁).ι)) {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hN : ZeroOver {a | lineClassAlong (isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) ≫ χ)
      (BunPoint.torsor (SquareRootPoint.point (L := L) a)) = 1} ((ofHalfTwisted L).obj N)) :
    IsZero ((StableHomotopy.map _ (isStableCategory_halfTwisted L₁) κ).obj N) := by
  refine isZero_map_of_isMapsAlong hκ (fun P => lineClassAlong_timesRoot φ β _ P ?_) hN
  let m := (((squareRootGerbe L₂).sliceSection (𝟙 (ClassicalPrestack.pointSpec
    (X := squareRootGerbe L₂) r))).obj P.snd).2.down
  exact (lineClassAlong_of_hom χ (SquareRootPoint.Hom.point (L := L₂) m)).trans
    ((congrArg _ hr).trans (along_one _))

end Products

section Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H Hd Λ Λ' Z : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd] [HopfAlgebra k Hd]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Λ'] [AddCommGroup Z]
  [Module.Free ℤ Z] [Module.Finite ℤ Z] [Algebra.FiniteType k (AddMonoidAlgebra k Z)]
  [Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k Z)]
  [ConnectedSpace (PrimeSpectrum (H ⊗[k] AddMonoidAlgebra k Z))]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {T : Pinning k (AddMonoidAlgebra k Z) Z}
  {Td : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ Z)}
  {Q : Pinning k (H ⊗[k] AddMonoidAlgebra k Z) (Λ × Z)}
  {Qd : Pinning k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ (Λ × Z))}
  {D : LanglandsDatum X Q Qd} {D₁ : LanglandsDatum X P Pd} {D₂ : LanglandsDatum X T Td}

/-- **No maps from the vacuum object to translates** by torsors without a section of sheaves that
come from the first factor of the product of a group with a torus. -/
theorem LanglandsDatum.FactorFunctors.eq_zero_of_translation
    (E : LanglandsDatum.FactorFunctors (FDComod.includeLeftBialgHom k Hd _)
      (FDComod.includeRightBialgHom k Hd (AddMonoidAlgebra k (Module.Dual ℤ Z))) D D₁ D₂)
    (hE : ∀ (χ : hopfGroup k (AddMonoidAlgebra k Z) ⟶ multiplicativeGroup k) [IsMonHom χ]
      (N : D.Crystals), ZeroOver {a | lineClassAlong
        (isogenyHom (FDComod.includeRightBialgHom k H (AddMonoidAlgebra k Z)) ≫ χ)
          (BunPoint.torsor (SquareRootPoint.point (L := D.L) a)) = 1} ((ofHalfTwisted D.L).obj N) →
        IsZero (E.κ₁.obj N))
    (hG : IsReductive k (H ⊗[k] AddMonoidAlgebra k Z)) (hT : Function.Injective T.torus)
    (hQ : IsProduct P T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    {BG : Prestack k} {ηG : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd ηG)
    {q : D.BG ⟶ BG}
    (hq : IsInducedClassifyingMap (FDComod.includeLeftBialgHom k Hd _) D.η ηG q) {c : Λ' →+ Λ × Z}
    (hc : ∀ x, ∃ y, (x, y) ∈ c.range) (hj : SchemeTorsor.IsCentralPoint (kernelInclusion Q c))
    {ξ : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ((Λ × Z) ⧸ c.range))) X}
    (hξ : ∀ s : X ⟶ ξ.tot, s ≫ ξ.proj ≠ 𝟙 X) (e')
    (N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))) {j : ℤ}
    (g : D.vacuum⟦j⟧ ⟶
      (translation hj ξ e').obj (D.e.obj ((hoPull (localSystemsMap X q)).obj N))) : g = 0 := by
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  obtain ⟨ψ, hψ⟩ := exists_lineClassAlong_ne_one hT hQ hc hξ
  obtain ⟨v, hv⟩ := LanglandsTheory.exists_inducedMap D₁.isClassifyingStack hη (BialgHom.id k Hd)
  obtain ⟨a⟩ := nonempty_hoPull_iso_of_homotopy (areNaturallyEquivalentOver_localSystemsMap_comp
    (X := X) D.isClassifyingStack hη (fun _ => rfl) E.isInduced₁ hv hq)
  rw [← CoarseFunctor.hoPull_comp rfl] at a
  rw [← cancel_mono ((translation hj ξ e').map (D.e.map (a.inv.app N))), zero_comp]
  have : D₁.functor.IsRightAdjoint := D₁.adj.isRightAdjoint
  exact LanglandsDatum.eq_zero_of_translation hG hj _ hψ e' E.adj₁ (fun M hM =>
    (D₁.functor.map_isZero (hE _ M hM)).of_iso (E.iso₁.app M).symm) _

end Values

end SatakeTheory.MainEquivalence

end
