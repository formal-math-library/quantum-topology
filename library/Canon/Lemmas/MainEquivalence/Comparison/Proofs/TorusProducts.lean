import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ExteriorVacuum
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ProductData
import Canon.Lemmas.MainEquivalence.Translates.Proofs.TorusFactors
import Canon.Lemmas.MainEquivalence.Translates.TrivialBundles

/-!
# Products of a group with a torus

Let a group be the product of a group `G` and a torus.  Central points of finite order act on the
vacuum object of the product through `G`.  There are no maps from it to translates of sheaves that
come from `G`, for torsors of the kernel of an isogeny without a section.

## Main results

* `SatakeTheory.MainEquivalence.exists_exteriorVacuum`: exterior products with the vacuum object of
  the torus.
* `SatakeTheory.MainEquivalence.eq_zero_of_translation_torus`: translates.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra SatakeTheory.CoarseFunctor
  TensorProduct MonoidalCategory
open FDComod (includeLeftBialgHom includeRightBialgHom)
open _root_.MainEquivalence (isDual_of_injective isReductive_tensorProduct)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ Λ' : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Λ'] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {T : Pinning k (AddMonoidAlgebra k Z) Z}
  {Td : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ Z)}
  {Q : Pinning k (H ⊗[k] AddMonoidAlgebra k Z) (Λ × Z)}
  {Qd : Pinning k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ (Λ × Z))}
  {c : Λ' →+ Λ × Z}
  [Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k Z)]
  [Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z))]

open scoped MonObj in
/-- **Exterior products with the vacuum object of a torus**, on which central points of finite order
act through the first factor. -/
theorem exists_exteriorVacuum (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    (hT : Function.Injective T.torus) (hTd : Function.Injective Td.torus)
    (hQ : _root_.MainEquivalence.IsProduct P T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    (hQd : _root_.MainEquivalence.IsProduct Pd Td Qd (LinearMap.fst ℤ Λ Z).dualMap.toAddMonoidHom
      (LinearMap.snd ℤ Λ Z).dualMap.toAddMonoidHom) (D : LanglandsDatum X Q Qd) :
    ∃ (D₁ : LanglandsDatum X P Pd) (q : D.BG ⟶ D₁.BG) (l : D₁.Crystals ⥤ D.Crystals)
      (i : hoPull (localSystemsMap X q) ⋙ D.e ≅ D₁.e ⋙ l),
      IsInducedClassifyingMap (includeLeftBialgHom k Hd _) D.η D₁.η q ∧
      ∀ {F : Over (Spec (CommRingCat.of k))} [GrpObj F]
        [Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)]
        {j : F ⟶ hopfGroup k (H ⊗[k] AddMonoidAlgebra k Z)} [IsMonHom j]
        (hj : SchemeTorsor.IsCentralPoint j) (hZ : SchemeTorsor.IsCentralPoint (centreMap P))
        {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F} {z₁ : CentrePoints P},
        z₁ ≫ centreMap P = z ≫ j ≫ isogenyHom (includeLeftBialgHom k H _) →
          (D.pointAction hj z).app _ ≫ i.hom.app D₁.unit =
            i.hom.app D₁.unit ≫ l.map ((D₁.centreAction hZ z₁).app D₁.vacuum) := by
  obtain ⟨_, _⟩ := StatementNotions.finiteType_connectedSpace_addMonoidAlgebra k Z
  obtain ⟨_, _⟩ := StatementNotions.finiteType_connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)
  have hZ := isReductive_addMonoidAlgebra k Z
  have hZd := isReductive_addMonoidAlgebra k (Module.Dual ℤ Z)
  have := (isReductive_tensorProduct hG hZ).2
  have := (isReductive_tensorProduct hGd hZd).2
  obtain ⟨D₁, D₂, -, E, E', -, -, -, -, -, -, h₂, h₁, hE, hE'⟩ := exists_productCoefficients hG hGd
    hdual hZ hZd (isDual_of_injective hT hTd) hQ hQd D
  obtain ⟨i, hi⟩ := LanglandsDatum.FactorFunctors.exists_exteriorIso hE hE' h₁ h₂ hT hTd
  exact ⟨D₁, E.q₁, E.l, i, E.isInduced₁, hi⟩

/-- **No maps from the vacuum object to translates** by torsors of the kernel without a section of
sheaves that come from the first factor of the product of a group with a torus. -/
theorem eq_zero_of_translation_torus (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (hT : Function.Injective T.torus) (hTd : Function.Injective Td.torus)
    (hQ : _root_.MainEquivalence.IsProduct P T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    (hQd : _root_.MainEquivalence.IsProduct Pd Td Qd (LinearMap.fst ℤ Λ Z).dualMap.toAddMonoidHom
      (LinearMap.snd ℤ Λ Z).dualMap.toAddMonoidHom) (hker : ∀ x, ∃ y, (x, y) ∈ c.range)
    (D : LanglandsDatum X Q Qd) {BG : Prestack k} {ηG : classifyingPoints k Hd ⟶ BG.obj}
    (hη : IsClassifyingStack k Hd ηG) {q : D.BG ⟶ BG}
    (hq : IsInducedClassifyingMap (FDComod.includeLeftBialgHom k Hd _) D.η ηG q)
    (hj : SchemeTorsor.IsCentralPoint (kernelInclusion Q c))
    {ξ : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ((Λ × Z) ⧸ c.range))) X}
    (hξ : ∀ s : X ⟶ ξ.tot, s ≫ ξ.proj ≠ 𝟙 X) (e')
    (E : StableHomotopy (isStableCategory_qcoh (localSystems X BG))) {j : ℤ}
    (g : D.vacuum⟦j⟧ ⟶
      (translation hj ξ e').obj (D.e.obj ((hoPull (localSystemsMap X q)).obj E))) : g = 0 := by
  obtain ⟨_, _⟩ := StatementNotions.finiteType_connectedSpace_addMonoidAlgebra k Z
  obtain ⟨_, _⟩ := StatementNotions.finiteType_connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)
  have hZ := isReductive_addMonoidAlgebra k Z
  have hZd := isReductive_addMonoidAlgebra k (Module.Dual ℤ Z)
  have := (isReductive_tensorProduct hG hZ).2
  have := (isReductive_tensorProduct hGd hZd).2
  obtain ⟨D₁, D₂, C, F, -, -, -, hκ, -⟩ := exists_productCoefficients hG hGd hdual hZ hZd
    (isDual_of_injective hT hTd) hQ hQd D
  refine F.eq_zero_of_translation (fun χ _ N hN => ?_) (isReductive_tensorProduct hG hZ).1 hT hQ hη
    hq hker hj hξ e' E g
  rw [hκ]
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  refine isZero_map_of_lineClassAlong_eq_one (χ := χ) C.lineIso C.toPair ?_ C.isMapsAlong_toLeft hN
  rw [C.right.point_eq]
  exact lineClassAlong_groupPoint hT C.right.isRhoTorsor C.right.bundle χ

end SatakeTheory.MainEquivalence

end
