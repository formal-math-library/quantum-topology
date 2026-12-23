import Canon.Lemmas.LanglandsSatake.Exact.DualityLevel
import Canon.Lemmas.LanglandsSatake.Exact.SemismallPush
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.SatakeTheory.Realisations.PartComplexes
import Canon.Lemmas.SatakeTheory.Realisations.PartSquares
import Canon.Lemmas.SatakeTheory.Realisations.SupportedSquare

/-!
# Satake modules on the ambient of a part of a realisation

For a part of a matrix realisation the direct image along the projection of the ambients takes the
objects of the Satake category at a level to those of the part that are supported on the points of
the loops of the level, in degree zero. The supported part of the inverse image takes these back, so
that it is an equivalence between these modules.

## Main definitions

* `SatakeTheory.IsPartModule`

## Main results

* `SatakeTheory.exists_isPartModule_push`, `SatakeTheory.isSatakeModule_homology_pullSupport`
* `SatakeTheory.exchangesModules`: the equivalence.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  Opposite LanglandsSatake LanglandsStatement LanglandsStatement.MatrixRealisation
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The objects of the Satake category at a level supported on the points of the loops of the same
level for another realisation. -/
def IsPartModule (P : HopfAlgebra.BorelTorus k H X) (ρ τ : MatrixRealisation k H) (N : ℕ) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :=
  fun M => ρ.IsSatakeModule P N M ∧ IsZeroOn M (levelOpen ρ τ N)

variable {P : HopfAlgebra.BorelTorus k H X}
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) {τ : MatrixRealisation k H} {m n : ℕ}
  {ε : Fin m ⊕ Fin n ≃ Fin τ.count} (h₁ : τ.Generates (ε ∘ Sum.inl))
  (h₂ : τ.Generates (ε ∘ Sum.inr)) {N : ℕ} [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H)

include I in
omit [ConnectedSpace (PrimeSpectrum H)] in
/-- An object of the Satake category at a level is supported on the points of loops. -/
theorem levelComplexes_of_isSatakeModule {K : Hol.{w} (ambientVariety τ N)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (τ.latticeAmbient N k))}
    (hM : τ.IsSatakeModule P N M) (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M) :
    levelComplexes I τ τ N K :=
  (vanishesOn_single_iff I (Y := ambientVariety τ N) (levelOpen τ τ N) K hM.1.1.1 e).2
    (isZeroOn_levelOpen hM)

include hG

omit [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- A module supported on the points of loops is supported on finitely many Schubert varieties. -/
theorem exists_finset_isZeroOn (ρ : MatrixRealisation k H) {N : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsZeroOn M (levelOpen ρ ρ N)) :
    ∃ S : Finset (X →+ ℤ), ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ l ∈ S, ρ.schubertVariety P N l) →
        IsZeroOn M V := by
  obtain ⟨S, -, hS⟩ := closure_boundedPoints_eq_biUnion hG P ρ (le_refl N)
  exact ⟨S, fun V hV V' hV' => hM V' fun x hx hx' =>
    Set.disjoint_left.1 hV (hV' hx) (hS.subset hx')⟩

include h₂ I

/-- The direct image of an object of the Satake category at a level is in degrees at least zero. -/
theorem isGE_push_partHom {K : Hol.{w} (ambientVariety τ N)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (τ.latticeAmbient N k))}
    (hM : τ.IsSatakeModule P N M) (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M) :
    ((Q.holPush (partHom h₁ N)).obj K).obj.IsGE 0 := by
  exact ((hasLoopCostalks_of_isSatakeModule (Q := Q) hG hM e).push I h₁ h₂ hG
    (levelComplexes_of_isSatakeModule I hM e)).isGE hG

/-- The direct image of an object of the Satake category at a level is in degrees at most zero. -/
theorem isLE_push_partHom {K : Hol.{w} (ambientVariety τ N)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (τ.latticeAmbient N k))}
    (hM : τ.IsSatakeModule P N M) (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M) :
    ((Q.holPush (partHom h₁ N)).obj K).obj.IsLE 0 := by
  have : Algebra.Smooth k H := hG.1
  have : IsProper (toSchemeHom (partHom h₁ N)) := isProper_partProjection h₁ h₂ N
  obtain ⟨b⟩ := nonempty_holBang_iso_holPush Q (partHom h₁ N)
  obtain ⟨M', hM', ⟨e'⟩⟩ := exists_isSatakeModule_iso_duality τ P N hM
  exact SemismallPush.isLE_push_of_isGE_push_dual Q _ K (b.app K)
    (isGE_push_partHom I h₁ h₂ hG hM' ((duality (τ.latticeAmbient N k)).mapIso e.symm.op ≪≫ e'))

/-- **The direct image of an object of the Satake category at a level is one of the part**, in
degree zero. -/
theorem exists_isPartModule_push {K : Hol.{w} (ambientVariety τ N)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (τ.latticeAmbient N k))}
    (hM : τ.IsSatakeModule P N M) (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M) :
    ∃ M', IsPartModule P (part h₁) τ N M' ∧ Nonempty (((Q.holPush (partHom h₁ N)).obj K).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj M') := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := isGE_push_partHom I h₁ h₂ hG hM e
  have := isLE_push_partHom I h₁ h₂ hG hM e
  have hzero : IsZeroOn ((DerivedCategory.homologyFunctor _ 0).obj
      ((Q.holPush (partHom h₁ N)).obj K).obj) (levelOpen (part h₁) τ N) :=
    isZeroOn_homology_of_vanishesOn I (levelComplexes_push I h₁ h₂ hG (P := P)
      (levelComplexes_of_isSatakeModule I hM e)) 0
  refine ⟨_, ⟨⟨((Q.holPush (partHom h₁ N)).obj K).property.2 0,
    exists_finset_isZeroOn hG (part h₁) fun V hV =>
      hzero V (hV.trans (levelOpen_part_le h₁ N)), ?_⟩, hzero⟩,
    DerivedCategory.nonempty_iso_single_homology _ 0⟩
  · obtain ⟨d, hd₁, hd₂⟩ := exists_smoothOfRelativeDimension_ambientAction (part h₁) N
    have : SmoothOfRelativeDimension d (toSchemeHom (jetAction (part h₁) N)) := hd₁
    have : SmoothOfRelativeDimension d (toSchemeHom (jetProjection (part h₁) N)) := hd₂
    have := (jetVariety τ N).property.1
    have := τ.smooth_ambientAction N
    have := τ.smooth_ambientProjection N
    obtain ⟨γ⟩ := nonempty_derivedInverseImage_iso (τ.ambientAction N)
      (τ.ambientProjection N (JetAlgebra k H (2 * N))) hM.1.1.1 hM.2.2
    exact isInvariantAlong_homology_push I (partHom h₁ N) (partJetHom N h₁)
      (jetAction (part h₁) N) (jetProjection (part h₁) N) (jetAction τ N) (jetProjection τ N) d
      (isPullback_jetAction N h₁) (isPullback_jetProjection N h₁) K
      ⟨(derivedInverseImage (τ.ambientAction N)).mapIso e ≪≫ γ ≪≫
        (derivedInverseImage (τ.ambientProjection N _)).mapIso e.symm⟩ 0

omit h₂ in
/-- **The cohomology of the supported part of the inverse image** of an object of the Satake
category of the part is one of the realisation. -/
theorem isSatakeModule_homology_pullSupport {K : Hol.{w} (ambientVariety (part h₁) N)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf ((part h₁).latticeAmbient N k))}
    (hM : (part h₁).IsSatakeModule P N M) (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M)
    (i : ℤ) : τ.IsSatakeModule P N ((DerivedCategory.homologyFunctor _ i).obj
      ((pullSupport I.operations (partHom h₁ N) (levelOpen τ τ N)).obj K).obj) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  let K' := (pullSupport I.operations (partHom h₁ N) (levelOpen τ τ N)).obj K
  refine ⟨K'.property.2 i, exists_finset_isZeroOn hG τ
    (isZeroOn_homology_of_vanishesOn I (vanishesOn_pullSupport I.operations _ K) i), ?_⟩
  obtain ⟨d, hd₁, hd₂⟩ := exists_smoothOfRelativeDimension_ambientAction (part h₁) N
  obtain ⟨d', hd₁', hd₂'⟩ := exists_smoothOfRelativeDimension_ambientAction τ N
  have : SmoothOfRelativeDimension d (toSchemeHom (jetAction (part h₁) N)) := hd₁
  have : SmoothOfRelativeDimension d (toSchemeHom (jetProjection (part h₁) N)) := hd₂
  have : SmoothOfRelativeDimension d' (toSchemeHom (jetAction τ N)) := hd₁'
  have : SmoothOfRelativeDimension d' (toSchemeHom (jetProjection τ N)) := hd₂'
  have := (jetVariety (part h₁) N).property.1
  have := (part h₁).smooth_ambientAction N
  have := (part h₁).smooth_ambientProjection N
  obtain ⟨γ⟩ := nonempty_derivedInverseImage_iso ((part h₁).ambientAction N)
    ((part h₁).ambientProjection N (JetAlgebra k H (2 * N))) hM.1.1.1 hM.2.2
  obtain ⟨δ⟩ := (nonempty_holPull_iso_iff (P := Q) (jetAction (part h₁) N)
    (jetProjection (part h₁) N) d (K := K)).2
      ⟨(derivedInverseImage ((part h₁).ambientAction N)).mapIso e ≪≫ γ ≪≫
        (derivedInverseImage ((part h₁).ambientProjection N _)).mapIso e.symm⟩
  have ha : jetAction τ N ≫ partHom h₁ N = partJetHom N h₁ ≫ jetAction (part h₁) N :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_jetAction N h₁).w)
  have hp : jetProjection τ N ≫ partHom h₁ N = partJetHom N h₁ ≫ jetProjection (part h₁) N :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_jetProjection N h₁).w)
  have hV : toSchemeHom (jetAction τ N) ⁻¹ᵁ levelOpen τ τ N =
      toSchemeHom (jetProjection τ N) ⁻¹ᵁ levelOpen τ τ N :=
    Opens.ext (congrArg compl (preimage_ambientAction_closure_boundedPoints hG P τ (le_refl N)))
  obtain ⟨ζ⟩ := nonempty_pull_support_pull_iso (H := fun Y : SmoothVariety k => Hol.{w} Y)
    I.operations ha hp hV δ
  exact isInvariantAlong_homology (P := Q) (jetAction τ N) (jetProjection τ N) d'
    (K := K') ζ i


include h₂

variable (P N) in
/-- **The direct image and the supported part of the inverse image exchange** the objects of the
Satake category at a level and those of the part supported on the points of the loops of the
level. -/
theorem exchangesModules :
    ExchangesModules (partHom h₁ N) (levelOpen τ τ N) I (levelOpen (part h₁) τ N)
      (τ.IsSatakeModule P N) (IsPartModule P (part h₁) τ N) where
  smooth := smooth_partProjection h₁ h₂ N
  isProper := isProper_partProjection h₁ h₂ N
  isBijectiveOff := isBijectiveOff_partHom h₁ h₂ N hG P
  source _ hM := ⟨hM.1, isZeroOn_levelOpen hM⟩
  target _ hM := ⟨hM.1.1, hM.2⟩
  push _ hM := exists_isPartModule_push (K := ⟨_, holonomicComplexes_of_module hM.1⟩) I h₁ h₂ hG hM
    (Iso.refl _)
  pull _ _ hM e i := isSatakeModule_homology_pullSupport I h₁ hG hM.1 e i

end SatakeTheory

end
