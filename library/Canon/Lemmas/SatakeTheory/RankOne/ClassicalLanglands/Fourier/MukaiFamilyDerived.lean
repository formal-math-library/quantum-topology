import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.MukaiDerived
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelLineBundle

/-!
# Integral functors of line bundles on derived categories of quasi-coherent modules

In a family of derived categories of quasi-coherent sheaves, an integral functor whose kernel is
a line bundle in degree zero on a scheme flat over the source is computed by
`ClassicalLanglands.mukaiTransform`. If it is an equivalence of quasicategories, the transform
induces an equivalence of derived categories.

## Main results

* `AlgebraicGeometry.Scheme.areNaturallyEquivalent_tensorWith_lineComplex`: tensoring with a line
  bundle in degree zero, on K-flat complexes.
* `ClassicalLanglands.isEquivalence_descend_mukaiTransform_of_family`: the derived equivalence.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w₁ w₂ u

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} {Z : P.FullSubcategory}

/-- Tensoring with a line bundle in degree zero is, on K-flat complexes, the tensor product with
the bundle as a complex. -/
theorem areNaturallyEquivalent_tensorWith_lineComplex (h : IsDerivedQCohFamily P L q)
    [Z.obj.left.IsSeparated] [CompactSpace Z.obj.left] {M : Z.obj.left.Modules}
    (hM : M.IsInvertible) {c : (familyValue q Z : SSet.{u + 1}) _⦋0⦌}
    (hc : IsPlacedSheaf q L M 0 c)
    {T : (familyValue q Z : SSet.{u + 1}) ⟶ familyValue q Z} (hT : IsTensoringWith q c T) :
    AreNaturallyEquivalent (h.modelLocalization Z ≫ T)
      (nerveMap (kFlatTensorRight (lineComplex M hM)) ≫ h.modelLocalization Z) := by
  have := h.quasicategory_derivedQCoh Z
  have := (nerveQCat (isKFlatQuasicoherent Z.obj.left).FullSubcategory).property
  obtain ⟨T', hT', hTT'⟩ := hT
  obtain ⟨a, ha⟩ :=
    h.exists_edge_of_isSheafInDegree (Iso.refl M) hc (h.isSheafInDegree_single hM 0)
  let Q := lineComplex M hM
  let l := h.modelLocalization Z
  have h₁ : AreNaturallyEquivalent (l ≫ lift (𝟙 _) (SSet.const c) ≫ T')
      (lift l (SSet.const (l.app (op ⦋0⦌) (nerveEquiv.symm Q))) ≫ T') := by
    rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    exact (Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_refl l)
      (areNaturallyEquivalent_const_of_edge a ha)).comp_right T'
  let G : (isKFlatQuasicoherent Z.obj.left).FullSubcategory ⥤
      (isKFlatQuasicoherent Z.obj.left).FullSubcategory ×
        (isKFlatQuasicoherent Z.obj.left).FullSubcategory :=
    Functor.prod' (𝟭 _) ((Functor.const _).obj Q)
  have h₂ := (hT'.areNaturallyEquivalent_modelLocalization h).comp_left (nerveMap G)
  have e : nerveMap G ≫ h.pairLocalization Z =
      lift l (SSet.const (l.app (op ⦋0⦌) (nerveEquiv.symm Q))) := by
    rw [comp_lift]
    exact congrArg₂ lift rfl ((congrArg (· ≫ l) (nerveMap_const Q)).trans (SSet.const_comp _ _))
  rw [← Category.assoc, e] at h₂
  have key : ∀ {A B D : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} D]
      (F₁ : A ⥤ B) (F₂ : B ⥤ D), nerveMap F₁ ≫ nerveMap F₂ = nerveMap (F₁ ⋙ F₂) :=
    fun _ _ => rfl
  have e₂ : nerveMap G ≫ nerveMap (kFlatTensor Z.obj.left) ≫ l =
      nerveMap (kFlatTensorRight Q) ≫ l :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ l) (key G (kFlatTensor Z.obj.left)))
  rw [e₂] at h₂
  exact ((hTT'.comp_left l).trans h₁).trans h₂

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open AlgebraicGeometry AlgebraicGeometry.Scheme SatakeTheory.RankOne.AlgebraicGeometry.Scheme

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {E : SSet.{u + 1}} {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}
  (h : IsDerivedQCohFamily P L q) {X Y Z : P.FullSubcategory} {p : Z ⟶ X} {f : Z ⟶ Y}
  [X.obj.left.IsSeparated] [Y.obj.left.IsSeparated] [Z.obj.left.IsSeparated]
  [CompactSpace X.obj.left] [CompactSpace Y.obj.left] [CompactSpace Z.obj.left]
  [QuasiCompact p.hom.left] [QuasiSeparated p.hom.left] [QuasiCompact f.hom.left]
  [QuasiSeparated f.hom.left] {M : Z.obj.left.Modules} [M.IsQuasicoherent]
  {ι : Type} [LinearOrder ι] [Fintype ι] {V : ι → Z.obj.left.Opens}
  [∀ s : Finset ι, QuasiCompact (s.inf V).ι]
  [HasDerivedCategory.{w₁} (Scheme.Modules.qcProp X.obj.left).FullSubcategory]
  [HasDerivedCategory.{w₂} (Scheme.Modules.qcProp Y.obj.left).FullSubcategory]
  [CochainComplex.MapsQuasiIsos (mukaiTransform p.hom M f.hom.left V)]

include h in
/-- **If the integral functor of a line bundle is an equivalence, the transform with it induces
an equivalence of derived categories of quasi-coherent modules.** -/
theorem isEquivalence_descend_mukaiTransform_of_family (hflat : Flat p.hom.left)
    (hM : M.IsInvertible)
    (hVf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.obj.left.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf V ⊓ f.hom.left ⁻¹ᵁ W))
    (hVcov : ⨆ i, V i = ⊤) {Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y}
    {c : (familyValue q Z : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M 0 c)
    (hΦ : IsFamilyIntegral q p f c Φ) (he : InfinityCat.IsEquivalence Φ) :
    (CochainComplex.descend (mukaiTransform p.hom M f.hom.left V)).IsEquivalence := by
  obtain ⟨F, T, R, hF, hT, ⟨G, hqY, hqZ, hG, ⟨adj⟩⟩, hcomp⟩ := hΦ
  have hqX := h.quasicategory_derivedQCoh X
  exact isEquivalence_descend_mukaiTransform hflat hM (isKFlatQuasicoherent_single hM 0) hVf hVcov
    (DX := ⟨_, hqX⟩) (DY := ⟨_, hqY⟩) (DZ := ⟨_, hqZ⟩)
    (locX := ObjectProperty.homMk (h.modelLocalization X))
    (locY := ObjectProperty.homMk (h.modelLocalization Y))
    (locZ := ObjectProperty.homMk (h.modelLocalization Z))
    (h.isLocalizationAt_modelLocalization X) (h.isLocalizationAt_modelLocalization Y)
    (h.isLocalizationAt_modelLocalization Z) (Lp := ObjectProperty.homMk F)
    (T := ObjectProperty.homMk T) (hF.areNaturallyEquivalent_modelLocalization h)
    (areNaturallyEquivalent_tensorWith_lineComplex h hM hc hT)
    (hG.areNaturallyEquivalent_modelLocalization h) adj
    (he.of_areNaturallyEquivalent hcomp)

end SatakeTheory.RankOne.ClassicalLanglands

end
