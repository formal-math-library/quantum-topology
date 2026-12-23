import Canon.Lemmas.MainEquivalence.Isogeny.NodeProjections
import Canon.Lemmas.MainEquivalence.Kunneth.BundleExtensions
import Canon.Lemmas.MainEquivalence.Kunneth.PairTransfer

/-!
# Relative determinants of products with a fixed bundle

Let the Lie algebra of a product of two groups be the sum of those of the factors.  The products of
the bundles of a chain of modifications for the first group with one bundle of the second have the
same relative determinants as the chain.

## Main definitions

* `MainEquivalence.ChainBundles.leftProjection`: the maps of products to their first factors.
* `MainEquivalence.ChainBundles.sectionsRetraction`: the projections of their adjoint sections.
* `MainEquivalence.LieProduct.detExtension`: the isomorphisms of relative determinants.

## Main results

* `MainEquivalence.LieProduct.isRunPushed_runDet_iff`: they are compatible with all maps of products
  over maps of the first factors.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsStatement LanglandsSpectral FactorisationOperation
open AlgebraicGeometry.SchemeTorsor (MapOver PairMaps)

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

namespace AlgebraicGeometry.SchemeTorsor.PairMaps

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {ι₁ : H₁ →ₐc[k] H} {ι₂ : H₂ →ₐc[k] H}
  {Y Z : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor (hopfGroup k H) Y}
  {E : SchemeTorsor (hopfGroup k H₁) Y} {P : SchemeTorsor (hopfGroup k H₂) Z} {y : Y ⟶ Z}
  (T : PairMaps (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) F E P y)

/-- The map to the first factor. -/
def alongLeft : TorsorMapAlong ι₁ F E where
  hom := T.left
  hom_proj := T.left_proj
  act_hom := T.act_left

/-- The map to the inverse image of the second factor. -/
def alongRight : TorsorMapAlong ι₂ F (P.pullback y) :=
  let r : F.tot ⟶ (P.pullback y).tot :=
    (P.isPullback_pullbackFst y).lift T.right F.proj T.right_proj
  have hr : r ≫ (P.pullback y).proj = F.proj := (P.isPullback_pullbackFst y).lift_snd _ _ _
  have hr' : r ≫ P.pullbackFst y = T.right := (P.isPullback_pullbackFst y).lift_fst _ _ _
  { hom := r
    hom_proj := hr
    act_hom := by
      apply (P.isPullback_pullbackFst y).hom_ext
      · rw [Category.assoc, hr', T.act_right, Category.assoc, act_pullbackFst, comp_lift_assoc,
          lift_fst_assoc, lift_snd, Category.assoc, hr']
      · rw [Category.assoc, hr, F.act_proj, Category.assoc, (P.pullback y).act_proj,
          lift_fst_assoc, Category.assoc, hr] }

theorem alongRight_pullbackFst : T.alongRight.hom ≫ P.pullbackFst y = T.right :=
  (P.isPullback_pullbackFst y).lift_fst _ _ _

variable [IsIso (lift (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)))]
  {Y' : Over (Spec (CommRingCat.of k))} {F' : SchemeTorsor (hopfGroup k H) Y'}
  {E' : SchemeTorsor (hopfGroup k H₁) Y'} {y' : Y' ⟶ Z}
  (T' : PairMaps (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) F' E' P y')
  {f : Y' ⟶ Y} (hf : f ≫ y = y') (m : MapOver f E' E)

/-- Maps of products of maps of the first factors are compatible with the maps to the second. -/
theorem mapOver_alongRight : (mapOver T T' hf m).hom ≫ T.alongRight.hom = T'.alongRight.hom ≫
    ((MapOver.ofPullback P y).lift (.ofPullback P y') f hf).hom := by
  apply (P.isPullback_pullbackFst y).hom_ext
  · rw [Category.assoc, Category.assoc, alongRight_pullbackFst, mapOver_right]
    refine T'.alongRight_pullbackFst.symm.trans (congrArg (_ ≫ ·) ?_)
    exact (MapOver.lift_hom_fst (MapOver.ofPullback P y) (.ofPullback P y') f hf).symm
  · rw [Category.assoc, Category.assoc, T.alongRight.hom_proj, (mapOver T T' hf m).isPullback.w,
      (MapOver.isPullback _).w]
    exact congrArg (· ≫ f) T'.alongRight.hom_proj.symm

end AlgebraicGeometry.SchemeTorsor.PairMaps

namespace MainEquivalence

section Discs

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {ι₁ : H₁ →ₐc[k] H} {ι₂ : H₂ →ₐc[k] H} (p : LieProduct ι₁ ι₂)
  {X Z : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {P : SchemeTorsor (hopfGroup k H₂) Z}
  {D D' : PuncturedDiscData X} {f : D ⟶ D'}
  {y : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ Z}
  {y' : testScheme (PuncturedDiscData.functionsFunctor.obj D') ⟶ Z}
  {F F₀ : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {E E₀ : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {F' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {E' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  (T : PairMaps (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) F E P y)

include p

/-- Adjoint sections of the first factor are images of those of the product. -/
theorem surjective_sectionsAlong_alongLeft : Function.Surjective (sectionsAlong T.alongLeft) :=
  fun t => (exists_sectionsAlong_eq p T.alongLeft T.alongRight t 0).imp fun _ h => h.1

variable [IsIso (lift (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)))]
  (T₀ : PairMaps (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) F₀ E₀ P y)
  (T' : PairMaps (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) F' E' P y')
  (hf : testHom (PuncturedDiscData.functionsFunctor.map f) ≫ y = y')
  (m : MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) E' E)
  (m₀ : MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) E' E₀)

/-- A section of the first factor that agrees with the image of a section of a product lifts to a
section of a second product with the same second factor that agrees with it. -/
theorem exists_sectionsAlong_alongLeft_eq (s : DiscSections D F) (t : DiscSections D E₀)
    (e : DiscSections.pullback f m (sectionsAlong T.alongLeft s) = DiscSections.pullback f m₀ t) :
    ∃ s' : DiscSections D F₀, sectionsAlong T₀.alongLeft s' = t ∧
      DiscSections.pullback f (T.mapOver T' hf m) s =
        DiscSections.pullback f (T₀.mapOver T' hf m₀) s' :=
  exists_pullback_eq_of_component p T.alongLeft T.alongRight T₀.alongLeft T₀.alongRight
    T'.alongLeft T'.alongRight (T.mapOver T' hf m) m
    ((MapOver.ofPullback P y).lift (.ofPullback P y') _ hf) (T₀.mapOver T' hf m₀) m₀
    (T.mapOver_left T' hf m) (T.mapOver_alongRight T' hf m) (T₀.mapOver_left T' hf m₀)
    (T₀.mapOver_alongRight T' hf m₀) s t e

end Discs

variable {k : Type u} [Field k] [IsAlgClosed k] {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R R' : CommAlgCat.{u} k}

namespace ChainBundles

section

variable {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H) (X ⊗ testScheme R)}
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}
  (T : ChainBundles 𝓔 A a) (S : ChainBundles 𝓔 B b)

/-- The bundles of the second group, without the relation to those of the first. -/
@[reducible] def nodeBundles : NodeBundles H A :=
  ⟨T.torsor, T.restrict, T.restrict_refl, T.restrict_trans⟩

/-- The maps of the bundles over a map of chains. -/
@[reducible] def homOver (f : ChainPoint.Hom A B) (h : a ≫ f.map = b) :
    NodeBundles.HomOver T.nodeBundles S.nodeBundles f :=
  ⟨mapTorsor T S f h, mapTorsor_natural T S f h⟩

end

variable {ι₁ : H₁ →ₐc[k] H} {ι₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)))]
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}
  (T : ChainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) P) A a)
  (S : ChainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) P) B b)

/-- The maps of the product at a node to its factors. -/
abbrev pairs (n : ChainNode A.operation) : PairMaps (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) (T.torsor n) (A.torsor n) P (nodePoint A a n) :=
  T.along n

/-- **The maps of products to their first factors.** -/
def leftProjection : NodeProjection ι₁ T.nodeBundles where
  along n := (T.pairs n).alongLeft
  restrict_along {n n'} h :=
    (T.pairs n).mapOver_left (T.pairs n') (functionsTestHom_nodePoint A a h) (A.restrict h)

/-- The maps of products lie over those of the first factors. -/
theorem mapTorsor_leftProjection (f : ChainPoint.Hom A B) (h : a ≫ f.map = b)
    (n : ChainNode B.operation) :
    (mapTorsor T S f h n).hom ≫ (T.leftProjection.along (n.lift f.operation)).hom =
      (S.leftProjection.along n).hom ≫ (f.torsor n).hom :=
  (T.pairs (n.lift f.operation)).mapOver_left (S.pairs n) (liftDiscHom_nodePoint f h n) (f.torsor n)

variable [Algebra.FiniteType k H] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  (p : LieProduct ι₁ ι₂)

include p in
/-- A section of the first factor that agrees with the image of a section of the product at another
node lifts to a section that agrees with it. -/
theorem exists_sections_leftProjection_eq {L : Set (Label A.operation)}
    {n n' m : ChainNode A.operation} (h : n.around L ≤ m) (h' : n'.around L ≤ m)
    (s : T.chain.SectionsOn L n) (t : A.SectionsOn L n')
    (e : DiscSections.pullback (ChainNode.discHom A.disjoint h) (A.restrict h)
        (T.leftProjection.sections L n s) =
      DiscSections.pullback (ChainNode.discHom A.disjoint h') (A.restrict h') t) :
    ∃ s' : T.chain.SectionsOn L n', T.leftProjection.sections L n' s' = t ∧
      DiscSections.pullback (ChainNode.discHom A.disjoint h) (T.restrict h) s =
        DiscSections.pullback (ChainNode.discHom A.disjoint h') (T.restrict h') s' :=
  exists_sectionsAlong_alongLeft_eq p
    (f := (ChainNode.discHom A.disjoint h : A.discOn L ⟶ m.disc A.points)) (T.pairs (n.around L))
    (T.pairs (n'.around L)) (T.pairs m) (functionsTestHom_nodePoint A a h) (A.restrict h)
    (A.restrict h') s t e

/-- **The projections of the adjoint sections of products** to those of the first factors. -/
def sectionsRetraction : SectionsRetraction T.nodeBundles where
  map := T.leftProjection.sections
  surjective_map L n := surjective_sectionsAlong_alongLeft p (T.pairs (n.around L))
  sectionsRestrict_map := T.leftProjection.sectionsRestrict_sections
  mem_agreeing := T.leftProjection.mem_agreeing
  exists_snd h s t e :=
    T.exists_sections_leftProjection_eq p h.around_le (ChainNode.around_le_offPoints _ _) s t e
  exists_fst h t s e :=
    have ⟨t', ht, h⟩ := T.exists_sections_leftProjection_eq p (ChainNode.around_le_offPoints _ _)
      h.around_le t s e.symm
    ⟨t', ht, h.symm⟩

theorem map_sectionsRetraction : (T.sectionsRetraction p).map = T.leftProjection.sections := by
  delta sectionsRetraction
  with_reducible exact rfl

end ChainBundles

namespace LieProduct

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum H₁)]
  [Algebra.FiniteType k H] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {ι₁ : H₁ →ₐc[k] H} {ι₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)))]
  (p : LieProduct ι₁ ι₂) (hH₁ : IsReductive k H₁) (hH : IsReductive k H)
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {P' : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R')}
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R' ⟶ B.algebra}
  (T : ChainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) P) A a)
  (S : ChainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) P') B b)

/-- The relative determinant of a run, as that of the products. -/
def runDet (D : RootSet A.operation) : A.RunDet D ≃ₗ[A.algebra] T.chain.RunDet D := by
  with_reducible exact (T.sectionsRetraction p).runDet hH₁ hH D

/-- **Pushes of relative determinants along maps of products over maps of the first factors** are
those of the first factors, also for products with two different bundles. -/
theorem isRunPushed_runDet_iff {f : ChainPoint.Hom A B}
    (F : NodeBundles.HomOver T.nodeBundles S.nodeBundles f)
    (hF : ∀ n, (F.torsor n).hom ≫ (T.leftProjection.along (n.lift f.operation)).hom =
      (S.leftProjection.along n).hom ≫ (f.torsor n).hom) {D : RootSet A.operation}
    {D' : RootSet B.operation} (h : RootSet.IsComap f.operation D D') {ω : A.RunDet D}
    {ω' : B.RunDet D'} :
    ChainPoint.IsRunPushed F.hom h (p.runDet hH₁ hH T D ω) (p.runDet hH₁ hH S D' ω') ↔
      ChainPoint.IsRunPushed f h ω ω' := by
  delta runDet
  with_reducible_and_instances
    exact NodeProjection.isRunPushed_runDet_iff hH₁ hH (T.map_sectionsRetraction p)
      (S.map_sectionsRetraction p) F hF h

variable (P) in
/-- **The relative determinants of products with a fixed bundle** are those of the first factors. -/
def detExtension : DetExtension.{u, w} (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) P) where
  runDet T D := by with_reducible exact p.runDet hH₁ hH T D
  isRunPushed_iff T S f hf D D' h ω ω' := by
    delta ChainBundles.map
    with_reducible_and_instances
      exact p.isRunPushed_runDet_iff hH₁ hH T S (T.homOver S f hf)
        (T.mapTorsor_leftProjection S f hf) h
  isRunComposite_iff T D₁ D₂ D₃ h ω₁ ω₂ ω₃ := by
    delta runDet
    with_reducible_and_instances
      exact (T.sectionsRetraction p).isRunComposite_runDet_iff hH₁ hH h

end LieProduct

end MainEquivalence
