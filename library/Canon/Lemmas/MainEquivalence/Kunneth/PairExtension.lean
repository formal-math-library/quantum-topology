import Canon.Lemmas.MainEquivalence.Kunneth.BundleExtensions
import Canon.Lemmas.MainEquivalence.Kunneth.PairLines
import Canon.Lemmas.MainEquivalence.Kunneth.PairTransfer

/-!
# Lines at the cuts of products with a fixed bundle

The bundles on the curve at the cuts of a chain of modifications for a product of two groups are the
products of those for the first group with the fixed bundle of the second one, so the lines there
are those for the first group.

## Main definitions

* `MainEquivalence.cutPair`: the bundle at a cut as a product.
* `MainEquivalence.pairLineExtension`: the comparison of the lines at the cuts.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori

namespace AlgebraicGeometry.SchemeTorsor.PairMaps

variable {B : Scheme.{u}} {G G₁ G₂ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂]
  {Y Y' U U' Z : Over B} {π₁ : G ⟶ G₁} {π₂ : G ⟶ G₂} {F : SchemeTorsor G Y} {E : SchemeTorsor G₁ Y}
  {P : SchemeTorsor G₂ Z} {y : Y ⟶ Z} {F' : SchemeTorsor G Y'} {E' : SchemeTorsor G₁ Y'}
  {y' : Y' ⟶ Z} (T : PairMaps π₁ π₂ F E P y) (T' : PairMaps π₁ π₂ F' E' P y') {f : Y' ⟶ Y}

section Restrict

variable {e : MapOver f F' F} {m : MapOver f E' E} {j : U ⟶ Y} {j' : U' ⟶ Y'} {z : U ⟶ Z}
  {z' : U' ⟶ Z} (hz : j ≫ y = z) (hz' : j' ≫ y' = z') (fU : U' ⟶ U) (hU : fU ≫ j = j' ≫ f)

/-- The first component of an inverse image. -/
@[reassoc]
theorem pullback_left_fst :
    (T.pullback j hz).left ≫ E.pullbackFst j = F.pullbackFst j ≫ T.left :=
  (E.isPullback_pullbackFst j).lift_fst _ _ _

/-- Restrictions of maps of products keep the first component. -/
theorem restrict_left (h : e.hom ≫ T.left = T'.left ≫ m.hom) :
    (e.restrict fU hU).hom ≫ (T.pullback j hz).left =
      (T'.pullback j' hz').left ≫ (m.restrict fU hU).hom := by
  refine (E.isPullback_pullbackFst j).hom_ext ?_ ?_
  · rw [Category.assoc, pullback_left_fst, e.restrict_hom_fst_assoc, h, Category.assoc,
      m.restrict_hom_fst, pullback_left_fst_assoc]
  · rw [Category.assoc, (T.pullback j hz).left_proj, e.restrict_hom_proj, Category.assoc,
      m.restrict_hom_proj, (T'.pullback j' hz').left_proj_assoc]

/-- Restrictions of maps of products keep the second component. -/
theorem restrict_right (h : e.hom ≫ T.right = T'.right) :
    (e.restrict fU hU).hom ≫ (T.pullback j hz).right = (T'.pullback j' hz').right :=
  (e.restrict_hom_fst_assoc fU hU _).trans (congrArg (F'.pullbackFst j' ≫ ·) h)

end Restrict

variable {Y'' : Over B} {F'' : SchemeTorsor G Y''} {E'' : SchemeTorsor G₁ Y''} {y'' : Y'' ⟶ Z}
  (T'' : PairMaps π₁ π₂ F'' E'' P y'') {g : Y'' ⟶ Y'} {l : Y'' ⟶ Y} [IsMonHom π₁] [IsMonHom π₂]
  [IsIso (lift π₁ π₂)] (hf : f ≫ y = y') (hg : g ≫ y' = y'') (w : g ≫ f = l) (m : MapOver f E' E)
  (n : MapOver g E'' E')

/-- The first component of a composite of maps of products. -/
theorem compOver_left : ((mapOver T' T'' hg n).compOver (mapOver T T' hf m) w).hom ≫ T.left =
    T''.left ≫ (n.compOver m w).hom := by
  change ((mapOver T' T'' hg n).hom ≫ (mapOver T T' hf m).hom) ≫ T.left = T''.left ≫ n.hom ≫ m.hom
  rw [Category.assoc, mapOver_left, mapOver_left_assoc]

/-- The second component of a composite of maps of products. -/
theorem compOver_right : ((mapOver T' T'' hg n).compOver (mapOver T T' hf m) w).hom ≫ T.right =
    T''.right := by
  change ((mapOver T' T'' hg n).hom ≫ (mapOver T T' hf m).hom) ≫ T.right = T''.right
  rw [Category.assoc, mapOver_right, mapOver_right]

end AlgebraicGeometry.SchemeTorsor.PairMaps

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

/-- The whole curve in the part of a cut, over the base. -/
theorem wholeCurve_domainPoint [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {A : GlobalChain.{u, w} X G} {a : R ⟶ A.algebra} (c : GlobalCut A.operation) :
    c.1.wholeCurve A.points c.2 ≫ domainPoint A a c.1 = X ◁ testHom a := by
  rw [domainPoint, GlobalNode.wholeCurve_ι_assoc]

variable {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  [IsMonHom (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))] [IsMonHom (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H))]
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]

variable (φ₁ φ₂ P) in
/-- Products with a fixed bundle, for a product of affine groups given on functions. -/
abbrev hopfTransfer : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H) (X ⊗ testScheme R) :=
  productTransfer (G₂ := hopfGroup k H₂) (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P

variable [IsSmoothProjectiveCurve X.hom]

/-- **The bundle at a cut is a product.** -/
def cutPair {A : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra}
    (T : CurveBundles (hopfTransfer φ₁ φ₂ P) A a) (c : GlobalCut A.operation) :
    BundlePair φ₁ φ₂ P a (A.cutBundle c.1 c.2).torsor (T.chain.cutBundle c.1 c.2).torsor :=
  PairMaps.pullback (T.along c.1) (c.1.wholeCurve A.points c.2) (wholeCurve_domainPoint c)

variable [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {L : StackLine (bunStack X (hopfGroup k H))}
  (i : StackLine.Iso ((L₁.pullback (bunHopfMap X φ₁)).tensor (L₂.pullback (bunHopfMap X φ₂))) L)
  {s : bunLine L₂ ⟨R, P⟩} (hs : Submodule.span R {s} = ⊤)

/-- The comparison of the lines at the cuts commutes with maps of chains. -/
theorem map_cutPair_line {A B : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra}
    {b : R ⟶ B.algebra} (T : CurveBundles (hopfTransfer φ₁ φ₂ P) A a)
    (S : CurveBundles (hopfTransfer φ₁ φ₂ P) B b) (f : GlobalChain.Hom A B) (hf : a ≫ f.map = b)
    {D : GlobalCut A.operation} {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation)
    (x : bunLine L₁ (A.cutBundle D.1 D.2)) :
    L.map (GlobalChain.cutMap (T.map S f hf) h) ((cutPair T D).line i hs x) =
      (cutPair S c).line i hs (L₁.map (GlobalChain.cutMap f h) x) :=
  BundlePair.map_line (b := f.map)
    (((CurveBundles.mapTorsor T S f hf c.1).compOver (T.restrict h) rfl).restrict _
      (GlobalChain.fromCurve_cutMap f h))
    (((f.torsor c.1).compOver (A.restrict h) rfl).restrict _
      (GlobalChain.fromCurve_cutMap f h)) i hs hf
    (PairMaps.restrict_left _ _ (wholeCurve_domainPoint D) (wholeCurve_domainPoint c) _ _
      (PairMaps.compOver_left (T.along D.1) (T.along (c.1.lift f.operation)) (S.along c.1)
        (restrictDomain_domainPoint A a h) (liftDomain_domainPoint f hf c.1) rfl _ _))
    (PairMaps.restrict_right _ _ (wholeCurve_domainPoint D) (wholeCurve_domainPoint c) _ _
      (PairMaps.compOver_right (T.along D.1) (T.along (c.1.lift f.operation)) (S.along c.1)
        (restrictDomain_domainPoint A a h) (liftDomain_domainPoint f hf c.1) rfl _ _)) x

/-- **Products with a fixed bundle keep the lines at the cuts.** -/
def pairLineExtension [IsAlgClosed k] [Algebra.FiniteType k H] :
    LineExtension.{u, w} (hopfTransfer φ₁ φ₂ P) L₁ L where
  cutLine T c := (cutPair T c).line i hs
  map_cutLine T S f hf _ _ h x := map_cutPair_line i hs T S f hf h x

end MainEquivalence

end
