import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.BundlePairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FamilyPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Zigzags

/-!
# Zigzags between chains of loops and graphs

Chains of loops whose levels are given map to the families of their graphs up to jets, and families
of graphs are points of products of the spaces of graphs.  These are the two roofs of a zigzag that
joins the chains with the products.

## Main definitions

* `SatakeTheory.deRhamZigzag`, `SatakeTheory.deRhamZigzagMap`: zigzags of classical prestacks.
* `SatakeTheory.OneLabel.loopZigzag`: from chains over families of graphs up to jets to products, with
  `SatakeTheory.OneLabel.loopEdge` to the zigzag `SatakeTheory.OneLabel.edgeZigzag` of one loop.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake DerivedGeometry
  Opposite

open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap deRhamMap restrictPoints
  restrictPointsι restrictPointsLift)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)
open DerivedGeometry.Prestack (schemeDeRham)
open LanglandsTheory (deRhamMap_comp_eq)

namespace SatakeTheory

section

variable {k : Type u} [CommRing k] {S T M S' T' : ClassicalPrestack k}
  {S₁ T₁ M₁ S₁' T₁' S₂ T₂ M₂ S₂' T₂' : ClassicalPrestack k}

/-- The zigzag of de Rham prestacks of four functors. -/
@[reducible] def deRhamZigzag (F : S.toBasedCategory ⥤ᵇ T.toBasedCategory)
    (G : S.toBasedCategory ⥤ᵇ M.toBasedCategory) (F' : S'.toBasedCategory ⥤ᵇ M.toBasedCategory)
    (G' : S'.toBasedCategory ⥤ᵇ T'.toBasedCategory) : Zigzag T.deRham T'.deRham where
  top := _
  mid := _
  top' := _
  fst := deRhamMap F
  snd := deRhamMap G
  fst' := deRhamMap F'
  snd' := deRhamMap G'

/-- Composites of maps of functors, on prestacks. -/
theorem ofFunctorMap_comp_eq {A B D : CommAlgCat.{u} k ⥤ Type u} {α : A ⟶ B}
    {β : B ⟶ D} {γ : A ⟶ D} (e : α ≫ β = γ) :
    (ofFunctorMap α).comp (ofFunctorMap β) = ofFunctorMap γ := by
  subst e
  rfl

variable {F : S.toBasedCategory ⥤ᵇ T.toBasedCategory} {G : S.toBasedCategory ⥤ᵇ M.toBasedCategory}
  {F' : S'.toBasedCategory ⥤ᵇ M.toBasedCategory} {G' : S'.toBasedCategory ⥤ᵇ T'.toBasedCategory}
  {F₁ : S₁.toBasedCategory ⥤ᵇ T₁.toBasedCategory} {G₁ : S₁.toBasedCategory ⥤ᵇ M₁.toBasedCategory}
  {F₁' : S₁'.toBasedCategory ⥤ᵇ M₁.toBasedCategory}
  {G₁' : S₁'.toBasedCategory ⥤ᵇ T₁'.toBasedCategory}
  {F₂ : S₂.toBasedCategory ⥤ᵇ T₂.toBasedCategory} {G₂ : S₂.toBasedCategory ⥤ᵇ M₂.toBasedCategory}
  {F₂' : S₂'.toBasedCategory ⥤ᵇ M₂.toBasedCategory}
  {G₂' : S₂'.toBasedCategory ⥤ᵇ T₂'.toBasedCategory}

/-- Functors to some of the points, followed by functors on all of them. -/
theorem eq_restrictPointsLift_comp {A : S.toBasedCategory ⥤ᵇ T'.toBasedCategory}
    {L : T.toBasedCategory ⥤ᵇ M.toBasedCategory} {Q : M.toBasedCategory ⥤ᵇ T'.toBasedCategory}
    (e : A = F.comp (L.comp Q)) {P : ObjectProperty T.obj}
    {hP : ∀ {a b : T.obj}, (a ⟶ b) → P a → P b} (h : ∀ b, P (F.obj b)) :
    A = (restrictPointsLift (hP := hP) F h).comp (((restrictPointsι T P hP).comp L).comp Q) :=
  e

/-- Equal composites of functors, on de Rham prestacks. -/
theorem deRhamMap_square {s : S.toBasedCategory ⥤ᵇ S₁.toBasedCategory}
    {t : T.toBasedCategory ⥤ᵇ T₁.toBasedCategory} (h : F.comp t = s.comp F₁) :
    deRhamMap F ≫ deRhamMap t = deRhamMap s ≫ deRhamMap F₁ :=
  (deRhamMap_comp_eq _ _).trans ((congrArg deRhamMap h).trans (deRhamMap_comp_eq _ _).symm)

/-- Maps between zigzags of de Rham prestacks. -/
def deRhamZigzagMap (s : S.toBasedCategory ⥤ᵇ S₁.toBasedCategory)
    (t : T.toBasedCategory ⥤ᵇ T₁.toBasedCategory) (m : M.toBasedCategory ⥤ᵇ M₁.toBasedCategory)
    (s' : S'.toBasedCategory ⥤ᵇ S₁'.toBasedCategory)
    (t' : T'.toBasedCategory ⥤ᵇ T₁'.toBasedCategory) (h : F.comp t = s.comp F₁)
    (h₁ : G.comp m = s.comp G₁) (h' : F'.comp m = s'.comp F₁') (h₁' : G'.comp t' = s'.comp G₁') :
    (deRhamZigzag F G F' G').Hom (deRhamZigzag F₁ G₁ F₁' G₁') (deRhamMap t) (deRhamMap t') where
  top := deRhamMap s
  mid := deRhamMap m
  top' := deRhamMap s'
  fst := deRhamMap_square h
  snd := deRhamMap_square h₁
  fst' := deRhamMap_square h'
  snd' := deRhamMap_square h₁'

/-- Composites of maps between zigzags of de Rham prestacks. -/
theorem deRhamZigzagMap_comp {s : S.toBasedCategory ⥤ᵇ S₁.toBasedCategory}
    {t : T.toBasedCategory ⥤ᵇ T₁.toBasedCategory} {m : M.toBasedCategory ⥤ᵇ M₁.toBasedCategory}
    {s' : S'.toBasedCategory ⥤ᵇ S₁'.toBasedCategory}
    {t' : T'.toBasedCategory ⥤ᵇ T₁'.toBasedCategory} {h : F.comp t = s.comp F₁}
    {h₁ : G.comp m = s.comp G₁} {h' : F'.comp m = s'.comp F₁'} {h₁' : G'.comp t' = s'.comp G₁'}
    {s₁ : S₁.toBasedCategory ⥤ᵇ S₂.toBasedCategory} {t₁ : T₁.toBasedCategory ⥤ᵇ T₂.toBasedCategory}
    {m₁ : M₁.toBasedCategory ⥤ᵇ M₂.toBasedCategory}
    {s₁' : S₁'.toBasedCategory ⥤ᵇ S₂'.toBasedCategory}
    {t₁' : T₁'.toBasedCategory ⥤ᵇ T₂'.toBasedCategory} {h₂ : F₁.comp t₁ = s₁.comp F₂}
    {h₃ : G₁.comp m₁ = s₁.comp G₂} {h₂' : F₁'.comp m₁ = s₁'.comp F₂'}
    {h₃' : G₁'.comp t₁' = s₁'.comp G₂'} {s₂ : S.toBasedCategory ⥤ᵇ S₂.toBasedCategory}
    {t₂ : T.toBasedCategory ⥤ᵇ T₂.toBasedCategory} {m₂ : M.toBasedCategory ⥤ᵇ M₂.toBasedCategory}
    {s₂' : S'.toBasedCategory ⥤ᵇ S₂'.toBasedCategory}
    {t₂' : T'.toBasedCategory ⥤ᵇ T₂'.toBasedCategory} {h₄ : F.comp t₂ = s₂.comp F₂}
    {h₅ : G.comp m₂ = s₂.comp G₂} {h₄' : F'.comp m₂ = s₂'.comp F₂'}
    {h₅' : G'.comp t₂' = s₂'.comp G₂'} (es : s.comp s₁ = s₂) (et : t.comp t₁ = t₂)
    (em : m.comp m₁ = m₂) (es' : s'.comp s₁' = s₂') (et' : t'.comp t₁' = t₂') :
    Zigzag.IsComp (deRhamZigzagMap s t m s' t' h h₁ h' h₁')
      (deRhamZigzagMap s₁ t₁ m₁ s₁' t₁' h₂ h₃ h₂' h₃')
      (deRhamZigzagMap s₂ t₂ m₂ s₂' t₂' h₄ h₅ h₄' h₅') :=
  ⟨Roof.Hom.ext ((deRhamMap_comp_eq _ _).trans (congrArg deRhamMap es))
      ((deRhamMap_comp_eq _ _).trans (congrArg deRhamMap et))
      ((deRhamMap_comp_eq _ _).trans (congrArg deRhamMap em)),
    Roof.Hom.ext ((deRhamMap_comp_eq _ _).trans (congrArg deRhamMap es'))
      ((deRhamMap_comp_eq _ _).trans (congrArg deRhamMap em))
      ((deRhamMap_comp_eq _ _).trans (congrArg deRhamMap et'))⟩

end

namespace OneLabel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [IsDomain H] {ρ : MatrixRealisation k H}

variable (ρ) in
/-- The graphs in the locus of loops. -/
def inGraphLocus (a b : ℕ) : ObjectProperty
    (ofFunctor ((Scheme.schemePoints (.of k)).obj (graphAmbient ρ a b))).obj :=
  fun x => pointRange x ⊆ graphLocus ρ a b

omit [IsAlgClosed k] [Algebra.Smooth k H] [IsDomain H] in
/-- Maps keep the locus of loops. -/
theorem inGraphLocus_of_hom {a b : ℕ}
    {x y : (ofFunctor ((Scheme.schemePoints (.of k)).obj (graphAmbient ρ a b))).obj} (f : x ⟶ y)
    (h : inGraphLocus ρ a b x) : inGraphLocus ρ a b y :=
  (pointRange_subset f).trans h

variable (ρ) in
/-- The graphs in the locus of loops. -/
@[reducible] def graphRange (a b : ℕ) : ClassicalPrestack k :=
  restrictPoints _ (inGraphLocus ρ a b) inGraphLocus_of_hom

variable (ρ) in
/-- The lattices of the graphs in the locus of loops. -/
@[reducible] def rangeLattice (a b : ℕ) : (graphRange ρ a b).toBasedCategory ⥤ᵇ
    (ofFunctor ((Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient b k))).toBasedCategory :=
  (restrictPointsι _ (inGraphLocus ρ a b) inGraphLocus_of_hom).comp
    (ofFunctorMap ((Scheme.schemePoints (.of k)).map (graphLattice ρ a b)))

variable (ρ) in
/-- The zigzag from loops over their lattices up to jets to graphs. -/
@[reducible] def edgeZigzag (a b : ℕ) :
    Zigzag (loopPrestack k H (Fin 2)).deRham ((schemeDeRham k).obj (graphAmbient ρ a b)) :=
  deRhamZigzag (restrictPointsι (loopPrestack k H (Fin 2)) (ofLevel
    (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ b 0 1) ofLevel_of_hom)
    (levelWindow _ ρ 0 1 le_rfl)
    ((rangeLattice ρ a b).comp (quotientAtlas (A := jetsOnWindows ρ b le_rfl) (Iso.refl _)))
    (restrictPointsι _ (inGraphLocus ρ a b) inGraphLocus_of_hom)

variable {I J : Type} [Preorder I] [Preorder J] {l : I → ℕ} (hl : Antitone l)
  (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)
  {Y Y' : Over (Spec (CommRingCat.of k))}

/-- The zigzag from chains of loops over families of graphs up to jets to a scheme with points from
families. -/
@[reducible] def loopZigzag (N : (graphFamilies ρ hl).space ⟶ (Scheme.schemePoints (.of k)).obj Y) :
    Zigzag (loopPrestack k H I).deRham ((schemeDeRham k).obj Y) :=
  deRhamZigzag (restrictPointsι (loopPrestack k H I) (hasLevels ρ l) hasLevels_of_hom)
    (chainFamilies hl hρ) (actedAtlas (graphFamilies ρ hl)) (ofFunctorMap N)

variable {N : (graphFamilies ρ hl).space ⟶ (Scheme.schemePoints (.of k)).obj Y}

/-- The loop between two bundles, and its graph. -/
def loopEdge {i j : I} (h : i < j) (q : Y ⟶ graphAmbient ρ (l j) (l i))
    (hq : N ≫ (Scheme.schemePoints (.of k)).map q = familyMember ρ hl h) :
    (loopZigzag hl hρ N).Hom (edgeZigzag ρ (l j) (l i)) (deRhamMap (bundlePair k H i j))
      ((schemeDeRham k).map q) :=
  deRhamZigzagMap (toLevelPair ρ h) (bundlePair k H i j) (familyWindow ρ hl h)
    (restrictPointsLift (hP := inGraphLocus_of_hom)
      (ofFunctorMap (familyMember ρ hl h)) fun x => GraphFamily.range_graph x.2 h)
    (ofFunctorMap ((Scheme.schemePoints (.of k)).map q)) rfl
    (toLevelPair_levelWindow hl hρ h).symm
    (eq_restrictPointsLift_comp (actedAtlas_familyWindow ρ hl h) _) (ofFunctorMap_comp_eq hq)

/-- Some of the bundles. -/
def loopFace (φ : J ↪o I) {N' : (graphFamilies ρ (hl.comp_monotone φ.monotone)).space ⟶
      (Scheme.schemePoints (.of k)).obj Y'} (p : Y ⟶ Y')
    (hp : N ≫ (Scheme.schemePoints (.of k)).map p = familyRestriction ρ hl φ ≫ N') :
    (loopZigzag hl hρ N).Hom (loopZigzag (hl.comp_monotone φ.monotone) hρ N')
      (deRhamMap (LoopChain.restrict φ)) ((schemeDeRham k).map p) :=
  deRhamZigzagMap (F := restrictPointsι (loopPrestack k H I) (hasLevels ρ l) hasLevels_of_hom)
    (G := chainFamilies hl hρ) (F' := actedAtlas (graphFamilies ρ hl)) (G' := ofFunctorMap N)
    (F₁ := restrictPointsι (loopPrestack k H J) (hasLevels ρ (l ∘ φ)) hasLevels_of_hom)
    (G₁ := chainFamilies (hl.comp_monotone φ.monotone) hρ)
    (F₁' := actedAtlas (graphFamilies ρ (hl.comp_monotone φ.monotone))) (G₁' := ofFunctorMap N')
    (restrictLevels ρ φ) (LoopChain.restrict φ) (restrictFamilies ρ hl φ)
    (ofFunctorMap (familyRestriction ρ hl φ)) (ofFunctorMap ((Scheme.schemePoints (.of k)).map p))
    rfl (chainFamilies_restrictFamilies hl hρ φ) (actedAtlas_restrictFamilies ρ hl φ)
    ((ofFunctorMap_comp_eq hp).trans (ofFunctorMap_comp_eq rfl).symm)

/-- The loop between two of the bundles. -/
theorem loopFace_loopEdge (φ : J ↪o I)
    {N' : (graphFamilies ρ (hl.comp_monotone φ.monotone)).space ⟶
      (Scheme.schemePoints (.of k)).obj Y'} {p : Y ⟶ Y'}
    (hp : N ≫ (Scheme.schemePoints (.of k)).map p = familyRestriction ρ hl φ ≫ N')
    {i j : J} (h : i < j) {q : Y' ⟶ graphAmbient ρ (l (φ j)) (l (φ i))} (hq)
    {q' : Y ⟶ graphAmbient ρ (l (φ j)) (l (φ i))} (hq') (e : p ≫ q = q') :
    Zigzag.IsComp (loopFace hl hρ φ p hp) (loopEdge (hl.comp_monotone φ.monotone) hρ h q hq)
      (loopEdge hl hρ (φ.lt_iff_lt.2 h) q' hq') := by
  have key {T : ClassicalPrestack k} {P : ObjectProperty T.obj}
      {hP : ∀ {a b : T.obj}, (a ⟶ b) → P a → P b}
      {F G : (chainsOfLevels ρ l).toBasedCategory ⥤ᵇ T.toBasedCategory} (e : F = G)
      (h : ∀ b, P (F.obj b)) (h') :
      restrictPointsLift (hP := hP) F h = restrictPointsLift G h' := by
    subst e
    rfl
  exact deRhamZigzagMap_comp (key (congrArg (fun F => (restrictPointsι (loopPrestack k H I)
    (hasLevels ρ l) hasLevels_of_hom).comp F) (restrict_bundlePair φ i j)) _ _)
    (restrict_bundlePair φ i j) rfl rfl (ofFunctorMap_comp_eq
      (((Scheme.schemePoints (.of k)).map_comp p q).symm.trans
        (congrArg (Scheme.schemePoints (.of k)).map e)))

/-- Three of the bundles of a chain. -/
def threeOf {i j m : I} (h : i < j) (h' : j < m) : Fin 3 ↪o I :=
  OrderEmbedding.ofStrictMono ![i, j, m]
    (Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2 ⟨h, h'⟩))

end OneLabel

end SatakeTheory

end
