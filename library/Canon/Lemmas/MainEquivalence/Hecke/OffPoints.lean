import Canon.ClassicalLanglands.BunStack
import Canon.LanglandsStatement.Hecke.Stack
import Canon.LanglandsStatement.SquareRootGerbe

/-!
# Bundles off moving points

Let `l : ι → σ` be labels of some of the points of a tuple.  Torsors on the complement of the graphs
of the points with these labels, with the tuple of all points, form a prestack in groupoids.
Bundles with a tuple of points restrict to it, and an isomorphism of the restrictions of two bundles
is a modification at the points with these labels.

## Main definitions

* `SatakeTheory.MainEquivalence.offPoints`: the prestack.
* `SatakeTheory.MainEquivalence.restrictToOffPoints`, `SatakeTheory.MainEquivalence.restrictRooted`: the
  restriction of bundles and of bundles with a root of a line.
* `SatakeTheory.MainEquivalence.modifications`: the bundles with a root that agree with given ones off
  the points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
  LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G] [IsSeparated X.hom]
  {ι σ : Type u} [Fintype ι] (l : ι → σ)

/-- An `R`-point of the bundles off the points with labels `l`: a tuple of `R`-points of `X` and a
torsor off the graphs of those with labels `l`. -/
structure OffPoint : Type (u + 1) where
  /-- The algebra over which the point is defined. -/
  algebra : CommAlgCat.{u} k
  /-- The tuple of points of the curve. -/
  points : σ → ((algSpec k).obj (op algebra) ⟶ X)
  /-- The torsor off the graphs of the points with labels `l`. -/
  bundle : SchemeTorsor G (graphsComplement fun i => points (l i))

namespace OffPoint

variable {X G l}

/-- A morphism of such points over a map of algebras: the points correspond, and there is a
cartesian map of the torsors. -/
structure Hom (A C : OffPoint X G l) where
  /-- The map of algebras. -/
  map : A.algebra ⟶ C.algebra
  /-- The points of the target are the composed ones. -/
  points_eq : ∀ i, C.points i = (algSpec k).map map.op ≫ A.points i
  /-- The map of the torsors. -/
  bundle : MapOver (graphsComplementMap ((algSpec k).map map.op) (fun i => A.points (l i))
    (fun i => C.points (l i)) fun i => points_eq (l i)) C.bundle A.bundle

/-- A morphism is determined by its two maps. -/
theorem Hom.ext {A C : OffPoint X G l} {m n : Hom A C} (h : m.map = n.map)
    (hb : m.bundle.hom = n.bundle.hom) : m = n := by
  obtain ⟨f, p, b⟩ := m
  obtain ⟨f', p', b'⟩ := n
  obtain rfl : f = f' := h
  obtain rfl : b = b' := MapOver.ext hb
  rfl

/-- Identities restrict to the complements of graphs. -/
theorem graphsComplementMap_id {R : CommAlgCat.{u} k}
    {x : ι → ((algSpec k).obj (op R) ⟶ X)} (h : ∀ i, x i = (algSpec k).map (𝟙 R).op ≫ x i) :
    graphsComplementMap ((algSpec k).map (𝟙 R).op) x x h = 𝟙 _ :=
  graphsComplement.hom_ext (by
    rw [graphsComplementMap_ι]
    simp)

/-- Maps of complements of graphs compose. -/
theorem graphsComplementMap_comp {R R' R'' : CommAlgCat.{u} k} (f : R ⟶ R') (g : R' ⟶ R'')
    {x : ι → ((algSpec k).obj (op R) ⟶ X)} {x' : ι → ((algSpec k).obj (op R') ⟶ X)}
    {x'' : ι → ((algSpec k).obj (op R'') ⟶ X)} (h : ∀ i, x' i = (algSpec k).map f.op ≫ x i)
    (h' : ∀ i, x'' i = (algSpec k).map g.op ≫ x' i)
    (h'' : ∀ i, x'' i = (algSpec k).map (f ≫ g).op ≫ x i) :
    graphsComplementMap _ x' x'' h' ≫ graphsComplementMap _ x x' h =
      graphsComplementMap _ x x'' h'' :=
  graphsComplement.hom_ext (by simp [graphsComplementMap_ι, graphsComplementMap_ι_assoc])

instance category : Category.{u} (OffPoint X G l) where
  Hom := Hom
  id A :=
    { map := 𝟙 A.algebra
      points_eq i := by simp
      bundle := .idMap A.bundle (graphsComplementMap_id _) }
  comp m n :=
    { map := m.map ≫ n.map
      points_eq i := by rw [n.points_eq, m.points_eq, op_comp, Functor.map_comp, Category.assoc]
      bundle := n.bundle.compOver m.bundle (graphsComplementMap_comp _ _ _ _ _) }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

/-- The map of torsors of a composite. -/
theorem comp_bundle_hom {A C D : OffPoint X G l} (m : A ⟶ C) (n : C ⟶ D) :
    (m ≫ n).bundle.hom = n.bundle.hom ≫ m.bundle.hom :=
  rfl

variable (X G l)

/-- The algebra under such a point. -/
def toAlgebra : OffPoint X G l ⥤ CommAlgCat.{u} k where
  obj A := A.algebra
  map m := m.map
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X G l}

/-- The points are pushed forward along maps of algebras. -/
theorem exists_lift (A : OffPoint X G l) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    ∃ (C : OffPoint X G l) (m : A ⟶ C), (toAlgebra X G l).IsHomLift f m :=
  let m : A ⟶ ⟨R, fun i => (algSpec k).map f.op ≫ A.points i,
      A.bundle.pullback (graphsComplementMap _ _ _ fun _ => rfl)⟩ :=
    ⟨f, fun _ => rfl, .ofPullback _ _⟩
  ⟨_, m, IsHomLift.map (toAlgebra X G l) m⟩

/-- Their morphisms are cocartesian. -/
theorem isStronglyCocartesian {A C : OffPoint X G l} (m : A ⟶ C) :
    (toAlgebra X G l).IsStronglyCocartesian ((toAlgebra X G l).map m) m :=
  ClassicalPrestack.isStronglyCocartesian_of_unique _ m
    fun {D} (g : C.algebra ⟶ D.algebra) n h => by
    replace h : n.map = m.map ≫ g := h
    have hp : ∀ i, D.points i = (algSpec k).map g.op ≫ C.points i := fun i ↦ by
      rw [n.points_eq, m.points_eq, h, op_comp, Functor.map_comp, Category.assoc]
    have hw : graphsComplementMap _ _ _ (fun i => hp (l i)) ≫
        graphsComplementMap _ _ _ (fun i => m.points_eq (l i)) =
          graphsComplementMap _ _ _ fun i => n.points_eq (l i) :=
      graphsComplement.hom_ext (by simp [graphsComplementMap_ι, graphsComplementMap_ι_assoc, h])
    refine ⟨⟨g, hp, m.bundle.lift n.bundle _ hw⟩, ⟨rfl, Hom.ext h.symm
      (MapOver.lift_hom_fst _ _ _ hw)⟩, ?_⟩
    rintro χ ⟨hχ, hc⟩
    replace hχ : χ.map = g := hχ
    refine Hom.ext hχ (m.bundle.isPullback.hom_ext ?_ ?_)
    · exact (congrArg (fun z => z.bundle.hom) hc).trans (MapOver.lift_hom_fst _ _ _ hw).symm
    · rw [χ.bundle.isPullback.w, (m.bundle.lift n.bundle _ hw).isPullback.w]
      simp only [hχ]

end OffPoint

/-- **Bundles off moving points**: torsors on the complement of the graphs of the points with labels
`l`, with a tuple of points. -/
def offPoints : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (OffPoint.toAlgebra X G l)
  exists_lift A _ f := OffPoint.exists_lift A f
  isStronglyCocartesian m := OffPoint.isStronglyCocartesian m

variable {X G}

/-- The restriction of a bundle with a tuple of points to the complement of the graphs of those with
labels `l`. -/
def OffPoint.restriction (b : BunPoint X G) (x : σ → ((algSpec k).obj (op b.algebra) ⟶ X)) :
    OffPoint X G l :=
  ⟨b.algebra, x, b.torsor.pullback (graphsComplementι _)⟩

variable {l}

/-- Maps of bundles restrict. -/
def OffPoint.restrictionMap {b b' : BunPoint X G} (m : b ⟶ b')
    {x : σ → ((algSpec k).obj (op b.algebra) ⟶ X)} {x' : σ → ((algSpec k).obj (op b'.algebra) ⟶ X)}
    (h : ∀ i, x' i = (algSpec k).map m.map.op ≫ x i) : restriction l b x ⟶ restriction l b' x' :=
  ⟨m.map, h, m.torsor.restrict _ (graphsComplementMap_ι _ _ _ _)⟩

/-- The identity restricts to the identity. -/
theorem OffPoint.restrictionMap_id_hom (b : BunPoint X G)
    {x : σ → ((algSpec k).obj (op b.algebra) ⟶ X)}
    (h : ∀ i, x i = (algSpec k).map (𝟙 b.algebra).op ≫ x i) :
    (restrictionMap (l := l) (𝟙 b) h).bundle.hom = 𝟙 _ := by
  refine (b.torsor.isPullback_pullbackFst _).hom_ext ?_ ?_
  · exact (MapOver.restrict_hom_fst _ _ (graphsComplementMap_ι _ _ _ _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (MapOver.restrict_hom_proj _ _ (graphsComplementMap_ι _ _ _ _)).trans ?_
    exact (congrArg (_ ≫ ·) (graphsComplementMap_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The restriction of a map commutes with the inclusions. -/
theorem OffPoint.restrictionMap_hom_fst {b b' : BunPoint X G} (m : b ⟶ b')
    {x : σ → ((algSpec k).obj (op b.algebra) ⟶ X)} {x' : σ → ((algSpec k).obj (op b'.algebra) ⟶ X)}
    (h : ∀ i, x' i = (algSpec k).map m.map.op ≫ x i) :
    (restrictionMap (l := l) m h).bundle.hom ≫ b.torsor.pullbackFst _ =
      b'.torsor.pullbackFst _ ≫ m.torsor.hom :=
  MapOver.restrict_hom_fst _ _ (graphsComplementMap_ι _ _ _ _)

/-- Restriction commutes with composition. -/
theorem OffPoint.restrictionMap_comp {b b' b'' : BunPoint X G} (m : b ⟶ b') (n : b' ⟶ b'')
    {x : σ → ((algSpec k).obj (op b.algebra) ⟶ X)} {x' : σ → ((algSpec k).obj (op b'.algebra) ⟶ X)}
    {x'' : σ → ((algSpec k).obj (op b''.algebra) ⟶ X)}
    (h : ∀ i, x' i = (algSpec k).map m.map.op ≫ x i)
    (h' : ∀ i, x'' i = (algSpec k).map n.map.op ≫ x' i)
    (h'' : ∀ i, x'' i = (algSpec k).map (m ≫ n).map.op ≫ x i) :
    restrictionMap (l := l) (m ≫ n) h'' = restrictionMap m h ≫ restrictionMap n h' := by
  refine Hom.ext rfl ((b.torsor.isPullback_pullbackFst _).hom_ext ?_ ?_)
  · refine (restrictionMap_hom_fst (m ≫ n) h'').trans (Eq.symm ?_)
    refine (congrArg (· ≫ _) (comp_bundle_hom _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictionMap_hom_fst m h)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (restrictionMap_hom_fst n h')).trans ?_)
    exact Category.assoc _ _ _
  · refine (restrictionMap (l := l) (m ≫ n) h'').bundle.isPullback.w.trans (Eq.symm ?_)
    exact (restrictionMap (l := l) m h ≫ restrictionMap n h').bundle.isPullback.w

variable (X G l) [Fintype σ]

omit [GrpObj G] [IsSeparated X.hom] [Fintype σ] in
/-- Points over algebras correspond along a commutative square. -/
theorem algSpec_map_comp_eq {A A' B B' : CommAlgCat.{u} k} {u : B ⟶ A} {v : B' ⟶ A'} {f : A ⟶ A'}
    {g : B ⟶ B'} (h : u ≫ f = g ≫ v) {x : (algSpec k).obj (op B) ⟶ X}
    {y : (algSpec k).obj (op B') ⟶ X} (hy : (algSpec k).map g.op ≫ x = y) :
    (algSpec k).map v.op ≫ y = (algSpec k).map f.op ≫ (algSpec k).map u.op ≫ x := by
  rw [← hy, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← op_comp, ← op_comp, h]

/-- The tuple of points over the algebra of the bundle. -/
def tupleOver (P : ((bunStack X G).prod (pointsStack X σ)).obj) (i : σ) :
    (algSpec k).obj (op P.fst.algebra) ⟶ X :=
  let u : P.snd.1 ⟶ P.fst.algebra := P.iso.inv
  (algSpec k).map u.op ≫ P.snd.2 i

/-- **Restriction of bundles** to the complement of the graphs of the points with labels `l`. -/
def restrictToOffPoints : ((bunStack X G).prod (pointsStack X σ)).toBasedCategory ⥤ᵇ
    (offPoints X G l).toBasedCategory where
  obj P := OffPoint.restriction l P.fst (tupleOver X G P)
  map m := OffPoint.restrictionMap m.fst fun i => algSpec_map_comp_eq X
    ((Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2 m.w)) (congrFun m.snd.2 i)
  map_id _ := OffPoint.Hom.ext rfl (OffPoint.restrictionMap_id_hom _ _)
  map_comp m n := OffPoint.restrictionMap_comp m.fst n.fst _ _ _
  w := rfl

variable {X G} (L : StackLine (bunStack X G))

/-- The restriction of bundles with a root and a tuple of points. -/
def restrictRooted : ((squareRootGerbe L).prod (pointsStack X σ)).toBasedCategory ⥤ᵇ
    (offPoints X G l).toBasedCategory :=
  (ClassicalPrestack.prodLift ((ClassicalPrestack.fiberProductFst _ _).comp (squareRootGerbeProj L))
    (ClassicalPrestack.fiberProductSnd _ _)).comp (restrictToOffPoints X G l)

/-- **Modifications**: bundles with a root and a tuple of points with an isomorphism with given
bundles `b` off the points with labels `l`. -/
abbrev modifications {S : ClassicalPrestack k}
    (b : S.toBasedCategory ⥤ᵇ (offPoints X G l).toBasedCategory) : ClassicalPrestack k :=
  ClassicalPrestack.fiberProduct (restrictRooted l L) b

end SatakeTheory.MainEquivalence

end
