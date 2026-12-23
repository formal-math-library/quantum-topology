import Canon.Lemmas.MainEquivalence.Kunneth.TorsorTransfer

/-!
# Chains of modifications on discs for a second group

Bundles that belong to those of a chain of modifications on discs form a chain for the second group,
and maps of chains extend to them.

## Main definitions

* `MainEquivalence.ChainBundles`: bundles that belong to those of a chain on discs.
* `MainEquivalence.ChainBundles.chain`, `MainEquivalence.ChainBundles.map`: the chain and the maps.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral SatakeTheory
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}

/-- A punctured disc over the curve times the spectrum of an algebra. -/
def discPoint (D : PuncturedDiscData X) (a : R ⟶ D.algebra) :
    testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R :=
  (exists_isDiscToCurve D).choose ≫ X ◁ testHom a

theorem isDiscToCurve_discPoint (D : PuncturedDiscData X) (a : R ⟶ D.algebra) :
    IsDiscToCurve D a (discPoint D a) := by
  have h := (exists_isDiscToCurve D).choose_spec.comp_testHom a
  rwa [Category.comp_id] at h

/-- Restriction of discs. -/
theorem functionsTestHom_discPoint {D D' : PuncturedDiscData X} {a : R ⟶ D.algebra}
    {a' : R ⟶ D'.algebra} (f : D ⟶ D') (h : a ≫ f.map = a') :
    functionsTestHom X f ≫ discPoint D a = discPoint D' a' :=
  discToCurve_eq ((isDiscToCurve_discPoint D a).functionsTestHom_comp f)
    (h ▸ isDiscToCurve_discPoint D' a')

/-- The inclusion of a disc followed by a change of algebras. -/
theorem comp_eq_discPoint {D : PuncturedDiscData X} {R' : CommAlgCat.{u} k} {φ : R' ⟶ D.algebra}
    {j : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R'}
    (hj : IsDiscToCurve D φ j) {a : R ⟶ R'} {b : R ⟶ D.algebra} (h : a ≫ φ = b) :
    j ≫ X ◁ testHom a = discPoint D b := by
  subst h
  exact discToCurve_eq (hj.comp_testHom a) (isDiscToCurve_discPoint D _)

variable {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']

/-- A node of a chain on discs over the curve times the spectrum of an algebra. -/
def nodePoint (A : ChainPoint.{u, w} X G) (a : R ⟶ A.algebra) (n : ChainNode A.operation) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc A.points)) ⟶ X ⊗ testScheme R :=
  discPoint (n.disc A.points) a

theorem functionsTestHom_nodePoint (A : ChainPoint.{u, w} X G) (a : R ⟶ A.algebra)
    {n n' : ChainNode A.operation} (h : n ≤ n') :
    functionsTestHom X (ChainNode.discHom A.disjoint h) ≫ nodePoint A a n = nodePoint A a n' :=
  functionsTestHom_discPoint (ChainNode.discHom A.disjoint h) (Category.comp_id a)

theorem liftDiscHom_nodePoint {A B : ChainPoint.{u, w} X G} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}
    (f : ChainPoint.Hom A B) (h : a ≫ f.map = b) (n : ChainNode B.operation) :
    functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n) ≫
      nodePoint A a (n.lift f.operation) = nodePoint B b n :=
  functionsTestHom_discPoint (ChainPoint.liftDiscHom f.operation f.map f.points_eq n) h

variable (𝓔 : TorsorTransfer G G' (X ⊗ testScheme R))

/-- Bundles that belong to those of a chain on discs. -/
structure ChainBundles (A : ChainPoint.{u, w} X G) (a : R ⟶ A.algebra) where
  /-- The bundle at a node. -/
  torsor (n : ChainNode A.operation) : SchemeTorsor G'
    (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc A.points)))
  /-- It belongs to the bundle of the chain. -/
  along (n : ChainNode A.operation) : 𝓔.Along (nodePoint A a n) (A.torsor n) (torsor n)

namespace ChainBundles

variable {𝓔} {A B C : ChainPoint.{u, w} X G} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}
  {c : R ⟶ C.algebra}

variable (𝓔 A a) in
/-- Bundles that belong to those of a chain exist. -/
theorem nonempty : Nonempty (ChainBundles 𝓔 A a) := by
  choose T t using fun n => 𝓔.exists_along (nodePoint A a n) (A.torsor n)
  exact ⟨⟨T, fun n => (t n).some⟩⟩

variable (T : ChainBundles 𝓔 A a) (S : ChainBundles 𝓔 B b) (U : ChainBundles 𝓔 C c)

/-- The restriction of bundles. -/
def restrict {n n' : ChainNode A.operation} (h : n ≤ n') : MapOver
    (functionsTestHom X (ChainNode.discHom A.disjoint h)) (T.torsor n') (T.torsor n) :=
  𝓔.map (functionsTestHom_nodePoint A a h) (T.along n) (T.along n') (A.restrict h)

theorem restrict_refl (n : ChainNode A.operation) : (T.restrict (le_refl n)).hom = 𝟙 _ :=
  𝓔.hom_map_id (functionsTestHom_nodePoint A a le_rfl) (T.along n) _ (A.restrict_refl n)

theorem restrict_trans {n n' n'' : ChainNode A.operation} (h : n ≤ n') (h' : n' ≤ n'') :
    (T.restrict h').hom ≫ (T.restrict h).hom = (T.restrict (h.trans h')).hom :=
  𝓔.hom_map_comp (functionsTestHom_nodePoint A a h) (functionsTestHom_nodePoint A a h')
    (functionsTestHom_nodePoint A a (h.trans h')) (T.along n) (T.along n') (T.along n'')
    (A.restrict h') (A.restrict h) (A.restrict (h.trans h')) (A.restrict_trans h h')

/-- **The chain of the bundles.** -/
@[reducible] def chain : ChainPoint.{u, w} X G' :=
  ⟨A.operation, A.algebra, A.points, A.disjoint, T.torsor, T.restrict, T.restrict_refl,
    T.restrict_trans⟩

/-- The maps of the bundles at the nodes. -/
def mapTorsor (f : ChainPoint.Hom A B) (h : a ≫ f.map = b) (n : ChainNode B.operation) :
    MapOver (functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n))
      (S.torsor n) (T.torsor (n.lift f.operation)) :=
  𝓔.map (liftDiscHom_nodePoint f h n) (T.along (n.lift f.operation)) (S.along n) (f.torsor n)

theorem mapTorsor_natural (f : ChainPoint.Hom A B) (h : a ≫ f.map = b)
    {n n' : ChainNode B.operation} (hn : n ≤ n') :
    (S.restrict hn).hom ≫ (mapTorsor T S f h n).hom =
      (mapTorsor T S f h n').hom ≫ (T.restrict (ChainNode.lift_monotone f.operation hn)).hom :=
  𝓔.hom_map_comp_eq (liftDiscHom_nodePoint f h n) (functionsTestHom_nodePoint B b hn)
    (functionsTestHom_nodePoint A a (ChainNode.lift_monotone f.operation hn))
    (liftDiscHom_nodePoint f h n') (T.along (n.lift f.operation)) (S.along n)
    (T.along (n'.lift f.operation)) (S.along n') (B.restrict hn) (f.torsor n)
    (f.torsor n') (A.restrict (ChainNode.lift_monotone f.operation hn)) (f.naturality hn)

/-- **The map of chains of the bundles.** -/
def map (f : ChainPoint.Hom A B) (h : a ≫ f.map = b) : ChainPoint.Hom T.chain S.chain where
  operation := f.operation
  map := f.map
  points_eq := f.points_eq
  torsor := mapTorsor T S f h
  naturality := mapTorsor_natural T S f h

/-- The identity goes to the identity. -/
theorem map_id (h : a ≫ (ChainPoint.Hom.id A).map = a) :
    map T T (ChainPoint.Hom.id A) h = ChainPoint.Hom.id T.chain :=
  ChainPoint.Hom.ext' rfl rfl fun n => (ChainPoint.comp_restrict_self (A := T.chain) _ _).trans
    (𝓔.hom_map_congr (liftDiscHom_nodePoint (ChainPoint.Hom.id A) h n)
      (functionsTestHom_nodePoint A a (ChainNode.lift_id n).le) _ _
      ((ChainPoint.Hom.id A).torsor n) (A.restrict (ChainNode.lift_id n).le) rfl)

/-- Composites go to composites. -/
theorem map_comp (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C) (hf : a ≫ f.map = b)
    (hg : b ≫ g.map = c) (h : a ≫ (f.comp g).map = c) :
    map T U (f.comp g) h = (map T S f hf).comp (map S U g hg) :=
  ChainPoint.Hom.ext' rfl rfl fun n => (ChainPoint.comp_restrict_self (A := T.chain) _ _).trans
    (𝓔.hom_map_comp_comp
      (functionsTestHom_nodePoint A a (ChainNode.lift_comp_le f.operation g.operation n).1)
      (liftDiscHom_nodePoint f hf _) (liftDiscHom_nodePoint g hg n)
      (liftDiscHom_nodePoint (f.comp g) h n) _ _ _ _ (g.torsor n)
      (f.torsor (n.lift g.operation)) (A.restrict _) ((f.comp g).torsor n) rfl).symm

end ChainBundles

/-- The chosen bundles that belong to those of a chain on discs. -/
def chainBundles (A : ChainPoint.{u, w} X G) (a : R ⟶ A.algebra) : ChainBundles 𝓔 A a :=
  (ChainBundles.nonempty 𝓔 A a).some

end MainEquivalence
