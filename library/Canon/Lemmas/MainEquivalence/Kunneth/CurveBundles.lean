import Canon.Lemmas.MainEquivalence.Kunneth.TorsorTransfer

/-!
# Chains of modifications on the curve for a second group

Bundles that belong to those of a chain of modifications on the curve form a chain for the second
group, and maps of chains extend to them.

## Main definitions

* `MainEquivalence.CurveBundles`: bundles that belong to those of a chain on the curve.
* `MainEquivalence.CurveBundles.chain`, `MainEquivalence.CurveBundles.map`: the chain and the maps.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {R : CommAlgCat.{u} k} {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']

/-- A node of a chain on the curve over the curve times the spectrum of an algebra. -/
def domainPoint (A : GlobalChain.{u, w} X G) (a : R ⟶ A.algebra) (n : GlobalNode A.operation) :
    n.domain A.points ⟶ X ⊗ testScheme R :=
  graphsComplementι _ ≫ X ◁ testHom a

theorem restrictDomain_domainPoint (A : GlobalChain.{u, w} X G) (a : R ⟶ A.algebra)
    {n n' : GlobalNode A.operation} (h : n ≤ n') :
    GlobalNode.restrictDomain A.points h ≫ domainPoint A a n = domainPoint A a n' := by
  rw [domainPoint, domainPoint, GlobalNode.restrictDomain, ← Category.assoc,
    GlobalNode.domainHom_ι, whiskerLeft_testHom_id, Category.comp_id]

theorem liftDomain_domainPoint {A B : GlobalChain.{u, w} X G} {a : R ⟶ A.algebra}
    {b : R ⟶ B.algebra} (f : GlobalChain.Hom A B) (h : a ≫ f.map = b) (n : GlobalNode B.operation) :
    GlobalChain.liftDomain f.operation f.map f.points_eq n ≫
      domainPoint A a (n.lift f.operation) = domainPoint B b n := by
  rw [domainPoint, domainPoint, GlobalChain.liftDomain, ← Category.assoc, GlobalNode.domainHom_ι,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, h]

variable (𝓔 : TorsorTransfer G G' (X ⊗ testScheme R))

/-- Bundles that belong to those of a chain on the curve. -/
structure CurveBundles (A : GlobalChain.{u, w} X G) (a : R ⟶ A.algebra) where
  /-- The bundle at a node. -/
  torsor (n : GlobalNode A.operation) : SchemeTorsor G' (n.domain A.points)
  /-- It belongs to the bundle of the chain. -/
  along (n : GlobalNode A.operation) : 𝓔.Along (domainPoint A a n) (A.torsor n) (torsor n)

namespace CurveBundles

variable {𝓔} {A B C : GlobalChain.{u, w} X G} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}
  {c : R ⟶ C.algebra}

variable (𝓔 A a) in
/-- Bundles that belong to those of a chain exist. -/
theorem nonempty : Nonempty (CurveBundles 𝓔 A a) := by
  choose T t using fun n => 𝓔.exists_along (domainPoint A a n) (A.torsor n)
  exact ⟨⟨T, fun n => (t n).some⟩⟩

variable (T : CurveBundles 𝓔 A a) (S : CurveBundles 𝓔 B b) (U : CurveBundles 𝓔 C c)

/-- The restriction of bundles. -/
def restrict {n n' : GlobalNode A.operation} (h : n ≤ n') :
    MapOver (GlobalNode.restrictDomain A.points h) (T.torsor n') (T.torsor n) :=
  𝓔.map (restrictDomain_domainPoint A a h) (T.along n) (T.along n') (A.restrict h)

theorem restrict_refl (n : GlobalNode A.operation) : (T.restrict (le_refl n)).hom = 𝟙 _ :=
  𝓔.hom_map_id (restrictDomain_domainPoint A a le_rfl) (T.along n) _ (A.restrict_refl n)

theorem restrict_trans {n n' n'' : GlobalNode A.operation} (h : n ≤ n') (h' : n' ≤ n'') :
    (T.restrict h').hom ≫ (T.restrict h).hom = (T.restrict (h.trans h')).hom :=
  𝓔.hom_map_comp (restrictDomain_domainPoint A a h) (restrictDomain_domainPoint A a h')
    (restrictDomain_domainPoint A a (h.trans h')) (T.along n) (T.along n') (T.along n'')
    (A.restrict h') (A.restrict h) (A.restrict (h.trans h')) (A.restrict_trans h h')

/-- **The chain of the bundles.** -/
@[reducible] def chain : GlobalChain.{u, w} X G' :=
  ⟨A.operation, A.algebra, A.points, T.torsor, T.restrict, T.restrict_refl, T.restrict_trans⟩

/-- The maps of the bundles at the nodes. -/
def mapTorsor (f : GlobalChain.Hom A B) (h : a ≫ f.map = b) (n : GlobalNode B.operation) :
    MapOver (GlobalChain.liftDomain f.operation f.map f.points_eq n) (S.torsor n)
      (T.torsor (n.lift f.operation)) :=
  𝓔.map (liftDomain_domainPoint f h n) (T.along (n.lift f.operation)) (S.along n) (f.torsor n)

theorem mapTorsor_natural (f : GlobalChain.Hom A B) (h : a ≫ f.map = b)
    {n n' : GlobalNode B.operation} (hn : n ≤ n') :
    (S.restrict hn).hom ≫ (mapTorsor T S f h n).hom =
      (mapTorsor T S f h n').hom ≫ (T.restrict (GlobalNode.lift_monotone f.operation hn)).hom :=
  𝓔.hom_map_comp_eq (liftDomain_domainPoint f h n) (restrictDomain_domainPoint B b hn)
    (restrictDomain_domainPoint A a (GlobalNode.lift_monotone f.operation hn))
    (liftDomain_domainPoint f h n') (T.along (n.lift f.operation)) (S.along n)
    (T.along (n'.lift f.operation)) (S.along n') (B.restrict hn) (f.torsor n) (f.torsor n')
    (A.restrict (GlobalNode.lift_monotone f.operation hn)) (f.naturality hn)

/-- **The map of chains of the bundles.** -/
def map (f : GlobalChain.Hom A B) (h : a ≫ f.map = b) : GlobalChain.Hom T.chain S.chain where
  operation := f.operation
  map := f.map
  points_eq := f.points_eq
  torsor := mapTorsor T S f h
  naturality := mapTorsor_natural T S f h

/-- The identity goes to the identity. -/
theorem map_id (h : a ≫ (GlobalChain.Hom.id A).map = a) :
    map T T (GlobalChain.Hom.id A) h = GlobalChain.Hom.id T.chain :=
  GlobalChain.Hom.ext' rfl rfl fun n => (GlobalChain.comp_restrict_self (A := T.chain) _ _).trans
    (𝓔.hom_map_congr (liftDomain_domainPoint (GlobalChain.Hom.id A) h n)
      (restrictDomain_domainPoint A a (GlobalNode.lift_id n).le) _ _
      ((GlobalChain.Hom.id A).torsor n) (A.restrict (GlobalNode.lift_id n).le) rfl)

/-- Composites go to composites. -/
theorem map_comp (f : GlobalChain.Hom A B) (g : GlobalChain.Hom B C) (hf : a ≫ f.map = b)
    (hg : b ≫ g.map = c) (h : a ≫ (f.comp g).map = c) :
    map T U (f.comp g) h = (map T S f hf).comp (map S U g hg) :=
  GlobalChain.Hom.ext' rfl rfl fun n => (GlobalChain.comp_restrict_self (A := T.chain) _ _).trans
    (𝓔.hom_map_comp_comp
      (restrictDomain_domainPoint A a (GlobalNode.lift_comp f.operation g.operation n).le)
      (liftDomain_domainPoint f hf _) (liftDomain_domainPoint g hg n)
      (liftDomain_domainPoint (f.comp g) h n) _ _ _ _ (g.torsor n)
      (f.torsor (n.lift g.operation)) (A.restrict _) ((f.comp g).torsor n) rfl).symm

end CurveBundles

/-- The chosen bundles that belong to those of a chain on the curve. -/
def curveBundles (A : GlobalChain.{u, w} X G) (a : R ⟶ A.algebra) : CurveBundles 𝓔 A a :=
  (CurveBundles.nonempty 𝓔 A a).some

end MainEquivalence
