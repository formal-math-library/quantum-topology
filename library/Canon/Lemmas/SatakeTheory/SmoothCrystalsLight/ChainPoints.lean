import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CrystalFamily.PointLifts
import Canon.Lemmas.InfinityCat.MappingSimplexPairs
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.AffinePoints

/-!
# Chains of affine points from chains of tuples and points in reductions

A chain of tuples of D-modules with a chain of points of the scheme of its last tuple in
reductions of algebras gives a chain of affine points, made of the chosen lifts.  Naturality in
the simplex is reduced to statements about variables, so that no composite of tuples of D-modules
is unfolded to compare two chains.

## Main definitions and results

* `SatakeTheory.SmoothCrystalsLight.reductionPairs`: the pairs;
* `SatakeTheory.SmoothCrystalsLight.reductionPairs.toAffinePoint`, with `toAffinePoint_base`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.diagramMappingSimplex SSet

noncomputable section

namespace SatakeTheory.SmoothCrystalsLight

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open DerivedGeometry
open DerivedGeometry.DeRhamLine (finiteTypeAlgebras)
open DerivedGeometry.SmoothCrystals

variable {k : Type u} [Field k] [CharZero k]

/-- The pairs of a chain of tuples of D-modules and a chain of points of its last scheme in
reductions. -/
abbrev reductionPairs (P : ObjectProperty (Over (Spec (CommRingCat.of k)))) :
    (nerve (DModuleTuple P) ⊗ diagramMappingSimplex (ReductionPoint.diagram P.ι)).Subcomplex :=
  pairs (operatorToBase (DModuleTuple.proj (P := P))) (ReductionPoint.diagram P.ι)

namespace reductionPairs

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} {n : ℕ}

/-- A chain of affine points, from its tuples, algebras and points. -/
abbrev chainOf (L : ComposableArrows (DModuleTuple P) n)
    (R : ComposableArrows (finiteTypeAlgebras k).FullSubcategory n)
    (p : ∀ i, ((affineSchemes k).obj (R.obj i).obj).unop.obj ⟶ (L.obj i).base.obj)
    (hp : ∀ {i j} (g : i ⟶ j),
      InfinitesimallyClose (((affineSchemes k).map (R.map g).hom).unop.hom ≫ p i).left
        (p j ≫ (L.map g).1.base).left) :
    ComposableArrows (AffineCrystalPoint P) n :=
  IndexedCrystalPoint.functorMk L (R ⋙ (finiteTypeAlgebras k).ι) p hp

variable (σ : ComposableArrows (DModuleTuple P) n)
  (s : ComposableArrows (ReductionPoint (σ.obj (Fin.last n)).base.obj) n)

/-- The point of the scheme of the `i`-th tuple in the reduction of the `i`-th algebra. -/
def pointAt (i : Fin (n + 1)) :
    (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj (s.obj i).1.obj)) ⟶
      (σ.obj i).base.obj :=
  (s.obj i).2 ≫ (σ.map (homOfLE (Fin.le_last i))).1.base

omit [CharZero k] in
/-- The points are natural. -/
theorem pointAt_naturality {i j : Fin (n + 1)} (g : i ⟶ j) :
    (algSpec (CommRingCat.of k)).map
        ((CommAlgCat.nilradicalReduction k).map (s.map g).1.hom).op ≫ pointAt σ s i =
      pointAt σ s j ≫ (σ.map g).1.base := by
  have hσ : (σ.map (homOfLE (Fin.le_last j))).1.base ≫ (σ.map g).1.base =
      (σ.map (homOfLE (Fin.le_last i))).1.base :=
    (congrArg (fun F : σ.obj i ⟶ σ.obj (Fin.last n) => F.1.base) ((σ.map_comp g _).symm.trans
      (congrArg σ.map (Subsingleton.elim _ _))) :)
  have hs := (s.map g).2
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs)).trans
    ((congrArg ((s.obj j).2 ≫ ·) hσ.symm).trans (Category.assoc _ _ _).symm)

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- **The chain of affine points**: the chosen lifts. -/
def chain : ComposableArrows (AffineCrystalPoint P) n :=
  chainOf σ (s ⋙ CategoryOfElements.π _)
    (fun i => ReductionPoint.pointLift (s.obj i).1 (pointAt σ s i))
    (fun g => ReductionPoint.pointLift_close (σ.map g).1.base (s.map g).1
      (pointAt_naturality σ s g))

omit [CharZero k] in
/-- The map of tuples of the chain is that of the tuples. -/
theorem chain_map_tuple {i j : Fin (n + 1)} (g : i ⟶ j) :
    ((chain σ s).map g).point.tuple = σ.map g :=
  IndexedCrystalPoint.functorMk_map_tuple (S := affineSchemes k) σ
    ((s ⋙ CategoryOfElements.π _) ⋙ (finiteTypeAlgebras k).ι) (fun i => ReductionPoint.pointLift (s.obj i).1 (pointAt σ s i))
    (fun g => ReductionPoint.pointLift_close (σ.map g).1.base (s.map g).1
      (pointAt_naturality σ s g)) g

omit [CharZero k] in
/-- The map of indices of the chain is that of the algebras of the points. -/
theorem chain_map_index {i j : Fin (n + 1)} (g : i ⟶ j) :
    ((chain σ s).map g).index = (s.map g).1.hom :=
  IndexedCrystalPoint.functorMk_map_index (S := affineSchemes k) σ
    ((s ⋙ CategoryOfElements.π _) ⋙ (finiteTypeAlgebras k).ι)
    (fun i => ReductionPoint.pointLift (s.obj i).1 (pointAt σ s i))
    (fun g => ReductionPoint.pointLift_close (σ.map g).1.base (s.map g).1
      (pointAt_naturality σ s g)) g

/-- Chains of affine points, at a chain of schemes equal to that of the tuples. -/
def chainAt (c : ComposableArrows P.FullSubcategoryᵒᵖ n)
    (e : σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c)
    (t : ComposableArrows (ReductionPoint (c.obj (Fin.last n)).unop.obj) n) :
    ComposableArrows (AffineCrystalPoint P) n :=
  Eq.ndrec (motive := fun c => ComposableArrows (ReductionPoint (c.obj (Fin.last n)).unop.obj) n →
      ComposableArrows (AffineCrystalPoint P) n)
    (fun t => chain σ t) e t

omit [CharZero k] in
/-- At heterogeneously equal points, `chainAt` is `chain`. -/
theorem chainAt_eq (c : ComposableArrows P.FullSubcategoryᵒᵖ n)
    (e : σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c)
    (t : ComposableArrows (ReductionPoint (c.obj (Fin.last n)).unop.obj) n)
    (t' : ComposableArrows (ReductionPoint (σ.obj (Fin.last n)).base.obj) n) (h : HEq t t') :
    chainAt σ c e t = chain σ t' := by
  subst e
  rw [eq_of_heq h]
  rfl

omit [CharZero k] [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] in
/-- Maps of affine points at equal points are equal when their tuples and indices are. -/
theorem hom_heq_of {a b : DModuleTuple P} {A B : CommAlgCat.{u} k}
    {p p' : ((affineSchemes k).obj A).unop.obj ⟶ a.base.obj}
    {q q' : ((affineSchemes k).obj B).unop.obj ⟶ b.base.obj} (ep : p = p') (eq : q = q')
    (f : (⟨a, A, p⟩ : AffineCrystalPoint P) ⟶ ⟨b, B, q⟩)
    (g : (⟨a, A, p'⟩ : AffineCrystalPoint P) ⟶ ⟨b, B, q'⟩)
    (ht : f.point.tuple = g.point.tuple) (hi : f.index = g.index) : HEq f g := by
  subst ep eq
  exact heq_of_eq (IndexedCrystalPoint.hom_ext ht hi)

omit [CharZero k] in
/-- Reindexing a chain of affine points. -/
theorem chain_comp {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (σ : ComposableArrows (DModuleTuple P) d.unop.len)
    (s : ComposableArrows (ReductionPoint (σ.obj (Fin.last d.unop.len)).base.obj) d.unop.len) :
    chain ((nerve (DModuleTuple P)).map θ σ)
        (ContravariantSimplex.map (G := ReductionPoint.diagram P.ι) θ
          ⟨σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _, s⟩).2 =
      (nerve (AffineCrystalPoint P)).map θ (chain σ s) := by
  let F : Fin (d'.unop.len + 1) ⥤ Fin (d.unop.len + 1) :=
    (SimplexCategory.toCat.map θ.unop).toFunctor
  let σ' : ComposableArrows (DModuleTuple P) d'.unop.len := (nerve (DModuleTuple P)).map θ σ
  let s' : ComposableArrows (ReductionPoint (σ'.obj (Fin.last d'.unop.len)).base.obj) d'.unop.len :=
    (ContravariantSimplex.map (G := ReductionPoint.diagram P.ι) θ
      ⟨σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _, s⟩).2
  have hp : ∀ i, pointAt σ' s' i = pointAt σ s (F.obj i) := fun i =>
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg
      (fun H : σ.obj (F.obj i) ⟶ σ.obj (Fin.last _) => H.1.base)
        ((σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _))) :))
  exact CategoryTheory.Functor.hext
    (fun i => congrArg (fun a => (⟨σ.obj (F.obj i), (s.obj (F.obj i)).1.obj,
        ReductionPoint.pointLift (s.obj (F.obj i)).1 a⟩ : AffineCrystalPoint P)) (hp i))
    fun i j g => hom_heq_of (congrArg _ (hp i)) (congrArg _ (hp j)) _ _
      (((chain_map_tuple σ' s' g).trans (rfl : σ'.map g = σ.map (F.map g))).trans
        (chain_map_tuple σ s (F.map g)).symm)
      ((chain_map_index σ' s' g).trans (chain_map_index σ s (F.map g)).symm)

omit [CharZero k] in
/-- Equal tuples and points give equal chains. -/
theorem chain_congr {σ σ' : ComposableArrows (DModuleTuple P) n} (h : σ = σ')
    {s : ComposableArrows (ReductionPoint (σ.obj (Fin.last n)).base.obj) n}
    {s' : ComposableArrows (ReductionPoint (σ'.obj (Fin.last n)).base.obj) n} (hs : HEq s s') :
    chain σ s = chain σ' s' := by
  subst h
  rw [eq_of_heq hs]

/-- The first component of a simplex of a subcomplex of a product commutes with the operators. -/
theorem fst_map {X Y : SSet.{u + 1}} (A : (X ⊗ Y).Subcomplex) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (x : (A : SSet).obj d) :
    ((A : SSet).map θ x).1.1 = X.map θ x.1.1 := rfl

variable (P)

/-- **The map to chains of affine points.** -/
def toAffinePoint : (reductionPairs P : SSet.{u + 1}) ⟶ nerve (AffineCrystalPoint P) where
  app d := ↾fun x => chainAt x.1.1 x.1.2.1 x.2 x.1.2.2
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    obtain ⟨⟨σ, ⟨c, t⟩⟩, e⟩ := x
    change σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c at e
    subst e
    let y := (reductionPairs P : SSet.{u + 1}).map θ ⟨⟨σ, ⟨_, t⟩⟩, rfl⟩
    change chainAt y.1.1 y.1.2.1 y.2 y.1.2.2 = _
    have h : y.1.1 = (nerve (DModuleTuple P)).map θ σ :=
      fst_map (reductionPairs P) θ ⟨⟨σ, ⟨_, t⟩⟩, rfl⟩
    exact (chainAt_eq y.1.1 y.1.2.1 y.2 y.1.2.2 y.1.2.2 HEq.rfl).trans
      ((chain_congr h HEq.rfl).trans (chain_comp θ σ t))

omit [CharZero k] in
/-- The map lies over the algebras and the positions. -/
theorem toAffinePoint_base {d : SimplexCategoryᵒᵖ} (x : (reductionPairs P : SSet.{u + 1}).obj d) :
    (toAffinePoint P).app d x ⋙ IndexedCrystalPoint.base P (affineSchemes k) =
      Functor.prod' (x.1.2.2 ⋙ ReductionPoint.forget _)
        (x.1.1 ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.snd _ _) := by
  obtain ⟨⟨σ, ⟨c, t⟩⟩, e⟩ := x
  change σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c at e
  subst e
  rfl

end reductionPairs

end SatakeTheory.SmoothCrystalsLight

end
