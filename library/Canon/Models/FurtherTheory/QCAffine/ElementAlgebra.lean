import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.DiagramElements
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ElementPairs

/-!
# The simplicial algebra of the elements of a diagram, functorially

The elements of a diagram `X` of simplicial sets on polynomial algebras form a diagram of polynomial
algebras.  Its simplicial algebra is functorial in `X`, and the pairs of an element and a map from a
polynomial algebra to its first one map naturally both to the values of `X` and to the tuples in
that simplicial algebra.  For the diagram of tuples in a simplicial algebra the elements give a map
back to it.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.14 and Corollary 5.5.9.3.

## Main definitions

* `FurtherTheory.QCAffine.elementAlgebra k`, `FurtherTheory.QCAffine.elementPairs k`.
* `FurtherTheory.QCAffine.elementPairsToValues k`,
  `FurtherTheory.QCAffine.elementPairsToTuples k`: the two maps.
* `FurtherTheory.QCAffine.elementCounit k`: the map back to a simplicial algebra.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry SatakeTheory.AnimatedEquivalence
  CobordismProgram

noncomputable section

namespace FurtherTheory.QCAffine

variable {k : Type u} [CommRing k] {X Y Z : (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}}

/-- A map of diagrams maps the elements, over the polynomial algebras. -/
def elementsMap (φ : X ⟶ Y) : elements X ⟶ elements Y :=
  Bisimplicial.diag.map (coefficientBarMap (𝟭 _) φ (𝟙 _))

theorem elementsMap_chain (φ : X ⟶ Y) : elementsMap φ ≫ elementsChain Y = elementsChain X :=
  rfl

/-- The points of the algebra of the elements of the target at the elements of the source. -/
def elementFamily (φ : X ⟶ Y) :
    PointsFamily (elementsChain X) (diagramAlgebra (elementsChain Y)) :=
  (diagramAlgebra.points (elementsChain Y)).restrict (elementsMap φ)

variable (k) in
/-- **The simplicial algebra of the elements of a diagram**, functorially. -/
def elementAlgebra :
    ((PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}) ⥤ SimplicialObject (CommAlgCat.{u} k) where
  obj X := diagramAlgebra (elementsChain X)
  map φ := diagramAlgebra.desc _ (elementFamily φ)
  map_id X := by
    refine diagramAlgebra.hom_ext _ ((diagramAlgebra.points_postcomp_desc _ _).trans ?_)
    rfl
  map_comp φ ψ := by
    refine diagramAlgebra.hom_ext _ ((diagramAlgebra.points_postcomp_desc _ _).trans ?_)
    refine PointsFamily.ext (funext fun n => funext fun σ => ?_)
    refine AlgHom.ext fun x => Eq.symm ?_
    change ((diagramAlgebra.desc _ (elementFamily ψ)).app n).hom
      (((diagramAlgebra.desc _ (elementFamily φ)).app n).hom
        (jointIncl (diagramSource (elementsChain _) (n := n)) σ x)) = _
    refine (congrArg ((diagramAlgebra.desc _ (elementFamily ψ)).app n).hom
      (desc_app_jointIncl _ (elementFamily φ) σ x)).trans ?_
    exact desc_app_jointIncl _ (elementFamily ψ) ((elementsMap φ).app n σ) x

/-- A map of diagrams maps the pairs of an element and a map to its first algebra. -/
def elementPairsMap (φ : X ⟶ Y) (a : PolynomialAlgebraCat k) :
    diagramPointsTotal (elementsChain X) a ⟶ diagramPointsTotal (elementsChain Y) a where
  app n := ↾fun d => ⟨(elementsMap φ).app n d.1, d.2⟩
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨σ, v⟩ => ?_
    have h := NatTrans.naturality_apply (elementsMap φ) θ σ
    exact Sigma.ext h HEq.rfl

variable (k) in
/-- The pairs of an element and a map to its first algebra, as a diagram in the algebra mapped
from. -/
def elementPairs :
    ((PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}) ⥤ (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u} where
  obj X :=
    { obj := fun a => diagramPointsTotal (elementsChain X) a.unop
      map := fun f => diagramPointsPrecomp _ f.unop
      map_id := fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        Sigma.ext rfl (heq_of_eq (Category.id_comp _))
      map_comp := fun _ _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _)) }
  map φ := { app := fun a => elementPairsMap φ a.unop, naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The value of a pair is that of its element along the map to its last algebra. -/
theorem pairsToValue_apply (a : PolynomialAlgebraCat k) {n : SimplexCategoryᵒᵖ}
    (σ : BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n) (v : a ⟶ σ.1.1.obj 0) :
    (pairsToValue X a).app n ⟨σ, v⟩ =
      (X.map (v ≫ σ.1.1.map (homOfLE (Fin.zero_le (Fin.last _)))).op).app n σ.2 :=
  rfl

variable (k) in
/-- **The pairs evaluate to the values**, naturally. -/
def elementPairsToValues : elementPairs k ⟶ 𝟭 _ where
  app X :=
    { app := fun a => pairsToValue X a.unop
      naturality := fun a b f => by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun d => ?_
        obtain ⟨σ, v⟩ := d
        exact presheafMap_comp_app X f.unop _ (Category.assoc _ _ _) _ }
  naturality X Y φ := by
    refine NatTrans.ext (funext fun a => SSet.hom_ext fun n =>
      ConcreteCategory.hom_ext _ _ fun d => ?_)
    obtain ⟨σ, v⟩ := d
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) n) _).symm

/-- The pairs give tuples in the simplicial algebra of the elements. -/
def elementPairsToTuple (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}) (a : PolynomialAlgebraCat k) :
    diagramPointsTotal (elementsChain X) a ⟶
      (tupleSpace (diagramAlgebra (elementsChain X)) a.arity).obj :=
  diagramPointsTotalMap (elementsChain X) a ≫
    { app := fun n => ↾fun (φ : a.Ring →ₐ[k] jointRing (diagramSource (elementsChain X) (n := n)))
        i => φ (MvPolynomial.X i)
      naturality := fun _ _ _ => rfl }

variable (k) in
/-- **The pairs give tuples in the simplicial algebra of the elements**, naturally. -/
def elementPairsToTuples :
    elementPairs k ⟶ elementAlgebra k ⋙ simplicialPoints k ⋙
      (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) where
  app X :=
    { app := fun a => elementPairsToTuple X a.unop
      naturality := fun a b f => by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨σ, v⟩ => funext fun i => ?_
        exact AlgHom.congr_fun (MvPolynomial.aeval_unique
          ((jointIncl (diagramSource (elementsChain X) (n := n)) σ).comp (polyMap v)))
          (polyMap f.unop (MvPolynomial.X i)) }
  naturality X Y φ := by
    refine NatTrans.ext (funext fun a => SSet.hom_ext fun n =>
      ConcreteCategory.hom_ext _ _ fun ⟨σ, v⟩ => funext fun i => ?_)
    exact (desc_app_jointIncl _ (elementFamily φ) σ (polyMap v (MvPolynomial.X i))).symm

/-- Substitution along a map of polynomial algebras, as a map of algebras. -/
theorem aeval_substTuple {R S : PolynomialAlgebraCat k} (f : R ⟶ S) {A : Type u} [CommRing A]
    [Algebra k A] (v : Fin S.arity → A) :
    MvPolynomial.aeval (substTuple f v) = (MvPolynomial.aeval v).comp (polyMap f) :=
  (MvPolynomial.aeval_unique ((MvPolynomial.aeval v).comp (polyMap f))).symm

/-- The point of a chain of polynomial algebras with a tuple for the last one, at the first. -/
def chainPoint {n : ℕ} (C : ComposableArrows (PolynomialAlgebraCat k) n) {A : Type u} [CommRing A]
    [Algebra k A] (x : Fin (C.obj (Fin.last _)).arity → A) : (C.obj 0).Ring →ₐ[k] A :=
  (MvPolynomial.aeval x).comp (polyMap (C.map (homOfLE (Fin.zero_le (Fin.last _)))))

theorem comp_chainPoint {n : ℕ} (C : ComposableArrows (PolynomialAlgebraCat k) n) {A A' : Type u}
    [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] (g : A →ₐ[k] A')
    (x : Fin (C.obj (Fin.last _)).arity → A) :
    g.comp (chainPoint C x) = chainPoint C fun i => g (x i) :=
  congrArg (AlgHom.comp · (polyMap (C.map (homOfLE (Fin.zero_le (Fin.last _))))))
    (MvPolynomial.comp_aeval x g)

theorem chainPoint_pull {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (C : ComposableArrows (PolynomialAlgebraCat k) n.unop.len) {A : Type u} [CommRing A]
    [Algebra k A] (x : Fin (C.obj (Fin.last _)).arity → A) :
    (chainPoint (pullChain θ C) (substTuple (lastMap θ C) x)).comp (polyMap (firstMap θ C)) =
      chainPoint C x := by
  have e : firstMap θ C ≫ (pullChain θ C).map (homOfLE (Fin.zero_le (Fin.last _))) ≫ lastMap θ C =
      C.map (homOfLE (Fin.zero_le (Fin.last _))) :=
    (congrArg (_ ≫ ·) (C.map_comp (homOfLE _) (homOfLE _)).symm).trans
      (C.map_comp (homOfLE _) (homOfLE _)).symm
  rw [chainPoint, chainPoint, aeval_substTuple, ← e]
  rfl

/-- An element of the diagram of tuples gives a point at its first algebra. -/
def elementPoints (B : SimplicialObject (CommAlgCat.{u} k)) :
    PointsFamily (elementsChain ((simplicialPoints k).obj B ⋙ ObjectProperty.ι _)) B where
  point {n} σ :=
    let σ' : BarSimplex ((simplicialPoints k).obj B ⋙ ObjectProperty.ι _)
      ((Functor.const _).obj PUnit) n.unop.len n := σ
    chainPoint σ'.1.1 σ'.2
  map_point {n l} θ σ := by
    let σ' : BarSimplex ((simplicialPoints k).obj B ⋙ ObjectProperty.ι _)
      ((Functor.const _).obj PUnit) n.unop.len n := σ
    have h₁ := congrArg (AlgHom.comp (B.map θ).hom) (chainPoint_pull θ σ'.1.1 σ'.2)
    have h₂ := comp_chainPoint (pullChain θ σ'.1.1) (B.map θ).hom
      (substTuple (lastMap θ σ'.1.1) σ'.2)
    have h₃ : diagramTransition (elementsChain _) θ σ = firstMap θ σ'.1.1 := Category.comp_id _
    refine h₁.symm.trans ((AlgHom.comp_assoc _ _ _).symm.trans ?_)
    rw [h₂, h₃]
    rfl

variable (k) in
/-- **The map back to a simplicial algebra** from the algebra of the elements of its tuples. -/
def elementCounit : simplicialPoints k ⋙ (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) ⋙
    elementAlgebra k ⟶ 𝟭 _ where
  app B := diagramAlgebra.desc _ (elementPoints B)
  naturality B B' φ := by
    refine diagramAlgebra.hom_ext _ (PointsFamily.ext (funext fun n => funext fun σ =>
      AlgHom.ext fun q => ?_))
    let X := (simplicialPoints k).obj B ⋙ ObjectProperty.ι fun Y : SSet.{u} => Y.KanComplex
    let σ' : BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n := σ
    change (diagramAlgebra.desc _ (elementPoints B')).app n
        ((diagramAlgebra.desc _ (elementFamily
          (Functor.whiskerRight ((simplicialPoints k).map φ) (ObjectProperty.ι _)))).app n
            (jointIncl _ σ q)) =
      (φ.app n).hom ((diagramAlgebra.desc _ (elementPoints B)).app n (jointIncl _ σ q))
    rw [desc_app_jointIncl, desc_app_jointIncl]
    refine (desc_app_jointIncl _ (elementPoints B') _ _).trans ?_
    exact (AlgHom.congr_fun (comp_chainPoint σ'.1.1 (φ.app n).hom σ'.2) q).symm

/-- The evaluation of the tuples factors through the map back. -/
theorem elementPairsToTuple_counit (B : SimplicialObject (CommAlgCat.{u} k))
    (a : PolynomialAlgebraCat k) :
    elementPairsToTuple ((simplicialPoints k).obj B ⋙ ObjectProperty.ι _) a ≫
        (((simplicialPoints k).map ((elementCounit k).app B)).app (op a)).hom =
      pairsToValue ((simplicialPoints k).obj B ⋙ ObjectProperty.ι _) a := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨σ, v⟩ => funext fun i => ?_
  exact desc_app_jointIncl _ (elementPoints B) σ (polyMap v (MvPolynomial.X i))

end FurtherTheory.QCAffine
