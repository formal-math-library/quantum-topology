import Canon.Lemmas.SSet.SpacesNerve.Vertices
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.InfinityCat.CoherentBottom
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Two points as the coproduct of two points in the ∞-category of spaces

In the Kan part of the coherent nerve of simplicial sets the two-point discrete space is the
colimit of the constant diagram at the point on two vertices.  A family of cocones under that
diagram is the same as one under the one-vertex diagram at the two-point space, because a simplex
of maps out of two points is a pair of simplices of maps out of the point; and a vertex is the
colimit of itself.

## Main results

* `SpacesTwoPoints.exists_isColimitCocone_twoPoints`.
-/

universe u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Opposite SSet CoherentNerve

noncomputable section

namespace SpacesTwoPoints

open NerveComponents SpacesExamples

/-- The vertex of the two-point space. -/
abbrev two : (SpacesNerve.KanPart.{u} : SSet.{u + 1}) _⦋0⦌ := discrete (ULift.{u} (Fin 2))

/-- The point, as a simplicial set. -/
abbrev Pt : SSet.{u} := value SpacesNerve.point.{u}

/-- The two points, as a simplicial set. -/
abbrev Two : SSet.{u} := value two.{u}

/-- A simplex of the point in every dimension. -/
def ptSimplex (e : SimplexCategoryᵒᵖ) : Pt.{u}.obj e :=
  stdSimplex.objEquiv.symm (SimplexCategory.const e.unop ⦋0⦌ 0)

/-- The point has one simplex in every dimension. -/
theorem eq_ptSimplex {e : SimplexCategoryᵒᵖ} (z : Pt.{u}.obj e) : z = ptSimplex e :=
  stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The inclusion of one of the two points. -/
def pick (i : Fin 2) : Pt.{u} ⟶ Two.{u} where
  app _ := ↾fun _ => (ULift.up i : ULift.{u} (Fin 2))

/-- Maps out of two points give maps out of the point by restriction to one of them. -/
def restrict (i : Fin 2) : BottomTransfer (fun _ : PUnit.{1} => Two.{u}) Pt.{u} where
  map {y d} s := sComp (constSimplex (pick i) d) (s PUnit.unit)
  map_map {y d d'} θ s := by rw [sComp_map, map_constSimplex]
  map_sComp {y z d} s t := (sComp_assoc _ _ t).symm

/-- Pairs of maps out of the point give maps out of two points. -/
def pairing : BottomTransfer (fun _ : Fin 2 => Pt.{u}) Two.{u} where
  map {y d} s :=
    { app := fun e f => ↾fun t => (s (ULift.down t)).app e f (ptSimplex e)
      naturality := fun {e e'} φ f => by
        ext t
        refine Eq.trans ?_ (ConcreteCategory.congr_hom ((s (ULift.down t)).naturality φ f)
          (ptSimplex e))
        change (s (ULift.down t)).app e' _ (ptSimplex e') = _
        rw [← eq_ptSimplex (Pt.{u}.map φ (ptSimplex e))]
        rfl }
  map_map _ _ := rfl
  map_sComp _ _ := rfl

/-- A map out of two points is the pair of its restrictions. -/
theorem pairing_restrict {y : SSet.{u}} {d : SimplexCategoryᵒᵖ} (w : (sHom Two.{u} y).obj d) :
    (pairing.map fun i => (restrict i).map fun _ => w) = w := by
  refine Functor.functorHom_ext fun e f => ?_
  ext t
  rfl

/-- The restrictions of a pair are its members. -/
theorem restrict_pairing {y : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (s : Fin 2 → (sHom Pt.{u} y).obj d) (i : Fin 2) :
    ((restrict i).map fun _ => pairing.map s) = s i := by
  refine Functor.functorHom_ext fun e f => ?_
  ext z
  change (s i).app e f (ptSimplex e) = _
  rw [← eq_ptSimplex z]
  rfl

/-- The shape of the diagram: two vertices. -/
abbrev Shape : SSet.{u + 1} := InfinityCat.DiscreteDiagram.sset (ULift.{u + 1} (Fin 2))

/-- The shape is a finite simplicial set. -/
theorem finite_shape : SSet.Finite Shape.{u} where
  finite := by
    obtain ⟨f, hf⟩ :=
      InfinityCat.DiscreteDiagram.exists_surjective_N (ULift.{u + 1} (Fin 2))
    exact Finite.of_surjective f hf

/-- The diagram with one vertex, at two points. -/
abbrev oneDiagram : (Δ[0] : SSet.{u + 1}) ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}) :=
  SSet.const two

/-- The diagram with two vertices, both at the point. -/
abbrev pairDiagram : Shape.{u} ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}) :=
  SSet.const SpacesNerve.point

/-! ### Cylinders -/

variable {Z Z' : SSet.{u + 1}}

/-- The cylinder over one of the two vertices. -/
abbrev side (Z : SSet.{u + 1}) (k : Fin 2) :
    ((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] ⟶ (Shape.{u} ⊗ Z) ⊗ Δ[1] :=
  ((SSet.const (ULift.up k : ULift.{u + 1} (Fin 2)) : (Δ[0] : SSet.{u + 1}) ⟶ Shape.{u}) ▷ Z) ▷
    Δ[1]

/-- The projection of the cylinder over two vertices to that over one. -/
abbrev proj (Z : SSet.{u + 1}) :
    (Shape.{u} ⊗ Z) ⊗ Δ[1] ⟶ ((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] :=
  (stdSimplex.isTerminalObj₀.from Shape.{u} ▷ Z) ▷ Δ[1]

/-- Two maps on the cylinders over one vertex, as a map on the cylinder over two. -/
def glue {X : SSet.{u + 1}} (g : Fin 2 → (((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] ⟶ X)) :
    (Shape.{u} ⊗ Z) ⊗ Δ[1] ⟶ X where
  app d := ↾fun x => (g (ULift.down x.1.1)).app d ((proj Z).app d x)
  naturality d d' θ := by
    ext x
    exact (congrArg ((g (ULift.down x.1.1)).app d')
      (NatTrans.naturality_apply (proj Z) θ x)).trans
        (NatTrans.naturality_apply (g (ULift.down x.1.1)) θ _)

/-- The glued map restricts to the given ones. -/
theorem side_glue {X : SSet.{u + 1}} (g : Fin 2 → (((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] ⟶ X))
    (k : Fin 2) : side Z k ≫ glue g = g k := by
  ext d x
  refine congrArg ((g k).app d) (Prod.ext (Prod.ext ?_ rfl) rfl)
  exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A map on the cylinder over two vertices is determined by its two restrictions. -/
theorem side_hom_ext {X : SSet.{u + 1}} {G G' : (Shape.{u} ⊗ Z) ⊗ Δ[1] ⟶ X}
    (h : ∀ k, side Z k ≫ G = side Z k ≫ G') : G = G' := by
  ext d ⟨⟨k, z⟩, t⟩
  have e := congrArg (fun φ => φ.app d ((proj Z).app d ((k, z), t))) (h k.down)
  exact e

/-- A simplex of a cylinder over the vertex `0` is in the bottom end. -/
theorem eq_ι₀_of_thr {A : SSet.{u + 1}} {d : SimplexCategoryᵒᵖ}
    (x : (A ⊗ Δ[1] : SSet.{u + 1}).obj d) (hx : ∀ a, thr.{u} (snd A Δ[1]) x a = 0) :
    x = ι₀.app d x.1 :=
  Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => hx ⟨i⟩))))

/-- A simplex of a cylinder over the vertex `1` is in the top end. -/
theorem eq_ι₁_of_thr {A : SSet.{u + 1}} {d : SimplexCategoryᵒᵖ}
    (x : (A ⊗ Δ[1] : SSet.{u + 1}).obj d) (hx : ∀ a, thr.{u} (snd A Δ[1]) x a = 1) :
    x = ι₁.app d x.1 :=
  Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => hx ⟨i⟩))))

/-- The constant map at a vertex takes the degeneracies of the vertex of its value. -/
theorem const_app_val {A : SSet.{u + 1}} (v : (SpacesNerve.KanPart.{u} : SSet.{u + 1}) _⦋0⦌)
    {d : SimplexCategoryᵒᵖ} (a : A.obj d) :
    ((SSet.const v : A ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1})).app d a).1 =
      (SimplicialNerve SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (vertexOf (value v)) :=
  congrArg ((SimplicialNerve SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
    (eq_vertexOf v.1)

/-! ### The two passages -/

/-- The legs of a family of cocones under the one-vertex diagram. -/
def oneLegs (f : Z ⟶ coconeSpace oneDiagram.{u}) :
    ((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] ⟶ SimplicialNerve SSet.{u} :=
  coconeSpaceCylinder f ≫ (SpacesNerve.KanPart.{u}).ι

/-- The legs of a family of cocones under the two-vertex diagram. -/
def pairLegs (g : Z ⟶ coconeSpace pairDiagram.{u}) (k : Fin 2) :
    ((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] ⟶ SimplicialNerve SSet.{u} :=
  side Z k ≫ coconeSpaceCylinder g ≫ (SpacesNerve.KanPart.{u}).ι

/-- The legs over the bottom are constant at two points. -/
theorem oneLegs_app_zero (f : Z ⟶ coconeSpace oneDiagram.{u}) {d : SimplexCategoryᵒᵖ}
    (x : (((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1]).obj d) (hx : ∀ a, thr.{u} (snd _ _) x a = 0) :
    (oneLegs f).app d x =
      (SimplicialNerve SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf Two) := by
  rw [eq_ι₀_of_thr x hx]
  exact (congrArg (fun φ => (φ.app d x.1).1) (ι₀_coconeSpaceCylinder f)).trans
    (const_app_val two _)

/-- The legs over the bottom are constant at the point. -/
theorem pairLegs_app_zero (g : Z ⟶ coconeSpace pairDiagram.{u}) (k : Fin 2)
    {d : SimplexCategoryᵒᵖ} (x : (((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1]).obj d)
    (hx : ∀ a, thr.{u} (snd _ _) x a = 0) :
    (pairLegs g k).app d x =
      (SimplicialNerve SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf Pt) := by
  rw [eq_ι₀_of_thr x hx]
  exact (congrArg (fun φ => (φ.app d
      (((SSet.const (ULift.up k : ULift.{u + 1} (Fin 2)) : (Δ[0] : SSet.{u + 1}) ⟶ Shape.{u}) ▷
        Z).app d x.1)).1) (ι₀_coconeSpaceCylinder g)).trans (const_app_val SpacesNerve.point _)

/-- The legs over the top are the apex. -/
theorem oneLegs_app_one (f : Z ⟶ coconeSpace oneDiagram.{u}) {d : SimplexCategoryᵒᵖ}
    (x : (((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1]).obj d) (hx : ∀ a, thr.{u} (snd _ _) x a = 1) :
    (oneLegs f).app d x = ((f ≫ pullback.snd _ _).app d x.1.2).1 := by
  conv_lhs => rw [eq_ι₁_of_thr x hx]
  exact congrArg (fun φ => (φ.app d x.1).1) (ι₁_coconeSpaceCylinder f)

/-- The legs over the top are the apex. -/
theorem pairLegs_app_one (g : Z ⟶ coconeSpace pairDiagram.{u}) (k : Fin 2)
    {d : SimplexCategoryᵒᵖ} (x : (((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1]).obj d)
    (hx : ∀ a, thr.{u} (snd _ _) x a = 1) :
    (pairLegs g k).app d x = ((g ≫ pullback.snd _ _).app d x.1.2).1 := by
  conv_lhs => rw [eq_ι₁_of_thr x hx]
  exact congrArg (fun φ => (φ.app d
      (((SSet.const (ULift.up k : ULift.{u + 1} (Fin 2)) : (Δ[0] : SSet.{u + 1}) ⟶ Shape.{u}) ▷
        Z).app d x.1)).1) (ι₁_coconeSpaceCylinder g)

/-- The legs under the one-vertex diagram can take a new bottom. -/
theorem isConstantAtZero_oneLegs (f : Z ⟶ coconeSpace oneDiagram.{u}) :
    BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => Two.{u}) PUnit.unit
      (fun _ => oneLegs f) (snd _ _) :=
  ⟨fun _ _ x hx => oneLegs_app_zero f x hx, fun _ _ _ _ => rfl⟩

/-- The two legs can be paired. -/
theorem isConstantAtZero_pairLegs (g : Z ⟶ coconeSpace pairDiagram.{u}) :
    BottomTransfer.IsConstantAtZero (fun _ : Fin 2 => Pt.{u}) 0 (pairLegs g) (snd _ _) :=
  ⟨fun k _ x hx => pairLegs_app_zero g k x hx,
    fun k _ x hx => (pairLegs_app_one g k x hx).trans (pairLegs_app_one g 0 x hx).symm⟩

/-- A map with a new bottom takes values in Kan complexes when the given map and the bottom
do. -/
theorem kanComplex_nerveMap {ι : Type} {m : ι → SSet.{u}} {m' : SSet.{u}} (hm : KanComplex m')
    (T : BottomTransfer m m') {L : SSet.{u + 1}} {i₀ : ι} {h : ι → (L ⟶ SimplicialNerve SSet.{u})}
    {τ : L ⟶ Δ[1]} (H : BottomTransfer.IsConstantAtZero m i₀ h τ)
    (hk : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) i, KanComplex (((h i₀).app d x).obj ⟨i⟩))
    (d : SimplexCategoryᵒᵖ) (x : L.obj d) (i : ULift.{u} (Fin (d.unop.len + 1))) :
    KanComplex (((T.nerveMap H).app d x).obj ⟨i⟩) := by
  change KanComplex (BottomTransfer.bottomObj m' (thr.{u} τ x i) (((h i₀).app d x).obj ⟨i⟩))
  generalize thr.{u} τ x i = ε
  match ε with
  | 0 => exact hm
  | 1 => exact hk d x i

/-- The values of a map to the Kan part are Kan complexes. -/
theorem kanComplex_ι {L : SSet.{u + 1}} (φ : L ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}))
    (d : SimplexCategoryᵒᵖ) (x : L.obj d) (i : ULift.{u} (Fin (d.unop.len + 1))) :
    KanComplex (((φ ≫ (SpacesNerve.KanPart.{u}).ι).app d x).obj ⟨i⟩) :=
  SpacesNerve.kanComplex_obj (φ.app d x) i

/-- The legs obtained by restriction to one of the two points. -/
def restrictLeg (f : Z ⟶ coconeSpace oneDiagram.{u}) (k : Fin 2) :
    ((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}) :=
  liftKan ((restrict k).nerveMap (isConstantAtZero_oneLegs f))
    (kanComplex_nerveMap (SpacesNerve.kanComplex_obj SpacesNerve.point ⟨0⟩) _ _
      (kanComplex_ι (coconeSpaceCylinder f)))

/-- Restricted to the two points, cocones under two points are cocones under a pair of points. -/
theorem exists_toPair (f : Z ⟶ coconeSpace oneDiagram.{u}) :
    ∃ g : Z ⟶ coconeSpace pairDiagram.{u}, coconeSpaceCylinder g = glue (restrictLeg f) ∧
      g ≫ pullback.snd _ _ = f ≫ pullback.snd _ _ := by
  refine exists_coconeSpaceCylinder_eq _ _ ?_ ?_
  · ext d ⟨k, z⟩
    refine Subtype.ext (Eq.trans ?_ (const_app_val SpacesNerve.point k).symm)
    exact (restrict k.down).nerveMap_app_of_zero _ _ fun _ => rfl
  · ext d ⟨k, z⟩
    refine Subtype.ext ?_
    refine ((restrict k.down).nerveMap_app_of_one _ _ fun _ => rfl).trans ?_
    exact oneLegs_app_one f _ fun _ => rfl

/-- The family of cocones under a pair of points given by one under two points. -/
def toPair (f : Z ⟶ coconeSpace oneDiagram.{u}) : Z ⟶ coconeSpace pairDiagram.{u} :=
  (exists_toPair f).choose

/-- The apex is kept. -/
theorem toPair_snd (f : Z ⟶ coconeSpace oneDiagram.{u}) :
    toPair f ≫ pullback.snd _ _ = f ≫ pullback.snd _ _ :=
  (exists_toPair f).choose_spec.2

/-- The legs of the family under a pair of points. -/
theorem pairLegs_toPair (f : Z ⟶ coconeSpace oneDiagram.{u}) (k : Fin 2) :
    pairLegs (toPair f) k = (restrict k).nerveMap (isConstantAtZero_oneLegs f) := by
  rw [pairLegs, toPair, (exists_toPair f).choose_spec.1, ← Category.assoc, side_glue]
  rfl

/-- The legs obtained by pairing. -/
def pairedLeg (g : Z ⟶ coconeSpace pairDiagram.{u}) :
    ((Δ[0] : SSet.{u + 1}) ⊗ Z) ⊗ Δ[1] ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}) :=
  liftKan (pairing.nerveMap (isConstantAtZero_pairLegs g))
    (kanComplex_nerveMap (SpacesNerve.kanComplex_obj two ⟨0⟩) _ _
      (kanComplex_ι (side Z 0 ≫ coconeSpaceCylinder g)))

/-- Paired, cocones under a pair of points are cocones under two points. -/
theorem exists_toOne (g : Z ⟶ coconeSpace pairDiagram.{u}) :
    ∃ f : Z ⟶ coconeSpace oneDiagram.{u}, coconeSpaceCylinder f = pairedLeg g ∧
      f ≫ pullback.snd _ _ = g ≫ pullback.snd _ _ := by
  refine exists_coconeSpaceCylinder_eq _ _ ?_ ?_
  · ext d x
    refine Subtype.ext (Eq.trans ?_ (const_app_val two x.1).symm)
    exact pairing.nerveMap_app_of_zero _ _ fun _ => rfl
  · ext d x
    refine Subtype.ext ?_
    refine (pairing.nerveMap_app_of_one _ _ fun _ => rfl).trans ?_
    exact pairLegs_app_one g 0 _ fun _ => rfl

/-- The family of cocones under two points given by one under a pair of points. -/
def toOne (g : Z ⟶ coconeSpace pairDiagram.{u}) : Z ⟶ coconeSpace oneDiagram.{u} :=
  (exists_toOne g).choose

/-- The apex is kept. -/
theorem toOne_snd (g : Z ⟶ coconeSpace pairDiagram.{u}) :
    toOne g ≫ pullback.snd _ _ = g ≫ pullback.snd _ _ :=
  (exists_toOne g).choose_spec.2

/-- The legs of the family under two points. -/
theorem oneLegs_toOne (g : Z ⟶ coconeSpace pairDiagram.{u}) :
    oneLegs (toOne g) = pairing.nerveMap (isConstantAtZero_pairLegs g) := by
  rw [oneLegs, toOne, (exists_toOne g).choose_spec.1]
  rfl

/-- A transfer takes equal families to equal simplices. -/
theorem sigma_map_congr {ι : Type} {m : ι → SSet.{u}} {m' : SSet.{u}} (T : BottomTransfer m m')
    {y y' : SSet.{u}} (hy : y = y') {d : SimplexCategoryᵒᵖ} (s : ∀ i, (sHom (m i) y).obj d)
    (s' : ∀ i, (sHom (m i) y').obj d)
    (h : ∀ i, (⟨m i, y, s i⟩ : Σ A B : SSet.{u}, (sHom A B).obj d) = ⟨m i, y', s' i⟩) :
    (⟨m', y, T.map s⟩ : Σ A B : SSet.{u}, (sHom A B).obj d) = ⟨m', y', T.map s'⟩ := by
  subst hy
  obtain rfl : s = s' := funext fun i => by
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h i
  rfl

/-- Pairing undoes restriction. -/
theorem toOne_toPair (f : Z ⟶ coconeSpace oneDiagram.{u}) : toOne (toPair f) = f := by
  refine coconeSpace_hom_ext_cylinder ((cancel_mono (SpacesNerve.KanPart.{u}).ι).1 ?_)
    ((toOne_snd _).trans (toPair_snd f))
  change oneLegs (toOne (toPair f)) = oneLegs f
  rw [oneLegs_toOne]
  refine pairing.nerveMap_eq _ _ (fun d x hx => oneLegs_app_zero f x hx) (fun d x hx => ?_) ?_
  · rw [pairLegs_app_one _ _ x hx, oneLegs_app_one _ x hx, toPair_snd]
  · intro d x a b ha hb d' v
    let w := ((isConstantAtZero_oneLegs f).isBottomed x).leg ha hb v PUnit.unit
    have hy : ((pairLegs (toPair f) 0).app d x).obj ⟨b⟩ = ((oneLegs f).app d x).obj ⟨b⟩ := by
      rw [pairLegs_toPair]
      exact congrArg (fun s : Σ A B : SSet.{u}, (sHom A B).obj d' => s.2.1)
        (((restrict 0).functor_sigma ((isConstantAtZero_oneLegs f).isBottomed x) a b
          (ha ▸ Fin.zero_le _) v).trans ((restrict 0).sigma_bottomApp_zero_one ha hb _ _ _))
    refine ((sigma_map_congr pairing hy _ (fun i => (restrict i).map fun _ => w) fun i =>
      BottomTransfer.leg_eq_map (isConstantAtZero_pairLegs (toPair f)) i (restrict i)
        (isConstantAtZero_oneLegs f) (pairLegs_toPair f i) x ha hb v).trans ?_)
    rw [pairing_restrict]
    exact mk_sCast _ _ _

/-- Restriction undoes pairing. -/
theorem toPair_toOne (g : Z ⟶ coconeSpace pairDiagram.{u}) : toPair (toOne g) = g := by
  refine coconeSpace_hom_ext_cylinder ((cancel_mono (SpacesNerve.KanPart.{u}).ι).1 ?_)
    ((toPair_snd _).trans (toOne_snd g))
  refine side_hom_ext fun k => ?_
  change pairLegs (toPair (toOne g)) k = pairLegs g k
  rw [pairLegs_toPair]
  refine (restrict k).nerveMap_eq _ _ (fun d x hx => pairLegs_app_zero g k x hx)
    (fun d x hx => ?_) ?_
  · rw [pairLegs_app_one _ _ x hx, oneLegs_app_one _ x hx, toOne_snd]
  · intro d x a b ha hb d' v
    let s := ((isConstantAtZero_pairLegs g).isBottomed x).leg ha hb v
    have hy : ((oneLegs (toOne g)).app d x).obj ⟨b⟩ = ((pairLegs g 0).app d x).obj ⟨b⟩ := by
      rw [oneLegs_toOne]
      exact congrArg (fun s : Σ A B : SSet.{u}, (sHom A B).obj d' => s.2.1)
        ((pairing.functor_sigma ((isConstantAtZero_pairLegs g).isBottomed x) a b
          (ha ▸ Fin.zero_le _) v).trans (pairing.sigma_bottomApp_zero_one ha hb _ _ _))
    refine ((sigma_map_congr (restrict k) hy _ (fun _ => pairing.map s) fun i =>
      BottomTransfer.leg_eq_map (isConstantAtZero_oneLegs (toOne g)) i pairing
        (isConstantAtZero_pairLegs g) (oneLegs_toOne g) x ha hb v).trans ?_)
    rw [restrict_pairing]
    exact mk_sCast _ _ _

/-- A map with a new bottom only depends on the maps. -/
theorem nerveMap_congr {ι : Type} {m : ι → SSet.{u}} {m' : SSet.{u}} (T : BottomTransfer m m')
    {L : SSet.{u + 1}} {i₀ : ι} {h h' : ι → (L ⟶ SimplicialNerve SSet.{u})} {τ τ' : L ⟶ Δ[1]}
    (H : BottomTransfer.IsConstantAtZero m i₀ h τ)
    (H' : BottomTransfer.IsConstantAtZero m i₀ h' τ') (hh : ∀ i, h i = h' i) (ht : τ = τ') :
    T.nerveMap H = T.nerveMap H' := by
  obtain rfl : h = h' := funext hh
  subst ht
  rfl

/-- Restriction is natural. -/
theorem comp_toPair (j : Z' ⟶ Z) (f : Z ⟶ coconeSpace oneDiagram.{u}) :
    j ≫ toPair f = toPair (j ≫ f) := by
  refine coconeSpace_hom_ext_cylinder ((cancel_mono (SpacesNerve.KanPart.{u}).ι).1 ?_) ?_
  · refine side_hom_ext fun k => ?_
    rw [coconeSpaceCylinder_comp]
    change ((Δ[0] : SSet.{u + 1}) ◁ j) ▷ Δ[1] ≫ pairLegs (toPair f) k = pairLegs (toPair (j ≫ f)) k
    rw [pairLegs_toPair, pairLegs_toPair, BottomTransfer.comp_nerveMap]
    refine nerveMap_congr _ _ _ (fun _ => ?_) rfl
    rw [oneLegs, oneLegs, coconeSpaceCylinder_comp, Category.assoc]
  · rw [Category.assoc, toPair_snd, toPair_snd, Category.assoc]

/-- Pairing is natural. -/
theorem comp_toOne (j : Z' ⟶ Z) (g : Z ⟶ coconeSpace pairDiagram.{u}) :
    j ≫ toOne g = toOne (j ≫ g) := by
  refine coconeSpace_hom_ext_cylinder ((cancel_mono (SpacesNerve.KanPart.{u}).ι).1 ?_) ?_
  · rw [coconeSpaceCylinder_comp, Category.assoc]
    change _ ≫ oneLegs (toOne g) = oneLegs (toOne (j ≫ g))
    rw [oneLegs_toOne, oneLegs_toOne, BottomTransfer.comp_nerveMap]
    refine nerveMap_congr _ _ _ (fun k => ?_) rfl
    rw [pairLegs, pairLegs, coconeSpaceCylinder_comp, Category.assoc]
    rfl
  · rw [Category.assoc, toOne_snd, toOne_snd, Category.assoc]

/-- The cocones under two points are the cocones under a pair of points. -/
def coconeSpaceIso : coconeSpace oneDiagram.{u} ≅ coconeSpace pairDiagram.{u} where
  hom := toPair (𝟙 _)
  inv := toOne (𝟙 _)
  hom_inv_id := by rw [comp_toOne, Category.comp_id, toOne_toPair]
  inv_hom_id := by rw [comp_toPair, Category.comp_id, toPair_toOne]

/-! ### A vertex is the colimit of itself -/

/-- In the Kan part the constant cocone at two points is a colimit. -/
theorem isColimitCocone_const_two :
    InfinityCat.IsColimitCocone
      (SSet.const two : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}))
      two := by
  let X : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
    ⟨Two, SpacesNerve.kanComplex_obj two ⟨0⟩⟩
  have hX : SpacesNerve.iso.hom.app _ (vertexOf X) = two :=
    Subtype.ext ((eq_vertexOf _).trans (eq_vertexOf two.1).symm)
  have h := (InfinityCat.isColimitCocone_comp_iso_iff SpacesNerve.iso.hom _ _).2
    (KanNerveConstColimit.isColimitCocone_const stdSimplex.isTerminalObj₀ X)
  rwa [const_comp, hX] at h

/-- **Two points are the colimit of the constant diagram at the point on two vertices.** -/
theorem exists_isColimitCocone_twoPoints :
    ∃ c : (coconeSpace pairDiagram.{u}) _⦋0⦌, coconeApex c = two ∧ IsColimitCocone c := by
  obtain ⟨c₁, hl, ha⟩ := exists_coconeCylinder_eq (p := oneDiagram.{u}) (SSet.const two) two
    (comp_const _ _) (comp_const _ _)
  have hc₁ : IsColimitCocone c₁ := InfinityCat.IsColimitCocone.sset (by
    rw [hl, ha]
    exact isColimitCocone_const_two)
  refine ⟨coconeSpaceIso.hom.app _ c₁, Eq.trans ?_ ha,
    (isHomInitial_iff_of_iso coconeSpaceIso c₁).2 hc₁⟩
  exact congrArg (fun φ : coconeSpace oneDiagram.{u} ⟶ _ => φ.app _ c₁)
    ((toPair_snd (𝟙 _)).trans (Category.id_comp _))

end SpacesTwoPoints

end
