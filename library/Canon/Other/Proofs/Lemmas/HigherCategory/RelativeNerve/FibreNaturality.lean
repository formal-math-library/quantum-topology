import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Fibre
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy

/-!
# Naturality of the fibre maps of a functor

The fibre maps of a functor preserving coCartesian edges commute with the maps of the diagrams up
to an invertible homotopy: it is the image of the coCartesian lift of an arrow on the whole value,
pushed forward to the target.

## Main results

* `Canon.RelativeNerve.exists_homotopy_fibreMap`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon.RelativeNerve

universe w

variable {C : Type} [SmallCategory C] {F G : C ⥤ SSet.{w}} {c c' : C} (f : c ⟶ c')

/-- The chain which a simplex of the interval makes of an arrow. -/
abbrev arrowBase {m : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{w}).obj m) :
    ComposableArrows C m.unop.len :=
  (SSet.stdSimplex.asOrderHom e).monotone.functor ⋙ ComposableArrows.mk₁ f

/-- The simplex over a chain of the arrow given by pushing forward a simplex of the source. -/
def arrowLift {m : SimplexCategoryᵒᵖ} (x : (F.obj c).obj m)
    (e : (Δ[1] : SSet.{w}).obj m) : (relativeNerve F).obj m where
  base := arrowBase f e
  fibre j := (F.map ((ComposableArrows.mk₁ f).map
    (homOfLE (Fin.zero_le (SSet.stdSimplex.asOrderHom e j))))).app _
      ((F.obj c).map (initialSegment j).op x)
  compat i j h := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map _) (initialIncl h).op _)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) _) _).symm.trans ?_
    refine Eq.trans ?_ (congrArg ((F.map _).app _)
      ((F.obj c).map_comp_apply (initialSegment j).op (initialIncl h).op x))
    refine ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg F.map ?_) _) _
    show (ComposableArrows.mk₁ f).map _ ≫ (ComposableArrows.mk₁ f).map
      (homOfLE ((SSet.stdSimplex.asOrderHom e).monotone h)) = _
    rw [← Functor.map_comp]
    rfl

/-- The lift of a simplex is natural in it. -/
theorem arrowLift_pull {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m') (x : (F.obj c).obj m)
    (e : (Δ[1] : SSet.{w}).obj m) :
    (relativeNerve F).map a (arrowLift f x e) =
      arrowLift f ((F.obj c).map a x) ((Δ[1] : SSet.{w}).map a e) := by
  refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  refine (NatTrans.naturality_apply (F.map _) (initialRestrict a.unop j).op _).symm.trans ?_
  refine congrArg ((F.map _).app _) ?_
  exact ((F.obj c).map_comp_apply (initialSegment (a.unop.toOrderHom j)).op
    (initialRestrict a.unop j).op x).symm.trans ((F.obj c).map_comp_apply a (initialSegment j).op x)

/-- At the start the lift is the simplex in the fibre over the source. -/
theorem arrowLift_start {m : SimplexCategoryᵒᵖ} (x : (F.obj c).obj m) :
    arrowLift f x ((SSet.ι₀ : F.obj c ⟶ F.obj c ⊗ Δ[1]).app m x).2 =
      (fibreIncl F c).app m x := by
  refine Simplex.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_)
    (heq_of_eq (funext fun j ↦ ?_))
  · show (ComposableArrows.mk₁ f).map (homOfLE le_rfl : (0 : Fin 2) ⟶ 0) = 𝟙 c ≫ 𝟙 c ≫ 𝟙 c
    simp only [Category.comp_id]
    exact (congrArg (ComposableArrows.mk₁ f).map
      (Subsingleton.elim (α := (0 : Fin 2) ⟶ 0) _ (𝟙 _))).trans
        ((ComposableArrows.mk₁ f).map_id _)
  · show (F.map ((ComposableArrows.mk₁ f).map (𝟙 (0 : Fin 2)))).app _ _ = _
    rw [(ComposableArrows.mk₁ f).map_id, CategoryTheory.Functor.map_id]
    rfl

/-- At the end the lift is the pushed forward simplex in the fibre over the target. -/
theorem arrowLift_finish {m : SimplexCategoryᵒᵖ} (x : (F.obj c).obj m) :
    arrowLift f x ((SSet.ι₁ : F.obj c ⟶ F.obj c ⊗ Δ[1]).app m x).2 =
      (fibreIncl F c').app m ((F.map f).app m x) := by
  refine Simplex.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_)
    (heq_of_eq (funext fun j ↦ ?_))
  · show (ComposableArrows.mk₁ f).map (homOfLE le_rfl : (1 : Fin 2) ⟶ 1) = 𝟙 c' ≫ 𝟙 c' ≫ 𝟙 c'
    simp only [Category.comp_id]
    exact (congrArg (ComposableArrows.mk₁ f).map
      (Subsingleton.elim (α := (1 : Fin 2) ⟶ 1) _ (𝟙 _))).trans
        ((ComposableArrows.mk₁ f).map_id _)
  · exact NatTrans.naturality_apply (F.map f) (initialSegment j).op x

/-- The last value of a simplex over a chain of an arrow, pushed forward to the target. -/
def valueAtTarget {m : SimplexCategoryᵒᵖ} {e : (Δ[1] : SSet.{w}).obj m}
    (s : Simplex G m.unop.len) (h : s.base = arrowBase f e) : (G.obj c').obj m :=
  (G.map ((ComposableArrows.mk₁ f).map
    (homOfLE (Fin.le_last (SSet.stdSimplex.asOrderHom e (Fin.last _)))))).app _
      (lastValue s (Functor.congr_obj h (Fin.last _)))

theorem valueAtTarget_congr {m : SimplexCategoryᵒᵖ} {e : (Δ[1] : SSet.{w}).obj m}
    {s t : Simplex G m.unop.len} (hst : s = t) (h : s.base = arrowBase f e)
    (h' : t.base = arrowBase f e) : valueAtTarget f s h = valueAtTarget f t h' := by
  subst hst; rfl

theorem valueAtTarget_pull {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m') {e : (Δ[1] : SSet.{w}).obj m}
    (s : Simplex G m.unop.len) (h : s.base = arrowBase f e)
    (h' : (s.pull a.unop).base = arrowBase f ((Δ[1] : SSet.{w}).map a e)) :
    valueAtTarget f (s.pull a.unop) h' = (G.obj c').map a (valueAtTarget f s h) := by
  have key := map_lastValue_pull a.unop s h (Functor.congr_obj h' (Fin.last _))
    ((arrowBase f e).map (homOfLE (Fin.le_last (a.unop.toOrderHom (Fin.last _)))))
    (Category.id_comp _).symm
  refine Eq.trans ?_ ((congrArg _ key).trans (NatTrans.naturality_apply (G.map _) a _))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp _ _) _) _)
  refine ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg G.map ?_) _) _
  show _ = (ComposableArrows.mk₁ f).map (homOfLE ((SSet.stdSimplex.asOrderHom e).monotone
    (Fin.le_last (a.unop.toOrderHom (Fin.last _))))) ≫ (ComposableArrows.mk₁ f).map _
  rw [← Functor.map_comp]
  rfl

/-- An edge over an arrow is coCartesian when its last component is an equivalence. -/
theorem isCocartesianEdge_iff_lastValue (p : (relativeNerve G) _⦋1⦌) {d : C}
    (h : p.base.obj (Fin.last 1) = d) :
    IsCocartesianEdge p ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (show (G.obj d) _⦋1⦌ from lastValue p h)) := by
  subst h
  refine iff_of_eq (congrArg (fun x : (G.obj _) _⦋1⦌ ↦
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' x)) ?_)
  show p.fibre 1 = (G.map (𝟙 _)).app _ (p.fibre (Fin.last 1))
  rw [CategoryTheory.Functor.map_id]
  rfl

section OverBase

variable (M : relativeNerve F ⊗ Δ[0] ⟶ relativeNerve G)
  (hM : ∀ l x, (M.app l x).base = x.1.base)

/-- The vertex of the point, degenerate in every dimension. -/
abbrev pointSimplex (m : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{w}).obj m :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

/-- The map of values at an object of a map of relative nerves over the base. -/
noncomputable def overFibreMap (c : C) : F.obj c ⟶ G.obj c where
  app m := ↾fun x ↦ toFibre (M.app m ((fibreIncl F c).app m x, pointSimplex m)) (hM _ _)
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have e : M.app m' ((fibreIncl F c).app m' ((F.obj c).map u x), pointSimplex m') =
        (M.app m ((fibreIncl F c).app m x, pointSimplex m)).pull u.unop :=
      (congrArg (M.app m') (Prod.ext (NatTrans.naturality_apply (fibreIncl F c) u x)
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))).trans
        (NatTrans.naturality_apply M u _)
    exact (toFibre_congr e (hM m' _) ((congrArg Simplex.base e).symm.trans (hM m' _))).trans
      (toFibre_pull u.unop _ (hM m _) _)

/-- The image of the lift of a simplex over a chain of an arrow. -/
abbrev liftImage {m : SimplexCategoryᵒᵖ} (x : (F.obj c).obj m) (e : (Δ[1] : SSet.{w}).obj m) :
    (relativeNerve G).obj m :=
  M.app m (arrowLift f x e, pointSimplex m)

include hM in
theorem liftImage_pull {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m') (x : (F.obj c).obj m)
    (e : (Δ[1] : SSet.{w}).obj m) :
    (liftImage f M x e).pull a.unop =
      liftImage f M ((F.obj c).map a x) ((Δ[1] : SSet.{w}).map a e) :=
  (NatTrans.naturality_apply M a _).symm.trans (congrArg (M.app _)
    (Prod.ext (arrowLift_pull f a x e)
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))))

/-- The values at the target of the images of the lifts, as a map out of the cylinder. -/
noncomputable def arrowCylinder : F.obj c ⊗ Δ[1] ⟶ G.obj c' where
  app m := ↾fun p ↦ valueAtTarget f (liftImage f M p.1 p.2) (hM _ _)
  naturality m m' a := ConcreteCategory.hom_ext _ _ fun p ↦
    (valueAtTarget_congr f (liftImage_pull f M hM a p.1 p.2).symm (hM _ _)
      ((congrArg Simplex.base (liftImage_pull f M hM a p.1 p.2)).trans (hM _ _))).trans
      (valueAtTarget_pull f a _ (hM _ _) _)

/-- The homotopy from the value pushed forward to the value at the pushed forward. -/
noncomputable def arrowHomotopy :
    SSet.Homotopy (overFibreMap M hM c ≫ G.map f) (F.map f ≫ overFibreMap M hM c') :=
  SSet.Homotopy.ofCylinder (arrowCylinder f M hM)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      have e := congrArg (fun t ↦ M.app m (t, pointSimplex m)) (arrowLift_start f x)
      exact valueAtTarget_congr f e (hM _ _) ((congrArg Simplex.base e).symm.trans (hM _ _)))
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      have e := congrArg (fun t ↦ M.app m (t, pointSimplex m)) (arrowLift_finish f x)
      refine (valueAtTarget_congr f e (hM _ _)
        ((congrArg Simplex.base e).symm.trans (hM _ _))).trans ?_
      show (G.map ((ComposableArrows.mk₁ f).map (𝟙 (1 : Fin 2)))).app _ _ = _
      rw [(ComposableArrows.mk₁ f).map_id]
      erw [G.map_id]
      rfl)

/-- The lift of an arrow at a vertex. -/
abbrev vertexLift (v : (F.obj c) _⦋0⦌) : (relativeNerve F) _⦋1⦌ :=
  arrowLift f (m := op ⦋1⦌) ((F.obj c).map (SimplexCategory.σ 0).op v) (SSet.stdSimplex.objMk₁ 1)

include hM in
/-- The image of the lift at a vertex ends over the target. -/
theorem base_obj_last_vertexLift (v : (F.obj c) _⦋0⦌) :
    (M.app _ (vertexLift f v, pointSimplex (op ⦋1⦌))).base.obj (Fin.last 1) = c' :=
  Functor.congr_obj (hM (op ⦋1⦌) (vertexLift f v, pointSimplex (op ⦋1⦌))) (Fin.last 1)

/-- The track of the homotopy at a vertex is an equivalence exactly when the image of the lift
at that vertex is coCartesian. -/
theorem isEquivalenceEdge_track_arrowHomotopy_iff (v : (F.obj c) _⦋0⦌) :
    SSet.IsEquivalenceEdge_o ((arrowHomotopy f M hM).track v) ↔
      IsCocartesianEdge (M.app _ (vertexLift f v, pointSimplex (op ⦋1⦌))) := by
  rw [isCocartesianEdge_iff_lastValue _ (base_obj_last_vertexLift f M hM v)]
  have e : ((arrowHomotopy f M hM).track v).edge =
      lastValue (M.app _ (vertexLift f v, pointSimplex (op ⦋1⦌)))
        (base_obj_last_vertexLift f M hM v) := by
    show valueAtTarget f (liftImage f M (SSet.Edge.id v).edge (SSet.stdSimplex.objMk₁ 1))
      (hM _ _) = _
    refine (valueAtTarget_congr f (t := M.app _ (vertexLift f v, pointSimplex (op ⦋1⦌)))
      (by rw [SSet.Edge.id_edge]; rfl) _ (hM _ _)).trans ?_
    show (G.map ((ComposableArrows.mk₁ f).map (𝟙 (1 : Fin 2)))).app _ _ = _
    rw [(ComposableArrows.mk₁ f).map_id]
    erw [G.map_id]
    rfl
  exact ⟨fun h ↦ SSet.isEquivalenceEdge_of_edge_eq e h,
    fun h ↦ SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) e.symm h⟩

end OverBase

/-- The fibre maps of a functor preserving coCartesian edges commute with the maps of the diagrams
up to an invertible homotopy. -/
theorem exists_homotopy_fibreMap (Φ : (functorSpace F G) _⦋0⦌) :
    ∃ H : SSet.Homotopy (fibreMap Φ c ≫ G.map f) (F.map f ≫ fibreMap Φ c'), H.IsInvertible := by
  refine ⟨arrowHomotopy f Φ.hom Φ.base_eq, fun v ↦
    (isEquivalenceEdge_track_arrowHomotopy_iff f Φ.hom Φ.base_eq v).2 ?_⟩
  have hlift : IsCocartesianEdge (vertexLift f v) := by
    refine SSet.isEquivalenceEdge_of_edge_eq (e := (SSet.Edge.id v).map (F.map f)) ?_
      ⟨(SSet.Edge.InvStruct.invStructId v).map (F.map f)⟩
    show (F.map f).app _ (SSet.Edge.id v).edge = (F.map f).app _ _
    rw [SSet.Edge.id_edge]
    exact congrArg ((F.map f).app _) ((F.obj c).map_id_apply _ _).symm
  refine Eq.mp (congrArg (fun t ↦ IsCocartesianEdge (Φ.hom.app _ (vertexLift f v, t))) ?_)
    (Φ.cocartesian (pointSimplex (op ⦋0⦌)) _ hlift)
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

end Canon.RelativeNerve
