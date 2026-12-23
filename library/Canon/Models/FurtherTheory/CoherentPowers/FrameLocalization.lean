import Canon.Lemmas.FurtherTheory.InfinityCat.LocalizationOfFibres
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Models.FurtherTheory.CoherentPowers.FramedSimplex

/-!
# A quasicategory as a localization of its simplices with a frame

Over each simplex the frames localize to the simplex, at the morphisms that keep the vertex. As the
simplices with a frame, and those with a vertex, are opfibred over the simplices, the functor
between them induces a localization of nerves, and so does the map to the simplicial set itself.

## Main results

* `FurtherTheory.FramedSimplex.isLocalizationAt_toSimplexVertex`
* `FurtherTheory.FramedSimplex.isLocalizationAt_toSimplicialSet`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace FurtherTheory

open InfinityCat InfinityCat.RelativeLocalization

variable {A : SSet.{u}}

namespace SimplexVertex

/-- The simplex. -/
def base (A : SSet.{u}) : SimplexVertex A ⥤ SimplexOf A where
  obj x := x.toSimplexOf
  map f := f.toHom

/-- The operators that keep the vertex are coCartesian. -/
theorem isCoCartesianEdge_of_fixesVertex {x y : SimplexVertex A} (f : x ⟶ y)
    (hf : fixesVertex A f) : IsCoCartesianEdge (nerveMap (base A)) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (base A) f).2 fun z g w hw => ?_
  have hw' : f.operator ≫ w.operator = g.operator := congrArg SimplexOf.Hom.operator hw
  refine ⟨⟨w, ?_⟩, ⟨rfl, hom_ext hw'⟩, fun h hh => hom_ext (congrArg SimplexOf.Hom.operator hh.1)⟩
  rw [← (hf : f.operator.toOrderHom x.vertex = y.vertex)]
  exact (congrArg (fun θ => θ.toOrderHom x.vertex) hw').le.trans g.map_vertex_le

/-- The simplices with vertices are coCartesian over the simplices. -/
theorem isCoCartesianFibration_base : IsCoCartesianFibration (nerveMap (base A)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨c, b, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨⟨c', a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : c = c' := congrArg (fun s : ComposableArrows (SimplexOf A) 0 => s.obj 0) hxf
  refine ⟨ComposableArrows.mk₁
    (⟨w, le_rfl⟩ : (⟨c, a⟩ : SimplexVertex A) ⟶ ⟨b, w.operator.toOrderHom a⟩),
    ComposableArrows.ext₀ rfl, ?_, isCoCartesianEdge_of_fixesVertex _ rfl⟩
  rw [nerveMap_app_mk₁]
  rfl

/-- Isomorphisms keep the vertex. -/
theorem fixesVertex_of_isIso {x y : SimplexVertex A} (f : x ⟶ y) [IsIso f] : fixesVertex A f := by
  have h : (inv f ≫ f).operator = 𝟙 _ :=
    congrArg (fun g : y ⟶ y => g.operator) (IsIso.inv_hom_id f)
  refine le_antisymm f.map_vertex_le (Eq.trans_le ?_
    (f.operator.toOrderHom.monotone (inv f).map_vertex_le))
  exact (congrArg (fun θ : y.len ⟶ y.len => θ.toOrderHom y.vertex) h).symm

/-- A morphism over an identity that keeps the vertex is an isomorphism. -/
theorem isIso_of_fixesVertex {x y : SimplexVertex A} (f : x ⟶ y)
    (hf : (base A).IsHomLift (𝟙 ((base A).obj x)) f) (h : fixesVertex A f) : IsIso f := by
  have hy : (base A).obj y = (base A).obj x := IsHomLift.codomain_eq (base A) (𝟙 ((base A).obj x)) f
  obtain ⟨σ, v⟩ := x
  obtain ⟨σ', v'⟩ := y
  obtain rfl : σ' = σ := hy
  have e : 𝟙 σ' = (base A).map f :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (base A) ⟨σ', v⟩ ⟨σ', v'⟩ (𝟙 σ') f hf
  obtain ⟨θ, hθ⟩ := f
  obtain rfl : 𝟙 σ' = θ := e
  obtain rfl : v = v' := h
  exact inferInstanceAs (IsIso (𝟙 (⟨σ', v⟩ : SimplexVertex A)))

/-- The vertices of a simplex. -/
def vertices (i : SimplexOf A) : Fin (i.len.len + 1) ⥤ SimplexVertex A where
  obj v := ⟨i, v⟩
  map h := ⟨𝟙 i, leOfHom h⟩

/-- The vertices of a simplex, as a map to the nerve. -/
def ofSimplex (i : SimplexOf A) : (Δ[i.len.len] : SSet.{u}) ⟶ nerve (SimplexVertex A) where
  app _ := ↾fun θ => (SSet.stdSimplex.asOrderHom θ).monotone.functor ⋙ vertices i
  naturality _ _ _ := rfl

/-- The vertices of a simplex lie over it. -/
theorem ofSimplex_base (i : SimplexOf A) :
    ofSimplex i ≫ nerveMap (base A) = SSet.const (nerveEquiv.symm i) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The vertices of a simplex, as a map to the fibre. -/
def toFibre (i : SimplexOf A) : (Δ[i.len.len] : SSet.{u}) ⟶
    (fibre (nerveMap (base A)) (nerveEquiv.symm i) : SSet.{u}) :=
  Subcomplex.lift (ofSimplex i) (range_le_fibre _ _ _ (ofSimplex_base i))

/-- A morphism over a simplex is one of its vertices. -/
theorem exists_heq_map {i : SimplexOf A} {x y : SimplexVertex A} (f : x ⟶ y)
    (hf : (base A).IsHomLift (𝟙 i) f) {v v' : Fin (i.len.len + 1)} (hx : x = ⟨i, v⟩)
    (hy : y = ⟨i, v'⟩) : ∃ h : v ≤ v', f ≍ (vertices i).map (homOfLE h) := by
  subst hx hy
  have e : 𝟙 i = (base A).map f :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (base A) ⟨i, v⟩ ⟨i, v'⟩ (𝟙 i) f hf
  obtain ⟨θ, hθ⟩ := f
  obtain rfl : 𝟙 i = θ := e
  exact ⟨hθ, HEq.rfl⟩

/-- The fibre over a simplex is the simplex. -/
instance isIso_toFibre (i : SimplexOf A) : IsIso (toFibre i) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun d => (isIso_iff_bijective _).2 ⟨fun θ θ' h => ?_, fun x => ?_⟩
  · have h' : (SSet.stdSimplex.asOrderHom θ).monotone.functor ⋙ vertices i =
        (SSet.stdSimplex.asOrderHom θ').monotone.functor ⋙ vertices i := congrArg Subtype.val h
    exact SSet.stdSimplex.ext _ _ fun j =>
      Fin.ext (congrArg (fun x : SimplexVertex A => x.vertex.val) (Functor.congr_obj h' j))
  · let c : ComposableArrows (SimplexVertex A) d.unop.len := x.1
    have hc : c ⋙ base A = (Functor.const _).obj i := by
      obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
      exact hφ.symm
    let c' := Functor.Fiber.inducedFunctor hc
    have hv : ∀ j, ∃ v, c.obj j = ⟨i, v⟩ := fun j => by
      have h : (c.obj j).toSimplexOf = i := (c'.obj j).2
      generalize c.obj j = y at h
      obtain ⟨σ, v⟩ := y
      obtain rfl : σ = i := h
      exact ⟨v, rfl⟩
    choose v hv using hv
    have hm : ∀ {j k : Fin (d.unop.len + 1)} (f : j ⟶ k), ∃ h : v j ≤ v k,
        c.map f ≍ (vertices i).map (homOfLE h) := fun {j k} f =>
      exists_heq_map (c.map f) (c'.map f).2 (hv j) (hv k)
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨v, fun j k h => (hm (homOfLE h)).1⟩), Subtype.ext ?_⟩
    exact (CategoryTheory.Functor.hext hv fun j k f => (hm f).2).symm

end SimplexVertex

namespace FramedSimplex

/-- The simplex. -/
def base (A : SSet.{u}) : FramedSimplex A ⥤ SimplexOf A where
  obj x := x.toSimplexOf
  map f := f.toHom

/-- The frame moved to another simplex. -/
abbrev moved (x : FramedSimplex A) {i : SimplexOf A} (f : (base A).obj x ⟶ i) : FramedSimplex A :=
  ⟨i, (Frame.map f.operator.toOrderHom).obj x.frame⟩

/-- Moving the frame to another simplex. -/
def push (x : FramedSimplex A) {i : SimplexOf A} (f : (base A).obj x ⟶ i) : x ⟶ moved x f :=
  ⟨f, 𝟙 _⟩

/-- After moving the frame, a morphism keeps its operator of frames. -/
theorem push_comp_frame_operator (x : FramedSimplex A) {i : SimplexOf A} (f : (base A).obj x ⟶ i)
    {y : FramedSimplex A} (g : moved x f ⟶ y) :
    (push x f ≫ g).frame.operator = g.frame.operator :=
  Category.comp_id _

/-- After moving the frame, a morphism keeps its paths. -/
theorem push_comp_frame_path (x : FramedSimplex A) {i : SimplexOf A} (f : (base A).obj x ⟶ i)
    {y : FramedSimplex A} (g : moved x f ⟶ y) (t) :
    (push x f ≫ g).frame.path t = g.frame.path t :=
  (congrArg (· ∪ g.frame.path t) Set.image_singleton).trans
    (Set.union_eq_right.2 (Set.singleton_subset_iff.2 (g.frame.left_mem t)))

/-- Moving the frame is cocartesian. -/
theorem isStronglyCocartesian_push (x : FramedSimplex A) {i : SimplexOf A}
    (f : (base A).obj x ⟶ i) : (base A).IsStronglyCocartesian f (push x f) := by
  refine @Functor.IsStronglyCocartesian.mk _ _ _ _ _ _ _ _ _ _ _
    (IsHomLift.map (base A) (push x f)) fun {y} g φ hφ => ?_
  have h : f ≫ g = (base A).map φ := IsHomLift.eq_of_isHomLift (base A) _ φ
  obtain ⟨θ, ψ⟩ := φ
  obtain rfl : f ≫ g = θ := h
  let χ : moved x f ⟶ y := ⟨g, ψ⟩
  refine ⟨χ, ⟨IsHomLift.map (base A) χ, Hom.ext' rfl (push_comp_frame_operator x f χ)
    (push_comp_frame_path x f χ)⟩, fun χ' ⟨hχ', e⟩ => Hom.ext' ?_ ?_ fun t => ?_⟩
  · exact (congrArg SimplexOf.Hom.operator
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (base A) (moved x f) y g χ' hχ')).symm
  · exact (push_comp_frame_operator x f χ').symm.trans
      (congrArg (β := y.frame.len ⟶ x.frame.len) (fun φ : x ⟶ y => φ.frame.operator) e)
  · exact (push_comp_frame_path x f χ' t).symm.trans (congrArg
      (fun φ : x ⟶ y => φ.frame.path t) e)

/-- Cocartesian morphisms keep the vertex. -/
theorem fixesIndex_of_isStronglyCocartesian {x y : FramedSimplex A} (φ : x ⟶ y)
    (hφ : (base A).IsStronglyCocartesian ((base A).map φ) φ) : fixesIndex A φ := by
  have h : (base A).IsHomLift ((base A).map φ ≫ 𝟙 _) (push x ((base A).map φ)) := by
    rw [Category.comp_id]
    exact IsHomLift.map (base A) (push x ((base A).map φ))
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := @Functor.IsStronglyCocartesian.universal_property' _ _ _ _ (base A)
    _ _ _ _ _ _ hφ (moved x ((base A).map φ)) (𝟙 _) (push x ((base A).map φ)) h
  have e : χ.operator = 𝟙 _ :=
    (congrArg SimplexOf.Hom.operator 
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (base A) y (moved x ((base A).map φ)) (𝟙 _) χ hχ)).symm
  refine le_antisymm (Frame.Hom.le φ.frame) (le_trans (le_of_eq ?_) (Frame.Hom.le χ.frame))
  exact (congrArg (fun θ : y.len ⟶ y.len => θ.toOrderHom y.frame.index) e).symm

/-- Cocartesian morphisms over any morphism keep the vertex. -/
theorem fixesIndex_of_lift {x y : FramedSimplex A} {i j : SimplexOf A} (f : i ⟶ j) (φ : x ⟶ y)
    [(base A).IsStronglyCocartesian f φ] : fixesIndex A φ := by
  obtain rfl : (base A).obj x = i := IsHomLift.domain_eq (base A) f φ
  exact fixesIndex_of_isStronglyCocartesian φ (isStronglyCocartesian_map f φ)

/-- The morphisms of frames in one simplex that keep the vertex. -/
def verticalFixed (A : SSet.{u}) : MorphismProperty (FramedSimplex A) :=
  fun x _ f => (base A).IsHomLift (𝟙 ((base A).obj x)) f ∧ fixesIndex A f

/-- The class is stable. -/
theorem isStableVertical_verticalFixed : IsStableVertical (base A) (verticalFixed A) where
  vertical _ _ _ h := h.1
  iso _ _ f _ h := ⟨h, SimplexVertex.fixesVertex_of_isIso ((toSimplexVertex A).map f)⟩
  comp x y z f g hf hg := by
    have := hf.1
    have := hg.1
    exact ⟨IsHomLift.comp_lift_id_right' (base A) _ f ((base A).obj y) g,
      (congrArg g.operator.toOrderHom hf.2).trans hg.2⟩
  transport x x' y y' i j f φ φ' w w' hφ hφ' hw' e hw := by
    obtain rfl : (base A).obj x' = j := IsHomLift.domain_eq (base A) (𝟙 j) w'
    refine ⟨hw', (congrArg w'.operator.toOrderHom (fixesIndex_of_lift f φ)).symm.trans (Eq.trans ?_
      ((congrArg φ'.operator.toOrderHom hw.2).trans (fixesIndex_of_lift f φ')))⟩
    exact congrArg (fun g : x ⟶ y' => g.operator.toOrderHom x.frame.index) e

/-- The frames of a simplex. -/
def inSimplex (i : SimplexOf A) : ULiftHom.{u} (Frame.{u} i.len.len) ⥤ (base A).Fiber i where
  obj x := ⟨⟨i, ULiftHom.objDown x⟩, rfl⟩
  map {x y} f :=
    let φ : (⟨i, ULiftHom.objDown x⟩ : FramedSimplex A) ⟶ ⟨i, ULiftHom.objDown y⟩ := ⟨𝟙 i, f.down⟩
    ⟨φ, IsHomLift.map (base A) φ⟩
  map_comp f g := Subtype.ext (Hom.ext' (Category.comp_id _).symm rfl fun t =>
    congrArg (· ∪ g.down.path t) (Set.image_id _).symm)

/-- The frames of a simplex are the fibre over it. -/
instance isEquivalence_inSimplex (i : SimplexOf A) : (inSimplex i).IsEquivalence where
  faithful := ⟨fun {x y f g} h => ULift.ext _ _ (Frame.hom_ext
    (congrArg (β := y.len ⟶ x.len) (fun φ => φ.1.frame.operator) h)
    fun t => congrArg (fun φ => φ.1.frame.path t) h)⟩
  full := ⟨fun {x y} ⟨φ, hφ⟩ => by
    have e : 𝟙 i = (base A).map φ := @IsHomLift.eq_of_isHomLift _ _ _ _ (base A)
      ⟨i, ULiftHom.objDown x⟩ ⟨i, ULiftHom.objDown y⟩ (𝟙 i) φ hφ
    obtain ⟨θ, ψ⟩ := φ
    obtain rfl : 𝟙 i = θ := e
    exact ⟨ULift.up ψ, rfl⟩⟩
  essSurj := ⟨fun ⟨⟨σ, x⟩, h⟩ => by
    obtain rfl : σ = i := h
    exact ⟨ULiftHom.objUp x, ⟨Iso.refl _⟩⟩⟩

/-- Forgetting the frame but for its vertex keeps the operators. -/
theorem isHomLift_toSimplexVertex {x y : FramedSimplex A} {i j : SimplexOf A} {f : i ⟶ j}
    {φ : x ⟶ y} (h : (base A).IsHomLift f φ) :
    (SimplexVertex.base A).IsHomLift f ((toSimplexVertex A).map φ) := by
  cases h
  exact IsHomLift.map (SimplexVertex.base A) ((toSimplexVertex A).map φ)

/-- The map that forgets all of the frame but its vertex is a localization, at the morphisms of
frames in one simplex that keep the vertex. -/
theorem isLocalizationAt_toSimplexVertex :
    IsLocalizationAt (nerveEdges (verticalFixed A)) (nerveMap (toSimplexVertex A)) := by
  have hΛ : nerveMap (toSimplexVertex A) ≫ nerveMap (SimplexVertex.base A) = nerveMap (base A) :=
    rfl
  refine isLocalizationAt_of_fibres (fun x i f => ⟨_, push x f, isStronglyCocartesian_push x f⟩)
    isStableVertical_verticalFixed SimplexVertex.isCoCartesianFibration_base hΛ (fun e he => ?_)
    (fun {x y} φ hφ => ?_) fun i => ?_
  · obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    replace he : verticalFixed A φ := he
    have : IsIso ((toSimplexVertex A).map φ) :=
      SimplexVertex.isIso_of_fixesVertex _ (isHomLift_toSimplexVertex he.1) he.2
    rw [nerveMap_app_mk₁]
    exact isInvertibleEdge_nerve_mk₁ _
  · rw [nerveMap_app_mk₁]
    exact SimplexVertex.isCoCartesianEdge_of_fixesVertex _
      (fixesIndex_of_isStronglyCocartesian φ hφ)
  · have := (SimplexVertex.isCoCartesianFibration_base (A := A)).1
    have := quasicategory_fibre (nerveMap (SimplexVertex.base A)) (nerveEquiv.symm i)
    refine isLocalizationAt_of_equivalence_comp (inSimplex i) (fun x y f _ => ?_)
      (fun _ _ _ f g hf hg => isStableVertical_verticalFixed.comp f.1 g.1 hf hg) ?_
    · have : IsIso f.1 := Functor.Fiber.fiberInclusion.map_isIso f
      refine isStableVertical_verticalFixed.iso f.1 ?_
      rw [show (base A).obj x.1 = i from x.2]
      exact f.2
    · have e : nerveMap (inSimplex i) ≫ fibreLift hΛ i = (nerveLiftIso (Frame.{u} i.len.len)).hom ≫
          Frame.toSimplex i.len.len ≫ SimplexVertex.toFibre i := by
        apply (cancel_mono (fibre (nerveMap (SimplexVertex.base A)) (nerveEquiv.symm i)).ι).1
        rw [Category.assoc, fibreLift_ι, Category.assoc, Category.assoc]
        exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
      rw [e]
      have : Quasicategory (Δ[i.len.len] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex _
      refine isLocalizationAt_iso_comp (nerveLiftIso (Frame.{u} i.len.len)) (fun x => ?_)
        (isLocalizationAt_comp_of_isEquivalence (Frame.isLocalizationAt_toSimplex i.len.len)
          (isEquivalence_of_isIso _))
      exact ⟨fun h => ⟨((inSimplex i).map (ComposableArrows.hom x)).2, h⟩, fun h => h.2⟩

/-- **The map that sends a chain of simplices with frames to the simplex spanned by the vertices
is a localization** at the morphisms that keep the vertex. -/
theorem isLocalizationAt_toSimplicialSet [Quasicategory A] :
    IsLocalizationAt (nerveEdges (fixesIndex A)) (toSimplicialSet A) := by
  refine isLocalizationAt_comp isLocalizationAt_toSimplexVertex
    SimplexVertex.isLocalizationAt_toSimplicialSet (fun e he => ?_) (fun e he => he.2)
    fun E _ G hG e he => ?_
  · exact SimplexVertex.isLocalizationAt_toSimplicialSet.1 _ he
  · obtain ⟨⟨σ, v⟩, ⟨σ', v'⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨(θ : SimplexOf.Hom σ σ'), hθ⟩ := f
    obtain rfl : θ.operator.toOrderHom v = v' := he
    exact (congrArg (fun z => E.IsInvertibleEdge (G.app (op ⦋1⦌) z))
      (nerveMap_app_mk₁ (toSimplexVertex A) (push (⟨σ, ⟨⦋0⦌, v⟩⟩ : FramedSimplex A) θ))).mp
        (hG _ rfl)

end FramedSimplex

end FurtherTheory
