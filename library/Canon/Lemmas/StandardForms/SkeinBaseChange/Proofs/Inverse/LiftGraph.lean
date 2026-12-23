/-
Ribbon graphs with the morphisms of the target lifted up to scalars.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Forward.NaturalMap
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.CouponExpr
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.LiftDiagram
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Lifting ribbon graphs up to scalars

A scaled lift of the morphisms of `ComparedTarget F` lifts ribbon graphs in a manifold, with only
the colours of coupons changed, and attaches to a graph the product of the scalars of its coupons.
When the scalars form a domain with field of fractions `L`, the inverse of this product times the
class of the lifted graph, with objects of the source as colours, respects isotopy and the skein
relations. So it gives a linear map from the skein module of `ComparedTarget F`.

## Main definitions

* `StandardForms.SkeinBaseChange.ScaledLift.liftManifoldFigure`, `liftGraph`: lifted figures and
  graphs.
* `StandardForms.SkeinBaseChange.ScaledLift.couponScalar`: the product of the scalars of coupons.
* `StandardForms.SkeinBaseChange.ScaledLift.liftValue`: the value of a graph.

## Main results

* `StandardForms.SkeinBaseChange.ScaledLift.exists_liftMap`: the linear map of skein modules.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists RibbonDiagramB
open RibbonSkein LatticeConjectures.Skein TensorProduct
open scoped ContDiff Manifold

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  {F : C ⥤ V}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The coupons of a figure in a manifold, each as a set of points with a colour. -/
def couponClasses {W : Type*} [Category W] (A : ManifoldFigure W I M) : Set (Set M × Arrow W) :=
  (fun w => (range w.1, w.2)) '' A.2

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The coupons of the image of a figure of space are the images of its coupons. -/
theorem couponClasses_image {W : Type*} [Category W] (ψ : ℝ × ℝ × ℝ → M) (A : Figure W) :
    couponClasses (Figure.image I ψ A) = (fun w => (range (ψ ∘ w.1), w.2)) '' A.2 := by
  ext z
  constructor
  · rintro ⟨w, ⟨w₀, hw₀, ha, hs⟩, rfl⟩
    exact ⟨w₀, hw₀, Prod.ext hs.range_eq.symm ha.symm⟩
  · rintro ⟨w₀, hw₀, rfl⟩
    exact ⟨(ψ ∘ w₀.1, w₀.2), ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩, rfl⟩

/-- A point of the unit square. -/
theorem nonempty_unitSquare : Nonempty unitSquare :=
  ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩

variable (F) in
/-- The map to the morphisms of the target keeps tensor products, the unit and duals. -/
theorem isStrictOnObjects_toTarget [F.Monoidal] : IsStrictOnObjects (toTarget F) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

variable {k : Type*} [CommRing k] {L : Type*} [CommRing L] [Algebra k L]
  [Preadditive V] [Linear L V]

namespace ScaledLift

variable (l : ScaledLift k L F)

/-- A figure in a manifold with the morphisms of its coupons lifted. -/
def liftManifoldFigure (A : ManifoldFigure (ComparedTarget F) I M) :
    ManifoldFigure (Compared F) I M :=
  (A.1, (fun w : (unitSquare → M) × Arrow (ComparedTarget F) => (w.1, l.arrow w.2)) '' A.2)

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- Lifting commutes with the image in a manifold. -/
theorem liftManifoldFigure_image (ψ : ℝ × ℝ × ℝ → M) (A : Figure (ComparedTarget F)) :
    l.liftManifoldFigure (Figure.image I ψ A) = Figure.image I ψ (l.liftFigure A) := by
  refine Prod.ext rfl (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨w₁, a⟩, ⟨w₀, hw₀, rfl, hs⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hw₀, rfl, hs⟩
  · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, h, hs⟩
    obtain ⟨w₁, a⟩ := w
    obtain rfl : a = l.arrow w₀.2 := h
    exact ⟨(w₁, w₀.2), ⟨w₀, hw₀, rfl, hs⟩, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- Lifting commutes with taking parts. -/
theorem part_liftManifoldFigure (A : ManifoldFigure (ComparedTarget F) I M) (K : Set M) :
    ManifoldFigure.part (l.liftManifoldFigure A) K = l.liftManifoldFigure (A.part K) := by
  refine Prod.ext rfl (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, hz, rfl⟩, hK⟩
    exact ⟨z, ⟨hz, hK⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hK⟩

/-- The product of the scalars of the coupons of a figure in a manifold. -/
def couponScalar (A : ManifoldFigure (ComparedTarget F) I M) : k :=
  ∏ᶠ z ∈ couponClasses A, l.scalar z.2

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The product of the scalars of a figure is not zero. -/
theorem couponScalar_ne_zero [IsDomain k] (A : ManifoldFigure (ComparedTarget F) I M) :
    l.couponScalar A ≠ 0 :=
  finprod_mem_induction (fun x : k => x ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
    fun _ _ => l.scalar_ne_zero _

variable [F.Monoidal]

/-- A colouring with the morphisms of its coupons lifted. -/
def liftColours {Γ : RibbonGraphB} (K : Γ.Colouring (ComparedTarget F)) :
    Γ.Colouring (Compared F) where
  ribbon := K.ribbon
  coupon c := eqToHom (C := Compared F)
      ((isStrictOnObjects_toTarget F).obj_baseColour Γ K.ribbon c false) ≫
    l.hom (Arrow.mk (K.coupon c)) ≫ eqToHom (C := Compared F)
      ((isStrictOnObjects_toTarget F).obj_baseColour Γ K.ribbon c true).symm

/-- The colour of a coupon of a lifted colouring, as an arrow. -/
theorem liftColours_arrow {Γ : RibbonGraphB} (K : Γ.Colouring (ComparedTarget F))
    (c : Fin Γ.coupons) :
    Arrow.mk ((l.liftColours K).coupon c) = l.arrow (Arrow.mk (K.coupon c)) :=
  arrow_mk_eq_of_heq ((isStrictOnObjects_toTarget F).obj_baseColour Γ K.ribbon c false)
    ((isStrictOnObjects_toTarget F).obj_baseColour Γ K.ribbon c true)
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

/-- Loose data with the morphisms of their coupons lifted. -/
def liftData (S : Shape (ComparedTarget F)) : Shape (Compared F) :=
  Shape.mk S.graph (l.liftColours S.colouring) S.strand S.framing S.plaque

/-- Lifted loose data are loose. -/
theorem isLoose_liftData {S : Shape (ComparedTarget F)} (h : S.IsLoose) :
    (l.liftData S).IsLoose :=
  ⟨h.closed, h.strand_contDiff, h.framing_contDiff, h.plaque_contDiff, h.framing_independent,
    h.plaque_immersion, h.annular_periodic, h.strand_injective, h.plaque_injective,
    h.strand_plaque, h.legs_attached⟩

/-- The figure of lifted data is the lifted figure. -/
theorem shapeFigure_liftData (S : Shape (ComparedTarget F)) :
    shapeFigure (l.liftData S) = l.liftFigure (shapeFigure S) := by
  refine Prod.ext rfl ?_
  change (range fun c => _) =
    (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow (ComparedTarget F) => (w.1, l.arrow w.2)) ''
      range fun c : Fin S.graph.coupons =>
        (unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c))
  rw [← range_comp]
  exact congrArg range (funext fun c => Prod.ext rfl (l.liftColours_arrow S.colouring c))

/-- The product of the scalars of a placed figure of data is the product over their coupons. -/
theorem couponScalar_image_shape {S : Shape (ComparedTarget F)} (hS : HasLegs S)
    {ψ : ℝ × ℝ × ℝ → M} (hψ : InjOn ψ (shapePoints S)) :
    l.couponScalar (Figure.image I ψ (shapeFigure S)) =
      ∏ c, l.scalar (Arrow.mk (S.colouring.coupon c)) := by
  have hinj : Function.Injective fun c : Fin S.graph.coupons =>
      ((range (ψ ∘ unitSquare.domRestrict (S.plaque c)) : Set M),
        Arrow.mk (S.colouring.coupon c)) := by
    intro c c' h
    obtain ⟨q⟩ := nonempty_unitSquare
    obtain ⟨q', hq'⟩ := (congrArg Prod.fst h).subset (mem_range_self q)
    exact ((hS.plaque_injective c' c q' q'.2 q q.2 (hψ (plaque_mem_shapePoints c' q'.2)
      (plaque_mem_shapePoints c q.2) hq')).1).symm
  rw [ScaledLift.couponScalar, couponClasses_image]
  change ∏ᶠ z ∈ _ '' range (fun c : Fin S.graph.coupons =>
    (unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c))), _ = _
  rw [← range_comp]
  exact (finprod_mem_range hinj).trans (finprod_eq_prod_of_fintype _)

/-- The product of the scalars of the image of a drawn expression is that of the expression. -/
theorem couponScalar_image_figure {β : ℝ × ℝ × ℝ → M} (hβ : InjOn β (Icc 0 1))
    {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)}
    (D : RibbonDiagramB (ComparedTarget F) X Y) :
    l.couponScalar (Figure.image I β (RibbonDiagramB.figure D)) = l.scalarExpr D := by
  rw [← l.finprod_figure, ScaledLift.couponScalar, couponClasses_image]
  refine finprod_mem_image fun w hw w' hw' e => ?_
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn D
  rw [← hD'] at hw hw'
  obtain ⟨c, rfl⟩ := hw
  obtain ⟨c', rfl⟩ := hw'
  obtain ⟨q⟩ := nonempty_unitSquare
  obtain ⟨q', hq'⟩ := (congrArg Prod.fst e :).subset (mem_range_self q)
  have hmem : ∀ (d : Fin D'.graph.coupons) (p : unitSquare),
      D'.plaque d p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun d p => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := D'.plaque_mem_openCube d p p.2
      exact ⟨⟨h1.1.le, h2.1.le, h3.1.le⟩, ⟨h1.2.le, h2.2.le, h3.2.le⟩⟩
  obtain rfl := (D'.plaque_injective c' c q' q q'.2 q.2 (hβ (hmem c' q') (hmem c q) hq')).1
  rfl

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A graph has a lift. -/
theorem exists_liftGraph (T : InManifold (ComparedTarget F) o) :
    ∃ T' : InManifold (Compared F) o, T'.figure = l.liftManifoldFigure T.figure := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨InManifold.void o, Prod.ext rfl (image_empty _).symm⟩
  · obtain ⟨T', hT'⟩ := exists_looseGraph (isSpaceChart_drawing P)
      (l.isLoose_liftData P.diagram.isLoose_shape) P.support_subset_nhd
    exact ⟨T', hT'.trans (by rw [figure_graph_drawing, liftManifoldFigure_image,
      shapeFigure_liftData])⟩

/-- A graph lifted. -/
def liftGraph (T : InManifold (ComparedTarget F) o) : InManifold (Compared F) o :=
  (l.exists_liftGraph T).choose

/-- The figure of a lifted graph is the lifted figure. -/
theorem figure_liftGraph (T : InManifold (ComparedTarget F) o) :
    (l.liftGraph T).figure = l.liftManifoldFigure T.figure :=
  (l.exists_liftGraph T).choose_spec

/-- A loose move lifts to a loose move and keeps the product of the scalars. -/
theorem isLooseMove_liftGraph {U : Set M} {T T' : InManifold (ComparedTarget F) o}
    (h : IsLooseMove U T T') :
    IsLooseMove U (l.liftGraph T) (l.liftGraph T') ∧
      l.couponScalar T.figure = l.couponScalar T'.figure := by
  obtain ⟨ψ, N, G, hψ, hG, h0, h1⟩ := h
  have e : ∀ t, shapePoints (l.liftData (G.shapeAt t)) = shapePoints (G.shapeAt t) := fun _ => rfl
  have hs : ∀ t ∈ Icc (0 : ℝ) 1,
      l.couponScalar (Figure.image I ψ (shapeFigure (G.shapeAt t))) =
        ∏ c, l.scalar (Arrow.mk (G.colouring.coupon c)) := fun t ht =>
    l.couponScalar_image_shape (hasLegs_of_isLoose (G.isLoose t ht))
      (hψ.injOn.mono (hG t ht).1)
  refine ⟨⟨ψ, N, ⟨G.graph, l.liftColours G.colouring, G.strand, G.framing, G.plaque,
    G.strand_contDiff, G.framing_contDiff, G.plaque_contDiff,
    fun t ht => l.isLoose_liftData (G.isLoose t ht)⟩, hψ, hG, ?_, ?_⟩, ?_⟩
  · rw [l.figure_liftGraph, h0, l.liftManifoldFigure_image, ← l.shapeFigure_liftData]
    rfl
  · rw [l.figure_liftGraph, h1, l.liftManifoldFigure_image, ← l.shapeFigure_liftData]
    rfl
  · rw [h0, h1, hs 0 (left_mem_Icc.2 zero_le_one), hs 1 (right_mem_Icc.2 zero_le_one)]

omit [Preadditive V] in
/-- The coupons of a graph are finite in number. -/
theorem finite_couponClasses (T : InManifold (ComparedTarget F) o) :
    (couponClasses T.figure).Finite := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact (finite_empty.image _)
  · rw [figure_graph_drawing, couponClasses_image]
    exact (finite_range _).image _

/-- **The scalar of a graph drawn in a cube by an expression** is the scalar of its part outside
times that of the expression. -/
theorem couponScalar_eq_mul {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    {T : InManifold (ComparedTarget F) o}
    {X Y : FreeMonoidalCategory (ComparedTarget F × Bool)}
    {D : RibbonDiagramB (ComparedTarget F) X Y}
    (hD : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image I β D.figure) :
    l.couponScalar T.figure =
      l.couponScalar (ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ) * l.scalarExpr D := by
  have hsub : ∀ z ∈ couponClasses (ManifoldFigure.part T.figure (β '' Icc 0 1)),
      z.1 ⊆ β '' Icc 0 1 := by
    rw [hD, couponClasses_image]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨q, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := (squares_figure D).2 w hw q
    exact mem_image_of_mem β ⟨⟨h1.1.le, h2.1.le, h3.1.le⟩, ⟨h1.2.le, h2.2.le, h3.2.le⟩⟩
  have hdis : Disjoint (couponClasses (ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ))
      (couponClasses (ManifoldFigure.part T.figure (β '' Icc 0 1))) := disjoint_left.2 <| by
    rintro _ ⟨w, ⟨-, x, hx, hxK⟩, rfl⟩ hz
    exact hxK (hsub _ hz hx)
  have hunion : couponClasses T.figure =
      couponClasses (ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ) ∪
        couponClasses (ManifoldFigure.part T.figure (β '' Icc 0 1)) := by
    refine Subset.antisymm ?_ (union_subset (image_mono (sep_subset _ _))
      (image_mono (sep_subset _ _)))
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q⟩ := nonempty_unitSquare
    by_cases h : w.1 q ∈ β '' Icc 0 1
    · exact Or.inr ⟨w, ⟨hw, w.1 q, mem_range_self q, h⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw, w.1 q, mem_range_self q, h⟩, rfl⟩
  have hfin := finite_couponClasses T
  rw [hunion] at hfin
  rw [← l.couponScalar_image_figure (I := I) hβ.2.2 D, ← hD]
  change ∏ᶠ z ∈ couponClasses T.figure, _ = _
  rw [hunion, finprod_mem_union hdis (hfin.subset subset_union_left)
    (hfin.subset subset_union_right)]
  rfl

end ScaledLift

end StandardForms.SkeinBaseChange

namespace StandardForms.SkeinBaseChange.ScaledLift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type*} [CommRing k] [IsDomain k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Preadditive V] {L : Type*} [Field L] [Algebra k L] [IsFractionRing k L]
  [Linear L V] [MonoidalPreadditive V] [MonoidalLinear L V]
  {F : C ⥤ V} [F.Braided] [F.Additive]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} (l : ScaledLift k L F)

/-- The first projection is additive. -/
instance instAdditiveFst : (Compared.fst F).Additive where
  map_add := rfl

/-- The first projection is linear. -/
instance instLinearFst : (Compared.fst F).Linear k where
  map_smul _ _ := rfl

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- The value of a graph: the inverse of the product of the scalars of its coupons times the
class of the lifted graph with objects of the source as colours. -/
def liftValue (T : InManifold (ComparedTarget F) o) : L ⊗[k] skeinModule k θ o :=
  (algebraMap k L (l.couponScalar T.figure))⁻¹ ⊗ₜ[k]
    skeinModule.mk k θ (mapGraph Compared.isStrictOnObjects_fst (l.liftGraph T))

variable {θ}

omit [CompleteSpace E] in
/-- **The value of a graph respects isotopy and the skein relations.** -/
theorem isRegionInvariant_liftValue [F.Faithful] (hθ : TensorCat.IsRibbon θ)
    (hlin : ∀ {X Y : C} (a : k) (f : X ⟶ Y), F.map (a • f) = algebraMap k L a • F.map f)
    {θV : 𝟭 V ≅ 𝟭 V} (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X)) :
    IsRegionInvariant L (ComparedTarget.twist F θV) univ
      (l.liftValue θ : InManifold (ComparedTarget F) o → L ⊗[k] skeinModule k θ o) := by
  have hfst := Compared.isRecolouring_fst (F := F) θ
  have hg := IsRegionInvariant.comp_mapGraph
    (isRegionInvariant_mk (k := k) (θ := θ) (U := univ) (o := o)) hfst hθ
  refine ⟨fun T T' h => ?_, fun n c T β A B D h _ _ => ?_⟩
  · obtain ⟨hmove, hs⟩ := l.isLooseMove_liftGraph h
    rw [ScaledLift.liftValue, ScaledLift.liftValue, hs, hg.map_move _ _ hmove]
  obtain ⟨-, hcube, hout, hin, hsum⟩ := h
  obtain ⟨N, hN, d, hd, hrel⟩ := l.exists_lift_relation hlin hF c D hsum
  have hinst : IsRelationInstance (Compared.twist F θ) o d (fun i => l.liftGraph (T i)) β
      fun i => l.liftExpr (D i) := by
    refine ⟨Compared.isRibbon_twist hθ, hcube, fun i j => ?_, fun i => ?_, hrel⟩
    · change ManifoldFigure.part (InManifold.figure (l.liftGraph (T i))) _ =
        ManifoldFigure.part (InManifold.figure (l.liftGraph (T j))) _
      rw [figure_liftGraph, figure_liftGraph, part_liftManifoldFigure, part_liftManifoldFigure]
      exact congrArg l.liftManifoldFigure (hout i j)
    · change ManifoldFigure.part (InManifold.figure (l.liftGraph (T i))) _ = _
      rw [figure_liftGraph, part_liftManifoldFigure, figure_liftExpr, ← liftManifoldFigure_image]
      exact congrArg l.liftManifoldFigure (hin i)
  have h0 := hg.map_relation n d (fun i => l.liftGraph (T i)) β A B _ hinst
    (fun _ => subset_univ _) (subset_univ _)
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · simp
  let out := l.couponScalar (ManifoldFigure.part (T i₀).figure (β '' Icc 0 1)ᶜ)
  have hout0 : algebraMap k L out ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k L)).2 (l.couponScalar_ne_zero _)
  have hN0 : algebraMap k L N ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective k L)).2 hN
  have hterm : ∀ i, c i • l.liftValue θ (T i) = (algebraMap k L (N * out))⁻¹ ⊗ₜ[k]
      (d i • skeinModule.mk k θ (mapGraph Compared.isStrictOnObjects_fst (l.liftGraph (T i)))) :=
    fun i => by
    have hs : algebraMap k L (l.scalarExpr (D i)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k L)).2 (l.scalarExpr_ne_zero _)
    have hT : l.couponScalar (T i).figure = out * l.scalarExpr (D i) :=
      (l.couponScalar_eq_mul hcube (hin i)).trans
        (congrArg (fun A => l.couponScalar A * l.scalarExpr (D i)) (hout i i₀))
    rw [ScaledLift.liftValue, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def, hT, map_mul, map_mul]
    congr 1
    have := hd i
    rw [map_mul] at this
    field_simp
    linear_combination this.symm
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← TensorProduct.tmul_sum, h0,
    TensorProduct.tmul_zero]

/-- **The map of skein modules** that sends a graph to its value. -/
theorem exists_liftMap [F.Faithful] (hθ : TensorCat.IsRibbon θ)
    (hlin : ∀ {X Y : C} (a : k) (f : X ⟶ Y), F.map (a • f) = algebraMap k L a • F.map f)
    {θV : 𝟭 V ≅ 𝟭 V} (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X)) :
    ∃ χ : skeinModule L (ComparedTarget.twist F θV) o →ₗ[L] L ⊗[k] skeinModule k θ o,
      ∀ T, χ (skeinModule.mk L (ComparedTarget.twist F θV) T) = l.liftValue θ T :=
  ⟨(l.isRegionInvariant_liftValue hθ hlin hF).lift,
    (l.isRegionInvariant_liftValue hθ hlin hF).lift_mk⟩

end StandardForms.SkeinBaseChange.ScaledLift

end
