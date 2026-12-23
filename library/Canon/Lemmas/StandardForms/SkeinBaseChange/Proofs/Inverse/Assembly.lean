/-
The natural map of skein modules is bijective over the field of fractions.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.LiftGraph
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.Scaled
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.Section
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.Transport

/-!
# The natural map over the field of fractions is bijective

Let `F : C ⥤ V` be a braided, semilinear, faithful functor that keeps twists, from a ribbon
category over a domain `k` to one over its field of fractions `L`, such that morphisms between
images have denominators and every object is isomorphic to an image. A choice of an object of `C`
over every object of `V` recolours the graphs of `V` by compared colours, and a scaled lift of the
morphisms turns these into classes of graphs of `C` over `L`. This inverts the natural map.

## Main results

* `StandardForms.SkeinBaseChange.exists_linearEquiv_isInducedMap`: the natural map is bijective.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonSkein LatticeConjectures.Skein
open scoped ContDiff Manifold TensorProduct

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

/-- Equal arrows have equal multiples. -/
theorem arrow_mk_smul {W : Type*} [Category W] [Preadditive W] {R : Type*} [Semiring R]
    [Linear R W] {X Y X' Y' : W} {f : X ⟶ Y} {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g)
    (r : R) : Arrow.mk (r • f) = Arrow.mk (r • g) := by
  obtain rfl : X = X' := congrArg Comma.left h
  obtain rfl : Y = Y' := congrArg Comma.right h
  rw [Arrow.mk_injective _ _ h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Preadditive V] {L : Type*} [Field L] [Algebra k L] [Linear L V]
  [MonoidalPreadditive V] [MonoidalLinear L V] {F : C ⥤ V} [F.Braided] [F.Additive]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}

/-- A graph with compared colours and its lifted projection have one class in the target. -/
theorem mk_snd_liftGraph (hθ : TensorCat.IsRibbon θ) (hθV : TensorCat.IsRibbon θV)
    (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X))
    (hlin : ∀ {X Y : C} (a : k) (f : X ⟶ Y), F.map (a • f) = algebraMap k L a • F.map f)
    (P : InManifold (Compared F) o) :
    skeinModule.mk L θV (mapGraph Compared.isStrictOnObjects_snd
        (liftGraph F (mapGraph Compared.isStrictOnObjects_fst P))) =
      skeinModule.mk L θV (mapGraph Compared.isStrictOnObjects_snd P) := by
  have := FiniteDimensional.complete ℝ E
  let _ : Linear k V := restrictScalarsLinear k V (L := L)
  let _ : Module k (skeinModule L θV o) := Module.compHom _ (algebraMap k L)
  have : MonoidalLinear k V :=
    { whiskerLeft_smul := fun X _ _ r f => MonoidalLinear.whiskerLeft_smul X (algebraMap k L r) f
      smul_whiskerRight := fun r _ _ f X =>
        MonoidalLinear.smul_whiskerRight (algebraMap k L r) f X }
  have : Functor.Linear k (Compared.snd F) :=
    ⟨fun {P Q} f a => by
      change P.iso.inv ≫ F.map (a • f.hom) ≫ Q.iso.hom =
        algebraMap k L a • (P.iso.inv ≫ F.map f.hom ≫ Q.iso.hom)
      rw [hlin, Linear.smul_comp, Linear.comp_smul]⟩
  have hf : IsRegionInvariant k θV univ
      (skeinModule.mk L θV : InManifold V o → skeinModule L θV o) :=
    ⟨fun _ _ h => isRegionInvariant_mk.map_move _ _ h, fun n c T β A B D h hT hβ =>
      isRegionInvariant_mk.map_relation n (fun i => algebraMap k L (c i)) T β A B D h hT hβ⟩
  refine eq_of_mapGraph_fst_eq hθ (hf.comp_mapGraph (Compared.isRecolouring_snd hF) hθV) ?_
  refine InManifold.ext_figure ?_
  rw [figure_mapGraph, mapFigure_fst_liftGraph]

/-- The natural map carries the class of the first colours to that of the second. -/
theorem IsInducedMap.map_mk_fst (hθ : TensorCat.IsRibbon θ) (hθV : TensorCat.IsRibbon θV)
    (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X))
    (hlin : ∀ {X Y : C} (a : k) (f : X ⟶ Y), F.map (a • f) = algebraMap k L a • F.map f)
    {φ : L ⊗[k] skeinModule k θ o →ₗ[L] skeinModule L θV o} (hφ : IsInducedMap F θ θV φ)
    (P : InManifold (Compared F) o) :
    φ (1 ⊗ₜ skeinModule.mk k θ (mapGraph Compared.isStrictOnObjects_fst P)) =
      skeinModule.mk L θV (mapGraph Compared.isStrictOnObjects_snd P) := by
  obtain ⟨T', hT'⟩ := exists_isRecolouring F (mapGraph Compared.isStrictOnObjects_fst P)
  rw [hφ _ _ hT', hT'.eq_mapGraph]
  exact mk_snd_liftGraph hθ hθV hF hlin P

variable (ch : V → C) (ι : ∀ v, F.obj (ch v) ≅ v)

include ch ι in
omit [Preadditive C] [MonoidalPreadditive C] [F.Additive] in
/-- An invariant on compared colours with the morphisms of the target only depends on the
projected graph. -/
theorem eq_of_mapGraph_proj_eq (hθV : TensorCat.IsRibbon θV) {W : Type*} [AddCommGroup W]
    [Module L W] {f : InManifold (ComparedTarget F) o → W}
    (hf : IsRegionInvariant L (ComparedTarget.twist F θV) univ f)
    {R R' : InManifold (ComparedTarget F) o}
    (h : mapGraph (ComparedTarget.isRecolouring_proj θV).toIsStrictOnObjects R =
      mapGraph (ComparedTarget.isRecolouring_proj θV).toIsStrictOnObjects R') :
    f R = f R' := by
  have hproj := ComparedTarget.isRecolouring_proj (F := F) θV
  have hsnd : IsStrictOnObjects (Compared.snd (chooseObjects ch ι)) :=
    Compared.isStrictOnObjects_snd
  suffices ∀ Q, f Q = f (mapGraph hsnd
      (liftGraph (chooseObjects ch ι) (mapGraph hproj.toIsStrictOnObjects Q))) by
    rw [this R, this R', h]
  intro Q
  obtain rfl | ⟨D, rfl⟩ := Q.eq_void_or_exists_graph_eq
  · refine congrArg f (InManifold.ext_figure ?_)
    set T := mapGraph hproj.toIsStrictOnObjects
      (InManifold.void o : InManifold (ComparedTarget F) o)
    have h0 : (InManifold.void o : InManifold (ComparedTarget F) o).figure = (∅, ∅) :=
      figure_eq_empty_of_carrier_eq_empty rfl
    have h1 : mapFigure (Compared.fst (chooseObjects ch ι))
        (liftGraph (chooseObjects ch ι) T).figure = (∅, ∅) := by
      rw [mapFigure_fst_liftGraph, figure_mapGraph, h0]
      exact Prod.ext (image_empty _) (image_empty _)
    rw [h0, figure_mapGraph, show (liftGraph (chooseObjects ch ι) T).figure = (∅, ∅) from
      Prod.ext (image_eq_empty.1 (congrArg Prod.fst h1))
        (image_eq_empty.1 (congrArg Prod.snd h1))]
    exact (Prod.ext (image_empty _) (image_empty _)).symm
  have : (ComparedTarget.proj F).Full := ⟨fun g => ⟨InducedCategory.homMk g, rfl⟩⟩
  have hψ := isSpaceChart_drawing D
  have hT : (mapGraph hproj.toIsStrictOnObjects D.graph).figure = Figure.image I D.chart
      (shapeFigure (mapShape hproj.toIsStrictOnObjects D.diagram.shape)) := by
    rw [figure_mapGraph, figure_graph_drawing, mapFigure_image, shapeFigure_mapShape]
  refine eq_of_mapArrow_eq hproj (ComparedTarget.isRibbon_twist hθV) hf hψ
    D.diagram.isLoose_shape D.support_subset_nhd
    (LatticeConjectures.Skein.mapColouring hsnd (liftColouring (chooseObjects ch ι)
      (LatticeConjectures.Skein.mapColouring hproj.toIsStrictOnObjects D.diagram.shape.colouring)))
    (fun _ => rfl) (fun c => ?_) (figure_graph_drawing D) ?_
  · rw [mapColouring_arrow, proj_mapArrow_liftColouring]
    refine (mapColouring_arrow hproj.toIsStrictOnObjects D.diagram.shape.colouring c).symm.trans ?_
    exact (arrow_mk_eq_of_heq (left_baseColour_lift (chooseObjects ch ι) _ _ c false)
      (left_baseColour_lift (chooseObjects ch ι) _ _ c true)
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))).symm
  · rw [figure_mapGraph, figure_liftGraph_of_figure_eq (chooseObjects ch ι) hψ
      (isLoose_mapShape _ D.diagram.isLoose_shape) D.support_subset_nhd hT, mapFigure_image]
    exact congrArg _ (shapeFigure_mapShape hsnd _).symm

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [F.Additive] in
/-- The second colours of a lifted graph are those of the graph, the coupons multiplied by their
scalars. -/
theorem mk_snd_scaledLift (hθV : TensorCat.IsRibbon θV) (l : ScaledLift k L F)
    (R : InManifold (ComparedTarget F) o) :
    skeinModule.mk L θV (mapGraph Compared.isStrictOnObjects_snd (l.liftGraph R)) =
      algebraMap k L (l.couponScalar R.figure) •
        skeinModule.mk L θV
          (mapGraph (ComparedTarget.isRecolouring_proj θV).toIsStrictOnObjects R) := by
  have hproj := ComparedTarget.isRecolouring_proj (F := F) θV
  have hsnd : IsStrictOnObjects (Compared.snd F) := Compared.isStrictOnObjects_snd
  obtain rfl | ⟨D, rfl⟩ := R.eq_void_or_exists_graph_eq
  · have h0 : (InManifold.void o : InManifold (ComparedTarget F) o).figure = (∅, ∅) :=
      figure_eq_empty_of_carrier_eq_empty rfl
    have h1 : l.couponScalar (InManifold.void o : InManifold (ComparedTarget F) o).figure = 1 := by
      rw [h0, ScaledLift.couponScalar, couponClasses, image_empty, finprod_mem_empty]
    rw [h1, map_one, one_smul]
    refine congrArg _ (InManifold.ext_figure ?_)
    rw [figure_mapGraph, figure_mapGraph, l.figure_liftGraph, h0]
    simp [ScaledLift.liftManifoldFigure, mapFigure]
  have := FiniteDimensional.complete ℝ E
  have hψ := isSpaceChart_drawing D
  rw [figure_graph_drawing, l.couponScalar_image_shape (hasLegs_shape _)
    (hψ.injOn.mono D.support_subset_nhd), map_prod]
  have key : ∀ c, Arrow.mk
      ((LatticeConjectures.Skein.mapColouring hsnd (l.liftColours D.diagram.colouring)).coupon c) =
      Arrow.mk (algebraMap k L (l.scalar (Arrow.mk (D.diagram.colouring.coupon c))) •
        (LatticeConjectures.Skein.mapColouring hproj.toIsStrictOnObjects
          D.diagram.colouring).coupon c) := fun c => by
    rw [mapColouring_arrow, l.liftColours_arrow]
    refine Eq.trans ?_
      (arrow_mk_smul (mapColouring_arrow hproj.toIsStrictOnObjects D.diagram.colouring c) _).symm
    exact congrArg Arrow.mk (congrArg InducedCategory.Hom.hom (l.map_hom _))
  refine map_eq_prod_smul_of_scaled hθV (isRegionInvariant_mk (k := L) (θ := θV) (U := univ)) hψ
    (S := mapShape hsnd (l.liftData D.diagram.shape))
    (isLoose_mapShape _ (l.isLoose_liftData D.diagram.isLoose_shape)) D.support_subset_nhd
    (LatticeConjectures.Skein.mapColouring hproj.toIsStrictOnObjects D.diagram.colouring).coupon
    (fun c => algebraMap k L (l.scalar (Arrow.mk (D.diagram.colouring.coupon c))))
    (fun c => Arrow.mk_injective _ _ (key c)) ?_ ?_
  · rw [figure_mapGraph, l.figure_liftGraph, figure_graph_drawing, l.liftManifoldFigure_image,
      mapFigure_image, ← l.shapeFigure_liftData]
    exact congrArg _ (shapeFigure_mapShape hsnd _).symm
  · rw [figure_mapGraph, figure_graph_drawing, mapFigure_image]
    exact congrArg _ (shapeFigure_mapShape hproj.toIsStrictOnObjects D.diagram.shape).symm

omit [MonoidalPreadditive V] [MonoidalLinear L V] [F.Additive] in
/-- The value of a graph with the morphisms of the source is the class of its first colours. -/
theorem liftValue_toTarget [F.Faithful] (hθ : TensorCat.IsRibbon θ)
    (hlin : ∀ {X Y : C} (a : k) (f : X ⟶ Y), F.map (a • f) = algebraMap k L a • F.map f)
    (l : ScaledLift k L F) (hinj : Function.Injective (algebraMap k L))
    (Q : InManifold (Compared F) o) :
    l.liftValue θ (mapGraph (isStrictOnObjects_toTarget F) Q) =
      1 ⊗ₜ skeinModule.mk k θ (mapGraph Compared.isStrictOnObjects_fst Q) := by
  have htgt := isStrictOnObjects_toTarget F
  have hfst : IsStrictOnObjects (Compared.fst F) := Compared.isStrictOnObjects_fst
  rw [ScaledLift.liftValue]
  obtain rfl | ⟨D, rfl⟩ := Q.eq_void_or_exists_graph_eq
  · have h0 : (InManifold.void o : InManifold (Compared F) o).figure = (∅, ∅) :=
      figure_eq_empty_of_carrier_eq_empty rfl
    have h1 : (mapGraph htgt (InManifold.void o : InManifold (Compared F) o)).figure = (∅, ∅) := by
      rw [figure_mapGraph, h0]
      exact Prod.ext (image_empty _) (image_empty _)
    rw [h1, ScaledLift.couponScalar, couponClasses, image_empty, finprod_mem_empty, map_one,
      inv_one]
    refine congrArg (fun T => 1 ⊗ₜ skeinModule.mk k θ T) (InManifold.ext_figure ?_)
    rw [figure_mapGraph, figure_mapGraph, l.figure_liftGraph, h1, h0]
    simp [ScaledLift.liftManifoldFigure, mapFigure]
  have := FiniteDimensional.complete ℝ E
  have hψ := isSpaceChart_drawing D
  set S := mapShape htgt D.diagram.shape
  have hfig : (mapGraph htgt D.graph).figure = Figure.image I D.chart (shapeFigure S) := by
    rw [figure_mapGraph, figure_graph_drawing, mapFigure_image, shapeFigure_mapShape]
  have hS : S.IsLoose := isLoose_mapShape _ D.diagram.isLoose_shape
  rw [hfig, l.couponScalar_image_shape (hasLegs_of_isLoose hS)
    (hψ.injOn.mono D.support_subset_nhd)]
  set s := fun c => l.scalar (Arrow.mk (S.colouring.coupon c))
  have hhom : ∀ a : Arrow (Compared F), l.arrow ((toTarget F).mapArrow.obj a) =
      Arrow.mk (l.scalar ((toTarget F).mapArrow.obj a) • a.hom) := fun a => by
    refine congrArg Arrow.mk ((toTarget F).map_injective ?_)
    refine (l.map_hom _).trans (InducedCategory.hom_ext ?_)
    change _ = (Compared.snd F).map (l.scalar _ • a.hom)
    change algebraMap k L _ • (a.left.iso.inv ≫ F.map a.hom.hom ≫ a.right.iso.hom) =
      a.left.iso.inv ≫ F.map (_ • a.hom.hom) ≫ a.right.iso.hom
    rw [hlin, Linear.smul_comp, Linear.comp_smul]
  have key : ∀ c, Arrow.mk
      ((LatticeConjectures.Skein.mapColouring hfst (l.liftColours S.colouring)).coupon c) =
      Arrow.mk (s c •
        (LatticeConjectures.Skein.mapColouring hfst D.diagram.colouring).coupon c) := fun c => by
    rw [mapColouring_arrow, l.liftColours_arrow]
    refine Eq.trans ?_
      (arrow_mk_smul (mapColouring_arrow hfst D.diagram.colouring c) _).symm
    change (Compared.fst F).mapArrow.obj (l.arrow (Arrow.mk (S.colouring.coupon c))) = _
    have hc : Arrow.mk (S.colouring.coupon c) =
        (toTarget F).mapArrow.obj (Arrow.mk (D.diagram.colouring.coupon c)) :=
      mapColouring_arrow htgt D.diagram.colouring c
    simp only [s]
    rw [hc, hhom]
    rfl
  have h := map_eq_prod_smul_of_scaled hθ (isRegionInvariant_mk (k := k) (θ := θ) (U := univ)) hψ
    (S := mapShape hfst (l.liftData S)) (isLoose_mapShape _ (l.isLoose_liftData hS))
    D.support_subset_nhd
    (LatticeConjectures.Skein.mapColouring hfst D.diagram.colouring).coupon s
    (fun c => Arrow.mk_injective _ _ (key c))
    (T := mapGraph hfst (l.liftGraph (mapGraph htgt D.graph))) (T' := mapGraph hfst D.graph)
    (by
      rw [figure_mapGraph, l.figure_liftGraph, hfig, l.liftManifoldFigure_image, mapFigure_image,
        ← l.shapeFigure_liftData]
      exact congrArg _ (shapeFigure_mapShape hfst _).symm)
    (by
      rw [figure_mapGraph, figure_graph_drawing, mapFigure_image]
      exact congrArg _ (shapeFigure_mapShape hfst D.diagram.shape).symm)
  rw [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
  congr 1
  refine mul_inv_cancel₀ ?_
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero_iff _ hinj).2 (l.scalar_ne_zero _)

omit ch ι in
/-- **The natural map over the field of fractions is bijective.** -/
theorem exists_linearEquiv_isInducedMap [IsDomain k] [IsFractionRing k L] [F.Faithful]
    (hθ : TensorCat.IsRibbon θ) (hθV : TensorCat.IsRibbon θV)
    (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X))
    (hlin : ∀ {X Y : C} (a : k) (f : X ⟶ Y), F.map (a • f) = algebraMap k L a • F.map f)
    (hden : ∀ {X Y : C} (g : F.obj X ⟶ F.obj Y),
      ∃ c : k, c ≠ 0 ∧ ∃ f : X ⟶ Y, algebraMap k L c • g = F.map f)
    (hsurj : ∀ Y : V, ∃ X : C, Nonempty (F.obj X ≅ Y)) :
    ∃ φ : (L ⊗[k] skeinModule k θ o) ≃ₗ[L] skeinModule L θV o,
      IsInducedMap F θ θV φ.toLinearMap := by
  have := FiniteDimensional.complete ℝ E
  choose ch hch using hsurj
  let ι := fun v => (hch v).some
  obtain ⟨l⟩ := nonempty_scaledLift k L F hden
  obtain ⟨φ, hφ⟩ := exists_isInducedMap (o := o) F hθV hF hlin
  obtain ⟨χ₁, hχ₁⟩ := exists_recolourMap (k := L) (L := L) (o := o) (chooseObjects ch ι)
    (θ := θV) (θV := ComparedTarget.twist F θV) (ComparedTarget.isRibbon_twist hθV)
    (fun _ => rfl) (fun a f => (chooseObjects ch ι).map_smul a f)
  obtain ⟨χ₂, hχ₂⟩ := l.exists_liftMap (o := o) hθ hlin hF
  let ψ : skeinModule L θV o →ₗ[L] L ⊗[k] skeinModule k θ o :=
    { toFun := fun x => χ₂ (χ₁ x)
      map_add' := fun x y => by simp
      map_smul' := fun a x => by simp }
  have hψφ : ∀ T, φ (ψ (skeinModule.mk L θV T)) = skeinModule.mk L θV T := fun T => by
    obtain ⟨R, hR⟩ := exists_isRecolouring (chooseObjects ch ι) T
    change φ (χ₂ (χ₁ _)) = _
    rw [hχ₁ T R hR, hχ₂, ScaledLift.liftValue, ← mul_one (algebraMap k L _)⁻¹, ← smul_eq_mul,
      ← TensorProduct.smul_tmul', map_smul, hφ.map_mk_fst hθ hθV hF hlin,
      mk_snd_scaledLift hθV l R,
      mapGraph_proj_of_isRecolouring ch ι hR, smul_smul,
      inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective k L)).2
        (l.couponScalar_ne_zero _)), one_smul]
  have hφψ : ∀ T, ψ (φ (1 ⊗ₜ skeinModule.mk k θ T)) = 1 ⊗ₜ skeinModule.mk k θ T := fun T => by
    obtain ⟨T', hT'⟩ := exists_isRecolouring F T
    obtain ⟨R, hR⟩ := exists_isRecolouring (chooseObjects ch ι) T'
    rw [hφ T T' hT']
    change χ₂ (χ₁ _) = _
    rw [hχ₁ T' R hR, hχ₂, eq_of_mapGraph_proj_eq ch ι hθV
      (l.isRegionInvariant_liftValue hθ hlin hF)
      (R' := mapGraph (isStrictOnObjects_toTarget F) (liftGraph F T)) ?_,
      liftValue_toTarget hθ hlin l (IsFractionRing.injective k L)]
    · refine congrArg (fun T => (1 : L) ⊗ₜ[k] skeinModule.mk k θ T) (InManifold.ext_figure ?_)
      rw [figure_mapGraph, mapFigure_fst_liftGraph]
    · rw [mapGraph_proj_of_isRecolouring ch ι hR, hT'.eq_mapGraph]
      refine InManifold.ext_figure ?_
      rw [figure_mapGraph, figure_mapGraph, figure_mapGraph]
      simp only [mapFigure, image_image]
      rfl
  have h₁ : φ.comp ψ = LinearMap.id := skeinModule.hom_ext fun T => hψφ T
  have h₂ : ψ.comp φ = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext fun a => ?_)
    refine skeinModule.hom_ext fun T => ?_
    change ψ (φ (a ⊗ₜ skeinModule.mk k θ T)) = a ⊗ₜ skeinModule.mk k θ T
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, hφψ]
  exact ⟨LinearEquiv.ofLinearMap φ ψ h₁ h₂, hφ⟩

end StandardForms.SkeinBaseChange

end
