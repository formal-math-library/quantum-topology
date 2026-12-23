/-
The map of skein modules induced by a ribbon functor.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Forward.Lift
import Canon.Lemmas.Skein.RibbonSkein.Basic
import Canon.StandardForms.SkeinBaseChange.InducedMap

/-!
# The natural map of skein modules

A braided functor `F : C ⥤ V` that keeps twists and is semilinear along a homomorphism of
scalars recolours every ribbon graph in exactly one way, and sends skein relations to skein
relations. So it induces a semilinear map of skein modules. The recoloured graph is the lift to
the compared colours followed by the projection to `V`, which is strict on objects.

## Main results

* `StandardForms.SkeinBaseChange.exists_isRecolouring`, `IsRecolouring.unique`.
* `StandardForms.SkeinBaseChange.exists_recolourMap`: the induced map of skein modules.
* `StandardForms.SkeinBaseChange.exists_isInducedMap`: the same with scalars extended.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonSkein LatticeConjectures.Skein
open scoped ContDiff Manifold

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  (F : C ⥤ V) [F.Monoidal]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V]
  [F.Monoidal] in
variable {F} in
/-- Comparisons of equal objects are equal, up to renaming objects. -/
theorem iso_hom_heq {P Q : Compared F} (h : P = Q) : P.iso.hom ≍ Q.iso.hom := by
  subst h
  rfl

/-- The object at a base of a ribbon in the lifted colours lies over the object at the base. -/
theorem left_legColour_lift (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b : Fin Γ.ribbons × Bool) :
    (Γ.legColour (Compared.lift F ∘ col) below b).left = Γ.legColour col below b := by
  unfold RibbonGraphB.legColour
  split <;> rfl

/-- The object at a base of a ribbon in the lifted colours projects to the object in the images. -/
theorem right_legColour_lift (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b : Fin Γ.ribbons × Bool) :
    (Γ.legColour (Compared.lift F ∘ col) below b).right =
      Γ.legColour (fun r => F.obj (col r)) below b := by
  unfold RibbonGraphB.legColour
  split <;> rfl

/-- The product along a list of bases in the lifted colours lies over the product. -/
theorem left_tensorList_lift (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (l : List (Fin Γ.ribbons × Bool)) :
    (tensorList (l.map (Γ.legColour (Compared.lift F ∘ col) below))).left =
      tensorList (l.map (Γ.legColour col below)) := by
  refine (Compared.isStrictOnObjects_fst.obj_tensorList _).trans ?_
  rw [List.map_map]
  exact congrArg tensorList (List.map_congr_left fun b _ => left_legColour_lift F Γ col below b)

/-- The product along a list of bases in the lifted colours projects to the product of the
images. -/
theorem right_tensorList_lift (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (l : List (Fin Γ.ribbons × Bool)) :
    (tensorList (l.map (Γ.legColour (Compared.lift F ∘ col) below))).right =
      tensorList (l.map (Γ.legColour (fun r => F.obj (col r)) below)) := by
  refine (Compared.isStrictOnObjects_snd.obj_tensorList _).trans ?_
  rw [List.map_map]
  exact congrArg tensorList (List.map_congr_left fun b _ => right_legColour_lift F Γ col below b)

/-- The comparison at a base of a ribbon is that of the lifted colour. -/
theorem iso_legColour_lift (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b : Fin Γ.ribbons × Bool) :
    (Γ.legColour (Compared.lift F ∘ col) below b).iso.hom ≍
      (legComparison F Γ col below b).hom := by
  unfold legComparison
  by_cases h : Γ.upward b below = true
  · rw [dif_pos h, eqToIso.hom]
    refine (iso_hom_heq (if_pos h : Γ.legColour (Compared.lift F ∘ col) below b =
      Compared.lift F (col b.1))).trans ?_
    exact (id_heq (congrArg F.obj (if_pos h : Γ.legColour col below b = col b.1).symm)).trans
      (eqToHom_heq_id_dom _ _ _).symm
  · rw [dif_neg h, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom]
    refine (iso_hom_heq (if_neg h : Γ.legColour (Compared.lift F ∘ col) below b =
      ((Compared.lift F (col b.1))ᘁ : Compared F))).trans ?_
    refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    refine heq_of_eq ?_
    change (dualComparison F (col b.1)).hom ≫ (𝟙 (F.obj (col b.1)))ᘁ = _
    rw [rightAdjointMate_id, Category.comp_id]

/-- The comparison along a base of a coupon is that of the lifted colours. -/
theorem iso_tensorList_lift (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool) :
    ∀ l : List (Fin Γ.ribbons × Bool),
      (tensorList (l.map (Γ.legColour (Compared.lift F ∘ col) below))).iso.hom ≍
        (legsComparison F Γ col below l).hom
  | [] => HEq.rfl
  | [b] => iso_legColour_lift F Γ col below b
  | b :: b' :: l => by
    change (Functor.Monoidal.μIso F _ _).inv ≫
      ((Γ.legColour (Compared.lift F ∘ col) below b).iso.hom ⊗ₘ
        (tensorList ((b' :: l).map (Γ.legColour (Compared.lift F ∘ col) below))).iso.hom) ≍
      (Functor.Monoidal.μIso F _ _).inv ≫ ((legComparison F Γ col below b).hom ⊗ₘ
        (legsComparison F Γ col below (b' :: l)).hom)
    have h₁ := congrArg F.obj (left_legColour_lift F Γ col below b)
    have h₂ := congrArg F.obj (left_tensorList_lift F Γ col below (b' :: l))
    refine heq_comp ?_ (congrArg₂ (· ⊗ ·) h₁ h₂) ?_ ?_
      (tensorHom_heq h₁ (right_legColour_lift F Γ col below b) h₂
        (right_tensorList_lift F Γ col below (b' :: l)) (iso_legColour_lift F Γ col below b)
        (iso_tensorList_lift Γ col below (b' :: l)))
    · rw [left_legColour_lift, left_tensorList_lift]
    · exact congrArg₂ (· ⊗ ·) (right_legColour_lift F Γ col below b)
        (right_tensorList_lift F Γ col below (b' :: l))
    · rw [left_legColour_lift, left_tensorList_lift]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V]
  [F.Monoidal] in
/-- A functor keeps a morphism between renamed objects, up to renaming objects. -/
theorem map_conj_eqToHom_heq {X X' Y Y' : C} (hX : X = X') (f : X' ⟶ Y') (hY : Y' = Y) :
    F.map (eqToHom hX ≫ f ≫ eqToHom hY) ≍ F.map f := by
  subst hX hY
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The drawing recoloured along the functor is the projection of the lifted drawing. -/
theorem figure_mapDrawing (P : InManifold.Drawing C o) :
    (mapDrawing F P).graph.figure =
      mapFigure (Compared.snd F) (liftDrawing F P).graph.figure := by
  rw [figure_graph_drawing, figure_graph_drawing, mapFigure_image]
  change Figure.image I P.chart _ = Figure.image I P.chart _
  refine congrArg _ ?_
  set d := P.diagram
  have harr : ∀ c, Arrow.mk ((mapColouring F d.colouring).coupon c) =
      (Compared.snd F).mapArrow.obj (Arrow.mk ((liftColouring F d.colouring).coupon c)) := by
    intro c
    have hl (top : Bool) := left_tensorList_lift F d.graph d.colouring.ribbon (!top)
      (d.graph.legs c top)
    have hr (top : Bool) := right_tensorList_lift F d.graph d.colouring.ribbon (!top)
      (d.graph.legs c top)
    have hiso (top : Bool) := iso_tensorList_lift F d.graph d.colouring.ribbon (!top)
      (d.graph.legs c top)
    refine (arrow_mk_eq_of_heq (hr false) (hr true) ?_).symm
    refine heq_comp (hr false) (congrArg F.obj (hl false)) (hr true)
      (inv_heq _ _ (congrArg F.obj (hl false)) (hr false) (hiso false))
      (heq_comp (congrArg F.obj (hl false)) (congrArg F.obj (hl true)) (hr true) ?_ (hiso true))
    exact map_conj_eqToHom_heq F (hl false) _ (hl true).symm
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · ext w
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨c, rfl⟩, Prod.ext rfl (harr c).symm⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, Prod.ext rfl (harr c)⟩

omit [MonoidalCategory V] [F.Monoidal] [RightRigidCategory V] in
/-- A graph without points has the empty figure. -/
theorem figure_eq_empty_of_carrier_eq_empty {T : InManifold C o} (h : T.carrier = ∅) :
    T.figure = (∅, ∅) := by
  rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure, union_empty_iff] at h
  refine Prod.ext (image_eq_empty.1 h.1) (eq_empty_of_forall_notMem fun w hw => ?_)
  exact eq_empty_iff_forall_notMem.1 (iUnion_eq_empty.1 (iUnion_eq_empty.1 h.2 w) hw) _
    (mem_range_self ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)

/-- **Every graph is recoloured.** -/
theorem exists_isRecolouring (T : InManifold C o) : ∃ T', IsRecolouring F T T' := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨InManifold.void o, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨P, rfl, rfl⟩⟩

variable [T2Space M]

variable {F} in
/-- A recoloured graph is the lifted graph projected. -/
theorem IsRecolouring.eq_mapGraph {T : InManifold C o} {T' : InManifold V o}
    (h : IsRecolouring F T T') :
    T' = mapGraph Compared.isStrictOnObjects_snd (liftGraph F T) := by
  refine InManifold.ext_figure ?_
  rw [figure_mapGraph]
  rcases h with ⟨hT, hT'⟩ | ⟨P, rfl, rfl⟩
  · have h1 := mapFigure_fst_liftGraph F T
    rw [figure_eq_empty_of_carrier_eq_empty hT] at h1
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    rw [figure_eq_empty_of_carrier_eq_empty hT',
      show (liftGraph F T).figure = (∅, ∅) from
        Prod.ext (image_eq_empty.1 h2) (image_eq_empty.1 h3)]
    exact (Prod.ext (image_empty _) (image_empty _)).symm
  · rw [figure_mapDrawing, figure_liftGraph_of_figure_eq F (isSpaceChart_drawing P)
      P.diagram.isLoose_shape P.support_subset_nhd rfl]
    rfl

variable {F} in
/-- **A graph is recoloured in one way.** -/
theorem IsRecolouring.unique {T : InManifold C o} {T₁ T₂ : InManifold V o}
    (h₁ : IsRecolouring F T T₁) (h₂ : IsRecolouring F T T₂) : T₁ = T₂ :=
  h₁.eq_mapGraph.trans h₂.eq_mapGraph.symm

end StandardForms.SkeinBaseChange

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Preadditive V] {L : Type*} [CommRing L] [Algebra k L] [Linear L V]
  [MonoidalPreadditive V] [MonoidalLinear L V]
  (F : C ⥤ V) [F.Braided] [F.Additive]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}

/-- Compared objects have a tensor product additive in each variable. -/
instance : MonoidalPreadditive (Compared F) where
  whiskerLeft_zero {_ _ _} := InducedCategory.hom_ext (MonoidalPreadditive.whiskerLeft_zero)
  zero_whiskerRight {_ _ _} := InducedCategory.hom_ext (MonoidalPreadditive.zero_whiskerRight)
  whiskerLeft_add {_ _ _} f g :=
    InducedCategory.hom_ext (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)
  add_whiskerRight {_ _ _} f g :=
    InducedCategory.hom_ext (MonoidalPreadditive.add_whiskerRight f.hom g.hom)

/-- Compared objects have a tensor product linear in each variable. -/
instance : MonoidalLinear k (Compared F) where
  whiskerLeft_smul P _ _ r f :=
    InducedCategory.hom_ext (MonoidalLinear.whiskerLeft_smul P.left r f.hom)
  smul_whiskerRight r _ _ f P :=
    InducedCategory.hom_ext (MonoidalLinear.smul_whiskerRight r f.hom P.left)

/-- The second projection is additive. -/
instance : (Compared.snd F).Additive where
  map_add {P Q f g} := by
    change P.iso.inv ≫ F.map (f.hom + g.hom) ≫ Q.iso.hom = _
    simp [Preadditive.add_comp, Preadditive.comp_add]
    rfl

variable (k V) in
/-- The scalars of the target restricted to the source ring. -/
abbrev restrictScalarsLinear : Linear k V where
  homModule X Y := Module.compHom (X ⟶ Y) (algebraMap k L)
  smul_comp _ _ _ r f g := Linear.smul_comp _ _ _ (algebraMap k L r) f g
  comp_smul _ _ _ f r g := Linear.comp_smul _ _ _ f (algebraMap k L r) g

/-- **The natural map of skein modules.** A braided additive functor that keeps twists and is
semilinear induces a semilinear map of skein modules, the recolouring on classes of graphs. -/
theorem exists_recolourMap (hθV : TensorCat.IsRibbon θV)
    (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X))
    (hlin : ∀ {X Y : C} (a : k) (f : X ⟶ Y), F.map (a • f) = algebraMap k L a • F.map f) :
    ∃ φ : skeinModule k θ o →ₛₗ[algebraMap k L] skeinModule L θV o,
      ∀ T T', IsRecolouring F T T' →
        φ (skeinModule.mk k θ T) = skeinModule.mk L θV T' := by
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
  have hsnd := Compared.isRecolouring_snd (θ := θ) (θV := θV) hF
  have hf : IsRegionInvariant k θV univ
      (skeinModule.mk L θV : InManifold V o → skeinModule L θV o) :=
    ⟨fun _ _ h => isRegionInvariant_mk.map_move _ _ h, fun n c T β A B D h hT hβ =>
      isRegionInvariant_mk.map_relation n (fun i => algebraMap k L (c i)) T β A B D h hT hβ⟩
  have hg := IsRegionInvariant.comp_mapGraph hf hsnd hθV
  have hfinal : IsRegionInvariant k θ univ fun T : InManifold C o =>
      skeinModule.mk L θV (mapGraph hsnd.toIsStrictOnObjects (liftGraph F T)) := by
    refine ⟨fun T T' h => hg.map_move _ _ ?_, fun n c T β A B D h _ _ => ?_⟩
    · obtain ⟨ψ, N, G, hψ, hG, h0, h1⟩ := h
      refine ⟨ψ, N, ⟨G.graph, liftColouring F G.colouring, G.strand, G.framing, G.plaque,
        G.strand_contDiff, G.framing_contDiff, G.plaque_contDiff,
        fun t ht => isLoose_liftShape F (G.isLoose t ht)⟩, hψ, hG, ?_, ?_⟩
      · exact figure_liftGraph_of_figure_eq F hψ (G.isLoose 0 (left_mem_Icc.2 zero_le_one))
          (hG 0 (left_mem_Icc.2 zero_le_one)).1 h0
      · exact figure_liftGraph_of_figure_eq F hψ (G.isLoose 1 (right_mem_Icc.2 zero_le_one))
          (hG 1 (right_mem_Icc.2 zero_le_one)).1 h1
    · obtain ⟨hθ, hcube, hout, hin, hsum⟩ := h
      refine hg.map_relation n c (fun i => liftGraph F (T i)) β _ _ (fun i => liftExpr F (D i))
        ⟨Compared.isRibbon_twist hθ, hcube,
          fun i j => part_liftGraph_compl F hcube (hin i) (hout i j),
          fun i => part_liftGraph_cube F hcube (hin i), ?_⟩ (fun _ => subset_univ _)
        (subset_univ _)
      refine InducedCategory.hom_ext ?_
      have hev : ∀ i, (RibbonDiagramB.eval (Compared.twist F θ) (liftExpr F (D i))).hom =
          eqToHom (left_obj_mapRow_lift F A) ≫ RibbonDiagramB.eval θ (D i) ≫
            eqToHom (left_obj_mapRow_lift F B).symm := fun i => by
        rw [conj_eqToHom_iff_heq']
        exact eval_liftExpr_heq F θ (D i)
      refine (map_sum (InducedCategory.homLinearEquiv (R := k)) _ _).trans ?_
      have hconj : ∀ i, c i • (eqToHom (left_obj_mapRow_lift F A) ≫ RibbonDiagramB.eval θ (D i) ≫
          eqToHom (left_obj_mapRow_lift F B).symm) = eqToHom (left_obj_mapRow_lift F A) ≫
            (c i • RibbonDiagramB.eval θ (D i)) ≫ eqToHom (left_obj_mapRow_lift F B).symm :=
        fun i => by rw [Linear.smul_comp, Linear.comp_smul]
      simp only [map_smul, InducedCategory.homLinearEquiv_apply, hev, hconj,
        ← Preadditive.comp_sum, ← Preadditive.sum_comp, hsum, Limits.zero_comp, Limits.comp_zero]
      rfl
  refine ⟨{ toFun := hfinal.lift, map_add' := map_add _, map_smul' := map_smul _ }, ?_⟩
  intro T T' h
  exact (hfinal.lift_mk T).trans (congrArg _ h.eq_mapGraph.symm)

open TensorProduct in
/-- **The natural map with scalars extended** exists. -/
theorem exists_isInducedMap (hθV : TensorCat.IsRibbon θV)
    (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X))
    (hlin : ∀ {X Y : C} (a : k) (f : X ⟶ Y), F.map (a • f) = algebraMap k L a • F.map f) :
    ∃ φ : L ⊗[k] skeinModule k θ o →ₗ[L] skeinModule L θV o, IsInducedMap F θ θV φ := by
  obtain ⟨φ, hφ⟩ := exists_recolourMap (o := o) F hθV hF hlin
  let _ : Module k (skeinModule L θV o) := Module.compHom _ (algebraMap k L)
  have : IsScalarTower k L (skeinModule L θV o) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine ⟨LinearMap.liftBaseChange L
    ({ toFun := φ, map_add' := map_add φ, map_smul' := map_smulₛₗ φ } :
      skeinModule k θ o →ₗ[k] skeinModule L θV o), fun T T' h => ?_⟩
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  exact hφ T T' h

end StandardForms.SkeinBaseChange

end
