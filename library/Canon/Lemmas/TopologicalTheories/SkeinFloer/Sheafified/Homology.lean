/-
Cohomology sheaves of inverse images of sheafified complexes of presheaves.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.Stalk

/-!
# Cohomology sheaves of sheafified complexes of presheaves

For a map `i : P → U` and a complex `Q` of presheaves on `U` the `n`-th cohomology sheaf of
`i⁻¹ Q⁺` has at `x` the stalk `colim Hⁿ(Q(V))`, over the neighbourhoods `V` of `i x`.

## Main definitions

* `FarTopology.SkeinFloer.classGerm`: the stalk element of a cohomology class of `Q(V)`.

## Main results

* `FarTopology.SkeinFloer.exists_classGerm_eq`, `FarTopology.SkeinFloer.classGerm_eq_zero_iff`.
* `FarTopology.SkeinFloer.isZero_homology_restrictedSheafify`: vanishing near every point.
* `FarTopology.SkeinFloer.classGerm_smul_bijective`: a class generating on a cofinal family.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

section

open ShortComplex

variable {A B C : Type*} [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]

/-- The homology isomorphisms of two exact functors compose to that of the composite. -/
theorem mapHomologyIso_comp_functor (S : ShortComplex A) (F : A ⥤ B) (G : B ⥤ C) [F.Additive]
    [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] [(F ⋙ G).PreservesHomology] :
    S.mapHomologyIso (F ⋙ G) = (S.map F).mapHomologyIso G ≪≫ G.mapIso (S.mapHomologyIso F) := by
  have h : ∀ {Y Z : B} (φ : Y ≅ Z) {W : C} (a : W ≅ G.obj Z),
      (a ≪≫ G.mapIso φ.symm) ≪≫ G.mapIso φ = a := fun φ _ a => by ext; simp
  have e : S.mapHomologyIso (F ⋙ G) = ((S.homologyData.left.map F).map G).homologyIso := by
    let γ : LeftHomologyMapData (𝟙 ((S.map F).map G)) (S.homologyData.left.map (F ⋙ G))
        ((S.homologyData.left.map F).map G) :=
      { φK := 𝟙 _
        φH := 𝟙 _
        commi := (Category.id_comp _).trans (Category.comp_id _).symm
        commf' := (Category.comp_id _).trans
          (((Category.id_comp _).trans ((cancel_mono ((S.homologyData.left.map F).map G).i).1
            (((S.homologyData.left.map F).map G).f'_i.trans
              (S.homologyData.left.map (F ⋙ G)).f'_i.symm)))).symm
        commπ := (Category.comp_id _).trans (Category.id_comp _).symm }
    have h' := γ.homologyMap_eq
    rw [homologyMap_id] at h'
    ext
    exact ((Iso.comp_inv_eq _).1 ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans h'.symm)).trans
      (Category.id_comp _)
  rw [(S.homologyData.left.map F).mapHomologyIso_eq G]
  exact e.trans (h (S.homologyData.left.map F).homologyIso
    ((S.homologyData.left.map F).map G).homologyIso).symm

/-- A transformation of exact functors on the homology of a complex. -/
theorem homologyMap_mapNatTrans_comp_hom (S : ShortComplex A) {F G : A ⥤ B} [F.Additive]
    [G.Additive] [F.PreservesHomology] [G.PreservesHomology] (τ : F ⟶ G) :
    homologyMap (S.mapNatTrans τ) ≫ (S.mapHomologyIso G).hom =
      (S.mapHomologyIso F).hom ≫ τ.app S.homology := by
  rw [homologyMap_mapNatTrans, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

section

open HomologicalComplex

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]

/-- The homology isomorphism of an exact functor, after a map of complexes and before a map. -/
theorem homologyMap_comp_map_comp_mapHomologyIso (G : A ⥤ B) [G.Additive] [G.PreservesHomology]
    {K K' : CochainComplex A ℤ} (f : K ⟶ K') (n : ℤ) {M : B} (a : M ⟶ ((G.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).homology n) {N : A} (s : K'.homology n ⟶ N) :
    (a ≫ homologyMap ((G.mapHomologicalComplex _).map f) n) ≫
        ((K'.sc n).mapHomologyIso G).hom ≫ G.map s =
      (a ≫ ((K.sc n).mapHomologyIso G).hom) ≫ G.map (homologyMap f n ≫ s) := by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_
    ((Category.assoc _ _ _).trans
      (congrArg (fun t => a ≫ ((K.sc n).mapHomologyIso G).hom ≫ t) (G.map_comp _ _))).symm)
  refine congrArg (a ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map s)
    (ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor A (ComplexShape.up ℤ) n).map f) G)).trans (Category.assoc _ _ _))

end

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [Field k] {U P : TopCat.{0}}

variable (k) in
/-- The evaluation of presheaves on an open set. -/
abbrev valueAt (V : Opens U) : U.Presheaf (ModuleCat.{0} k) ⥤ ModuleCat.{0} k :=
  (evaluation (Opens U)ᵒᵖ (ModuleCat.{0} k)).obj (op V)

/-- Evaluation of presheaves is additive. -/
instance valueAt_additive (V : Opens U) : (valueAt k V).Additive where
  map_add := by intros; rfl

/-- Evaluation of presheaves is left exact. -/
instance valueAt_preservesFiniteLimits (V : Opens U) : PreservesFiniteLimits (valueAt k V) :=
  inferInstanceAs (PreservesFiniteLimits
    ((evaluation (Opens U)ᵒᵖ (ModuleCat.{0} k)).obj (op V)))

/-- Evaluation of presheaves is right exact. -/
instance valueAt_preservesFiniteColimits (V : Opens U) : PreservesFiniteColimits (valueAt k V) :=
  inferInstanceAs (PreservesFiniteColimits
    ((evaluation (Opens U)ᵒᵖ (ModuleCat.{0} k)).obj (op V)))

variable (k) in
/-- Restriction to a smaller open set, as a transformation of evaluations. -/
abbrev valueRes {V W : Opens U} (h : W ≤ V) : valueAt k V ⟶ valueAt k W :=
  (evaluation (Opens U)ᵒᵖ (ModuleCat.{0} k)).map (homOfLE h).op

/-- Restriction of the classes of a complex of presheaves to a smaller open set. -/
abbrev classRes (Q : CochainComplex (U.Presheaf (ModuleCat.{0} k)) ℤ) (n : ℤ) {V W : Opens U}
    (h : W ≤ V) :
    (((valueAt k V).mapHomologicalComplex _).obj Q).homology n ⟶
      (((valueAt k W).mapHomologicalComplex _).obj Q).homology n :=
  HomologicalComplex.homologyMap
    ((NatTrans.mapHomologicalComplex (valueRes k h) _).app Q) n

variable (i : P ⟶ U) {x : P}

/-- The germs at `x` of values on a neighbourhood of `i x`, natural in the presheaf. -/
def sheafifiedGerm (V : Opens U) (hx : i x ∈ V) :
    valueAt k V ⟶ restrictedSheafify k i ⋙ moduleStalk k x where
  app F := sheafifiedSection k i F V ≫
    ((restrictedSheafify k i).obj F).presheaf.germ ((Opens.map i).obj V) x hx
  naturality F F' η := by
    ext a
    refine Eq.trans ?_ (TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map i).obj V) x hx
      ((restrictedSheafify k i).map η).hom (sheafifiedSection k i F V a)).symm
    exact congrArg _ (map_sheafifiedSection η V a).symm

/-- Germs of values do not change on restriction. -/
theorem valueRes_comp_sheafifiedGerm {V W : Opens U} (h : W ≤ V) (hx : i x ∈ W) :
    valueRes k h ≫ sheafifiedGerm i W hx = sheafifiedGerm i V (h hx) := by
  ext F a
  change ((restrictedSheafify k i).obj F).presheaf.germ ((Opens.map i).obj W) x hx
    (sheafifiedSection k i F W (F.map (homOfLE h).op a)) = _
  rw [sheafifiedSection_res]
  exact TopCat.Presheaf.germ_res_apply _ ((Opens.map i).map (homOfLE h)) x hx _

variable (Q : CochainComplex (U.Presheaf (ModuleCat.{0} k)) ℤ) (n : ℤ)

/-- The element of the stalk at `x` of the `n`-th cohomology sheaf of `i⁻¹ Q⁺` given by a class
of `Q(V)`, for a neighbourhood `V` of `i x`. -/
def classGerm (V : Opens U) (hx : i x ∈ V) :
    (((valueAt k V).mapHomologicalComplex _).obj Q).homology n ⟶
      (moduleStalk k x).obj
        ((((restrictedSheafify k i).mapHomologicalComplex _).obj Q).homology n) :=
  HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex (sheafifiedGerm i V hx) _).app Q) n ≫
    (((Q.sc n).map (restrictedSheafify k i)).mapHomologyIso (moduleStalk k x)).hom

/-- The class germ is the germ of the value of the cohomology presheaf. -/
theorem classGerm_eq (V : Opens U) (hx : i x ∈ V) :
    classGerm i Q n V hx = ((Q.sc n).mapHomologyIso (valueAt k V)).hom ≫
      (sheafifiedGerm i V hx).app (Q.homology n) ≫
        (moduleStalk k x).map ((Q.sc n).mapHomologyIso (restrictedSheafify k i)).inv := by
  let e := (moduleStalk k x).mapIso ((Q.sc n).mapHomologyIso (restrictedSheafify k i))
  have h₁ : (((Q.sc n).map (restrictedSheafify k i)).mapHomologyIso (moduleStalk k x)).hom =
      ((Q.sc n).mapHomologyIso (restrictedSheafify k i ⋙ moduleStalk k x)).hom ≫ e.inv :=
    e.eq_comp_inv.2 (congrArg Iso.hom
      (mapHomologyIso_comp_functor (Q.sc n) (restrictedSheafify k i)
        (moduleStalk k x))).symm
  refine (congrArg (ShortComplex.homologyMap ((Q.sc n).mapNatTrans (sheafifiedGerm i V hx)) ≫ ·)
    h₁).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ e.inv)
    (homologyMap_mapNatTrans_comp_hom (Q.sc n) (sheafifiedGerm i V hx))).trans
      (Category.assoc _ _ _)

/-- Restriction of classes is restriction of the values of the cohomology presheaf. -/
theorem classRes_comp_hom {V W : Opens U} (h : W ≤ V) :
    classRes Q n h ≫ ((Q.sc n).mapHomologyIso (valueAt k W)).hom =
      ((Q.sc n).mapHomologyIso (valueAt k V)).hom ≫ (valueRes k h).app (Q.homology n) :=
  homologyMap_mapNatTrans_comp_hom (Q.sc n) (valueRes k h)

/-- Restrictions of classes compose. -/
theorem classRes_classRes {O V W : Opens U} (h : V ≤ O) (h' : W ≤ V)
    (c : (((valueAt k O).mapHomologicalComplex _).obj Q).homology n) :
    classRes Q n h' (classRes Q n h c) = classRes Q n (h'.trans h) c := by
  refine ConcreteCategory.congr_hom (f := classRes Q n h ≫ classRes Q n h') ?_ c
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  refine congrArg (HomologicalComplex.homologyMap · n) (HomologicalComplex.hom_ext _ _ fun j => ?_)
  exact ((Q.X j).map_comp (homOfLE h).op (homOfLE h').op).symm

/-- Class germs do not change on restriction. -/
theorem classGerm_classRes {V W : Opens U} (h : W ≤ V) (hx : i x ∈ W)
    (c : (((valueAt k V).mapHomologicalComplex _).obj Q).homology n) :
    classGerm i Q n W hx (classRes Q n h c) = classGerm i Q n V (h hx) c := by
  have e : classRes Q n h ≫ classGerm i Q n W hx = classGerm i Q n V (h hx) := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
    refine congrArg (HomologicalComplex.homologyMap · n)
      (HomologicalComplex.hom_ext _ _ fun j => ?_)
    exact congrArg (fun τ => NatTrans.app τ (Q.X j)) (valueRes_comp_sheafifiedGerm i h hx)
  exact ConcreteCategory.congr_hom e c

/-- Every element of the stalk of a cohomology sheaf is the germ of a class. -/
theorem exists_classGerm_eq
    (s : (moduleStalk k x).obj
      ((((restrictedSheafify k i).mapHomologicalComplex _).obj Q).homology n)) :
    ∃ (V : Opens U) (hx : i x ∈ V) (c : (((valueAt k V).mapHomologicalComplex _).obj Q).homology n),
      classGerm i Q n V hx c = s := by
  let e := (moduleStalk k x).mapIso ((Q.sc n).mapHomologyIso (restrictedSheafify k i))
  obtain ⟨V, hx, a, ha⟩ := exists_germ_sheafifiedSection_eq (i := i) (Q.homology n) x (e.hom s)
  refine ⟨V, hx, ((Q.sc n).mapHomologyIso (valueAt k V)).inv a,
    (ConcreteCategory.congr_hom (classGerm_eq i Q n V hx) _).trans ?_⟩
  refine Eq.trans ?_ (e.hom_inv_id_apply s)
  exact congrArg e.inv (Eq.trans (congrArg ((sheafifiedGerm i V hx).app (Q.homology n))
    (((Q.sc n).mapHomologyIso (valueAt k V)).inv_hom_id_apply a)) ha)

/-- A class germ is zero exactly when the class dies on a smaller neighbourhood. -/
theorem classGerm_eq_zero_iff (V : Opens U) (hx : i x ∈ V)
    (c : (((valueAt k V).mapHomologicalComplex _).obj Q).homology n) :
    classGerm i Q n V hx c = 0 ↔
      ∃ (W : Opens U) (h : W ≤ V), i x ∈ W ∧ classRes Q n h c = 0 := by
  let e := (moduleStalk k x).mapIso ((Q.sc n).mapHomologyIso (restrictedSheafify k i))
  have he := (ConcreteCategory.isIso_iff_bijective e.inv).1 inferInstance
  refine Iff.trans ?_ (Iff.trans (germ_sheafifiedSection_eq_zero_iff (i := i) (Q.homology n) V hx
    (((Q.sc n).mapHomologyIso (valueAt k V)).hom c)) ?_)
  · exact (Eq.congr_left (ConcreteCategory.congr_hom (classGerm_eq i Q n V hx) c)).trans
      (map_eq_zero_iff _ he.1)
  refine exists_congr fun W => exists_congr fun h => and_congr_right fun _ => ?_
  refine (Eq.congr_left (ConcreteCategory.congr_hom (classRes_comp_hom Q n h) c)).symm.trans ?_
  exact map_eq_zero_iff _ ((ConcreteCategory.isIso_iff_bijective
    ((Q.sc n).mapHomologyIso (valueAt k W)).hom).1 inferInstance).1

/-- The cohomology sheaf is zero when all classes die near every point. -/
theorem isZero_homology_restrictedSheafify
    (h : ∀ (x : P) (V : Opens U), i x ∈ V →
      ∀ c : (((valueAt k V).mapHomologicalComplex _).obj Q).homology n,
        ∃ (W : Opens U) (hW : W ≤ V), i x ∈ W ∧ classRes Q n hW c = 0) :
    IsZero ((((restrictedSheafify k i).mapHomologicalComplex _).obj Q).homology n) := by
  refine IsZero.of_iso (isZero_restrictedSheafify _ fun x V hx a => ?_)
    ((Q.sc n).mapHomologyIso (restrictedSheafify k i))
  obtain ⟨W, hW, hxW, hc⟩ := h x V hx (((Q.sc n).mapHomologyIso (valueAt k V)).inv a)
  refine ⟨W, hW, hxW, ?_⟩
  have e₁ := ConcreteCategory.congr_hom (classRes_comp_hom Q n hW)
    (((Q.sc n).mapHomologyIso (valueAt k V)).inv a)
  have e₂ := congrArg ((valueRes k hW).app (Q.homology n))
    (((Q.sc n).mapHomologyIso (valueAt k V)).inv_hom_id_apply a)
  exact ((congrArg ((Q.sc n).mapHomologyIso (valueAt k W)).hom hc).symm.trans
    (e₁.trans e₂)).symm.trans (map_zero _)

/-- A class whose restrictions freely generate the classes on a cofinal family of neighbourhoods
of `i x` has a germ which freely generates the stalk at `x`. -/
theorem classGerm_smul_bijective {O : Opens U} (hx : i x ∈ O)
    (c : (((valueAt k O).mapHomologicalComplex _).obj Q).homology n)
    (h : ∀ V : Opens U, i x ∈ V → ∃ (W : Opens U) (hWO : W ≤ O), W ≤ V ∧ i x ∈ W ∧
      Function.Bijective fun r : k => r • classRes Q n hWO c) :
    Function.Bijective fun r : k => r • classGerm i Q n O hx c := by
  refine ⟨fun r r' hr => ?_, fun s => ?_⟩
  · have hz : classGerm i Q n O hx ((r - r') • c) = 0 := by
      rw [map_smul, sub_smul, sub_eq_zero]
      exact hr
    obtain ⟨V, hVO, hxV, hV⟩ := (classGerm_eq_zero_iff i Q n O hx _).1 hz
    obtain ⟨W, hWO, hWV, -, hbij⟩ := h V hxV
    refine sub_eq_zero.1 (hbij.1 ?_)
    show (r - r') • classRes Q n hWO c = (0 : k) • classRes Q n hWO c
    rw [zero_smul, ← map_smul, ← classRes_classRes Q n hVO hWV, hV, map_zero]
  · obtain ⟨V, hxV, a, rfl⟩ := exists_classGerm_eq i Q n s
    obtain ⟨W, hWO, hWV, hxW, hbij⟩ := h V hxV
    obtain ⟨r, hr⟩ := hbij.2 (classRes Q n hWV a)
    refine ⟨r, ?_⟩
    have e := congrArg (classGerm i Q n W hxW) hr
    rw [map_smul, classGerm_classRes, classGerm_classRes] at e
    exact e

end FarTopology.SkeinFloer

end
