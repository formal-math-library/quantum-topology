import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.MorphismFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Objects

/-!
# Morphisms of a classification in the first direction

The space of morphisms between two objects of the classification in the first direction is the
simplicial set of families of edges between them. So in an injectively fibrant space of Segal
lines it receives a natural weak equivalence from the space of morphisms, which keeps vertices.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

/-- The maps out of the interval with given values at the two ends. -/
noncomputable def endsMaps {S : SSet.{u}} (a b : S _⦋0⦌) :
    ((ihom (Δ[1] : SSet.{u})).obj S).Subcomplex :=
  (SSet.Subcomplex.ofSimplex a).preimage (evalVertex (SSet.stdSimplex.obj₀Equiv.symm 0) S) ⊓
    (SSet.Subcomplex.ofSimplex b).preimage (evalVertex (SSet.stdSimplex.obj₀Equiv.symm 1) S)

/-- A simplex of maps as a map out of a prism. -/
noncomputable abbrev prismOfSimplex {A S : SSet.{u}} {p : SimplexCategoryᵒᵖ}
    (σ : ((ihom A).obj S).obj p) : A ⊗ SSet.stdSimplex.{u}.obj p.unop ⟶ S :=
  uncurry ((SSet.yonedaEquiv (n := p.unop)).symm σ)

/-- The value of a simplex of maps at a vertex is the simplex of its restriction. -/
theorem evalVertex_app_eq {A S : SSet.{u}} (pt : A _⦋0⦌) {p : SimplexCategoryᵒᵖ}
    (σ : ((ihom A).obj S).obj p) :
    (evalVertex pt S).app p σ =
      SSet.yonedaEquiv (n := p.unop) (lift (SSet.const pt) (𝟙 _) ≫ prismOfSimplex σ) := by
  rw [prismOfSimplex, uncurry_eq, CartesianMonoidalCategory.lift_whiskerLeft_assoc,
      Category.id_comp]
  have h : lift (SSet.const pt) ((SSet.yonedaEquiv (n := p.unop)).symm σ) ≫ (ihom.ev A).app S =
      (SSet.yonedaEquiv (n := p.unop)).symm σ ≫ evalVertex pt S := by
    rw [evalVertex, CartesianMonoidalCategory.comp_lift_assoc, Category.comp_id, SSet.comp_const]
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- A simplex of maps out of the interval has given ends when its prism is constant on them. -/
theorem mem_endsMaps_iff {S : SSet.{u}} (a b : S _⦋0⦌) {p : SimplexCategoryᵒᵖ}
    (σ : ((ihom (Δ[1] : SSet.{u})).obj S).obj p) :
    σ ∈ (endsMaps a b).obj p ↔
      ∀ t : Fin 2, SSet.atTime t (SSet.stdSimplex.{u}.obj p.unop) ≫ prismOfSimplex σ =
        SSet.const (![a, b] t) := by
  have key : ∀ (t : Fin 2) (c : S _⦋0⦌),
      (evalVertex (SSet.stdSimplex.obj₀Equiv.symm t) S).app p σ ∈
          (SSet.Subcomplex.ofSimplex c).obj p ↔
        SSet.atTime t (SSet.stdSimplex.{u}.obj p.unop) ≫ prismOfSimplex σ = SSet.const c := by
    intro t c
    rw [evalVertex_app_eq, SSet.Subcomplex.mem_ofSimplex_obj_iff,
      ← (SSet.yonedaEquiv (X := S) (n := p.unop)).apply_eq_iff_eq (y := SSet.const c)]
    constructor
    · rintro ⟨f, hf⟩
      rw [← hf]
      exact congrArg (fun g : p.unop ⟶ ⦋0⦌ ↦ S.map g.op c) (Subsingleton.elim _ _)
    · exact fun h ↦ ⟨SimplexCategory.const _ _ 0, h.symm⟩
  rw [Fin.forall_fin_two]
  exact and_congr (key 0 a) (key 1 b)

/-- A map of targets carries prisms to composites. -/
theorem prismOfSimplex_map {A S S' : SSet.{u}} (F : S ⟶ S') {p : SimplexCategoryᵒᵖ}
    (σ : ((ihom A).obj S).obj p) :
    prismOfSimplex (((ihom A).map F).app p σ) = prismOfSimplex σ ≫ F := by
  rw [prismOfSimplex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]

/-- Restriction of simplices of maps restricts prisms. -/
theorem prismOfSimplex_restrict {A S : SSet.{u}} {p p' : SimplexCategoryᵒᵖ} (g : p ⟶ p')
    (σ : ((ihom A).obj S).obj p) :
    prismOfSimplex (((ihom A).obj S).map g σ) =
      A ◁ SSet.stdSimplex.map g.unop ≫ prismOfSimplex σ := by
  exact (congrArg uncurry (SSet.yonedaEquiv_symm_naturality_left g.unop σ).symm).trans
    (uncurry_natural_left _ _)

theorem prismOfSimplex_injective {A S : SSet.{u}} {p : SimplexCategoryᵒᵖ} :
    Function.Injective (prismOfSimplex (A := A) (S := S) (p := p)) :=
  uncurry_injective.comp (Equiv.injective _)

theorem prismOfSimplex_surjective {A S : SSet.{u}} {p : SimplexCategoryᵒᵖ}
    (u : A ⊗ SSet.stdSimplex.{u}.obj p.unop ⟶ S) : ∃ σ, prismOfSimplex (p := p) σ = u :=
  ⟨(SSet.yonedaEquiv (n := p.unop)) (curry u), by
    rw [prismOfSimplex, Equiv.symm_apply_apply, uncurry_curry]⟩

namespace MultiSimplicialSpace

open MultiSimplex

variable {n : ℕ} (X : MultiSimplicialSpace.{u} (n + 1))
  [∀ k, SSet.Quasicategory ((directionVertices 0 X).obj k)]

/-- The vertices of the slice line as those of the first direction. -/
noncomputable def sliceVerticesIso (a : SimplexCategory) (k : (MultiSimplex n)ᵒᵖ) :
    SimplicialSpace.levelVertices (X.slice.flip.obj k) ≅
      (directionVertices 0 X).obj (op ((cons n).obj (a, k.unop))) :=
  Functor.isoWhiskerRight ((directionFirstIso X).app (op ((cons n).obj (a, k.unop)))) _

omit [∀ k, SSet.Quasicategory ((directionVertices 0 X).obj k)] in
/-- The identification is natural. -/
theorem sliceVerticesIso_naturality {a a' : SimplexCategory} (θ : a' ⟶ a)
    {k k' : (MultiSimplex n)ᵒᵖ} (g : k ⟶ k') :
    SimplicialSpace.levelVerticesMap (X.slice.flip.map g) ≫ (sliceVerticesIso X a' k').hom =
      (sliceVerticesIso X a k).hom ≫
        (directionVertices 0 X).map
          ((cons n).map (X := (a', k'.unop)) (Y := (a, k.unop)) (Prod.mkHom θ g.unop)).op := by
  have := congrArg SimplicialSpace.levelVerticesMap ((directionFirstIso X).hom.naturality
    ((cons n).map (X := (a', k'.unop)) (Y := (a, k.unop)) (Prod.mkHom θ g.unop)).op)
  exact this

variable {X}

omit [∀ k, SSet.Quasicategory ((directionVertices 0 X).obj k)] in
theorem sliceVerticesIso_objectSimplex (x : X.Object) (a : SimplexCategory)
    (k : (MultiSimplex n)ᵒᵖ) :
    (sliceVerticesIso X a k).hom.app _ (objectSimplex x k.unop) =
      objectVertex 0 x (op ((cons n).obj (a, k.unop))) :=
  map_degenerate_self x _

/-- An edge in the first direction over a multi-index in the others. -/
abbrev edgeIndex (k : (MultiSimplex n)ᵒᵖ) : (MultiSimplex (n + 1))ᵒᵖ :=
  op ((cons n).obj (⦋1⦌, k.unop))

/-- Morphisms of the classification are maps out of the interval with given ends. -/
theorem homSubcomplex_classify_iff (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ)
    {l : SimplexCategoryᵒᵖ}
    (σ : (pinnedMaps (directionObjects 0 X (edgeIndex k)) (Δ[1] : SSet.{u}) : SSet.{u}).obj l) :
    σ ∈ (homSubcomplex (classifyObject 0 x) (classifyObject 0 y) k.unop).obj l ↔
      σ.1 ∈ (endsMaps (objectVertex 0 x (edgeIndex k)) (objectVertex 0 y (edgeIndex k))).obj l := by
  have key : ∀ (i : Fin 2) (t : Fin 2) (_ : t = 1 - i) (z : X.Object),
      (((classify 0 X).slice.map (SimplexCategory.δ i).op).app k).app l σ ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex (classifyObject 0 z) k.unop)).obj l ↔
        (evalVertex (SSet.stdSimplex.obj₀Equiv.symm t) _).app l σ.1 ∈
          (SSet.Subcomplex.ofSimplex (objectVertex 0 z (edgeIndex k))).obj l := by
    intro i t ht z
    let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    let G := (directionVertices 0 X).map
      ((cons n).map (X := (⦋0⦌, k.unop)) (Y := (⦋1⦌, k.unop))
        (Prod.mkHom (SimplexCategory.δ i) (𝟙 k.unop))).op
    have : IsIso G := by
      have e := sliceVerticesIso_naturality X (SimplexCategory.δ i) (𝟙 k)
      rw [CategoryTheory.Functor.map_id] at e
      have e' : (sliceVerticesIso X ⦋1⦌ k).inv ≫ (sliceVerticesIso X ⦋0⦌ k).hom = G := by
        rw [Iso.inv_comp_eq]
        exact (Category.id_comp _).symm.trans e
      rw [← e']
      infer_instance
    have hinj : ∀ {S : SSet.{u}}, Function.Injective ((evalVertex pt S).app l) :=
        fun {S} s s' h ↦ by
      have hs : ∀ r, (constantFamilyMaps (Δ[0] : SSet.{u}) S).app l ((evalVertex pt S).app l r) =
          r := by
        intro r
        obtain ⟨r', rfl⟩ := ((isIso_iff_bijective _).1
          (inferInstance : IsIso ((constantFamilyMaps (Δ[0] : SSet.{u}) S).app l))).2 r
        exact congrArg _ (ConcreteCategory.congr_hom
          (NatTrans.congr_app (constantFamilyMaps_evalVertex pt S) l) r')
      rw [← hs s, ← hs s', h]
    have hG : Function.Injective (G.app l) := ((isIso_iff_bijective _).1 inferInstance).1
    have hpt : (SSet.stdSimplex.{u}.map (SimplexCategory.δ i)).app _ pt =
        SSet.stdSimplex.obj₀Equiv.symm t := by
      subst ht
      fin_cases i <;> decide
    have hv : (evalVertex pt _).app l (((ihom _).map G).app l
        (((MonoidalClosed.pre (SSet.stdSimplex.map (SimplexCategory.δ i))).app _).app l σ.1)) =
        G.app l ((evalVertex (SSet.stdSimplex.obj₀Equiv.symm t) _).app l σ.1) := by
      rw [← hpt, ← pre_evalVertex]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (ihom_map_evalVertex G pt) l) _
    have hz : ∀ f : l.unop ⟶ ⦋0⦌,
        (evalVertex pt _).app l (((classify 0 X).slice.obj (op ⦋0⦌)).obj k |>.map f.op
          (objectSimplex (classifyObject 0 z) k.unop)).1 =
        G.app l (((directionVertices 0 X).obj (edgeIndex k)).map f.op
          (objectVertex 0 z (edgeIndex k))) := fun f ↦ by
      refine Eq.trans ?_ (NatTrans.naturality_apply G f.op (objectVertex 0 z (edgeIndex k))).symm
      refine Eq.trans ?_ (congrArg _ (directionVertices_map_objectVertex 0 z _)).symm
      refine (NatTrans.naturality_apply (evalVertex pt _) f.op _).trans (congrArg _ ?_)
      exact (congrArg ((evalVertex pt _).app _) (degenerate_classifyObject_val 0 z _)).trans
        ((evalVertex_ihomVertex _ _).trans (congrArg (fun h : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦
          ((directionVertices 0 X).obj _).map h.op (objectVertex 0 z _))
            (Subsingleton.elim _ (𝟙 _)) |>.trans (Functor.map_id_apply _ _ _)))
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff, SSet.Subcomplex.mem_ofSimplex_obj_iff]
    refine exists_congr fun f ↦ ⟨fun h ↦ hG ?_, fun h ↦ Subtype.ext (hinj ?_)⟩
    · rw [← hz f, ← hv, h]
      rfl
    · rw [hz f, h, ← hv]
      rfl
  exact and_congr (key 1 0 (by decide) x) (key 0 1 (by decide) y)

/-- Maps out of the interval with given ends are pinned. -/
theorem mem_pinnedMaps_of_endsMaps (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ)
    {l : SimplexCategoryᵒᵖ} (σ : ((ihom (Δ[1] : SSet.{u})).obj _).obj l)
    (h : σ ∈ (endsMaps (objectVertex 0 x (edgeIndex k)) (objectVertex 0 y (edgeIndex k))).obj l) :
    σ ∈ (pinnedMaps (directionObjects 0 X (edgeIndex k)) (Δ[1] : SSet.{u})).obj l := by
  refine (mem_pinnedMaps_iff _ _ _).2 fun p ↦ ?_
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective p
  fin_cases t
  · exact SSet.Subcomplex.ofSimplex_le_iff _ _ |>.2 (objectVertex_mem 0 x _) _ h.1
  · exact SSet.Subcomplex.ofSimplex_le_iff _ _ |>.2 (objectVertex_mem 0 y _) _ h.2

omit [∀ k, SSet.Quasicategory ((directionVertices 0 X).obj k)] in
private theorem sliceVerticesIso_inv_objectSimplex (x : X.Object) (k : (MultiSimplex n)ᵒᵖ) :
    (sliceVerticesIso X ⦋1⦌ k).inv.app _ (objectVertex 0 x (edgeIndex k)) =
      objectSimplex x k.unop := by
  rw [← sliceVerticesIso_objectSimplex x ⦋1⦌ k]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (sliceVerticesIso X ⦋1⦌ k).hom_inv_id _) _

private theorem mapPoint_mem_endsFixed {Y : SimplicialSpace.{u}}
    {a b : (Y _⦋0⦌) _⦋0⦌} {A : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⊗ A ⟶ Y.levelVertices) :
    SimplicialSpace.mapPoint u ∈ (SimplicialSpace.endsFixed a b A).obj (op ⦋0⦌) ↔
      ∀ t : Fin 2, SSet.atTime t A ≫ u =
        SSet.const (X := A) (Y := Y.levelVertices) (![a, b] t) := by
  rw [SimplicialSpace.mem_endsFixed_iff]
  refine forall_congr' fun t ↦ ?_
  rw [SimplicialSpace.precomp_mapPoint, SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, hf⟩
    rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply] at hf
    exact SimplicialSpace.mapPoint_bijective.1 hf.symm
  · exact fun h ↦ ⟨𝟙 _, by rw [op_id, Functor.map_id_apply, h]⟩

/-- The prism of a morphism of the classification, in the line of the slice. -/
private noncomputable def homPrism {x y : X.Object} {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : ((Hom (classifyObject 0 x) (classifyObject 0 y)).obj k).obj l) :
    (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.{u}.obj l.unop ⟶
      SimplicialSpace.levelVertices (X.slice.flip.obj k) :=
  prismOfSimplex σ.1.1 ≫ (sliceVerticesIso X ⦋1⦌ k).inv

private theorem homPrism_mem {x y : X.Object} {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : ((Hom (classifyObject 0 x) (classifyObject 0 y)).obj k).obj l) :
    SimplicialSpace.mapPoint (homPrism σ) ∈ (SimplicialSpace.endsFixed (objectSimplex x k.unop)
      (objectSimplex y k.unop) (SSet.stdSimplex.{u}.obj l.unop)).obj (op ⦋0⦌) := by
  refine (mapPoint_mem_endsFixed _).2 fun t ↦ ?_
  have h := (mem_endsMaps_iff _ _ _).1 ((homSubcomplex_classify_iff x y k σ.1).1 σ.2) t
  rw [homPrism, ← Category.assoc, h, SSet.const_comp]
  fin_cases t <;> exact congrArg SSet.const (sliceVerticesIso_inv_objectSimplex _ k)

/-- Morphisms of the classification as families of edges. -/
noncomputable def classifyHomToFamilies (x y : X.Object) :
    Hom (classifyObject 0 x) (classifyObject 0 y) ⟶ edgeFamilies x y ⋙
      (Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) where
  app k :=
    { app := fun l ↦ ↾fun σ ↦ ⟨SimplicialSpace.mapPoint (homPrism σ), homPrism_mem σ⟩
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
        change SimplicialSpace.mapPoint
            (prismOfSimplex (((ihom (Δ[1] : SSet.{u})).obj _).map g σ.1.1)
            ≫ (sliceVerticesIso X ⦋1⦌ k).inv) = _
        refine (congrArg (fun u ↦ SimplicialSpace.mapPoint (u ≫ (sliceVerticesIso X ⦋1⦌ k).inv))
          (prismOfSimplex_restrict g σ.1.1)).trans ?_
        rfl) }
  naturality k k' g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
    let G := (directionVertices 0 X).map
      ((cons n).map (X := (⦋1⦌, k'.unop)) (Y := (⦋1⦌, k.unop)) (Prod.mkHom (𝟙 _) g.unop)).op
    change SimplicialSpace.mapPoint (prismOfSimplex (((ihom (Δ[1] : SSet.{u})).map G).app l
        (((MonoidalClosed.pre (SSet.stdSimplex.map (𝟙 (⦋1⦌ : SimplexCategory)))).app
            _).app l σ.1.1))
          ≫ (sliceVerticesIso X ⦋1⦌ k').inv) =
      (SimplicialSpace.discretePostcomp (X.slice.flip.map g) _).app _
        (SimplicialSpace.mapPoint (prismOfSimplex σ.1.1 ≫ (sliceVerticesIso X ⦋1⦌ k).inv))
    rw [SimplicialSpace.postcomp_mapPoint, prismOfSimplex_map, Category.assoc, Category.assoc]
    have e : (sliceVerticesIso X ⦋1⦌ k).inv ≫ SimplicialSpace.levelVerticesMap
        (X.slice.flip.map g) =
        G ≫ (sliceVerticesIso X ⦋1⦌ k').inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact sliceVerticesIso_naturality X (𝟙 _) g
    rw [e]
    erw [SSet.stdSimplex.map_id, MonoidalClosed.pre_id]
    rfl)

/-- Morphisms of the classification are exactly the families of edges. -/
theorem isIso_classifyHomToFamilies_app (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ) :
    IsIso ((classifyHomToFamilies x y).app k) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun l ↦ (isIso_iff_bijective _).2 ⟨fun σ τ h ↦ ?_, fun φ ↦ ?_⟩
  · refine Subtype.ext (Subtype.ext (prismOfSimplex_injective ?_))
    have := SimplicialSpace.mapPoint_bijective.1 (congrArg Subtype.val h)
    exact (cancel_mono _).1 this
  · obtain ⟨u, hu⟩ := SimplicialSpace.mapPoint_bijective.2 φ.1
    obtain ⟨s, hs⟩ := prismOfSimplex_surjective (p := l) (u ≫ (sliceVerticesIso X ⦋1⦌ k).hom)
    have hmem : s ∈ (endsMaps (objectVertex 0 x (edgeIndex k))
        (objectVertex 0 y (edgeIndex k))).obj l := by
      refine (mem_endsMaps_iff _ _ _).2 fun t ↦ ?_
      have hu' := (mapPoint_mem_endsFixed (Y := X.slice.flip.obj k) (a := objectSimplex x k.unop)
        (b := objectSimplex y k.unop) u).1 (hu ▸ φ.2) t
      rw [hs, ← Category.assoc, hu', SSet.const_comp]
      fin_cases t <;> exact congrArg SSet.const (sliceVerticesIso_objectSimplex _ _ k)
    refine ⟨⟨⟨s, mem_pinnedMaps_of_endsMaps x y k s hmem⟩,
      (homSubcomplex_classify_iff x y k _).2 hmem⟩, Subtype.ext (Eq.trans ?_ hu)⟩
    refine congrArg SimplicialSpace.mapPoint ?_
    change prismOfSimplex s ≫ _ = u
    rw [hs, Category.assoc, Iso.hom_inv_id, Category.comp_id]

instance isIso_classifyHomToFamilies (x y : X.Object) : IsIso (classifyHomToFamilies x y) := by
  have := isIso_classifyHomToFamilies_app x y
  exact NatIso.isIso_of_isIso_app _

variable (x y : X.Object) (hX : IsInjectivelyFibrant X)

/-- Morphisms mapped to morphisms of the classification. -/
noncomputable def homToClassify : Hom x y ⟶ Hom (classifyObject 0 x) (classifyObject 0 y) :=
  homToFamilies x y hX ≫ inv (classifyHomToFamilies x y)

/-- Morphisms are weakly equivalent to morphisms of the classification. -/
theorem isLevelwiseWeakEquivalence_homToClassify
    (hS : ∀ k, SimplicialSpace.IsSegalSpace (X.slice.flip.obj k)) :
    IsLevelwiseWeakEquivalence (homToClassify x y hX) := fun k ↦
  (isLevelwiseWeakEquivalence_homToFamilies x y hX hS k).comp
    (IsWeakEquivalence.of_isIso ((inv (classifyHomToFamilies x y)).app k))

/-- A morphism goes to the maps out of the interval at it. -/
theorem homToClassify_app_zero (k : (MultiSimplex n)ᵒᵖ) (e : ((Hom x y).obj k) _⦋0⦌) :
    (((homToClassify x y hX).app k).app (op ⦋0⦌) e).1.1 =
      ihomVertex (SSet.yonedaEquiv.symm ((sliceVerticesIso X ⦋1⦌ k).hom.app (op ⦋1⦌) e.1)) := by
  set τ := ((homToClassify x y hX).app k).app (op ⦋0⦌) e
  refine prismOfSimplex_injective ((cancel_mono (sliceVerticesIso X ⦋1⦌ k).inv).1 ?_)
  refine SimplicialSpace.mapPoint_bijective.1 ?_
  have h₁ : ((classifyHomToFamilies x y).app k).app (op ⦋0⦌) τ =
      ((homToFamilies x y hX).app k).app (op ⦋0⦌) e := by
    change (((homToFamilies x y hX ≫ inv (classifyHomToFamilies x y)) ≫
      classifyHomToFamilies x y).app k).app _ e = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine (congrArg Subtype.val (h₁.trans (homToFamilies_app_zero x y hX k e))).trans ?_
  let u : (Δ[1] : SSet.{u}) ⟶ SimplicialSpace.levelVertices (X.slice.flip.obj k) :=
    SSet.yonedaEquiv.symm e.1
  have h₂ : prismOfSimplex (p := op ⦋0⦌) (ihomVertex (SSet.yonedaEquiv.symm
      ((sliceVerticesIso X ⦋1⦌ k).hom.app (op ⦋1⦌) e.1))) ≫ (sliceVerticesIso X ⦋1⦌ k).inv =
        fst _ _ ≫ u := by
    rw [prismOfSimplex, ihomVertex, Equiv.symm_apply_apply, uncurry_curry, Category.assoc,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine Eq.trans ?_ (congrArg SimplicialSpace.mapPoint h₂).symm
  refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨⟨f, t⟩, s⟩
  refine (SimplicialSpace.constFamily_app (X := X.slice.flip.obj k) (op ⦋0⦌)
    ((homEdges x y k).app _ e) f t s).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (((X.slice.flip.obj k).map
    (SSet.stdSimplex.objEquiv f).op)) (SimplexCategory.const m.unop ⦋0⦌ 0).op e.1)
  exact congrArg (fun g : m.unop ⟶ ⦋0⦌ ↦ ((X.slice.flip.obj k).map
    (SSet.stdSimplex.objEquiv f).op).app m (((X.slice.flip.obj k).obj (op ⦋1⦌)).map g.op e.1))
      (Subsingleton.elim _ _)

end MultiSimplicialSpace

end Canon
