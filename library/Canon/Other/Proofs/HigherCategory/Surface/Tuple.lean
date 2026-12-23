import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsAndOpens
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section.Basic
import Canon.Other.Proofs.HigherCategory.Surface.Diagram

/-!
# Tuples of disjoint open subsets of a surface

Tuples of disjoint finitary open subsets of a framed or oriented surface and their inclusions map
to tuples of surfaces and embeddings, over finite pointed sets.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

section

variable (M : Type) [TopologicalSpace M]

/-- A tuple is one of pairwise disjoint finitary open subsets. -/
def surfaceTupleProperty : ObjectProperty (OpenTuple M) :=
  fun T ↦ (Pairwise fun i j ↦ Disjoint (T.member i) (T.member j)) ∧
    ∀ i, IsFinitarySurface (T.member i : Set M)

/-- The tuples of disjoint finitary open subsets of a surface, with the maps of tuples of open
subsets, given by inclusions: the tuples on which functors of finitary surfaces are defined. -/
abbrev SurfaceTuple : Type := (surfaceTupleProperty M).FullSubcategory

/-- The finite pointed set under a tuple. -/
def SurfaceTuple.toGamma : SurfaceTuple M ⥤ SegalGamma where
  obj T := T.obj.index
  map f := f.hom.1

end

section

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {U V W : Opens M}

/-- The inclusion of an open subset into a larger one, as a family constant in a parameter. -/
def constantInclusion (X : Type) [TopologicalSpace X] (h : U ≤ V) : C(X × U, V) :=
  ⟨fun p ↦ Opens.inclusion h p.2, (continuous_subtype_val.comp continuous_snd).subtype_mk _⟩

theorem coe_constantInclusion (h : U ≤ V) (p : X × U) : (constantInclusion X h p).1 = p.2.1 :=
  rfl

theorem isOpenEmbedding_constantInclusion (h : U ≤ V) (s : X) :
    Topology.IsOpenEmbedding fun x ↦ constantInclusion X h (s, x) :=
  Opens.isOpenEmbedding_of_le h

theorem constantInclusion_trans (h : U ≤ V) (h' : V ≤ W) (h'' : U ≤ W) :
    constantInclusion X h'' = (constantInclusion X h').comp
      ⟨fun p ↦ (p.1, constantInclusion X h p),
        continuous_fst.prodMk (constantInclusion X h).continuous⟩ :=
  rfl

variable [ChartedSpace (EuclideanQuadrant 2) M] [IsManifold surfaceModel ∞ M]

theorem opensDifferential_constantInclusion_frame (h : U ≤ V)
    (F : Fin 2 → M → EuclideanSpace ℝ (Fin 2)) (p : X × U) (a : Fin 2) :
    opensDifferential (fun x ↦ constantInclusion X h (p.1, x)) p.2 (F a p.2.1) =
      ∑ b, (1 : Matrix (Fin 2) (Fin 2) ℝ) b a • F b (constantInclusion X h p).1 := by
  refine (DFunLike.congr_fun (opensDifferential_inclusion h p.2) _).trans ?_
  simp [Matrix.one_apply, coe_constantInclusion]

theorem preservesOrientation_constantInclusion (h : U ≤ V)
    (o : M → Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (p : X × U) :
    PreservesOrientation
      (opensDifferential (fun x ↦ constantInclusion X h (p.1, x)) p.2).toLinearMap
      (o p.2.1) (o (constantInclusion X h p).1) := by
  show PreservesOrientation (opensDifferential (Opens.inclusion h) p.2).toLinearMap (o p.2.1)
    (o p.2.1)
  rw [opensDifferential_inclusion h p.2]
  exact preservesOrientation_id _

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanQuadrant 2) M]
  [IsManifold surfaceModel ∞ M] {k : SurfaceStructureKind} {Y : SegalGamma}

namespace SurfaceTuple

/-- A tuple of open subsets as a tuple of surfaces, with the structure of the surface. -/
def toLabelled (σ : SurfaceStructure M k) (T : SurfaceTuple M) :
    LabelledSurface k T.obj.index where
  space := M
  tangent := σ
  part := T.obj.member
  disjoint := T.property.1
  finitary := T.property.2

/-- The tuple of surfaces pushed forward along a map of pointed sets. -/
abbrev pushed (σ : SurfaceStructure M k) (T : SurfaceTuple M) (f : T.obj.index ⟶ Y) :
    LabelledSurface k Y :=
  (T.toLabelled σ).push f

theorem part_pushed_le (σ : SurfaceStructure M k) {T T' : SurfaceTuple M} (g : T ⟶ T')
    (f : T'.obj.index ⟶ Y) {f₀ : T.obj.index ⟶ Y} (h : f₀ = g.hom.1 ≫ f) (j : Fin Y.card) :
    (T.pushed σ f₀).part j ≤ (T'.pushed σ f).part j := by
  subst h
  refine iSup_le fun i ↦ ?_
  obtain ⟨a, ha, hj⟩ := Option.bind_eq_some_iff.1 i.2
  exact le_trans (g.hom.2.1 i.1 a ha)
    (le_iSup (fun b : {b // f.toFun b = some j} ↦ T'.obj.member b.1) ⟨a, hj⟩)

theorem support_pushed_le (σ : SurfaceStructure M k) {T T' : SurfaceTuple M} (g : T ⟶ T')
    (f : T'.obj.index ⟶ Y) {f₀ : T.obj.index ⟶ Y} (h : f₀ = g.hom.1 ≫ f) :
    (T.pushed σ f₀).support ≤ (T'.pushed σ f).support :=
  iSup_mono (part_pushed_le σ g f h)

/-- The change of an inclusion: constant framings, orientations preserved. -/
noncomputable def inclusionChange (σ : SurfaceStructure M k) {T T' : SurfaceTuple M}
    (f₀ : T.obj.index ⟶ Y) (f : T'.obj.index ⟶ Y)
    (h : (T.pushed σ f₀).support ≤ (T'.pushed σ f).support) (l : ℕ) :
    EmbeddingChange k (T.pushed σ f₀) (T'.pushed σ f) l
      (constantInclusion (TopologicalSimplex l) h) :=
  match k, σ, h with
  | .framed, σ, h => ⟨ContinuousMap.const _ 1, fun _ ↦ by simp, fun _ ↦ rfl, fun p a ↦
      opensDifferential_constantInclusion_frame (M := (T.pushed σ f₀).space) h
        (fun b x ↦ (T.toLabelled σ).frame b x) p a⟩
  | .oriented, σ, h => ⟨fun p ↦ preservesOrientation_constantInclusion
      (M := (T.pushed σ f₀).space) h (fun x ↦ (T.toLabelled σ).orientation x) p⟩

/-- The inclusion of pushed forward tuples, as a constant family of embeddings. -/
noncomputable def inclusion (σ : SurfaceStructure M k) {T T' : SurfaceTuple M} (g : T ⟶ T')
    (f : T'.obj.index ⟶ Y) {f₀ : T.obj.index ⟶ Y} (h : f₀ = g.hom.1 ≫ f) (l : ℕ) :
    SurfaceEmbeddingFamily (T.pushed σ f₀) (T'.pushed σ f) l where
  toFun := constantInclusion (TopologicalSimplex l) (support_pushed_le σ g f h)
  isOpenEmbedding s := isOpenEmbedding_constantInclusion (X := TopologicalSimplex l)
    (U := (T.pushed σ f₀).support) (V := (T'.pushed σ f).support) (support_pushed_le σ g f h) s
  smooth _ := contMDiff_inclusion (support_pushed_le σ g f h)
  bijective_differential p := by
    show Function.Bijective (opensDifferential (Opens.inclusion (support_pushed_le σ g f h)) p.2)
    exact Eq.mpr (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      Function.Bijective L) (opensDifferential_inclusion (M := (T.pushed σ f₀).space)
        (support_pushed_le σ g f h) p.2)) Function.bijective_id
  part_mem s x j hx :=
    (coe_constantInclusion (X := TopologicalSimplex l) (U := (T.pushed σ f₀).support)
      (V := (T'.pushed σ f).support) (support_pushed_le σ g f h) (s, x)).symm ▸
        part_pushed_le σ g f h j hx
  change := inclusionChange σ f₀ f (support_pushed_le σ g f h) l

theorem coe_inclusion_apply (σ : SurfaceStructure M k) {T T' : SurfaceTuple M} (g : T ⟶ T')
    (f : T'.obj.index ⟶ Y) {f₀ : T.obj.index ⟶ Y} (h : f₀ = g.hom.1 ≫ f) {l : ℕ}
    (p : TopologicalSimplex l × (T.pushed σ f₀).support) :
    ((inclusion σ g f h l).toFun p).1 = p.2.1 :=
  coe_constantInclusion (X := TopologicalSimplex l) (support_pushed_le σ g f h) p

theorem inclusion_self (σ : SurfaceStructure M k) {T : SurfaceTuple M} (g : T ⟶ T)
    (f : T.obj.index ⟶ Y) (h : f = g.hom.1 ≫ f) (l : ℕ) :
    inclusion σ g f h l = SurfaceEmbeddingFamily.id (T.pushed σ f) l := by
  cases k with
  | framed => exact SurfaceEmbeddingFamily.ext_framed rfl fun _ ↦ rfl
  | oriented => exact SurfaceEmbeddingFamily.ext_oriented rfl

theorem inclusion_comp (σ : SurfaceStructure M k) {T T' T'' : SurfaceTuple M} (g : T ⟶ T')
    (g' : T' ⟶ T'') (g'' : T ⟶ T'') {f : T''.obj.index ⟶ Y} {f₁ : T'.obj.index ⟶ Y}
    {f₀ : T.obj.index ⟶ Y} (h : f₀ = g.hom.1 ≫ f₁) (h' : f₁ = g'.hom.1 ≫ f)
    (h'' : f₀ = g''.hom.1 ≫ f) (l : ℕ) :
    inclusion σ g'' f h'' l = (inclusion σ g f₁ h l).comp (inclusion σ g' f h' l) := by
  have e : (inclusion σ g'' f h'' l).toFun =
      ((inclusion σ g f₁ h l).comp (inclusion σ g' f h' l)).toFun :=
    constantInclusion_trans (X := TopologicalSimplex l) (support_pushed_le σ g f₁ h)
      (support_pushed_le σ g' f h') (support_pushed_le σ g'' f h'')
  cases k with
  | framed => exact SurfaceEmbeddingFamily.ext_framed e fun _ ↦ (one_mul 1).symm
  | oriented => exact SurfaceEmbeddingFamily.ext_oriented e

theorem inclusion_comap (σ : SurfaceStructure M k) {T T' : SurfaceTuple M} (g : T ⟶ T')
    (f : T'.obj.index ⟶ Y) {f₀ : T.obj.index ⟶ Y} (h : f₀ = g.hom.1 ≫ f) {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (inclusion σ g f h l).comap u = inclusion σ g f h l' := by
  cases k with
  | framed => exact SurfaceEmbeddingFamily.ext_framed rfl fun _ ↦ rfl
  | oriented => exact SurfaceEmbeddingFamily.ext_oriented rfl

theorem index_map_trans {n : ℕ} (c : ComposableArrows (SurfaceTuple M) n) {i j l : Fin (n + 1)}
    (hij : i ≤ j) (hjl : j ≤ l) :
    (c.map (homOfLE (hij.trans hjl))).hom.1 =
      (c.map (homOfLE hij)).hom.1 ≫ (c.map (homOfLE hjl)).hom.1 :=
  congrArg (fun q : c.obj i ⟶ c.obj l ↦ q.hom.1)
    ((congrArg c.map (Subsingleton.elim (homOfLE (hij.trans hjl))
      (homOfLE hij ≫ homOfLE hjl))).trans (c.map_comp _ _))

variable (σ : SurfaceStructure M k)

/-- The inclusion of an earlier tuple of a chain into a later one, both pushed forward to the
last index set. -/
noncomputable def chainInclusion {n : ℕ} (c : ComposableArrows (SurfaceTuple M) n)
    {i j : Fin (n + 1)} (h : i ≤ j) (l : ℕ) :
    SurfaceEmbeddingFamily ((c.obj i).pushed σ (c.map (homOfLE (Fin.le_last i))).hom.1)
      ((c.obj j).pushed σ (c.map (homOfLE (Fin.le_last j))).hom.1) l :=
  inclusion σ (c.map (homOfLE h)) (c.map (homOfLE (Fin.le_last j))).hom.1
    (index_map_trans c h (Fin.le_last j)) l

theorem chainInclusion_self {n : ℕ} (c : ComposableArrows (SurfaceTuple M) n) {i : Fin (n + 1)}
    (h : i ≤ i) (l : ℕ) : chainInclusion σ c h l = SurfaceEmbeddingFamily.id _ l :=
  inclusion_self σ _ _ _ l

theorem chainInclusion_trans {n : ℕ} (c : ComposableArrows (SurfaceTuple M) n)
    {i j q : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ q) (h'' : i ≤ q) (l : ℕ) :
    chainInclusion σ c h'' l = (chainInclusion σ c h l).comp (chainInclusion σ c h' l) :=
  inclusion_comp σ _ _ _ _ _ _ l

theorem chainInclusion_comap {n : ℕ} (c : ComposableArrows (SurfaceTuple M) n) {i j : Fin (n + 1)}
    (h : i ≤ j) {l l' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (chainInclusion σ c h l).comap u = chainInclusion σ c h l' :=
  inclusion_comap σ _ _ _ u

/-- The simplex of tuples of surfaces of a chain of tuples: the tuples pushed forward to the last
index set, with their inclusions. -/
noncomputable def chainSimplex {m : SimplexCategoryᵒᵖ}
    (c : ComposableArrows (SurfaceTuple M) m.unop.len) :
    ((surfaceDiagram k).obj c.right.obj.index).obj m where
  obj x := ForgetEnrichment.of SSet.{0}
    ((c.obj x.as.down).pushed σ (c.map (homOfLE (Fin.le_last _))).hom.1)
  map x y :=
    { app := fun L ↦ ↾fun p ↦ chainInclusion σ c
        (CoherentInclusion.down_le (p.obj 0)) L.unop.len
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        (chainInclusion_comap σ c (CoherentInclusion.down_le (p.obj 0))
          (TopologicalSimplex.map u.unop)).symm }
  map_id x := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    chainInclusion_self σ c le_rfl L.unop.len)
  map_comp x y z := by
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    exact chainInclusion_trans σ c
      (CoherentInclusion.down_le (p.1.obj 0))
      (CoherentInclusion.down_le (p.2.obj 0))
      ((CoherentInclusion.down_le (p.1.obj 0)).trans
        (CoherentInclusion.down_le (p.2.obj 0))) L.unop.len

theorem pushed_pushed (T : SurfaceTuple M) {Y Z : SegalGamma} (f : T.obj.index ⟶ Y) (g : Y ⟶ Z)
    {f' : T.obj.index ⟶ Z} (h : f' = f ≫ g) : (T.pushed σ f).push g = T.pushed σ f' := by
  subst h
  exact (LabelledSurface.push_comp f g (T.toLabelled σ)).symm

theorem coe_push_inclusion_apply {T T' : SurfaceTuple M} (g : T ⟶ T') {Y Z : SegalGamma}
    (f : T'.obj.index ⟶ Y) {f₀ : T.obj.index ⟶ Y} (h : f₀ = g.hom.1 ≫ f) (q : Y ⟶ Z) {l : ℕ}
    (s : TopologicalSimplex l) (x : ((T.pushed σ f₀).push q).support) :
    (((inclusion σ g f h l).push q).toFun (s, x)).1 = x.1 :=
  coe_inclusion_apply σ g f h (s, (T.pushed σ f₀).pushInclusion q x)

theorem push_inclusion_heq {T T' : SurfaceTuple M} (g : T ⟶ T') {Y Z : SegalGamma}
    (f : T'.obj.index ⟶ Y) {f₀ : T.obj.index ⟶ Y} (h : f₀ = g.hom.1 ≫ f) (q : Y ⟶ Z)
    {f' : T'.obj.index ⟶ Z} {f₀' : T.obj.index ⟶ Z} (h' : f₀' = g.hom.1 ≫ f')
    (hf : f' = f ≫ q) (hf₀ : f₀' = f₀ ≫ q) (l : ℕ) :
    (inclusion σ g f h l).push q ≍ inclusion σ g f' h' l := by
  cases k with
  | framed =>
    exact LabelledSurface.framed_heq (pushed_pushed σ T f₀ q hf₀) (pushed_pushed σ T' f q hf)
      fun s x x' hx ↦ ⟨(heq_of_eq (coe_push_inclusion_apply σ g f h q s x)).trans
        (hx.trans (heq_of_eq (coe_inclusion_apply σ g f' h' (s, x')).symm)), fun _ ↦ rfl⟩
  | oriented =>
    exact LabelledSurface.oriented_heq (pushed_pushed σ T f₀ q hf₀) (pushed_pushed σ T' f q hf)
      fun s x x' hx ↦ (heq_of_eq (coe_push_inclusion_apply σ g f h q s x)).trans
        (hx.trans (heq_of_eq (coe_inclusion_apply σ g f' h' (s, x')).symm))

/-- The section over tuples of disjoint finitary open subsets of a surface: to a chain of tuples
it attaches the chain of the surfaces they are, pushed forward to the last index set.

-/
noncomputable def toSurfaces :
    NerveSection (nerveMap (SurfaceTuple.toGamma M)) (surfaceDiagram k) where
  app x := chainSimplex σ x
  compat {m m'} g x := by
    have key : ∀ i : Fin (m'.unop.len + 1),
        (x.map (homOfLE (Fin.le_last (g.unop.toOrderHom i)))).hom.1 =
          (x.map (homOfLE (g.unop.toOrderHom.monotone (Fin.le_last i)))).hom.1 ≫
            NerveSection.lastHom (nerveMap (SurfaceTuple.toGamma M)) g x := fun i ↦ by
      refine (index_map_trans x (g.unop.toOrderHom.monotone (Fin.le_last i))
        (Fin.le_last (g.unop.toOrderHom (Fin.last m'.unop.len)))).trans ?_
      refine congrArg (fun q ↦ (x.map (homOfLE _)).hom.1 ≫ q) ?_
      exact (Category.id_comp _).symm
    have hobj : ∀ i : Fin (m'.unop.len + 1),
        ((x.obj (g.unop.toOrderHom i)).pushed σ
          (x.map (homOfLE (g.unop.toOrderHom.monotone (Fin.le_last i)))).hom.1).push
            (NerveSection.lastHom (nerveMap (SurfaceTuple.toGamma M)) g x) =
          (x.obj (g.unop.toOrderHom i)).pushed σ
            (x.map (homOfLE (Fin.le_last (g.unop.toOrderHom i)))).hom.1 :=
      fun i ↦ pushed_pushed σ _ _ _ (key i)
    refine EnrichedFunctor.ext _ (fun i ↦ hobj i.as.down) fun i j ↦ ?_
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun q ↦ eq_of_heq ?_)
    refine (LabelledSurface.eqToHom_app_heq (hobj i.as.down) (hobj j.as.down) _ _ _).trans ?_
    have hq : i.as.down ≤ j.as.down := CoherentInclusion.down_le (q.obj 0)
    exact push_inclusion_heq σ (x.map (homOfLE (g.unop.toOrderHom.monotone hq)))
      (x.map (homOfLE (g.unop.toOrderHom.monotone (Fin.le_last j.as.down)))).hom.1
      (index_map_trans x (g.unop.toOrderHom.monotone hq)
        (g.unop.toOrderHom.monotone (Fin.le_last j.as.down)))
      (NerveSection.lastHom (nerveMap (SurfaceTuple.toGamma M)) g x)
      (index_map_trans x (g.unop.toOrderHom.monotone hq)
        (Fin.le_last (g.unop.toOrderHom j.as.down)))
      (key j.as.down) (key i.as.down) L.unop.len

end SurfaceTuple

end Canon
