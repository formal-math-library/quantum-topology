import Canon.Lemmas.SatakeTheory.Tori.Localisation.LabelledReading
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedSystems
import Canon.Lemmas.SatakeTheory.Tori.Localisation.TupleDiagram

/-!
# The tuples of the parts of chains of modules

Let a category have a functor to the operators of Hecke actions whose values are modules alone, with
marked labels.  A spectral point over the parts of the image of a chain has a tuple of points for
the labels of its output.  Over a simplex of parts these labels are those of the last level, moved
along the chain, so the points map to the replacement of the diagram of local systems with tuples.

## Main definitions and results

* `SatakeTheory.ModuleMarks.tuplesAt`: the tuples over a simplex of parts.
* `SatakeTheory.ModuleMarks.toReplacement`: the map to the replacement.
* `SatakeTheory.ModuleMarks.labelledPoints`: with its properties.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry Opposite LanglandsStatement
  LanglandsStatement.HeckeActionOperad InfinityCat CartesianMonoidalCategory
open LanglandsTheory.ModuleLabels (HasModuleOutput)
open LanglandsTheory.SpectralFibration (dgOperations)

noncomputable section

namespace SatakeTheory

variable {D : Type (u + 1)} [Category.{0} D] {g : D ⥤ HeckeActionOperad.{u + 1}} {ι : Type u}
  (m : ModuleMarks g ι) {n : ℕ} (σ : ComposableArrows D n) (b : Fin (n + 1))

variable (g) in
/-- The parts of a chain around a level: it lies between the level of the part and its output. -/
def AroundLevel : ObjectProperty (SubOperation toFinPtd (σ ⋙ g)) :=
  fun x => x.level ≤ b ∧ b ≤ x.last

variable (g) in
/-- Their operations. -/
abbrev aroundOperation : (AroundLevel g σ b).FullSubcategory ⥤ HeckeOperation.{u} :=
  (AroundLevel g σ b).ι ⋙ SubOperation.toOperation (σ ⋙ g)

/-- The labels at the level, as marks of the outputs. -/
def ModuleMarks.levelMarks : OutputMarks (aroundOperation g σ b) (TupleLabels g (σ.obj b)) where
  mark x i := Fin.cast (congrArg Slot.labels (m.slot_eq _ x.1.root)).symm
    (labelMap g (σ.map (homOfLE x.2.2)) i).down
  outputSlotLabel_mark {x y} f i := by
    refine (slotLabel_cast _ (m.slot_eq _ y.1.root) (m.slot_eq _ x.1.root) _ _).trans
      (congrArg (Fin.cast _) ?_)
    have e : labelMap g (σ.map (homOfLE x.2.2)) =
        labelMap g (σ.map (homOfLE f.hom.last_le)) ∘ labelMap g (σ.map (homOfLE y.2.2)) :=
      (congrArg (labelMap g) (σ.map_comp _ _)).trans (labelMap_comp g _ _)
    exact (congrArg (fun t => (t i).down) e).symm

/-- Labels at a lower level, as marks. -/
private theorem ModuleMarks.levelMarks_map {b b' : Fin (n + 1)} (hb : b' ≤ b)
    {x : (AroundLevel g σ b).FullSubcategory} {x' : (AroundLevel g σ b').FullSubcategory}
    (hx : x.1 = x'.1) (i : TupleLabels g (σ.obj b')) :
    ((m.levelMarks σ b).mark x (labelMap g (σ.map (homOfLE hb)) i)).val =
      ((m.levelMarks σ b').mark x' i).val := by
  obtain ⟨x, h⟩ := x
  obtain ⟨x', h'⟩ := x'
  obtain rfl : x = x' := hx
  have e : labelMap g (σ.map (homOfLE h'.2)) =
      labelMap g (σ.map (homOfLE h.2)) ∘ labelMap g (σ.map (homOfLE hb)) :=
    (congrArg (labelMap g) (σ.map_comp _ _)).trans (labelMap_comp g _ _)
  exact congrArg (fun t => (t i).down.val) e.symm

/-- Labels at the levels of a restricted chain. -/
private theorem ModuleMarks.levelMarks_restrict {l : ℕ} (τ : Fin (l + 1) →o Fin (n + 1))
    (b' : Fin (l + 1)) {x : (AroundLevel g σ (τ b')).FullSubcategory}
    {x' : (AroundLevel g (σ.whiskerLeft τ.monotone.functor) b').FullSubcategory}
    (hx : x.1 = (SubOperation.restrict (σ ⋙ g) τ).obj x'.1) (i : TupleLabels g (σ.obj (τ b'))) :
    ((m.levelMarks σ (τ b')).mark x i).val =
      ((m.levelMarks (σ.whiskerLeft τ.monotone.functor) b').mark x' i).val := by
  obtain ⟨x, h⟩ := x
  obtain rfl : x = _ := hx
  rfl

/-- If operations keep all labels, all labels of the outputs are marked. -/
private theorem ModuleMarks.surjective_levelMarks
    (hg : ∀ {d d' : D} (f : d ⟶ d'), Function.Surjective (labelMap g f))
    (x : (AroundLevel g σ b).FullSubcategory) :
    Function.Surjective ((m.levelMarks σ b).mark x) := fun j => by
  obtain ⟨i, hi⟩ := hg (σ.map (homOfLE x.2.2))
    ⟨Fin.cast (congrArg Slot.labels (m.slot_eq _ x.1.root)) j⟩
  exact ⟨i, Fin.ext (congrArg (fun t => t.down.val) hi)⟩

/-- The marks of the modules at the level are those of the outputs. -/
private theorem ModuleMarks.levelMarks_label {x : (AroundLevel g σ b).FullSubcategory}
    {ρ : Operation (g ⋙ toFinPtd)}
    (hρ : ρ = (imageParts g σ ⋙ SubOperation.toOperation σ).obj x.1) (i : ι) :
    ((m.levelMarks σ b).mark x (m.label (σ.obj b) i)).val = (m.outputMarks.mark ρ i).val := by
  subst hρ
  have h := congrArg Fin.val (m.label_mark (σ.map (homOfLE x.2.2)) i)
  exact h

variable {σ} {r : SimplexCategory}

/-- The value of a composite at a face. -/
private theorem yonedaEquiv_face {K L : SSet.{u + 1}} (f : SSet.stdSimplex.obj r ⟶ K) (h : K ⟶ L)
    {r' : SimplexCategory} (θ : r' ⟶ r) :
    h.app (op r') (K.map θ.op (SSet.yonedaEquiv f)) =
      SSet.yonedaEquiv (SSet.stdSimplex.map θ ≫ f ≫ h) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  rw [← Category.assoc, SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A chain as a map from a simplex. -/
abbrev chainMap {C : Type (u + 1)} [Category.{0} C] (F : ComposableArrows C r.len) :
    (SSet.stdSimplex.obj r : SSet.{u + 1}) ⟶ nerve C :=
  SSet.yonedaEquiv.symm F

/-- Maps to full subcategories with the same values have the same vertices. -/
theorem obj_eq_of_comp_ι_eq {C : Type (u + 1)} [Category.{0} C] {P Q : ObjectProperty C}
    {K : SSet.{u + 1}} {c : K ⟶ nerve P.FullSubcategory} {c' : K ⟶ nerve Q.FullSubcategory}
    (h : c ≫ nerveMap P.ι = c' ≫ nerveMap Q.ι) (v : K _⦋0⦌) :
    (nerveEquiv (c.app _ v)).1 = (nerveEquiv (c'.app _ v)).1 :=
  congrArg (fun f : K ⟶ nerve C => nerveEquiv (f.app _ v)) h

section Chain

variable (F : ComposableArrows (SubOperation toFinPtd (σ ⋙ g)) r.len)

/-- The last level of a chain of parts. -/
abbrev lastLevel : Fin (n + 1) :=
  (F.obj (Fin.last r.len)).level

/-- The parts of a chain lie around its last level. -/
def liftAround : ComposableArrows (AroundLevel g σ (lastLevel F)).FullSubcategory r.len :=
  (AroundLevel g σ (lastLevel F)).lift F fun i =>
    ⟨(F.map (homOfLE (Fin.le_last i))).level_le,
      (F.obj (Fin.last r.len)).le_last.trans (F.map (homOfLE (Fin.le_last i))).last_le⟩

/-- They are the parts of the chain. -/
theorem liftAround_ι :
    chainMap (liftAround F) ≫ nerveMap (AroundLevel g σ (lastLevel F)).ι = chainMap F :=
  SSet.yonedaEquiv_symm_comp _ _

end Chain

section Value

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {z : (SSet.stdSimplex.obj r : SSet.{u + 1}) ⟶ partPoints (dgOperations X W) (σ ⋙ g)}
  {F : ComposableArrows (SubOperation toFinPtd (σ ⋙ g)) r.len}
  (hF : z ≫ pullback.fst _ _ = chainMap F)

include hF in
/-- The operations of the spectral points over a chain of parts. -/
private theorem around_operations :
    chainMap (liftAround F) ≫ nerveMap (aroundOperation g σ (lastLevel F)) =
      ((z ≫ pullback.snd _ _) ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (SubOperation.toOperation
    (σ ⋙ g))) ((liftAround_ι F).trans hF.symm)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) pullback.condition).trans ?_)
  simp only [Category.assoc]
  rfl

include m in
/-- The points over the parts have the module as output. -/
theorem ModuleMarks.hasModuleOutput_parts {K : SSet.{u + 1}}
    (z : K ⟶ partPoints (dgOperations X W) (σ ⋙ g)) :
    HasModuleOutput ((z ≫ pullback.snd _ _) ≫ dgPointTuples X W) := by
  have h := (m.hasModuleOutput X W).comp (z ≫ toImagePoints (dgOperations X W) σ)
  have e : (z ≫ toImagePoints (dgOperations X W) σ) ≫ pullback.snd _ _ = z ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (pullback.lift_snd _ _ _))
  exact (congrArg HasModuleOutput ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ dgPointTuples X W) e))).mp h

/-- **The tuples of the labels at the last level** over a chain of parts. -/
def ModuleMarks.tuplesAt : (SSet.stdSimplex.obj r : SSet.{u + 1}) ⟶
    Prestack.dgPoints (localSystemsWithTuples X W (TupleLabels g (σ.obj (lastLevel F)))) :=
  markedSystems (m.levelMarks σ (lastLevel F)) (m.hasModuleOutput_parts z) (around_operations hF)

/-- The last level of a face is smaller. -/
private theorem lastLevel_face {r' : SimplexCategory} (θ : r' ⟶ r) :
    lastLevel (F.whiskerLeft θ.toOrderHom.monotone.functor) ≤ lastLevel F :=
  (F.map (homOfLE (Fin.le_last _))).level_le

/-- **Faces.** -/
private theorem ModuleMarks.tuplesAt_face {r' : SimplexCategory} (θ : r' ⟶ r)
    (hF' : (SSet.stdSimplex.map θ ≫ z) ≫ pullback.fst _ _ =
      chainMap (F.whiskerLeft θ.toOrderHom.monotone.functor)) :
    SSet.stdSimplex.map θ ≫ m.tuplesAt hF ≫ Prestack.dgPointsMap (tupleChange X W
        (labelMap g (σ.map (homOfLE (lastLevel_face (F := F) θ))))) =
      m.tuplesAt hF' := by
  have e : SSet.stdSimplex.map θ ≫ z ≫ pullback.snd _ _ =
      (SSet.stdSimplex.map θ ≫ z) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm
  have a : (SSet.stdSimplex.map θ ≫ chainMap (liftAround F)) ≫
      nerveMap (aroundOperation g σ (lastLevel F)) = (((SSet.stdSimplex.map θ ≫ z) ≫
        pullback.snd _ _) ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
    rw [Category.assoc, around_operations hF]
    simp only [Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Prestack.dgPointsMap _)
    (comp_markedSystems (m.levelMarks σ (lastLevel F)) (m.hasModuleOutput_parts z)
      (around_operations hF) (SSet.stdSimplex.map θ) e (m.hasModuleOutput_parts _) a)).trans ?_)
  have e' : (SSet.stdSimplex.map θ ≫ chainMap (liftAround F)) ≫ nerveMap (ObjectProperty.ι _) =
      chainMap (liftAround (F.whiskerLeft θ.toOrderHom.monotone.functor)) ≫
        nerveMap (ObjectProperty.ι _) := by
    rw [Category.assoc, liftAround_ι, liftAround_ι]
    exact SSet.yonedaEquiv_symm_naturality_left (X := nerve _) θ F
  exact markedSystems_tupleChange _
    (fun v i => m.levelMarks_map σ _ (obj_eq_of_comp_ι_eq e' v) i) _ _ rfl _ _

/-- **Their sets of entries with marks.** -/
private theorem ModuleMarks.tuplesAt_withTuplesMarked [∀ d, NeZero (g.obj d).size]
    (hg : ∀ {d d' : D} (f : d ⟶ d'), Function.Surjective (labelMap g f))
    (hT : KeepsAllLabels (Operation.along g toFinPtd)) :
    m.tuplesAt hF ≫ Prestack.dgPointsMap (withTuplesMarked X W (m.label (σ.obj (lastLevel F)))) =
      (z ≫ toImagePoints (dgOperations X W) σ) ≫ m.toRan X W hT := by
  let d := z ≫ toImagePoints (dgOperations X W) σ
  have e : d ≫ pullback.snd _ _ = z ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (pullback.lift_snd _ _ _))
  have a : (d ≫ pullback.fst _ _) ≫ nerveMap (Operation.along g toFinPtd) =
      ((z ≫ pullback.snd _ _) ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
    rw [← e, Category.assoc, imagePoints_operations]
    simp only [Category.assoc]
  refine Eq.trans ?_ (comp_moduleWith_markedSubset m.outputMarks (m.hasModuleOutput X W)
    (imagePoints_operations X W) hT d e (m.hasModuleOutput_parts z) a).symm
  have e' : d ≫ pullback.fst _ _ = (chainMap (liftAround F) ≫ nerveMap (ObjectProperty.ι _)) ≫
      nerveMap (imageParts g σ ⋙ SubOperation.toOperation σ) := by
    rw [liftAround_ι, ← hF]
    exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _).symm)
  exact markedSystems_withTuplesMarked _ (fun v i => m.levelMarks_label σ _ (congrArg
    (fun f : SSet.stdSimplex.obj r ⟶ nerve (Operation (g ⋙ toFinPtd)) => nerveEquiv (f.app _ v))
      e') i) _ _ rfl _ _ hT fun v => m.surjective_levelMarks σ _ hg _

end Value

section Restrict

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {l : ℕ}
  (τ : Fin (l + 1) →o Fin (n + 1))
  {z : (SSet.stdSimplex.obj r : SSet.{u + 1}) ⟶
    partPoints (dgOperations X W) (σ.whiskerLeft τ.monotone.functor ⋙ g)}
  {F : ComposableArrows (SubOperation toFinPtd (σ.whiskerLeft τ.monotone.functor ⋙ g)) r.len}
  (hF : z ≫ pullback.fst _ _ = chainMap F)

/-- **Restricted chains.** -/
private theorem ModuleMarks.tuplesAt_restrict
    (hF' : (z ≫ partPoints.restrict (dgOperations X W) (σ ⋙ g) τ) ≫ pullback.fst _ _ =
      chainMap (F ⋙ SubOperation.restrict (σ ⋙ g) τ)) :
    m.tuplesAt hF' = m.tuplesAt hF := by
  have e : (z ≫ partPoints.restrict (dgOperations X W) (σ ⋙ g) τ) ≫ pullback.snd _ _ =
      z ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (pullback.lift_snd _ _ _))
  have e' : chainMap (liftAround (F ⋙ SubOperation.restrict (σ ⋙ g) τ)) ≫
      nerveMap (ObjectProperty.ι _) = (chainMap (liftAround F) ≫ nerveMap (ObjectProperty.ι _)) ≫
        nerveMap (SubOperation.restrict (σ ⋙ g) τ) := by
    rw [liftAround_ι, liftAround_ι]
    exact (SSet.yonedaEquiv_symm_comp (X := nerve _) F (nerveMap _)).symm
  exact markedSystems_congr _ _ e _ _ fun v i => m.levelMarks_restrict σ τ _ (congrArg
    (fun f : SSet.stdSimplex.obj r ⟶ nerve (SubOperation toFinPtd (σ ⋙ g)) =>
      nerveEquiv (f.app _ v)) e') i

end Restrict

section Replacement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {z z' : (SSet.stdSimplex.obj r : SSet.{u + 1}) ⟶ partPoints (dgOperations X W) (σ ⋙ g)}
  {F F' : ComposableArrows (SubOperation toFinPtd (σ ⋙ g)) r.len}

/-- The levels of a chain of parts. -/
def levelChain (F : ComposableArrows (SubOperation toFinPtd (σ ⋙ g)) r.len) :
    Fin (r.len + 1) ⥤ Fin (n + 1) where
  obj i := (F.obj i).level
  map f := homOfLE (F.map f).level_le

/-- The tuples over a chain of parts, over the levels. -/
def ModuleMarks.partSimplex (hF : z ≫ pullback.fst _ _ = chainMap F) :
    ReplacementSimplex (tupleSystems g X W) r where
  chain := levelChain F ⋙ liftChain σ
  value := SSet.yonedaEquiv (m.tuplesAt hF)

/-- They depend on the points alone. -/
private theorem ModuleMarks.partSimplex_congr (hz : z = z') (hF : z ≫ pullback.fst _ _ = chainMap F)
    (hF' : z' ≫ pullback.fst _ _ = chainMap F') : m.partSimplex hF = m.partSimplex hF' := by
  subst hz
  obtain rfl : F = F' := SSet.yonedaEquiv.symm.injective (hF.symm.trans hF')
  rfl

/-- Faces. -/
private theorem ModuleMarks.partSimplex_face (hF : z ≫ pullback.fst _ _ = chainMap F)
    {r' : SimplexCategory} (θ : r' ⟶ r) (hF' : (SSet.stdSimplex.map θ ≫ z) ≫ pullback.fst _ _ =
      chainMap (F.whiskerLeft θ.toOrderHom.monotone.functor)) :
    (m.partSimplex hF).face θ = m.partSimplex hF' := by
  refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
  exact (yonedaEquiv_face _ _ θ).trans (congrArg SSet.yonedaEquiv (m.tuplesAt_face hF θ hF'))

/-- The parts of a point over the parts of a chain. -/
theorem parts_eq {r : SimplexCategoryᵒᵖ} (x : (partPoints (dgOperations X W) (σ ⋙ g)).obj r) :
    (SSet.yonedaEquiv.symm x : SSet.stdSimplex.obj r.unop ⟶ _) ≫ pullback.fst _ _ =
      chainMap ((pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ g))) _).app r x) :=
  SSet.yonedaEquiv_symm_comp _ _

variable (σ X W) in
/-- **The tuples over the parts of a chain.** -/
def ModuleMarks.toReplacement :
    partPoints (dgOperations X W) (σ ⋙ g) ⟶ replacement (tupleSystems g X W) where
  app r := ↾fun x => m.partSimplex (parts_eq x)
  naturality {r r'} θ := ConcreteCategory.hom_ext _ _ fun x => by
    have h := parts_eq x
    have hF : (SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x) ≫ pullback.fst _ _ =
        chainMap (((pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ g))) _).app r x :
          ComposableArrows (SubOperation toFinPtd (σ ⋙ g)) r.unop.len).whiskerLeft
            θ.unop.toOrderHom.monotone.functor) :=
      (Category.assoc _ _ _).trans ((congrArg (SSet.stdSimplex.map θ.unop ≫ ·) h).trans
        (SSet.yonedaEquiv_symm_naturality_left (X := nerve _) θ.unop _))
    exact (m.partSimplex_congr (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm _ hF).trans
      (m.partSimplex_face h θ.unop hF).symm

end Replacement

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The tuples lie over the levels. -/
private theorem ModuleMarks.toReplacement_proj (σ : ComposableArrows D n) :
    m.toReplacement σ X W ≫ replacement.proj _ =
      pullback.fst _ _ ≫ SubOperation.levelMap _ ≫ SSet.yonedaEquiv.symm (liftChain σ) :=
  rfl

/-- They are natural in the chain. -/
private theorem ModuleMarks.restrict_toReplacement {r r' : SimplexCategory} (θ : r ⟶ r')
    (σ : ComposableArrows D r'.len) :
    partPoints.restrict (dgOperations X W) (σ ⋙ g) θ.toOrderHom ≫ m.toReplacement σ X W =
      m.toReplacement (σ.whiskerLeft θ.toOrderHom.monotone.functor) X W := by
  refine SSet.hom_ext fun s => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h := parts_eq (σ := σ.whiskerLeft θ.toOrderHom.monotone.functor) x
  have hF : (SSet.yonedaEquiv.symm x ≫ partPoints.restrict (dgOperations X W) (σ ⋙ g)
      θ.toOrderHom) ≫ pullback.fst _ _ =
        chainMap (((pullback.fst (nerveMap (SubOperation.toOperation _)) _).app s x :
          ComposableArrows _ s.unop.len) ⋙ SubOperation.restrict (σ ⋙ g) θ.toOrderHom) := by
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.yonedaEquiv.symm x ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ nerveMap (SubOperation.restrict (σ ⋙ g) θ.toOrderHom)) h).trans
      (SSet.yonedaEquiv_symm_comp (X := nerve _) _ (nerveMap _))
  refine (m.partSimplex_congr (SSet.yonedaEquiv_symm_comp x _).symm _ hF).trans ?_
  exact ReplacementSimplex.ext rfl
    (heq_of_eq (congrArg SSet.yonedaEquiv (m.tuplesAt_restrict θ.toOrderHom h hF)))

/-- Their sets of entries with marks are those of the points. -/
private theorem ModuleMarks.toReplacement_desc [∀ d, NeZero (g.obj d).size]
    (hg : ∀ {d d' : D} (f : d ⟶ d'), Function.Surjective (labelMap g f))
    (hT : KeepsAllLabels (Operation.along g toFinPtd)) (σ : ComposableArrows D n) :
    m.toReplacement σ X W ≫ replacement.desc (m.toMarked X W hg) =
      toImagePoints (dgOperations X W) σ ≫ m.toRan X W hT := by
  refine SSet.hom_ext fun s => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h := congrArg SSet.yonedaEquiv (m.tuplesAt_withTuplesMarked (parts_eq x) hg hT)
  rw [SSet.yonedaEquiv_comp, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  exact h

/-- **The tuples over the parts of chains** read the sets of entries with marks. -/
def ModuleMarks.labelledPoints [∀ d, NeZero (g.obj d).size]
    (hg : ∀ {d d' : D} (f : d ⟶ d'), Function.Surjective (labelMap g f))
    (hT : KeepsAllLabels (Operation.along g toFinPtd)) :
    LabelledPoints (m.toRan X W hT) (m.toMarked X W hg) where
  map σ := m.toReplacement σ X W
  map_proj σ := m.toReplacement_proj X W σ
  restrict_map θ σ := m.restrict_toReplacement X W θ σ
  map_desc σ := m.toReplacement_desc X W hg hT σ

end SatakeTheory

end
