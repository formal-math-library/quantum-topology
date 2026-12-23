import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleTuplesDescent
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ChainTuples

/-!
# The tuples of single modules

The spectral points over a single module are those over its identity, so they have the tuple of
points for all its labels.  This is what the replacement of the diagram of local systems with tuples
has over the module, and coCartesian sections descend to it.

## Main definitions and results

* `SatakeTheory.ModuleMarks.vertexTuples`: the tuples.
* `SatakeTheory.ModuleMarks.toReplacement_mk₀`: they are those over the parts of the module.
* `SatakeTheory.ModuleMarks.descends_vertexTuples`: sections descend.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry Opposite LanglandsStatement
  LanglandsStatement.HeckeActionOperad InfinityCat CartesianMonoidalCategory SSet
open LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (dgOperations)

noncomputable section

namespace SatakeTheory

variable {D : Type (u + 1)} [Category.{0} D] {g : D ⥤ HeckeActionOperad.{u + 1}} {ι : Type u}
  (m : ModuleMarks g ι) {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k) (d : D)

variable (g) in
/-- The parts of a single module lie around its level. -/
def toAround : SubOperation toFinPtd (ComposableArrows.mk₀ d ⋙ g) ⥤
    (AroundLevel g (ComposableArrows.mk₀ d) 0).FullSubcategory :=
  (AroundLevel g (ComposableArrows.mk₀ d) 0).lift (𝟭 _) fun x =>
    ⟨(Subsingleton.elim (α := Fin 1) x.level 0).le, Fin.zero_le _⟩

/-- The operations of the spectral points over a single module. -/
private theorem toAround_operations :
    (pullback.fst (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀ d ⋙ g)))
        (dgOperations X W) ≫ nerveMap (toAround g d)) ≫
        nerveMap (aroundOperation g (ComposableArrows.mk₀ d) 0) =
      ((𝟙 _ ≫ pullback.snd _ _) ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
  refine (Category.assoc _ _ _).trans (pullback.condition.trans ?_)
  simp only [Category.assoc, Category.id_comp]
  rfl

/-- **The tuples over a single module.** -/
def ModuleMarks.vertexTuples : partPoints (dgOperations X W) (ComposableArrows.mk₀ d ⋙ g) ⟶
    Prestack.dgPoints (localSystemsWithTuples X W (TupleLabels g d)) :=
  markedSystems (m.levelMarks (ComposableArrows.mk₀ d) 0)
    (m.hasModuleOutput_parts (σ := ComposableArrows.mk₀ d) (𝟙 _)) (toAround_operations X W d)

/-- The marks of a single module. -/
private theorem ModuleMarks.levelMarks_mk₀ {b : Fin 1}
    {x : (AroundLevel g (ComposableArrows.mk₀ d) b).FullSubcategory}
    {x' : (AroundLevel g (ComposableArrows.mk₀ d) 0).FullSubcategory} (hx : x.1 = x'.1)
    (i : TupleLabels g d) : ((m.levelMarks (ComposableArrows.mk₀ d) b).mark x i).val =
      ((m.levelMarks (ComposableArrows.mk₀ d) 0).mark x' i).val := by
  obtain rfl : b = 0 := Subsingleton.elim _ _
  obtain ⟨x, h⟩ := x
  obtain rfl : x = _ := hx
  rfl

/-- They are the tuples over its parts. -/
theorem ModuleMarks.toReplacement_mk₀ : m.toReplacement (ComposableArrows.mk₀ d) X W =
    m.vertexTuples X W d ≫ replacement.inclusion (tupleSystems g X W) (ULiftHom.objUp d) := by
  refine SSet.hom_ext fun r => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
  have h : m.tuplesAt (parts_eq x) = SSet.yonedaEquiv.symm x ≫ m.vertexTuples X W d := by
    refine Eq.trans ?_ (comp_markedSystems (m.levelMarks (ComposableArrows.mk₀ d) 0) _
      (toAround_operations X W d) (SSet.yonedaEquiv.symm x) rfl
      ((congrArg HasModuleOutput (Category.assoc _ _ _)).mpr
        ((m.hasModuleOutput_parts (𝟙 _)).comp _)) ?_).symm
    · refine markedSystems_congr _ _ (congrArg (_ ≫ ·) (Category.id_comp _)).symm _ _ fun v i => ?_
      exact m.levelMarks_mk₀ d (obj_eq_of_comp_ι_eq ((liftAround_ι _).trans (parts_eq x).symm) v) i
    · have h := congrArg (SSet.yonedaEquiv.symm x ≫ ·) (toAround_operations X W d)
      simp only [Category.assoc] at h ⊢
      exact h
  exact (congrArg SSet.yonedaEquiv h).trans ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg ((m.vertexTuples X W d).app r) (Equiv.apply_symm_apply _ _)))

section Descent

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {σ : ComposableArrows O 0}

/-- The points over a single operator with one position are those over its identity. -/
private theorem exists_isIso_toIdentity {Y : O} {r : Fin (π.obj Y).card} (hr : ∀ s, s = r)
    {K : SSet.{u + 1}} (ω : K ⟶ nerve (Operation π)) (hσ : σ.obj 0 = Y) :
    ∃ t : partPoints ω σ ⟶ LanglandsSpectral.operationPoints ω (Operation.identity Y r),
      IsIso t ∧ t ≫ pullback.snd _ _ = pullback.snd _ _ := by
  obtain rfl : σ = constChain Y 0 := ComposableArrows.ext₀ hσ
  exact ⟨partPoints.toIdentity hr ω 0, LanglandsTheory.SpectralFibre.isIso_toIdentity_zero hr ω,
    pullback.lift_snd _ _ _⟩

/-- A single operator with one position has one part. -/
private theorem eq_const_part {r : Fin (π.obj (σ.obj 0)).card} (hr : ∀ s, s = r) {K : SSet.{u + 1}}
    (f : K ⟶ nerve (SubOperation π σ)) :
    f = SSet.const (nerveEquiv.symm ⟨0, 0, 0, le_rfl, le_rfl, r⟩) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  have key : ∀ x : SubOperation π σ, x = ⟨0, 0, 0, le_rfl, le_rfl, r⟩ := by
    rintro ⟨a, b, c, _, _, s⟩
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl := hr s
    rfl
  exact CategoryTheory.Functor.ext (fun i => key _) fun _ _ _ =>
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _

end Descent

variable {d} {n : ℕ} (hd : g.obj d = HeckeActionOperad.moduleObject n)

/-- The identity of a module with labels. -/
private theorem identity_eq_labelIdentity {Y : HeckeActionOperad.{u + 1}} (hY : Y = moduleObject n)
    (r : Fin (toFinPtd.obj Y).card) : Operation.identity Y r = labelIdentity.{u} n := by
  subst hY
  exact congrArg (Operation.identity _) (eq_labelRoot.{u} n r)

include hd in
/-- The tuples over a single module are those over its identity. -/
private theorem ModuleMarks.vertexTuples_eq
    {t : partPoints (dgOperations X W) (ComposableArrows.mk₀ d ⋙ g) ⟶
      LanglandsSpectral.operationPoints (dgOperations X W) (labelIdentity.{u} n)}
    (ht : t ≫ pullback.snd _ _ = pullback.snd _ _)
    (e : Fin (outputSlot (labelIdentity.{u} n)).labels ≃ TupleLabels g d)
    (he : ∀ i, (e i).down.val = i.val) :
    m.vertexTuples X W d = t ≫ moduleTuples X W (outputSlot_labelIdentity n) e := by
  have hP : HasModuleOutput ((t ≫ pullback.snd _ _) ≫ dgPointTuples X W) := by
    rw [ht]
    have h := m.hasModuleOutput_parts (X := X) (W := W) (σ := ComposableArrows.mk₀ d) (𝟙 _)
    rwa [Category.id_comp] at h
  have hτ : (t ≫ operationTuple X W (sameCluster_of_module (outputSlot_labelIdentity n)) e) ≫
      (tuplesDeRham X (TupleLabels g d)).proj =
        ((t ≫ pullback.snd _ _) ≫ pullback.snd _ _) ≫ toAnimated k := by
    rw [Category.assoc, operationTuple_proj]
    simp only [Category.assoc]
  refine Eq.trans ?_ (comp_moduleWith _ _ _ (operationTuple_proj X W _ e) t hP hτ).symm
  refine moduleWith_congr _ _ ((markedTuple_proj _ _).trans dgPointTuples_algebras) _
    ((Category.id_comp _).trans ht.symm) ?_
  obtain ⟨r, hr⟩ : ∃ r : Fin (toFinPtd.obj (g.obj d)).card, ∀ s, s = r := by
    rw [hd]
    exact ⟨_, eq_labelRoot.{u} n⟩
  let x₀ : SubOperation toFinPtd (ComposableArrows.mk₀ d ⋙ g) :=
    ⟨0, 0, 0, le_rfl, le_rfl, r⟩
  have hx₀ : (SubOperation.toOperation (ComposableArrows.mk₀ d ⋙ g)).obj x₀ = labelIdentity n :=
    (congrArg (fun f => (⟨g.obj d, g.obj d, f, r⟩ : HeckeOperation.{u})) (g.map_id d)).trans
      (identity_eq_labelIdentity hd r)
  have h := markedTuple_labelledTuples (toAround_operations X W d)
    (m.levelMarks (ComposableArrows.mk₀ d) 0) (c₀ := (toAround g d).obj x₀)
    (τ := t ≫ operationTuple X W (sameCluster_of_module (outputSlot_labelIdentity n)) e)
    (sameCluster_of_module ((m.slot_eq _ _)))
    (fun i => ⟨Fin.cast (congrArg Slot.labels (m.slot_eq _ _)) i⟩) ?_ ?_
  · refine h.trans ((congrArg (_ ≫ Prestack.Hom.points ·) ((congrArg (tuplesDiagonal X)
      (funext fun i => ULift.ext _ _ (Fin.ext ?_))).trans (tuplesDiagonal_id X))).trans
        (Category.comp_id _))
    exact congrArg (fun t => (t i).down.val) (labelMap_id g d)
  · refine (congrArg (· ≫ nerveMap (toAround g d)) (eq_const_part hr _)).trans ?_
    exact (SSet.const_comp _ _).trans rfl
  · refine (congrArg (· ≫ dgPointTuples X W) ((Category.id_comp _).trans ht.symm)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (operationTuple_labelledTuples X W _
      e).symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) ?_)))
    refine ModuleMarks.labelledTuples_congr hx₀.symm fun i i' h => ULift.ext _ _ (Fin.ext ?_)
    exact (he i).trans h

section Sections

variable {E S : SSet.{u + 1}} [Quasicategory S] {q : E ⟶ S} (hq : InnerFibration q)

include hq in
/-- Sections descend from the points over the identity of a module. -/
private theorem descends_moduleTuples {s : ℕ} (hs : s = n)
    (e : Fin (outputSlot (labelIdentity.{u} n)).labels ≃ ULift.{u} (Fin s))
    (he : ∀ i, (e i).down.val = i.val)
    (v : (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶ S) :
    MarkedPair.Descends q v (moduleTuples X W (outputSlot_labelIdentity n) e) := by
  subst hs
  obtain rfl : e = moduleLabels s := Equiv.ext fun i => ULift.ext _ _ (Fin.ext (he i))
  rw [moduleTuples_labelIdentity]
  exact LanglandsTheory.SpectralFibre.descends_of_hasLiftingProperty hq _ _
    (hasLiftingProperty_labelPointsToDgPoints X W s)

include hd hq in
/-- **Sections descend from the points over a single module** to the local systems with tuples. -/
theorem ModuleMarks.descends_vertexTuples
    (v : (Prestack.dgPoints (localSystemsWithTuples X W (TupleLabels g d)) : SSet.{u + 1}) ⟶ S) :
    MarkedPair.Descends q v (m.vertexTuples X W d) := by
  have hs : (g.obj d).size = n := congrArg HeckeActionOperad.size hd
  obtain ⟨t, ht, h⟩ := exists_isIso_toIdentity (σ := ComposableArrows.mk₀ d ⋙ g)
    (eq_labelRoot.{u} n) (dgOperations X W) hd
  let e : Fin (outputSlot (labelIdentity.{u} n)).labels ≃ TupleLabels g d :=
    (finCongr ((labels_labelIdentity n).trans hs.symm)).trans Equiv.ulift.symm
  rw [m.vertexTuples_eq X W hd h e fun _ => rfl]
  exact (descends_moduleTuples X W hq hs e (fun _ => rfl) v).comp
    (MarkedPair.descends_of_isIso hq t)

end Sections

end SatakeTheory

end
