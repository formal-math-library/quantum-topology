import Canon.Lemmas.DerivedGeometry.DG.Proofs.ModuleSectionsValues
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Unit.Proofs.Cycle
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Evaluation from the points under the universal point

The universal point is initial among the points under it, so their sections are the modules over
the model of `R`, the section of the shifted unit being the shifted unit.  A map from that section
to a restricted crystal goes to a unit cycle, so if it corepresents restriction, the crystals of
the shifts of the operators corepresent evaluation at the universal point.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.isEquivalence_evalUnder`;
* `DerivedGeometry.SmoothCrystals.PointModels.restrictUnder_evalUnder`;
* `DerivedGeometry.SmoothCrystals.PointModels.bijective_moduleClass_comp_evalUniversal`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.InfinityCat

variable {X Y Z : SSet.{u}}

/-- If an edge corepresents a map, an edge with its image under an equivalence as simplex
corepresents the composite. -/
theorem bijective_comp_classesMap {r : X ⟶ Y} {e : Y ⟶ Z} {s : X ⟶ Z} (hs : r ≫ e = s)
    (he : IsEquivalence e) {c b : X _⦋0⦌} {o : Y _⦋0⦌} (ε : Edge o (r.app _ c)) {p p' q : Z _⦋0⦌}
    (e' : Edge p' q) (he' : e'.edge = e.app _ ε.edge)
    (φ : LeftClass.hoObj p ⟶ LeftClass.hoObj q) (hp : LeftClass.hoObj p = LeftClass.hoObj p')
    (hφ : φ = eqToHom hp ≫ Truncated.HomotopyCategory.homMk e'.toTruncated)
    (hq : LeftClass.hoObj q = LeftClass.hoObj (s.app _ c))
    (hb : Function.Bijective fun g : LeftClass.hoObj c ⟶ LeftClass.hoObj b =>
      Truncated.HomotopyCategory.homMk ε.toTruncated ≫ classesMap r g) :
    Function.Bijective fun g : LeftClass.hoObj c ⟶ LeftClass.hoObj b =>
      φ ≫ eqToHom hq ≫ classesMap s g := by
  subst hs hφ
  have : (Truncated.mapHomotopyCategory ((truncation 2).map e)).IsEquivalence :=
    isEquivalence_hoFunctor_map he
  have hE : Function.Bijective fun g : LeftClass.hoObj o ⟶ LeftClass.hoObj (r.app _ b) =>
      classesMap e g :=
    (Functor.FullyFaithful.ofFullyFaithful
      (Truncated.mapHomotopyCategory ((truncation 2).map e))).map_bijective _ _
  have hc : ∀ g : LeftClass.hoObj c ⟶ LeftClass.hoObj b,
      classesMap (r ≫ e) g = classesMap e (classesMap r g) := fun g => by
    have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp r e)) g
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl : p' = e.app _ o :=
    e'.src_eq.symm.trans ((congrArg _ he').trans (ε.map e).src_eq)
  obtain rfl : e.app _ (r.app _ c) = q :=
    (ε.map e).tgt_eq.symm.trans ((congrArg _ he'.symm).trans e'.tgt_eq)
  obtain rfl : e' = ε.map e := Edge.ext he'
  have hP : Function.Bijective fun (h : LeftClass.hoObj (e.app _ o) ⟶
      LeftClass.hoObj (e.app _ (r.app _ b))) => eqToHom hp ≫ h :=
    ⟨fun x y h => (cancel_epi (eqToHom hp)).1 h,
      fun y => ⟨eqToHom hp.symm ≫ y, by simp⟩⟩
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp (hP.comp (hE.comp hb))
  simp only [Category.assoc, Function.comp_apply]
  exact congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·)
    ((hc g).symm.trans (Category.id_comp _).symm)))

/-- An edge of sections with a constant cylinder at a vertex has that value there. -/
theorem sectionsAt.family_app_of_cylinder {K B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B}
    {t : T _⦋0⦌} {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌} (ε : Edge a b) (v : K _⦋0⦌)
    (x : E _⦋1⦌)
    (h : (SSet.const v : Δ[0] ⟶ K) ▷ Δ[1] ≫ sectionsAt.cylinder ε =
      snd _ _ ≫ SSet.yonedaEquiv.symm x) :
    (lift (SSet.const v) (𝟙 _) ≫ sectionsAt.family q G t).app _ ε.edge = x := by
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
    (((stdSimplex.objEquiv (n := ⦋0⦌) (m := op ⦋1⦌)).symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0),
      (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋1⦌)).symm (𝟙 ⦋1⦌)) :
        (Δ[0] ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
  refine Eq.trans ?_ (h₂.trans (SSet.yonedaEquiv.apply_symm_apply x))
  exact congrArg ((sectionsAt.family q G t).app (op ⦋1⦌))
    (Prod.ext rfl (SSet.yonedaEquiv.apply_symm_apply ε.edge).symm)

/-- A simplex of a subobject is the image of one mapping to its value. -/
theorem eq_app_of_incl_app {i : Z ⟶ Y} [Mono i] {ev : X ⟶ Z} {g : X ⟶ Y} (h : ev ≫ i = g)
    {n : SimplexCategoryᵒᵖ} {e : X.obj n} {x : Z.obj n} (hx : i.app n x = g.app n e) :
    x = ev.app n e := by
  subst h
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 ‹_› n) hx

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A map out of a module equal to a shift of the unit, as a map out of that shift. -/
theorem exists_moduleClass_unitShift {n : ℤ} {P N : SemifreeModule R.1.obj}
    (h : P = (SemifreeModule.unit R.1.obj).shift n) (g : P.toDGModule ⟶ N.toDGModule) :
    ∃ g' : ((SemifreeModule.unit R.1.obj).shift n).toDGModule ⟶ N.toDGModule,
      moduleClass g' = eqToHom (congrArg (fun P => LeftClass.hoObj (moduleObject R P)) h.symm) ≫
        moduleClass g ∧
      ∀ i, ∃ j, g'.toLinearMap (((SemifreeModule.unit R.1.obj).shift n).gen i).val =
        g.toLinearMap (P.gen j).val := by
  subst h
  exact ⟨g, (Category.id_comp _).symm, fun i => ⟨i, rfl⟩⟩

variable [Algebra ℚ k]

/-- Maps out of a shift of the unit into a resolution with one value in the module have one
class. -/
theorem moduleClass_eq_of_totalMap {n : ℤ} {N : DGModule R.1.obj}
    (f f' : ((SemifreeModule.unit R.1.obj).shift n).toDGModule ⟶
      (DGModule.Resolution.total N).toDGModule)
    (h : ∀ i, (DGModule.Resolution.totalMap N).toLinearMap
        (f.toLinearMap (((SemifreeModule.unit R.1.obj).shift n).gen i).val) =
      (DGModule.Resolution.totalMap N).toLinearMap
        (f'.toLinearMap (((SemifreeModule.unit R.1.obj).shift n).gen i).val)) :
    moduleClass f = moduleClass f' := by
  rw [homMk_chainMapEdge_eq_iff, SemifreeModule.homClass_eq_iff_unitShift f f' PUnit.unit]
  obtain ⟨hd, hc⟩ := SemifreeModule.gen_mem_cycles_unitShift (A := R.1.obj) (n := n) PUnit.unit
  obtain ⟨-, hk⟩ := DGModule.Resolution.isAcyclicSurjection_totalMap N
  obtain ⟨v, hv, -, hdv⟩ := hk n
    (f.toLinearMap (((SemifreeModule.unit R.1.obj).shift n).gen PUnit.unit).val -
      f'.toLinearMap (((SemifreeModule.unit R.1.obj).shift n).gen PUnit.unit).val)
    (sub_mem (f.map_mem hd) (f'.map_mem hd))
    ((map_sub _ _ _).trans (sub_eq_zero.2 (h _)))
    (by rw [map_sub, ← f.map_d, ← f'.map_d, hc, map_zero, map_zero, sub_zero])
  exact ⟨v, hv, hdv⟩

omit [Algebra ℚ k] in
/-- The edge of a map of one-module tuples is that of the chain map. -/
theorem edge_oneHom {P N : SemifreeModule R.1.obj} (g : P.toDGModule ⟶ N.toDGModule) :
    SemifreeTuples.edge (SemifreeTuples.oneHom (R := R) g) =
      (moduleCategoryIncl R).app (op ⦋1⦌) (chainMapEdge (DGModule.homCycleOfHom g)).edge :=
  (congrArg (fun F : @Quiver.Hom (SemifreeTuples k) _ (oneTuple R P) (oneTuple R N) =>
      SemifreeTuples.edge F)
    (InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl) :
      SemifreeTuples.oneHom (R := R) g = (InducedCategory.homMk
        (chainMapHom (DGModule.homCycleOfHom g)).1 :
        @Quiver.Hom (SemifreeTuples k) _ (oneTuple R P) (oneTuple R N)))).trans
    ((SemifreeTuples.edge_eq_constantForms (chainMapHom (DGModule.homCycleOfHom g))).trans rfl)

end SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  _root_.DerivedGeometry.SmoothCrystals.PointModels
open DerivedGeometry.SmoothCrystals.ClassicalPoint (UnderUniversal underPoints)

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  (Q : PointModels k R)

/-- The universal point, among the points under it. -/
abbrev underVertex : (nerve (UnderUniversal k R)) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 (ClassicalPoint.universal k R)))

omit [CharZero k] in
/-- The universal point is initial among the points under it. -/
theorem isStronglyInitial_underVertex : IsStronglyInitial (underVertex (k := k) (R := R)) :=
  fun n σ hσ => nerve_boundary_extension_of_isInitial Under.mkIdInitial n σ hσ

omit [CharZero k] in
/-- Its algebra is the model of `R`. -/
theorem underAlgebras_app_underVertex :
    Q.underAlgebras.app _ (underVertex (k := k) (R := R)) = algebraVertex Q.universalAlg :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The value of sections over the points under the universal point at that point. -/
def evalUnder : Q.underSections ⟶ moduleCategory Q.universalAlg :=
  moduleSectionsValueAt Q.underAlgebras underVertex Q.underAlgebras_app_underVertex

omit [CharZero k] in
/-- The value is that of the family. -/
theorem evalUnder_incl :
    Q.evalUnder ≫ moduleCategoryIncl Q.universalAlg =
      lift (SSet.const (underVertex (k := k) (R := R))) (𝟙 _) ≫
        sectionsAt.family (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) := by
  rw [evalUnder, moduleSectionsValueAt_ι]
  rfl

/-- **Sections over the points under the universal point are modules over the model of `R`.** -/
theorem isEquivalence_evalUnder : InfinityCat.IsEquivalence Q.evalUnder :=
  isEquivalence_moduleSectionsValueAt _ isStronglyInitial_underVertex _

omit [CharZero k] in
/-- The value of a restricted section at the universal point is its value there. -/
theorem restrictUnder_evalUnder : Q.restrictUnder ≫ Q.evalUnder = Q.evalUniversal := by
  have hm : Mono (moduleCategoryIncl Q.universalAlg) := by
    unfold moduleCategoryIncl
    infer_instance
  have hu : Q.evalUniversal ≫ moduleCategoryIncl Q.universalAlg =
      lift (SSet.const (universalVertex (k := k) (R := R))) (𝟙 _) ≫
        sectionsAt.family (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) := Q.evalUniversal_incl.trans rfl
  rw [← cancel_mono (moduleCategoryIncl Q.universalAlg), Category.assoc, evalUnder_incl,
    hu, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  have h : lift (SSet.const (underVertex (k := k) (R := R))) Q.restrictUnder =
      lift (SSet.const (underVertex (k := k) (R := R))) (𝟙 _) ≫
        nerve (UnderUniversal k R) ◁ Q.restrictUnder := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [h, Category.assoc, whiskerLeft_restrictUnder, ← Category.assoc, lift_whiskerRight,
    SSet.const_comp]
  exact congrArg (fun v => lift (SSet.const v) (𝟙 _) ≫ _) (ComposableArrows.ext₀ rfl)

variable [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

omit [CharZero k] [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n,
    Module.Projective R (PrincipalParts k R n)] in
/-- At the universal point the base change of the shifted unit is the shifted unit. -/
theorem moduleAt_underVertex (n : ℤ) :
    StrictModels.moduleAt Q.underStructureMap
        (Q.shiftedUnitModule (ClassicalPoint.universal k R) n)
        (AsSmall.up.obj (Under.mk (𝟙 (ClassicalPoint.universal k R)))) =
      (SemifreeModule.unit Q.universalAlg.1.obj).shift n := by
  have h : ∀ (φ : Q.universalAlg.1.obj ⟶ Q.universalAlg.1.obj)
      (M : SemifreeModule Q.universalAlg.1.obj), (∀ i, M.differential i = 0) →
      M.baseChange φ = M := by
    rintro φ ⟨ι, deg, δ, h₁, h₂, h₃⟩ hz
    simp only [SemifreeModule.baseChange]
    congr 1
    exact funext fun i => (congrArg (Finsupp.mapRange _ _) (hz i)).trans
      (Finsupp.mapRange_zero.trans (hz i).symm)
  exact h _ _ (Q.differential_shiftedUnitModule _ n)

variable {n : ℤ}
  (y : ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
    (operatorsComplex n)).X (-n))
  (hy : (((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
    (operatorsComplex n)).d (-n) (-n + 1)).hom y = 0)

/-- The map given by the cycle at the universal point, out of the shifted unit. -/
theorem moduleClass_eq_underUnitHom
    (f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule)
    (hf : ∀ i, (DGModule.Resolution.totalMap (Q.crystalObj (ClassicalPoint.universal k R,
        (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
          (operatorsComplex n))).module).toLinearMap
          (f.toLinearMap (((SemifreeModule.unit Q.universalAlg.1.obj).shift n).gen i).val) =
      DirectSum.of (fun m : ℤ => (fibreComplex (ClassicalPoint.universal k R)
        ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
          (operatorsComplex n))).X (-m)) n
        ((1 : (ClassicalPoint.universal k R).alg) ⊗ₜ[R] y)) :
    moduleClass (R := Q.universalAlg) f =
      eqToHom (congrArg (fun P => LeftClass.hoObj (moduleObject Q.universalAlg P))
          (Q.moduleAt_underVertex n).symm) ≫
        moduleClass (R := Q.universalAlg)
          (Q.underUnitHom y hy (AsSmall.up.obj (Under.mk (𝟙 (ClassicalPoint.universal k R))))) := by
  obtain ⟨g', hg', hv⟩ := exists_moduleClass_unitShift (Q.moduleAt_underVertex n)
    (Q.underUnitHom y hy (AsSmall.up.obj (Under.mk (𝟙 (ClassicalPoint.universal k R)))))
  refine (moduleClass_eq_of_totalMap f g' fun i => ?_).trans hg'
  obtain ⟨j, hj⟩ := hv i
  refine (hf i).trans ((congrArg _ hj).trans ((Q.totalMap_underUnitHom y hy _ j).trans ?_)).symm
  show DGModuleOver.Hom.apply
    ((Q.crystalAt _).map (𝟙 (ClassicalPoint.universal k R))) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The value at the universal point of a map with the cylinder of the cycle is the edge of the
map given by the cycle there. -/
theorem edge_chainMapEdge_underUnitHom {hQ : Q.IsResolved}
    (ε : Edge (Q.shiftedUnitSection n) (Q.restrictUnder.app _
        ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n)))))
    (hε : ∀ w : UnderUniversal k R,
        (SSet.const (nerveEquiv.symm w) : Δ[0] ⟶ nerve (UnderUniversal k R)) ▷ Δ[1] ≫
            sectionsAt.cylinder ε =
          snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (SemifreeTuples.oneHom
            (R := Q.alg.obj w.right) (Q.underUnitHom y hy (AsSmall.up.obj w))))) :
    (chainMapEdge (R := Q.universalAlg) (DGModule.homCycleOfHom
      (Q.underUnitHom y hy (AsSmall.up.obj (Under.mk (𝟙 (ClassicalPoint.universal k R))))))).edge =
      Q.evalUnder.app _ ε.edge := by
  have : Mono (moduleCategoryIncl Q.universalAlg) := by
    unfold moduleCategoryIncl
    infer_instance
  exact eq_app_of_incl_app Q.evalUnder_incl ((edge_oneHom _).symm.trans
    (sectionsAt.family_app_of_cylinder ε _ _
      (hε (Under.mk (𝟙 (ClassicalPoint.universal k R))))).symm)

/-- **If the map of the shifted unit to the crystal corepresents restriction, the unit cycle
corepresents evaluation.** -/
theorem bijective_moduleClass_comp_evalUniversal (hQ : Q.IsResolved)
    (f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule)
    (hf : ∀ i, (DGModule.Resolution.totalMap (Q.crystalObj (ClassicalPoint.universal k R,
        (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
          (operatorsComplex n))).module).toLinearMap
          (f.toLinearMap (((SemifreeModule.unit Q.universalAlg.1.obj).shift n).gen i).val) =
      DirectSum.of (fun m : ℤ => (fibreComplex (ClassicalPoint.universal k R)
        ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
          (operatorsComplex n))).X (-m)) n
        ((1 : (ClassicalPoint.universal k R).alg) ⊗ₜ[R] y))
    (ε : Edge (Q.shiftedUnitSection n) (Q.restrictUnder.app _
        ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n)))))
    (hε : ∀ w : UnderUniversal k R,
        (SSet.const (nerveEquiv.symm w) : Δ[0] ⟶ nerve (UnderUniversal k R)) ▷ Δ[1] ≫
            sectionsAt.cylinder ε =
          snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (SemifreeTuples.oneHom
            (R := Q.alg.obj w.right) (Q.underUnitHom y hy (AsSmall.up.obj w)))))
    (b : Q.sections _⦋0⦌)
    (hb : Function.Bijective fun g : LeftClass.hoObj
          ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n))) ⟶
          LeftClass.hoObj b =>
        Truncated.HomotopyCategory.homMk ε.toTruncated ≫
          InfinityCat.classesMap Q.restrictUnder g) :
    Function.Bijective fun g : LeftClass.hoObj
          ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n))) ⟶
          LeftClass.hoObj b =>
        moduleClass (R := Q.universalAlg) f ≫
          eqToHom (congrArg LeftClass.hoObj
            (Q.evalUniversal_crystalSections hQ (operatorsComplex n)).symm) ≫
          InfinityCat.classesMap Q.evalUniversal g :=
  bijective_comp_classesMap Q.restrictUnder_evalUnder Q.isEquivalence_evalUnder ε _
    (Q.edge_chainMapEdge_underUnitHom y hy ε hε) (moduleClass (R := Q.universalAlg) f)
    (congrArg (fun P => LeftClass.hoObj (moduleObject Q.universalAlg P))
      (Q.moduleAt_underVertex n).symm)
    (Q.moduleClass_eq_underUnitHom y hy f hf) _ hb

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

end
