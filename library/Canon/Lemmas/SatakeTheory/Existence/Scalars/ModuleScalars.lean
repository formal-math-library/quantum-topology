import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.SatakeTheory.Existence.Scalars.FibreScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.OperatorScalars

/-!
# Values of multiples of sections

The value at a point of the multiple of a section of the family of modules by a scalar is
multiplication by the scalar on its module.

## Main definitions and results

* `SatakeTheory.scalarHom M c`: multiplication by a scalar, as a map of modules.
* `SatakeTheory.app_scaleEdge`: the values of the multiples of a section.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry SSet LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k]

section Modules

variable {A B : DGAlgCat.{u} k}

/-- Multiplication by a scalar of the ground ring, as a map of modules. -/
def scalarHom (M : DGModule A) (c : k) : M ⟶ M where
  toLinearMap :=
    { toFun := fun x => algebraMap k A.carrier c • x
      map_add' := smul_add _
      map_smul' := fun r x => by
        rw [RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] }
  map_mem h := by simpa using M.smul_mem (A.algebraMap_mem c) h
  map_d x := (M.d_algebraMap_smul c x).symm

/-- Multiplication by a scalar commutes with maps of modules. -/
theorem scalarHom_comp {M N : DGModule A} (f : M ⟶ N) (c : k) :
    scalarHom M c ≫ f = f ≫ scalarHom N c :=
  DGModule.hom_ext fun x => f.toLinearMap.map_smul _ x

variable (φ : A ⟶ B) (P : SemifreeModule A) (c : k)

/-- Base change takes multiples by a scalar to multiples by it. -/
theorem toBaseChange_algebraMap_smul (x : P.toDGModule.carrier) :
    (P.toBaseChange φ (algebraMap k A.carrier c • x) : (P.baseChange φ).toDGModule.carrier) =
      (algebraMap k B.carrier c • (P.toBaseChange φ x : (P.baseChange φ).toDGModule.carrier) :
        (P.baseChange φ).toDGModule.carrier) :=
  (P.toBaseChange_smul φ _ x).trans (by rw [AlgHom.commutes])

/-- Base change of multiplication by a scalar. -/
theorem baseChangeHom_scalarHom : SemifreeModule.baseChangeHom φ (scalarHom P.toDGModule c) =
    scalarHom (P.baseChange φ).toDGModule c := by
  refine (P.baseChange φ).hom_ext fun i => ?_
  refine (SemifreeModule.baseChangeHom_gen φ _ i).trans ?_
  exact (toBaseChange_algebraMap_smul φ P c _).trans (congrArg (fun x : (P.baseChange
    φ).toDGModule.carrier => algebraMap k B.carrier c • x) (SemifreeModule.toBaseChange_gen φ i))

end Modules

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (P : SemifreeModule R.1.obj) (c : k)

/-- Multiplication by a scalar on one module, as a map of tuples. -/
theorem constantFormsFunctor_map_scalarHom :
    (constantFormsFunctor R).map (chainMapHom (DGModule.homCycleOfHom (scalarHom P.toDGModule c))) =
      scaleHom (SemifreeOperators.toTuple (R := R) ⟨FinPtd.of 1, fun _ => P⟩) fun _ => c := by
  let T : SemifreeTuple k := SemifreeOperators.toTuple (R := R) ⟨FinPtd.of 1, fun _ => P⟩
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  refine SemifreeTuple.hom_ext_constants (levelExtension_algHom _ n) (levelExtension_indexHom _ n)
    ((constants_levelExtension _ n).trans ?_)
  refine ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) rfl
    fun (j : Fin 1) x => ?_
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps (X := T) (scaleTuple (T.level n) fun _ => c)
    (0 : Fin 1) x).symm
  refine Eq.trans ?_ (toBaseChange_algebraMap_smul ((constIncl R.1).app n).hom P c
    (x (0 : Fin 1)).val)
  refine (congrArg (fun c : ℤ => ((c.negOnePow : ℤˣ) : ℤ) • _)
    (Koszul.crossing_id_eq_zero _ _)).trans ?_
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

/-- The multiple of the identity of a module by a scalar is multiplication by it. -/
theorem scaledFunctor_eq_chainMapEdge
    {E : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj}
    {g : ULift.{u} (Fin 2) ⥤ ScaledSet.{u + 1} k} (hE : IsScaledBy E g)
    (h : E = (moduleFamily k).σ 0 (moduleObject R P).1.1)
    (hc : ∀ {i j : ULift.{u} (Fin 2)} (hij : i ≤ j), i ≠ j → ∀ a : Fin 1, scalarsAt g hij a = c) :
    scaledFunctor hE =
      (chainMapEdge (R := R) (DGModule.homCycleOfHom (scalarHom P.toDGModule c))).edge.1.1 := by
  let T : (moduleTuples k).Obj := SemifreeOperators.toTuple (R := R) ⟨FinPtd.of 1, fun _ => P⟩
  have h' : E = CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙
      ComposableArrows.mk₁ (𝟙 T)) :=
    h.trans ((σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) 0
      (ComposableArrows.mk₀ T)).symm.trans (congrArg ((CoherentNerve.ofNerve
        (moduleTuples k).Obj).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  subst h'
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ (scaledFunctor hE)).trans ?_
  change (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ _) =
    (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (chainMapHom _) ⋙ constantFormsFunctor R)
  refine congrArg _ (ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
    ((Category.id_comp _).trans (Category.comp_id _)).symm))
  refine (underlying_scaledFunctor_map hE _).trans (Eq.trans ?_
    (constantFormsFunctor_map_scalarHom P c).symm)
  have h₀ := CoherentNerve.underlying_ofOrderFunctor_map_edgePath (CoherentNerve.down.{u} 1 ⋙
    ComposableArrows.mk₁ (𝟙 T)) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  refine (congrArg (· ≫ scaleHom T _) h₀).trans ((Category.id_comp _).trans
    (congrArg (scaleHom T) (funext fun a => hc _ ?_ a)))
  rintro ⟨⟩

section Values

variable {K : SSet.{u + 1}} {a : K ⟶ DGAlgebra k} (v : K _⦋0⦌)

/-- The value of a simplex of sections at a point. -/
theorem ι_sectionsEval_app {d : SimplexCategoryᵒᵖ}
    (y : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
      SSet.{u + 1}).obj d) :
    ((underlying _).ι ≫ coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) v).app d
        y = (K ◁ SSet.yonedaEquiv.symm y ≫ sectionsEvaluation (moduleFamilyProj k) a).app d
        ((SSet.const v : Δ[d.unop.len] ⟶ K).app d (SSet.yonedaEquiv (𝟙 _)),
          SSet.yonedaEquiv (𝟙 _)) :=
  (congrArg (fun z => (sectionsEvaluation (moduleFamilyProj k) a).app d
    ((SSet.const v : Δ[d.unop.len] ⟶ K).app d (SSet.yonedaEquiv (𝟙 _)), z))
      (SSet.yonedaEquiv_symm_app_id y)).symm

variable {ev : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
    SSet.{u + 1}) ⟶ moduleCategory R}
  (hev : ev ≫ (underlying (modProj (algebraVertex R))).ι ≫ (Mod (algebraVertex R)).ι =
    (underlying _).ι ≫ coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) v)
  {x : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
    SSet.{u + 1}) _⦋0⦌} (hx : ev.app _ x = moduleObject R P)

include hev hx in
/-- **The value of a multiple of a section** is multiplication by the scalar on its module. -/
theorem app_scaleEdge {p : ℕ} (hp : p = 1) :
    ev.app _ (((sectionScaling a).onFibre (NFin.pt 1)).scaleEdge (Edge.id x)
        (extendScalars fun _ : Fin p => c)).edge =
      (chainMapEdge (R := R) (DGModule.homCycleOfHom (scalarHom P.toDGModule c))).edge := by
  have hev' {d : SimplexCategoryᵒᵖ} (y) : (ev.app d y).1.1 =
      (K ◁ SSet.yonedaEquiv.symm y ≫ sectionsEvaluation (moduleFamilyProj k) a).app d
        ((SSet.const v : Δ[d.unop.len] ⟶ K).app d (SSet.yonedaEquiv (𝟙 _)),
          SSet.yonedaEquiv (𝟙 _)) := by
    refine Eq.trans ?_ (ι_sectionsEval_app v y)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hev d) y
  refine Subtype.ext (Subtype.ext ((hev' _).trans ?_))
  refine (congrArg (fun F : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ moduleFamily k => F.app (op ⦋1⦌)
    ((SSet.const v : Δ[1] ⟶ K).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)), SSet.yonedaEquiv (𝟙 _)))
      (whiskerLeft_scale (edgeScalars_forget _ _))).trans ?_
  refine scaledFunctor_eq_chainMapEdge P c (isScaledBy_app _ _ (sectionsEvaluation_toNFin
    (edgeScalars_forget _ _)) _) ((hev' _).symm.trans ?_) fun {i j} hij hne b => ?_
  · exact congrArg (fun y : (moduleCategory R) _⦋1⦌ => y.1.1)
      ((σ_naturality_apply ev 0 x).trans (congrArg ((moduleCategory R).σ 0) hx))
  subst hp
  have key : ∀ (F : ComposableArrows FinPtd.{u + 1} 1) (hF : F.right.card = 1)
      (G : ComposableArrows (ScaledSet.{u + 1} k) 1),
        G = edgeScalars F (extendScalars fun _ : Fin 1 => c) →
      extendScalars (G.map (homOfLE (show i.down ≤ j.down from hij))).scalar b = c := by
    rintro F hF _ rfl
    obtain ⟨rfl, rfl⟩ : i = ⟨0⟩ ∧ j = ⟨1⟩ := by
      obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      have : i ≤ j := hij
      have : i ≠ j := fun h => hne (congrArg ULift.up h)
      exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩
    have h : ∀ {q : ℕ}, q = 1 → extendScalars (fun b : Fin q =>
        extendScalars (fun _ : Fin 1 => c) b) b = c := by
      rintro _ rfl
      exact (extendScalars_val _ b).trans (extendScalars_val _ b)
    exact h hF
  let F : ComposableArrows FinPtd.{u + 1} 1 := ((underlying _).ι ≫
    coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})).app (op ⦋1⦌) (Edge.id x).edge
  have hF : F = (SSet.const (NFin.pt 1) : (underlying (coCartesianSectionsProj
      (moduleFamilyProj k) (a ▷ NFin.{u + 1})) : SSet.{u + 1}) ⟶ NFin.{u + 1}).app (op ⦋1⦌)
        (Edge.id x).edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp _ _) (op ⦋1⦌)) _
  exact key F (congrArg (fun F : ComposableArrows FinPtd.{u + 1} 1 => F.right.card) hF) _
    (SSet.yonedaEquiv_symm_app_id (X := nerve (ScaledSet.{u + 1} k)) (edgeScalars F _))

end Values

end SatakeTheory

end
