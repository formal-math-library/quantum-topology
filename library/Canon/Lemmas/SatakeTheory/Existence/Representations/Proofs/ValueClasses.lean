import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SingleClasses
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Action
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.HomClasses
import Canon.Lemmas.SatakeTheory.Existence.Representations.FreeValues
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RestrictedModules

/-!
# The modules of a representation at the trivial torsors have its classes

A map of trivial torsors acts on the classes of vectors of a representation by its element of the
group.  So the family of modules of the representation has the classes of the representation.

## Main results

* `SatakeTheory.RepValue.valueClass_pairPushClass`: maps of torsors act by their elements.
* `SatakeTheory.RepValue.hasActionClasses_singleTorsorModules`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.ComoduleTuple DerivedGeometry.TrivialTorsors LanglandsStatement
open LanglandsTheory.RepresentationAction (pointValue factorAction_tmul)
open scoped TensorProduct

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] {X Y : SemifreePair k}

/-- A map of one-module tuples that keeps the position is one of pairs. -/
theorem exists_toTuples_map_eq (F : (toTuples k).obj X ⟶ (toTuples k).obj Y)
    (hI : F.hom.indexHom = 𝟙 (FinPtd.of.{u} 1)) :
    ∃ t : X ⟶ Y, (toTuples k).map t = F := by
  obtain ⟨⟨φ, α, maps⟩⟩ := F
  cases hI
  obtain ⟨g, hg⟩ := MultilinearMap.exists_semilinear (maps (0 : Fin 1)) (ModuleTuple.fibre_id _)
  refine ⟨⟨φ.hom, g⟩, InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun j x => ?_)⟩
  obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
  exact (hg x).symm

end DerivedGeometry.SemifreePair

namespace SatakeTheory.RepValue

section Step

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {V : FDComod.{u, u} k H} {a b : TrivialTorsors k H} {h : a ⟶ b}

/-- The map of modules along a map of trivial torsors is over the resolved map of algebras and acts
by the element of the group. -/
theorem valueProj_apply_of_edge {t : valuePair V a ⟶ valuePair V b}
    (ht : SemifreePair.edge t =
      (torsorModules (single (degreeZero V))).app (op ⦋1⦌) (ComposableArrows.mk₁ h)) :
    SemifreePair.algMap t = resolutionMap (CommDGAlgCat.ofAlgebraMap h.base.hom) ∧
      ∀ (w : (valuePair V a).module.toDGModule.cycles 0) (v : V.carrier),
        (valueProj a (degreeZero V)).toLinearMap w.1 = (degreeZero V).toExtension a.base v →
          (valueProj b (degreeZero V)).toLinearMap (DGModuleOver.Hom.apply t w.1) =
            (degreeZero V).twist (pointHom h) v := by
  let F : (SemifreePair.toTuples k).obj (valuePair V a) ⟶
      (SemifreePair.toTuples k).obj (valuePair V b) := (torsorTuples (single (degreeZero V))).map h
  obtain ⟨t₀, h₀⟩ := SemifreePair.exists_toTuples_map_eq F rfl
  obtain rfl : t = t₀ := by
    refine Arrow.mk_injective _ _ (SemifreePair.arrowMk_eq_of_edge_eq t t₀ (ht.trans ?_))
    refine Eq.trans ?_ (LanglandsTheory.edge_eq_edge_toTuples t₀).symm
    rw [h₀]
    exact (NatTrans.comp_app_apply _ _ _ _).trans
      (congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
        (nerveMap_app_mk₁ (torsorTuples (single (degreeZero V))) h))
  refine ⟨congrArg (fun G : (SemifreePair.toTuples k).obj (valuePair V a) ⟶
    (SemifreePair.toTuples k).obj (valuePair V b) => G.hom.algHom) h₀, fun w v hw => ?_⟩
  obtain ⟨T, hT, hT'⟩ := exists_twist_component h (single (degreeZero V)) (0 : Fin 1)
  let z : Fin 1 → (valueModule a (degreeZero V)).toDGModule.Homog := fun _ => ⟨0, w.1, w.2.1⟩
  have h₁ : DGModuleOver.Hom.apply t w.1 = (F.hom.maps (0 : Fin 1)).toFun z :=
    congrArg (fun G : (SemifreePair.toTuples k).obj (valuePair V a) ⟶
      (SemifreePair.toTuples k).obj (valuePair V b) => (G.hom.maps (0 : Fin 1)).toFun z) h₀
  refine (congrArg (valueProj b (degreeZero V)).toLinearMap h₁).trans ?_
  refine (ModuleTuple.replacementComponent_map (resolutionProjNat k)
      (extensionMap h (𝟙 (single (degreeZero V)))) (0 : Fin 1) z).trans ((hT _).trans ?_)
  exact (congrArg T.toLinearMap hw).trans (hT' v)

end Step

section Classes

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (V : FDComod.{u, u} k H)

/-- The scalars at trivial torsors are natural. -/
theorem valueScalars_natural {a b : TrivialTorsors k H} (h : a ⟶ b)
    (c : (valuePair V a).alg.1.zeroHomology) :
    valueScalars V b (CommDGAlgCat.zeroHomologyMap
        (resolutionMap (CommDGAlgCat.ofAlgebraMap h.base.hom)) c) =
      h.base.hom (valueScalars V a c) :=
  resolvedZeroHomologyEquiv_natural h.base c

/-- The map of modules along a map of trivial torsors is over the map of scalars. -/
theorem zeroHomologyMap_of_edge {a b : TrivialTorsors k H} {h : a ⟶ b}
    {t : valuePair V a ⟶ valuePair V b} (ht : SemifreePair.edge t =
      (torsorModules (single (degreeZero V))).app (op ⦋1⦌) (ComposableArrows.mk₁ h)) (r : a.base) :
    CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap t) ((valueScalars V a).symm r) =
      (valueScalars V b).symm (h.base.hom r) := by
  refine (valueScalars V b).injective ?_
  refine (congrArg (fun φ => valueScalars V b (CommDGAlgCat.zeroHomologyMap φ
    ((valueScalars V a).symm r))) (valueProj_apply_of_edge ht).1).trans ?_
  refine (valueScalars_natural V h _).trans ?_
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- The class of a vector at a trivial torsor. -/
def vectorClass (a : TrivialTorsors k H) :
    V.carrier →+ (valuePair V a).module.toDGModule.homology 0 :=
  (AddEquiv.ofBijective (valueClass V a) (bijective_valueClass V a)).symm.toAddMonoidHom.comp
    ((degreeZero V).toExtension a.base).toAddMonoidHom

theorem valueClass_vectorClass (a : TrivialTorsors k H) (v : V.carrier) :
    valueClass V a (vectorClass V a v) = (degreeZero V).toExtension a.base v :=
  (AddEquiv.ofBijective (valueClass V a) (bijective_valueClass V a)).apply_symm_apply _

/-- The class of a vector is linear in it. -/
theorem vectorClass_smul (a : TrivialTorsors k H) (c : k) (v : V.carrier) :
    vectorClass V a (c • v) =
      algebraMap k (valuePair V a).alg.1.zeroHomology c • vectorClass V a v := by
  refine (bijective_valueClass V a).1 ((valueClass_vectorClass V a _).trans ?_)
  rw [valueClass_smul, valueClass_vectorClass, map_smul, AlgEquiv.commutes, algebraMap_smul]

/-- The classes of a basis are those of free generators. -/
theorem exists_free_vectorClass (a : TrivialTorsors k H) :
    ∃ (b : Module.Basis (Fin (Module.finrank k V.carrier)) k V.carrier)
      (w : Fin (Module.finrank k V.carrier) → (valuePair V a).module.toDGModule.cycles 0),
      (∀ i, QuotientAddGroup.mk (w i) = vectorClass V a (b i)) ∧
        IsFreelyGenerated (R := (valuePair V a).alg.1) (valuePair V a).module.toDGModule w := by
  obtain ⟨e, b, hb⟩ := exists_basis_toExtension V a.base
  choose w hw using fun i => QuotientAddGroup.mk_surjective (vectorClass V a (b i))
  exact ⟨b, w, hw, isFreelyGenerated_value V a fun i =>
    (congrArg (valueClass V a) (hw i)).trans ((valueClass_vectorClass V a _).trans (hb i))⟩

/-- The map of modules along a map of trivial torsors acts on the classes of vectors by the element
of the group. -/
theorem valueClass_pairPushClass {a b : TrivialTorsors k H} {h : a ⟶ b}
    {t : valuePair V a ⟶ valuePair V b} (ht : SemifreePair.edge t =
      (torsorModules (single (degreeZero V))).app (op ⦋1⦌) (ComposableArrows.mk₁ h))
    (v : V.carrier) : valueClass V b (LanglandsTheory.pairPushClass t (vectorClass V a v)) =
      (degreeZero V).twist (pointHom h) v := by
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (vectorClass V a v)
  rw [← hw, LanglandsTheory.pairPushClass_mk]
  refine (valueClass_mk V b _).trans ((valueProj_apply_of_edge ht).2 w v ?_)
  rw [← valueClass_mk, hw, valueClass_vectorClass]

/-- The class of a vector with scalars is its extension. -/
theorem valueClass_scalarExtension (a : TrivialTorsors k H) (t : a.base ⊗[k] V.carrier) :
    valueClass V a (scalarExtension (valueScalars V a).symm.toAlgHom (vectorClass V a)
        (vectorClass_smul V a) t) =
      LinearMap.liftBaseChange a.base ((degreeZero V).toExtension a.base) t := by
  induction t with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    refine (valueClass_smul V a _ (vectorClass V a v)).trans ?_
    rw [valueClass_vectorClass, LinearMap.liftBaseChange_tmul]
    exact congrArg (· • _) ((valueScalars V a).apply_symm_apply r)

/-- The trivial torsor of the only factor. -/
def oneTorsor (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    PowerTorsor k H 1 ⥤ TrivialTorsors k H where
  obj a := ⟨a.base, PUnit.unit⟩
  map f := ⟨f.base, f.elem 0, rfl⟩
  map_id _ := ActedFunctor.QuotientPoint.Hom.ext rfl rfl
  map_comp _ _ := ActedFunctor.QuotientPoint.Hom.ext rfl rfl

omit [CharZero k] in
/-- A change of frames of one factor is the coaction at its element. -/
theorem frameChange_eq_pointValue (W : PowerRepresentation k H 1) {o o' : PowerTorsor k H 1}
    (f : o ⟶ o') (v : W.carrier) :
    W.frameChange f v = pointValue W (f.elem 0) (W.coact 0 v) := by
  have h : W.action o'.base f.elem = W.factorAction o'.base 0 (f.elem 0) := by
    simp [PowerRepresentation.action]
  exact (LinearMap.congr_fun h _).trans
    ((factorAction_tmul W 0 (f.elem 0) 1 v).trans (one_smul _ _))

omit [CharZero k] in
/-- A change of frames extends to the action of its element. -/
theorem liftBaseChange_frameChange {o o' : PowerTorsor k H 1} (f : o ⟶ o') (v : V.carrier) :
    LinearMap.liftBaseChange o'.base ((degreeZero V).toExtension o'.base)
        ((PowerRepresentation.ofComodule V).frameChange f v) =
      (degreeZero V).twist (pointHom ((oneTorsor k H).map f)) v := by
  have key : (LinearMap.liftBaseChange o'.base
      ((degreeZero V).toExtension o'.base)).restrictScalars k ∘ₗ
        pointValue (PowerRepresentation.ofComodule V) (f.elem 0) =
          (degreeZero V).evalTensor (pointHom ((oneTorsor k H).map f)) :=
    TensorProduct.ext' fun v c => rfl
  exact (congrArg (LinearMap.liftBaseChange o'.base ((degreeZero V).toExtension o'.base))
    (frameChange_eq_pointValue (PowerRepresentation.ofComodule V) f v)).trans
      (LinearMap.congr_fun key (V.coact v))

/-- The modules of a representation have one position. -/
theorem torsorModules_toNFin : torsorModules (single (degreeZero V)) ≫ moduleFamilyToNFin k =
    SSet.const (NFin.pt.{u + 1} 1) := by
  ext d x
  refine (SemifreeTuples.toFamily_moduleFamilyToNFin_app d
    (x ⋙ torsorTuples (single (degreeZero V)))).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j e => heq_of_eq ?_
  exact tupleExtension_indexHom _ _

/-- The modules of a representation at the trivial torsors, as single modules. -/
def singleTorsorModules : nerve (TrivialTorsors k H) ⟶ (singleModules k : SSet.{u + 1}) :=
  Subcomplex.lift (torsorModules (single (degreeZero V)))
    (range_le_fibre _ _ _ (torsorModules_toNFin V))

theorem ofVertex_singleTorsorModules (a : TrivialTorsors k H) :
    SemifreePair.ofVertex ((singleTorsorModules V).app _ (nerveEquiv.symm a)) = valuePair V a := by
  refine Eq.trans (congrArg SemifreePair.ofVertex (Subtype.ext ?_))
    (SemifreePair.ofVertex_toSingle (valuePair V a))
  exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- **The modules of a representation have its classes.** -/
theorem hasActionClasses_singleTorsorModules :
    LanglandsTheory.HasActionClasses (PowerRepresentation.ofComodule V)
      (oneTorsor k H ⋙ nerveToHo ⋙
        Truncated.mapHomotopyCategory ((truncation 2).map (singleTorsorModules V))) := by
  refine LanglandsTheory.hasActionClasses_of_pairs (oneTorsor k H) (singleTorsorModules V)
    (X := fun o => valuePair V ((oneTorsor k H).obj o))
    (fun o => ofVertex_singleTorsorModules V _)
    (fun o => (valueScalars V ((oneTorsor k H).obj o)).symm.toAlgHom)
    (fun o => vectorClass V ((oneTorsor k H).obj o))
    (fun o => vectorClass_smul V _) (fun o => exists_free_vectorClass V _) fun {o o'} f t ht => ?_
  have h₁ := zeroHomologyMap_of_edge V (h := (oneTorsor k H).map f) ht
  have h₂ := valueClass_pairPushClass V (h := (oneTorsor k H).map f) ht
  have h₃ := valueClass_scalarExtension V ((oneTorsor k H).obj o')
  refine ⟨h₁, fun v => (bijective_valueClass V _).1 ?_⟩
  exact (h₂ v).trans ((liftBaseChange_frameChange V f v).symm.trans (h₃ _).symm)

end Classes

end SatakeTheory.RepValue
