import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DiagramImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars

/-!
# Scalars on direct images of modules

The sheaves on a prestack and the modules over the algebra of a point are linear over the ground
field.  On the direct image of a module the scalars act as on the module.

## Main results

* `SatakeTheory.CoarseFunctor.map_pointValue_sectionScalar`: values of multiples of sheaves.
* `SatakeTheory.MainEquivalence.map_smul_id_heart`: direct images of modules.
* `SatakeTheory.IsResolvedLift.map_ordinaryModules_smul_id`: members of a diagram of points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ v = algebraVertex R)

/-- **The value of a multiple** of a sheaf at a dg point. -/
theorem CoarseFunctor.map_pointValue_sectionScalar (M : StableHomotopy (isStableCategory_qcoh Y))
    (c : k) : (StableHomotopy.map _ (isStableCategory_moduleCategory R) (pointValue hR)).map
      (sectionScalar M c) = algebraMap k R.1.zeroHomology c • 𝟙 _ := by
  obtain ⟨P, hP⟩ := exists_eq_moduleObject ((pointValue hR).app _ M.as.as)
  rw [MainEquivalence.smul_id_eq_scalarEnd]
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans (homMk_eq_scalarEnd hP _ ?_)
  exact app_scaleEdge P c v (pointValue_ι hR) hP (congrArg
    (fun f : (QCoh Y : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
      FinPtd.card (nerveEquiv (f.app (op ⦋0⦌) M.as.as))) (fibre_ι_comp (qcohProj _) _))

namespace MainEquivalence

/-- If a full functor carries scalars on an object to scalars, it does so on the objects whose
endomorphisms are detected by this object. -/
private theorem map_smul_id_of_detects {k R C D : Type*} [Semiring k] [Semiring R] [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] [Linear k C] [Linear R D] {V : C ⥤ D} [V.Full]
    {U M : C} {F : D} (hF : V.obj U = F) {c : k} {r : R} (hU : V.map (c • 𝟙 U) = r • 𝟙 _)
    (hM : ∀ f g : V.obj M ⟶ V.obj M, (∀ a : F ⟶ V.obj M, a ≫ f = a ≫ g) → f = g) :
    V.map (c • 𝟙 M) = r • 𝟙 _ := by
  subst hF
  refine hM _ _ fun a => ?_
  obtain ⟨a, rfl⟩ := V.map_surjective a
  rw [← V.map_comp, Linear.comp_smul, Linear.comp_smul, Category.comp_id, Category.comp_id,
    ← Category.id_comp a, ← Linear.smul_comp, V.map_comp, hU, Linear.smul_comp, Category.id_comp,
    Category.id_comp]

variable {z : Y.points _⦋0⦌} (ε : SSet.Edge z v.1.1) (hε : Nonempty ε.InvStruct)
  {G : StableHomotopy (isStableCategory_moduleCategory R) ⥤
    StableHomotopy (isStableCategory_qcoh Y)}
  (adj : StableHomotopy.map _ (isStableCategory_moduleCategory R) (pointValue hR) ⊣ G)

include hε adj

/-- **Scalars act on direct images of modules** as on the modules. -/
theorem map_smul_id_heart (W : ModuleCat.{u} R.1.zeroHomology) (c : k) :
    G.map ((heart R).map (algebraMap k R.1.zeroHomology c • 𝟙 W)) =
      c • 𝟙 (G.obj ((heart R).obj W)) := by
  obtain ⟨V, _, hV, hV'⟩ := exists_pointSlice_equivalence ε hε hR
  let E := hoPull (pointSlice.toBase Y z)
  let a : E ⊣ V ⋙ G := ((adj.ofNatIsoLeft (eqToIso hV'.symm)).comp
    V.asEquivalence.symm.toAdjunction).ofNatIsoLeft (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ V.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)
  have hU : V.map (c • 𝟙 (unitObject (pointSlice Y z))) =
      algebraMap k R.1.zeroHomology c • 𝟙 _ := by
    have h := map_pointValue_sectionScalar hR (unitObject Y) c
    rw [sectionScalar_unitObject, ← hV'] at h
    rw [← hoPull_obj_unitObject (pointSlice.toBase Y z)]
    refine Eq.trans (congrArg V.map ?_) h
    exact (congrArg (c • ·) (E.map_id _).symm).trans (E.map_smul _ _).symm
  let M := V.objPreimage ((heart R).obj W)
  let i : V.obj M ≅ (heart R).obj W := V.objObjPreimageIso _
  have hM := map_smul_id_of_detects hV hU (M := M) fun f g h => (cancel_mono i.hom).1
    (hom_ext_heart i fun b => by rw [← Category.assoc, h, Category.assoc])
  have hG : (V ⋙ G).map (c • 𝟙 M) = c • 𝟙 _ := (a.homEquiv _ _).symm.injective (by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, a.counit_naturality, E.map_smul]
    simp)
  have hG : G.map (V.map (c • 𝟙 M)) = c • 𝟙 (G.obj (V.obj M)) := hG
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, ← cancel_epi (G.map i.hom), ← G.map_comp,
    Linear.comp_smul, Category.comp_id,
    ← Category.id_comp i.hom, ← Linear.smul_comp, ← hM, G.map_comp, hG]
  simp

end MainEquivalence

/-- **Scalars act on direct images of modules** over a member of a diagram as on the modules. -/
theorem IsResolvedLift.map_ordinaryModules_smul_id {J : Type (u + 1)} [Category.{u} J]
    {D : J ⥤ CommAlgCat.{u} k} {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
    {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
    (h : IsResolvedLift (nerveMap D) x s) {j : J}
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value j ⊣ G)
    (V : ModuleCat.{u} (D.obj j)) (c : k) :
    G.map ((MainEquivalence.ordinaryModules _).map (algebraMap k (D.obj j) c • 𝟙 V)) =
      c • 𝟙 (G.obj ((MainEquivalence.ordinaryModules _).obj V)) := by
  obtain ⟨ε, hε⟩ := h.exists_edge j
  have hc : algebraMap k (D.obj j) c = resolvedZeroHomologyEquiv (D.obj j) (algebraMap k _ c) :=
    ((congrArg (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (D.obj j))
      ((CommDGAlgCat.zeroHomologyMap (resolutionProj ((degreeZeroAlgebras k).obj
        (D.obj j)))).commutes c)).trans
          ((CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (D.obj j)).commutes c)).symm
  have hV : (ModuleCat.restrictScalars (resolvedZeroHomologyEquiv (D.obj j)).toRingHom).map
      (algebraMap k (D.obj j) c • 𝟙 V) =
        algebraMap k (CommDGAlgCat.zeroHomology (resolvedObj k (D.obj j)).1) c • 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext fun v => (congrArg (· • (show V from v)) hc :))
  exact (congrArg (fun f => G.map ((MainEquivalence.heart _).map f)) hV).trans
    (MainEquivalence.map_smul_id_heart (h.algebra_app j) ε hε adj _ c)

end SatakeTheory
