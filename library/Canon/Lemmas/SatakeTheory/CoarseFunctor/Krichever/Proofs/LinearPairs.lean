import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OriginValues
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ValueClasses
import Canon.Lemmas.SatakeTheory.Existence.Representations.VectorTuples

/-!
# Linear maps of representations on homology at the trivial torsor

At the trivial torsor over the field a linear map of representations acts on the classes of vectors,
whether it respects the coactions or not.

## Main results

* `SatakeTheory.CoarseFunctor.exists_linearPair`: the map of modules and its action on the classes.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry DerivedGeometry.ComoduleTuple
  DerivedGeometry.TrivialTorsors SatakeTheory.RepValue

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Linear maps act on the classes of vectors.** -/
theorem exists_linearPair {V W : FDComod.{u, u} k H}
    (m : (single (degreeZero V)).toModuleTuple ⟶ (single (degreeZero W)).toModuleTuple)
    (hm : m.indexHom = 𝟙 _) {μ : V.carrier → W.carrier}
    (hμ : ∀ v, (m.maps (0 : Fin 1)).toFun (zeroElems (V := fun _ : Fin 1 => V) fun _ => v) = μ v) :
    ∃ t : valuePair V (origin k H) ⟶ valuePair W (origin k H),
      SemifreePair.edge t = (constantForms (resolvedGround k) ≫
        (DerivedGeometry.Mod (algebraVertex (resolvedGround k))).ι).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (linearValue m)) ∧
      ∀ v, LanglandsTheory.pairPushClass t (vectorClass V _ v) = vectorClass W _ (μ v) := by
  let F : (SemifreePair.toTuples k).obj (valuePair V (origin k H)) ⟶
      (SemifreePair.toTuples k).obj (valuePair W (origin k H)) :=
    (ModuleTuple.toSemifreeTuples k).map (linearExtension m)
  obtain ⟨t, ht⟩ := SemifreePair.exists_toTuples_map_eq F hm
  refine ⟨t, ?_, fun v => ?_⟩
  · refine (LanglandsTheory.edge_eq_edge_toTuples t).trans ?_
    rw [ht, SemifreeOperators.constantForms_ι]
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (vectorClass V (origin k H) v)
    have hw' : (valueProj (origin k H) (degreeZero V)).toLinearMap w.1 =
        (degreeZero V).toExtension (origin k H).base v := by
      rw [← valueClass_mk, hw, valueClass_vectorClass]
    refine (bijective_valueClass W (origin k H)).1 ?_
    rw [← hw, LanglandsTheory.pairPushClass_mk, valueClass_vectorClass]
    let z : Fin 1 → (valueModule (origin k H) (degreeZero V)).toDGModule.Homog :=
      fun _ => ⟨0, w.1, w.2.1⟩
    have h₁ : DGModuleOver.Hom.apply t w.1 = (F.hom.maps (0 : Fin 1)).toFun z :=
      congrArg (fun G : (SemifreePair.toTuples k).obj (valuePair V (origin k H)) ⟶
        (SemifreePair.toTuples k).obj (valuePair W (origin k H)) =>
          (G.hom.maps (0 : Fin 1)).toFun z) ht
    refine (valueClass_mk W _ _).trans
      ((congrArg (valueProj (origin k H) (degreeZero W)).toLinearMap h₁).trans ?_)
    refine (ModuleTuple.replacementComponent_map (resolutionProjNat k) (linearExtension m)
      (0 : Fin 1) z).trans ?_
    refine Eq.trans (b := ((linearExtension m).maps (0 : Fin 1)).toFun
      (ComoduleComplex.extensionTuple (origin k H).base
        (zeroElems (V := fun _ : Fin 1 => V) fun _ => v)))
          (congrArg _ (funext fun _ => DGModule.Homog.ext rfl hw')) ?_
    exact (ComoduleComplex.twistMap_apply _ _ (m.maps (0 : Fin 1)) _).trans
      (((degreeZero W).twist_counit _).trans
        (congrArg ((degreeZero W).toExtension (origin k H).base) (hμ v)))

end SatakeTheory.CoarseFunctor

end
