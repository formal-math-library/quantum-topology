import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.CurveDescent
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepChains
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.FibreLifts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreeLifts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.GerbeIso
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.PointDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.StartCentre

/-!
# Universal arrows to the last bundle of chains of one label

Let one Hecke colour with one label act on the module, for a torus.  Take an arrow of D-modules on
the chains with roots that is universal to pullback from the last bundle with its root and the tuple
of points, and let its source not see the sign of the root at the start.  Then the arrow is a split
monomorphism at every chain.  If the source vanishes on the chains whose first bundle is off given
degrees, the arrow is an isomorphism at the other ones.

## Main results

* `SatakeTheory.Tori.isSplitMono_map_finish`
* `SatakeTheory.Tori.isIso_map_finish_of_hom`, `SatakeTheory.Tori.isIso_map_finish`
* `SatakeTheory.Tori.acting_colourAction`: they apply to the action of a colour with one label.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsStatement.ModuleOperation
open ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke AlgebraicGeometry SatakeTheory.OneLabel
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

noncomputable section

namespace SatakeTheory.Tori

/-- An arrow universal to pullback along `F` is one universal to pullback along `T`, when `F` is
`T` followed by a morphism that is an equivalence over reduced algebras. -/
theorem exists_isUniversalArrowTo_of_isEquivalence {k : Type u} [Field k] [CharZero k]
    {W V Y : ClassicalPrestack k} {F : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {E : V.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (α : F ⟶ T.comp E) (hE : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq E R)).IsEquivalence)
    {M : qcohHo.obj (op (deRham W))} {N : qcohHo.obj (op (deRham Y))}
    {η : M ⟶ (sheafPullback (deRhamMap F)).obj N}
    (hη : (sheafPullback (deRhamMap F)).IsUniversalArrowTo η) :
    ∃ i : (sheafPullback (deRhamMap F)).obj N ≅
        (sheafPullback (deRhamMap T)).obj ((sheafPullback (deRhamMap E)).obj N),
      (sheafPullback (deRhamMap T)).IsUniversalArrowTo (η ≫ i.hom) := by
  have := Prestack.quasicategory_qcoh (deRham W)
  have := Prestack.quasicategory_qcoh (deRham Y)
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (sheafPullback (deRhamMap E)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_pullback_deRhamMap E hE)
  obtain ⟨i⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
  let e : sheafPullback (deRhamMap F) ⋙ 𝟭 _ ≅
      sheafPullback (deRhamMap E) ⋙ sheafPullback (deRhamMap T) :=
    i ≪≫ eqToIso ((congrArg sheafPullback (deRhamMap_comp T E)).trans (sheafPullback_comp _ _))
  exact ⟨e.app N, (Functor.IsUniversalArrowTo.map_equivalence_iff e η).2 hη⟩

/-- Chains with roots reach the chains with their other roots smooth locally. -/
theorem holdsSmoothLocally_toRootedTarget {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] {L : StackLine (bunStack X G)} {ρ σ : ModuleOperation.{u + 1}} (f : ρ ⟶ σ)
    (c : GlobalCut σ) {D : GlobalCut ρ} (hD : ∀ D', D' = D ∨ D' = c.lift f)
    [Subsingleton (GlobalCut σ)] (hne : D ≠ c.lift f) :
    HoldsSmoothLocally (reached (toRootedTarget (L := L) f)) := fun y p => by
  obtain ⟨b, m, ⟨Q, rfl⟩, hm⟩ := holdsSmoothLocally_squareRoot
    (cutLine (L := L) f (fun _ : Fin 1 => D) 0) y p
  obtain ⟨A, ⟨t⟩⟩ := exists_hom_startRoots c hD hne Q
  exact ⟨Q.point, m, ⟨A, ⟨SquareRootPoint.Hom.point t⟩⟩, hm⟩

/-- Isomorphisms stay such after cancelling one. -/
theorem isIso_map_of_comp {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B) {x y z : A}
    (f : x ⟶ y) (j : y ⟶ z) [IsIso j] (h : IsIso (G.map (f ≫ j))) : IsIso (G.map f) := by
  rw [Functor.map_comp] at h
  exact (isIso_comp_right_iff _ _).1 h

section Cuts

/-- The action of a colour with one label has this colour acting, at its label. -/
theorem acting_colourAction {s : ℕ} (l : Fin 1 → Fin s) :
    actingInputs (mapOperation (colourAction.{u + 1} 0 l)) = {(0 : Fin 1)} ∧
      ∃! j, Reaches (mapOperation (colourAction.{u + 1} 0 l)) (0 : Fin 1) j := by
  obtain ⟨a, ha, hl⟩ := (isStep_colourAction.{u} l).exists_actingInputs
  obtain rfl := Subsingleton.elim (α := Fin 1) a 0
  refine ⟨ha, l 0, (hl _).2 ⟨⟨0⟩, rfl⟩, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ := (hl j).1 hj
  exact congrArg l (Subsingleton.elim (α := Fin 1) _ _)

variable {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})

include ha

/-- The colour acts before the part at the end. -/
theorem isSome_act_toEnd : ((toEnd h).pre.act a).isSome :=
  (ha.superset rfl).1

/-- When one colour acts there are two cuts. -/
theorem eq_start_or_eq_lift_toEnd (c : GlobalCut (identityOperation Z))
    (D : GlobalCut (mapOperation h)) :
    D = GlobalCut.start (mapOperation h) ∨ D = c.lift (toEnd h) := by
  rcases Set.subset_singleton_iff_eq.1 (D.1.inputs_subset.trans ha.le) with h' | h'
  · exact Or.inl (eq_start_of_inputs_eq_empty D h')
  · have := (isIdle_identityOperation Z).subsingleton_globalCut
    rw [Subsingleton.elim c (GlobalCut.start _), start_lift_toEnd]
    exact Or.inr (Subtype.ext (GlobalNode.ext (h'.trans ha.symm) D.2))

/-- The part at the end comes after a modification. -/
theorem inputs_lift_toEnd_ne (c : GlobalCut (identityOperation Z)) :
    (c.lift (toEnd h)).1.inputs ≠ ∅ := by
  have := (isIdle_identityOperation Z).subsingleton_globalCut
  rw [Subsingleton.elim c (GlobalCut.start _), start_lift_toEnd]
  exact ha.trans_ne (Set.singleton_ne_empty a)

end Cuts

section Ends

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (L : StackLine (bunStack X (hopfGroup k H)))
  {Y Z : HeckeActionOperad.{u + 1}} (h : Y ⟶ Z)

/-- The first bundle of chains with its root and the tuple of points. -/
abbrev startTuple : (rootedCurveFibre L (mapOperation h)).toBasedCategory ⥤ᵇ
    (rootedTuples L Z.size).toBasedCategory :=
  cutTuple L (GlobalCut.start (mapOperation h))

/-- The last bundle of chains with its root and the tuple of points. -/
abbrev endTuple : (rootedCurveFibre L (mapOperation h)).toBasedCategory ⥤ᵇ
    (rootedTuples L Z.size).toBasedCategory :=
  cutTuple L (finish (mapOperation h))

end Ends

section Universal

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}

include hH in
/-- Chains descend, and transport to the end is universally left adjointable. -/
theorem descended_and_adjointable_toEnd :
    (∀ x : (curveFibre X (hopfGroup k H) (mapOperation h)).obj,
      IsReduced ((curveFibre X (hopfGroup k H) (mapOperation h)).p.obj x) →
      ∃ v : (curveFibre X (hopfGroup k H) (mapOperation h)).obj, Nonempty (v ⟶ x) ∧
        Algebra.FiniteType k ((curveFibre X (hopfGroup k H) (mapOperation h)).p.obj v) ∧
        IsReduced ((curveFibre X (hopfGroup k H) (mapOperation h)).p.obj v)) ∧
      Prestack.IsUniversallyLeftAdjointable
        (deRhamMap (curveTransport X (hopfGroup k H) (toEnd h))) := by
  have hsurj := fun {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'} (ho : IsNodeExtension o)
      {N : GlobalNode ρ'} (hN : IsLeastOverStart o N)
      (v : (curveFibre X (hopfGroup k H) ρ').obj) A hA M =>
    exists_stepModification_of_chains (v := v) hN.inputs_eq_empty hN.start_le
      (fun b _ S s => exists_chain_over_node ho hN b S s) A hA M
  exact ⟨exists_descended_curveFibre hH hsurj _,
    isUniversallyLeftAdjointable_curvePush_of_modifications hH hsurj h (toEnd h) rfl rfl⟩

variable {P : qcohHo.obj (op (deRham (rootedCurveFibre L (mapOperation h))))}
  {N : qcohHo.obj (op (deRham (rootedTuples L Z.size)))}
  {η : P ⟶ (sheafPullback (deRhamMap (endTuple L h))).obj N}
  (hη : (sheafPullback (deRhamMap (endTuple L h))).IsUniversalArrowTo η)

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hη in
/-- The arrow is universal to pullback along transport of the chains to the end. -/
theorem exists_isUniversalArrowTo_toEnd :
    ∃ (N' : qcohHo.obj (op (deRham (rootedCurveFibre L (identityOperation Z)))))
      (i : (sheafPullback (deRhamMap (endTuple L h))).obj N ≅
        (sheafPullback (deRhamMap (rootedCurveTransport L (toEnd h)))).obj N'),
      (sheafPullback (deRhamMap (rootedCurveTransport L (toEnd h)))).IsUniversalArrowTo
        (η ≫ i.hom) := by
  let E : (rootedCurveFibre L (identityOperation Z)).toBasedCategory ⥤ᵇ
      (rootedTuples L Z.size).toBasedCategory := cutTuple L (GlobalCut.start (identityOperation Z))
  let α : endTuple L h ⟶ (rootedCurveTransport L (toEnd h)).comp E :=
    eqToHom (congrArg (cutTuple L) (start_lift_toEnd h).symm) ≫
      cutTupleTransport L (toEnd h) (GlobalCut.start (identityOperation Z))
  exact ⟨_, exists_isUniversalArrowTo_of_isEquivalence α
    (fun R _ => isEquivalence_fibre_startFunctor (isIdle_identityOperation Z) L R) hη⟩

variable [Quasicategory (Prestack.QCoh (rootedCurveFibre L (mapOperation h)).deRham : SSet.{u + 1})]
  (hP : ((rootedCurveFibre L (mapOperation h)).hoCentre (startCentre L (mapOperation h))).app P =
    𝟙 P)
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})
  (hone : ∃! j, Reaches (mapOperation h) a j)
  {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))

include hH hη hP ha hone e in
/-- **An arrow universal to pullback from the bundles at the end is a split monomorphism at every
chain.** -/
theorem isSplitMono_map_finish (c : (rootedCurveFibre L (mapOperation h)).obj) :
    IsSplitMono ((sheafPullback (deRhamMap (elementsProj (rootedCurveFibre L (mapOperation h))
      (coyoneda.obj (op c))))).map η) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := quasicategory_dgAlgebra k
  have hidle := isIdle_identityOperation Z
  have := hidle.subsingleton_globalCut
  let c₀ := GlobalCut.start (identityOperation Z)
  obtain ⟨hdesc, hadj⟩ := descended_and_adjointable_toEnd (X := X) hH (h := h)
  obtain ⟨N', i, hi⟩ := exists_isUniversalArrowTo_toEnd hη
  have hne := inputs_lift_toEnd_ne ha c₀
  have ha' := isSome_act_toEnd ha
  have key := isSplitMono_map_of_gerbe (Ψ := startRoots (toEnd h) (GlobalCut.start _))
    (isEquivalence_dmodPullback_startRoots c₀ (eq_start_or_eq_lift_toEnd ha c₀)
      fun h' => hne (h' ▸ rfl))
    (exists_descended_rootedTarget c₀ (toEnd h) hdesc) (z := startCentre L _)
    (startRoots_map_startCentre (toEnd h) c₀ hne) (Φ := toRootedTarget (toEnd h)) rfl
    (isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hadj (forgetCurveRoots L _)) rfl hP hi
    (a := c) (HasClopenLifts.fiberProductSnd
      (hasClopenLifts_curveTransport ha ha' hidle Function.bijective_id hone e _))
    fun b _ _ => injective_fiberProductSnd_map
      (injective_curveTransport_map_of_single ha ha' hidle Function.bijective_id _ _)
  simpa using isSplitMono_map_conj _ (𝟙 P) _ i.inv key

include hH hη hP ha hone e in
/-- **It is an isomorphism at a chain whose first bundle has given degrees**, if its source vanishes
on the chains with the same last bundle whose first bundles have other degrees. -/
theorem isIso_map_finish_of_hom {d : Fin r → ℤ}
    {c : (rootedCurveFibre L (mapOperation h)).obj}
    (hoff : ∀ {V : ClassicalPrestack k}
      (G : V.toBasedCategory ⥤ᵇ (rootedCurveFibre L (mapOperation h)).toBasedCategory),
      (∀ v, offPart (k := k) (Y := bunStack X (hopfGroup k H)) (HasDegrees (coordinate e) d)
          ((cutFunctor (GlobalCut.start (mapOperation h))).obj
            ((forgetCurveRoots L (mapOperation h)).obj (G.obj v))) ∧
        Nonempty ((cutFunctor (finish (mapOperation h))).obj
          ((forgetCurveRoots L (mapOperation h)).obj c) ⟶ (cutFunctor (finish (mapOperation h))).obj
            ((forgetCurveRoots L (mapOperation h)).obj (G.obj v)))) →
        IsZero ((sheafPullback (deRhamMap G)).obj P))
    (hc : HasDegrees (coordinate e) d ((cutFunctor (GlobalCut.start (mapOperation h))).obj
      ((forgetCurveRoots L (mapOperation h)).obj c))) :
    IsIso ((sheafPullback (deRhamMap (elementsProj (rootedCurveFibre L (mapOperation h))
      (coyoneda.obj (op c))))).map η) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := quasicategory_dgAlgebra k
  have hidle := isIdle_identityOperation Z
  have := hidle.subsingleton_globalCut
  let c₀ := GlobalCut.start (identityOperation Z)
  let Φ := toRootedTarget (L := L) (toEnd h)
  obtain ⟨hdesc, hadj⟩ := descended_and_adjointable_toEnd (X := X) hH (h := h)
  obtain ⟨N', i, hi⟩ := exists_isUniversalArrowTo_toEnd hη
  have hne := inputs_lift_toEnd_ne ha c₀
  have ha' := isSome_act_toEnd ha
  have key := isIso_map_of_gerbe (Ψ := startRoots (toEnd h) (GlobalCut.start _))
    (isEquivalence_dmodPullback_startRoots c₀ (eq_start_or_eq_lift_toEnd ha c₀)
      fun h' => hne (h' ▸ rfl))
    (exists_descended_rootedTarget c₀ (toEnd h) hdesc) (z := startCentre L _)
    (startRoots_map_startCentre (toEnd h) c₀ hne) (Φ := Φ) rfl
    (isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hadj (forgetCurveRoots L _)) rfl hP hi
    (a := c) (HasClopenLifts.fiberProductSnd
      (hasClopenLifts_curveTransport ha ha' hidle Function.bijective_id hone e _))
    (fun b _ _ => injective_fiberProductSnd_map
      (injective_curveTransport_map_of_single ha ha' hidle Function.bijective_id _ _))
    (holdsSmoothLocally_toRootedTarget (toEnd h) c₀ (eq_start_or_eq_lift_toEnd ha c₀)
      fun h' => hne (h' ▸ rfl))
    fun G hG => hoff G fun v => by
      obtain ⟨m, hm⟩ := hG v
      refine ⟨offPart_start_of_offSection (f := toEnd h) ha ha' hidle Function.bijective_id hone e
        (c := Φ.obj c) (w := Φ.obj (G.obj v)) hc (m := m) hm, ?_⟩
      rw [← start_lift_toEnd h]
      exact ⟨targetCut (toEnd h) c₀ (Φ.obj c) ≫ (cutFunctor c₀).map ((forgetCurveRoots L _).map m) ≫
        @inv _ _ _ _ (targetCut (toEnd h) c₀ (Φ.obj (G.obj v))) (isIso_targetCut _ _ _)⟩
  exact isIso_map_of_comp _ η i.hom key

variable {e} {d : Fin r → ℤ} (hoff : ∀ {V : ClassicalPrestack k}
    (G : V.toBasedCategory ⥤ᵇ (rootedCurveFibre L (mapOperation h)).toBasedCategory),
    (∀ v, offPart (k := k) (Y := bunStack X (hopfGroup k H)) (HasDegrees (coordinate e) d)
      ((cutFunctor (GlobalCut.start (mapOperation h))).obj
        ((forgetCurveRoots L (mapOperation h)).obj (G.obj v)))) →
          IsZero ((sheafPullback (deRhamMap G)).obj P))

include hH hη hP ha hone hoff in
/-- **It is an isomorphism at the chains whose first bundles have given degrees**, if its source
vanishes where they have other ones. -/
theorem isIso_map_finish {c : (rootedCurveFibre L (mapOperation h)).obj}
    (hc : HasDegrees (coordinate e) d ((cutFunctor (GlobalCut.start (mapOperation h))).obj
      ((forgetCurveRoots L (mapOperation h)).obj c))) :
    IsIso ((sheafPullback (deRhamMap (elementsProj (rootedCurveFibre L (mapOperation h))
      (coyoneda.obj (op c))))).map η) :=
  isIso_map_finish_of_hom hH hη hP ha hone e (fun G hG => hoff G fun v => (hG v).1) hc

end Universal

end SatakeTheory.Tori

end
