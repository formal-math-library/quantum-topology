import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.TupleTransport
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.StepFunctor
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.Exists
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.IsTwist
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.TwistedKernel
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions

/-!
# The kernel of a torus along chains

Let one Hecke colour act on bundles of a split torus at one label, by modifications that shift the
degrees by a cocharacter.  Along these chains the kernel of the transform of the torus changes by
the universal local system at the label and by given line bundles on the curve.

## Main results

* `SatakeTheory.Tori.isStep_oneLabel`, `SatakeTheory.Tori.stepFunctor_heckePoint`: the modification of a
  chain at one label.
* `SatakeTheory.Tori.exists_chainKernel`: the kernel with given factors along chains.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  InfinityCat.SymmetricMonoidalInfinityCategory AlgebraicGeometry
  AlgebraicGeometry.TrivialisedTorsor DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard LanglandsTheory.CrystalPoint LanglandsTheory.Hecke
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.Tori

/-- In the action of one colour at one label this colour acts there. -/
theorem isStep_oneLabel {s : ℕ} (j : Fin s) :
    IsStep (ρ := mapOperation (colourAction.{u + 1} 0 fun _ => j)) fun _ : PUnit.{u + 1} => j where
  exists_actingInputs := by
    obtain ⟨a, ha, h⟩ := (isStep_colourAction.{u} fun _ : Fin 1 => j).exists_actingInputs
    exact ⟨a, ha, fun i => (h i).trans ⟨fun ⟨_, hi⟩ => ⟨⟨⟩, hi⟩, fun ⟨_, hi⟩ => ⟨⟨0⟩, hi⟩⟩⟩

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : ClassicalPrestack k}
  {I J : Type u} (T : V.toBasedCategory ⥤ᵇ (pointsStack X I).toBasedCategory) (i : I)

/-- A class on tuples with one label, at an entry of other tuples. -/
theorem pullbackClass_constantTuple [CharZero k] [Unique J] {S : Prestack k} (p : S ⟶ V.deRham)
    (c : SheafClasses (tuplesDeRham X J)) :
    pullbackClass (p ≫ ClassicalPrestack.deRhamMap (T.comp (tupleEntry X i)))
        (pullbackClass (ClassicalPrestack.deRhamMap (constantTuple X J) ≫ stackTuples X J) c) =
      pullbackClass (p ≫ ClassicalPrestack.deRhamMap T ≫ stackTuples X I)
        (pullbackClass (tuplesDiagonal X fun _ : J => i) c) := by
  have h : ClassicalPrestack.deRhamMap (T.comp (tupleEntry X i)) ≫
      ClassicalPrestack.deRhamMap (constantTuple X J) ≫ stackTuples X J =
        (ClassicalPrestack.deRhamMap T ≫ stackTuples X I) ≫ tuplesDiagonal X fun _ : J => i :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ stackTuples X J)
      ((deRhamMap_comp_eq (T.comp (tupleEntry X i)) (constantTuple X J)).trans
        (deRhamMap_comp_eq T (pointsStackMap X fun _ : J => i)).symm)).trans
          ((Category.assoc _ _ _).trans ((congrArg (ClassicalPrestack.deRhamMap T ≫ ·)
            (pointsStackMap_stackTuples X fun _ : J => i)).trans (Category.assoc _ _ _).symm)))
  exact (pullbackClass_pullbackClass _ _ _).trans ((congrArg (fun f => pullbackClass f c)
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) h).trans (Category.assoc _ _ _).symm))).trans
      (pullbackClass_pullbackClass _ _ _).symm)

/-- The entry of a tuple over animated algebras. -/
theorem deRhamMap_comp_tupleEntry : ClassicalPrestack.deRhamMap (T.comp (tupleEntry X i)) =
    (ClassicalPrestack.deRhamMap T ≫ stackTuples X I) ≫ entryPoint X i :=
  (deRhamMap_comp_eq T (tupleEntry X i)).symm.trans
    ((congrArg (ClassicalPrestack.deRhamMap T ≫ ·) (stackTuples_entryPoint X i).symm).trans
      (Category.assoc _ _ _).symm)

/-- The class of a local system at an entry of a tuple. -/
theorem pullbackClass_valueAtPoint [CharZero k] {W S : Prestack k} (a : S ⟶ tuplesDeRham X I)
    (c : SheafClasses W) :
    pullbackClass (prod.map (𝟙 (localSystems X W)) a) (pullbackClass (valueAtPoint X W i) c) =
      pullbackClass (prod.map (𝟙 _) (a ≫ entryPoint X i) ≫ universalMap X W) c := by
  refine (pullbackClass_pullbackClass _ _ _).trans (congrArg (fun f => pullbackClass f c) ?_)
  have h : valueAtPoint X W i =
      prod.map (𝟙 (localSystems X W)) (entryPoint X i) ≫ universalMap X W :=
    restrictToTuple_entryValue ..
  exact (congrArg (prod.map (𝟙 (localSystems X W)) a ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ universalMap X W) (prod.map_id_comp ..)))

end Points

/-- The point of the modification of a chain by a colour with one label is that of the label. -/
theorem stepFunctor_heckePoint {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {ρ : ModuleOperation.{u + 1}} {j : Fin ρ.tgt.size} (h : IsStep fun _ : PUnit.{u + 1} => j) :
    (stepFunctor X H h).comp (heckePoint X (hopfGroup k H)) =
      (ModuleFibre.tupleFunctor X (hopfGroup k H) ρ).comp (tupleEntry X (ULift.up j)) :=
  rfl

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k H Hd : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd] [HopfAlgebra k Hd]
  {BG Z : Prestack k} {r : ℕ} {η : classifyingPoints k Hd ⟶ BG.obj}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **The kernel of a torus along chains.** Let `τ i` be classes of line bundles on the curve, one
for each coordinate. There is a kernel with an invertible transform, trivial at the trivial bundle,
with the following property. Along chains by which a colour acts at the label `j` and which shift
the degrees by `-μ`, its value at the last bundle times the local system at `j`, in the
representation `μ` of the dual torus, is its value at the first bundle times the product of the
`τ i` at `j`, to the powers `μ i`. -/
theorem exists_chainKernel [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hM : IsGeneratingLineBundle Z M) {D : OffDiagonal X (multiplicativeGroup k)}
    (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (hm' : IsGroupTensorMap m)
    {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hQ : HasPoincareLaws M (D.pointFunctor.comp (bunLineMap X)) m Q)
    (hW : IsPerfectArtinStack (localSystems X Z)) (hQ' : IsTransformKernel hq Q)
    (hη : IsClassifyingStack k Hd η) (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {f : Fin r → (BG ⟶ Z)}
    (hf : ∀ i, IsInducedClassifyingMap (coordinate ed i) η ζ (f i)) {g : (SheafClasses Z)ˣ}
    (hg : g.val = sheafClass M)
    {N : Fin r → (QCoh (tuplesDeRham X (ULift.{u} (Fin 1))) : SSet.{u + 1}) _⦋0⦌}
    (hN : ∀ i, IsLineBundle _ (N i))
    {τ : Fin r → (SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1))))ˣ}
    (hτ : ∀ i, (τ i).val = sheafClass (N i)) :
    ∃ K : (QCoh (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham) :
        SSet.{u + 1}) _⦋0⦌, IsLineBundle _ K ∧ IsTransformKernel hq K ∧
      (∀ s : point k ⟶ (ClassicalPrestack.base k).deRham,
        pullbackClass (prod.lift (𝟙 (localSystems X BG)) (toPoint (localSystems X BG) ≫
          s ≫ ClassicalPrestack.deRhamMap (trivialBundle X (hopfGroup k H)))) (sheafClass K) = 1) ∧
      ∀ {s : ℕ} {j : Fin s} {μ l : Fin r → ℤ} (_ : ∀ i, l i = -μ i) {V : ClassicalPrestack k}
        {F : V.toBasedCategory ⥤ᵇ (curveFibre X (hopfGroup k H)
          (mapOperation (colourAction.{u + 1} 0 fun _ => j))).toBasedCategory}
        (_ : ∀ v, _root_.IsReduced (V.p.obj v) → ∃ d,
          HasDegrees (coordinate e) d ((cutFunctor (GlobalCut.start _)).obj (F.obj v)) ∧
            HasDegrees (coordinate e) (d + l) ((cutFunctor (finish _)).obj (F.obj v))),
        pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
            (F.comp (cutFunctor (GlobalCut.start _))))) (sheafClass K) *
          pullbackClass (prod.snd (localSystems X BG) V.deRham ≫ ClassicalPrestack.deRhamMap
            (F.comp (ModuleFibre.tupleFunctor X _ _)) ≫ stackTuples X _)
              (pullbackClass (tuplesDiagonal X fun _ : ULift.{u} (Fin 1) => ULift.up j)
                (∏ i, τ i ^ μ i).val) =
        pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
            (F.comp (cutFunctor (finish _))))) (sheafClass K) *
          pullbackClass (prod.map (𝟙 _) (ClassicalPrestack.deRhamMap
            (F.comp (ModuleFibre.tupleFunctor X _ _)) ≫ stackTuples X _))
              (pullbackClass (valueAtPoint X BG (ULift.up j))
                (∏ i, Units.map (pullbackClass (f i)) (g ^ μ i)).val) := by
  have := isCommMonObj_hopfGroup e
  let c : schemeDeRham X ⟶ tuplesDeRham X (ULift.{u} (Fin 1)) :=
    ClassicalPrestack.deRhamMap (constantTuple X (ULift.{u} (Fin 1))) ≫ stackTuples X _
  obtain ⟨K, h₁, h₂, h₃, hK⟩ := exists_twistedKernel (hq := hq) hζ hM hm hm' hQ hW hQ' hη ed e hf hg
    (fun i => (hN i).pullback c) (τ := fun i => Units.map (pullbackClass c) (τ i)) fun i => by
      rw [Units.coe_map, ← pullbackClass_sheafClass, ← hτ]
  refine ⟨K, h₁, h₂, h₃, ?_⟩
  intro s j μ l hl V F hF
  obtain ⟨q, hq₁, hq₂⟩ := exists_cocharacter e l
  let h := F.comp (stepFunctor X H (isStep_oneLabel j))
  have key := hK (l := q) (μ := μ) (fun i => by rw [hq₂, hl]) (h := h) (fun v hv => by
    obtain ⟨d, hd, hd'⟩ := hF v hv
    have hA : _root_.IsReduced ((heckeStack X (hopfGroup k H) PUnit.{u + 1}).p.obj (h.obj v)) :=
      (h.w_obj v).symm ▸ hv
    exact isTwist_of_hasDegrees hD e (lift_id_one_translation q) (n := l) (fun i =>
      (lift_one_id_translation_assoc q _).trans (hq₂ i)) (A := h.obj v) hA hd hd')
  let t := F.comp (ModuleFibre.tupleFunctor X (hopfGroup k H) _)
  have k₁ : h.comp (heckeSource X (hopfGroup k H) PUnit.{u + 1}) =
      F.comp (cutFunctor (GlobalCut.start _)) :=
    (BasedFunctor.comp_assoc F (stepFunctor X H (isStep_oneLabel j)) _).trans
      (congrArg F.comp (toHecke_source _ _ _))
  have k₂ : h.comp (heckeModified X (hopfGroup k H) PUnit.{u + 1}) =
      F.comp (cutFunctor (finish _)) :=
    (BasedFunctor.comp_assoc F (stepFunctor X H (isStep_oneLabel j)) _).trans
      (congrArg F.comp (toHecke_modified _ _ _))
  have k₃ : h.comp (heckePoint X (hopfGroup k H)) = t.comp (tupleEntry X (ULift.up j)) :=
    (BasedFunctor.comp_assoc F (stepFunctor X H (isStep_oneLabel j)) _).trans
      ((congrArg F.comp (stepFunctor_heckePoint (isStep_oneLabel j))).trans
        (BasedFunctor.comp_assoc F _ _).symm)
  rw [k₁, k₂, k₃] at key
  have e₁ : ∏ i, Units.map (pullbackClass c) (τ i) ^ μ i =
      Units.map (pullbackClass c) (∏ i, τ i ^ μ i) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => (map_zpow _ _ _).symm
  have e₂ := pullbackClass_constantTuple t (ULift.up j) (prod.snd (localSystems X BG) V.deRham)
    (∏ i, τ i ^ μ i).val
  have e₃ := (pullbackClass_valueAtPoint (ULift.up j) (ClassicalPrestack.deRhamMap t ≫
    stackTuples X _) (∏ i, Units.map (pullbackClass (f i)) (g ^ μ i)).val).trans
      (congrArg (fun a => pullbackClass (prod.map (𝟙 _) a ≫ universalMap X BG) _)
        (deRhamMap_comp_tupleEntry t (ULift.up j)).symm)
  rw [e₁] at key
  exact (congrArg (_ * ·) e₂.symm).trans (key.trans (congrArg (_ * ·) e₃.symm))

end SatakeTheory.Tori

end
