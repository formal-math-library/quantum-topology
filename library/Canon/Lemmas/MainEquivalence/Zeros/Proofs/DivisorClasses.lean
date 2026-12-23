import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Colours
import Canon.Lemmas.MainEquivalence.Zeros.DivisorSums
import Canon.Lemmas.MainEquivalence.Zeros.PointLines
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorTuples
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.CharacterClass

/-!
# A Poincaré bundle at the lines of divisors

A Poincaré bundle takes the line of a single point to the value of the universal local system at the
point, and a tensor product of lines to the product of its values. The line of a divisor with the
points `x i` is the tensor product of the lines of the points, so the bundle takes it to the product
of the values at the `x i`.

## Main definitions

* `MainEquivalence.divisorClass`: the value of a sheaf at the lines of divisors.

## Main results

* `MainEquivalence.divisorClass_mul`, `divisorClass_of_isEmpty`, `divisorClass_point`: the values of
  a Poincaré bundle at a sum of divisors, at the empty divisor and at a single point.
* `MainEquivalence.divisorClass_eq_prod`: the value at a divisor is a product over its points.
* `MainEquivalence.pullbackClass_divisorOfTuple`: the same on the de Rham prestack of the tuples.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Simplicial
open DerivedGeometry ClassicalLanglands InfinityCat LanglandsTheory LanglandsTheory.BunPicard
open LanglandsSpectral LanglandsStatement SatakeTheory.Tori

namespace MainEquivalence

attribute [local instance] isAffineHom_tensorObj flat_tensorObj flat_hopfGroup isMonHom_one
  locallyOfFinitePresentation_tensorObj locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Z W : Prestack k} {ι κ κ₁ κ₂ : Type u} [Fintype κ] [Fintype κ₁]
  [Fintype κ₂] (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ localSystems X Z)
  (P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌) (T : W ⟶ (pointsStack X ι).deRham)

/-- The value of a sheaf at the lines of the divisors with the points `x (j a)`, where `x` is the
tuple of points given by `T`. -/
abbrev divisorClass (j : κ → ι) :=
  familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap
    (((pointsStackMap X j).comp (divisorMap X κ)).comp (bunLineMap X)))

variable {P} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- A Poincaré bundle takes a sum of two divisors to the product of its values. -/
theorem divisorClass_mul (hP : HasPoincareLaws L a m P) (hm : IsGroupTensorMap m) {j : κ → ι}
    {j₁ : κ₁ → ι} {j₂ : κ₂ → ι}
    (hj : ∀ {S : Over (Spec (CommRingCat.of k))} (x : ι → (S ⟶ X)),
      graphsIdeal (x ∘ j) = graphsIdeal (x ∘ j₁) * graphsIdeal (x ∘ j₂)) :
    divisorClass hW h P T j = divisorClass hW h P T j₁ * divisorClass hW h P T j₂ := by
  obtain ⟨α₁⟩ := nonempty_hom_divisorPair_fst X j₁ j₂
  obtain ⟨α₂⟩ := nonempty_hom_divisorPair_snd X j₁ j₂
  obtain ⟨α⟩ := nonempty_hom_divisorPair_mul X j₁ j₂ hj
  have e {F G : (pointsStack X ι).toBasedCategory ⥤ᵇ (bunStack X (lineUnits k)).toBasedCategory}
      (α : F ⟶ G) :=
    familyClass_deRhamMap_eq (P := P) hW h T (BasedCategory.whiskerRight α (bunLineMap X))
  exact (e α).trans ((familyClassAt_mul hW h T (divisorPair X j₁ j₂) hP hm (fst _ _) (snd _ _)
    (by rw [lift_fst_snd, Category.id_comp])).trans (congrArg₂ (· * ·) (e α₁).symm (e α₂).symm))

/-- A Poincaré bundle takes the divisor with no points to the unit. -/
theorem divisorClass_of_isEmpty (hP : HasPoincareLaws L a m P) (hm : IsGroupTensorMap m)
    [IsEmpty κ] (j : κ → ι) : divisorClass hW h P T j = 1 :=
  ((hP.1.pullback (Prestack.prod.lift h _)).isUnit_toSkeleton hW).mul_eq_left.1
    (divisorClass_mul hW h T hP hm (j := j) (j₁ := j) (j₂ := j)
      fun x => by simp [graphsIdeal]).symm

/-- A Poincaré bundle takes a divisor with one point to the value of the universal local system at
the point. -/
theorem divisorClass_point
    (hP : HasPoincareLaws L (((singleTuple X).comp (divisorMap X PUnit)).comp (bunLineMap X)) m P)
    (i : ι) : divisorClass hW h P T (fun _ : PUnit.{u + 1} => i) =
      universalClass hW L h (T ≫ ClassicalPrestack.deRhamMap (tupleEntry X i)) := by
  have e₀ : (tupleEntry X i).comp (singleTuple X) =
      pointsStackMap X fun _ : PUnit.{u + 1} => i := rfl
  have e : ((pointsStackMap X fun _ : PUnit.{u + 1} => i).comp (divisorMap X PUnit)).comp
      (bunLineMap X) = (tupleEntry X i).comp
        (((singleTuple X).comp (divisorMap X PUnit)).comp (bunLineMap X)) := by
    rw [← e₀, BasedFunctor.comp_assoc, BasedFunctor.comp_assoc, BasedFunctor.comp_assoc]
  exact (congrArg (fun F => familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap F)) e).trans
    ((congrArg (familyClass hW h P) (deRhamMap_comp_assoc T _ _)).trans
      (familyClass_abelJacobi hP hW h _))

/-- **The value of a Poincaré bundle at the line of a divisor** is the product of the values of the
universal local system at its points. -/
theorem divisorClass_eq_prod
    (hP : HasPoincareLaws L (((singleTuple X).comp (divisorMap X PUnit)).comp (bunLineMap X)) m P)
    (hm : IsGroupTensorMap m) (j : κ → ι) : divisorClass hW h P T j =
      ∏ a, universalClass hW L h (T ≫ ClassicalPrestack.deRhamMap (tupleEntry X (j a))) := by
  refine Fintype.induction_empty_option (P := fun κ [Fintype κ] => ∀ j : κ → ι,
    divisorClass hW h P T j = ∏ a, universalClass hW L h
      (T ≫ ClassicalPrestack.deRhamMap (tupleEntry X (j a)))) (fun α β _ e ih j => ?_)
    (fun j => ?_) (fun α _ ih j => ?_) κ j
  · let _ := Fintype.ofEquiv β e.symm
    have hj := divisorClass_mul hW h T hP hm (j := j) (j₁ := j ∘ e) (j₂ := PEmpty.elim) fun x =>
      (e.prod_comp fun b => (Limits.pullback.lift (x (j b)).left (𝟙 _) (by simp)).ker).symm.trans
        (mul_one _).symm
    refine hj.trans ((congrArg _ (divisorClass_of_isEmpty hW h T hP hm _)).trans
      ((mul_one _).trans ((ih _).trans ?_)))
    exact e.prod_comp fun b => universalClass hW L h
      (T ≫ ClassicalPrestack.deRhamMap (tupleEntry X (j b)))
  · exact divisorClass_of_isEmpty hW h T hP hm j
  · have hj := divisorClass_mul hW h T hP hm (j := j) (j₁ := fun _ : PUnit.{u + 1} => j none)
      (j₂ := fun b => j (some b)) fun x => graphsIdeal_option X fun b => x (j b)
    rw [hj, ih, Fintype.prod_option, divisorClass_point hW h T hP]

open DerivedGeometry.Prestack SatakeTheory.MainEquivalence in
/-- **A Poincaré bundle at the lines of divisors**, over the de Rham prestack of the tuples of
points. -/
theorem pullbackClass_divisorOfTuple
    (hP : HasPoincareLaws L (((singleTuple X).comp (divisorMap X PUnit)).comp (bunLineMap X)) m P)
    (hm : IsGroupTensorMap m) (κ : Type u) [Fintype κ] :
    pullbackClass (prod.map (𝟙 (localSystems X Z))
        (divisorOfTuple X κ ≫ ClassicalPrestack.deRhamMap (bunLineMap X))) (sheafClass P) =
      valuesClass (universalMap X Z) fun _ : κ => sheafClass L := by
  have := SatakeTheory.isIso_stackTuples X κ
  have hfst {T T' : Prestack k} (g : prod (localSystems X Z) T ⟶ T') :
      prod.lift (prod.fst _ _ ≫ 𝟙 (localSystems X Z)) g = prod.lift (prod.fst _ _) g := by
    rw [Category.comp_id]
  have h₁ : pullbackClass (prod.map (𝟙 (localSystems X Z)) (ClassicalPrestack.deRhamMap
      ((divisorMap X κ).comp (bunLineMap X)))) (sheafClass P) =
        ∏ a, pullbackClass (prod.map (𝟙 (localSystems X Z))
          (ClassicalPrestack.deRhamMap (tupleEntry X a)) ≫ universalMap X Z) (sheafClass L) := by
    refine (congrArg (fun f => pullbackClass f (sheafClass P)) (hfst _)).trans
      ((pullbackClass_sheafClass _ P).trans ((divisorClass_eq_prod (isSymmetricMonoidal_qcoh _)
        (prod.fst _ _) (prod.snd _ _) hP hm id).trans (Finset.prod_congr rfl fun a _ => ?_)))
    refine (pullbackClass_sheafClass _ L).symm.trans ?_
    exact congrArg (fun f => pullbackClass (f ≫ universalMap X Z) (sheafClass L)) (hfst _).symm
  have h₂ {Y Y' : Prestack k} (f : tuplesDeRham X κ ⟶ Y) (g : Y ⟶ Y') :
      prod.map (𝟙 (localSystems X Z)) f ≫ prod.map (𝟙 _) g = prod.map (𝟙 _) (f ≫ g) := by
    rw [prod.map_map, Category.id_comp]
  have h₃ : divisorOfTuple X κ ≫ ClassicalPrestack.deRhamMap (bunLineMap X) =
      inv (SatakeTheory.stackTuples X κ) ≫
        ClassicalPrestack.deRhamMap ((divisorMap X κ).comp (bunLineMap X)) := by
    rw [divisorOfTuple, Category.assoc, ← deRhamMap_comp']
  rw [h₃, ← h₂, ← pullbackClass_pullbackClass, h₁, map_prod]
  refine Finset.prod_congr rfl fun a _ => (pullbackClass_pullbackClass _ _ _).trans
    (congrArg (fun f => pullbackClass f (sheafClass L)) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ universalMap X Z) ((h₂ _ _).trans
    (congrArg (prod.map _) ((IsIso.inv_comp_eq _).2 (stackTuples_entryPoint X a).symm))))

end MainEquivalence

end
