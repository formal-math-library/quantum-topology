import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SheafTensor
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TensorCocones
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportColimits
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TupleSheaves

/-!
# Tensor products of sheaves over a tuple keep colimits

The tensor product of sheaves on spaces over operations keeps small colimits of sheaves over a tuple
of colours in each factor.

## Main results

* `SatakeTheory.exists_isPointwiseTensorOf_colourSheaf`: the sheaves at the colours.
* `SatakeTheory.isColimitCocone_sheafTensor`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V K L : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)] (hV : leftFibrations (lift ω a))
  {Y : FactorisationOperad.{u + 1}} (τ : PointwiseTensor (moduleFamilyProj k))
  {s t T : L ⟶ (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1})}

/-- **The tensor product of two objects over a tuple** is, at each colour, that of the sheaves. -/
theorem exists_isPointwiseTensorOf_colourSheaf
    (hT : T ≫ Subcomplex.ι _ = lift s t ≫ fibrePair _ _ _ ≫ sheafTensor ω a τ) :
    ∃ u : L ⟶ sheavesOver ω a (.mk₀ Y),
      AreNaturallyEquivalent T (u ≫ toFibre _ _ _ (ComposableArrows.mk₀ Y)) ∧ ∀ r, ∃ x pr v,
        IsPointwiseTensorOf (Prestack.qcohProj (positionPrestack hV (.mk₀ Y) r))
          (fun j => ![s, t] j ≫ colourSheaf hV Y r) x pr (u ≫ positionSheaf hV (.mk₀ Y) r) v := by
  let σ₀ : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm Y
  let F : sheavesOver ω a (.mk₀ Y) ⟶ (fibre (sheafFamily.proj ω a) σ₀ : SSet.{u + 1}) :=
    toFibre _ _ _ (ComposableArrows.mk₀ Y)
  obtain ⟨u, hu, hr⟩ := exists_sheafTensor hV τ (σ₀ := .mk₀ Y) (s ≫ fromFibre Y) (t ≫ fromFibre Y)
  let Φ := fibrePairMap ((sheafTensor_proj ω a τ).trans pullback.condition) σ₀
  have hT' : T = lift s t ≫ Φ := (cancel_mono (Subcomplex.ι _)).1 (by
    rw [hT, Category.assoc, fibrePairMap_ι])
  have hF : ∀ f : L ⟶ sheavesOver ω a (.mk₀ Y),
      (f ≫ F) ≫ Subcomplex.ι _ = f ≫ toFamily _ _ _ (.mk₀ Y) := fun f => by
    rw [Category.assoc]
    exact congrArg (f ≫ ·) (Subcomplex.lift_ι _ _)
  have hu' : u ≫ F = lift ((s ≫ fromFibre Y) ≫ F) ((t ≫ fromFibre Y) ≫ F) ≫ Φ := by
    have h : ∀ f : L ⟶ sheavesOver ω a (.mk₀ Y),
        ((f ≫ F) ≫ Subcomplex.ι _) ≫ sheafFamily.proj ω a = SSet.const σ₀ := fun f => by
      rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
    refine (cancel_mono (Subcomplex.ι _)).1 ?_
    rw [Category.assoc (lift _ _), fibrePairMap_ι, ← Category.assoc (lift _ _),
      lift_fibrePair _ _ ((h _).trans (h _).symm)]
    simp only [hF] at h ⊢
    exact (hu ((h _).trans (h _).symm)).symm
  have : Quasicategory (fibre (sheafFamily.proj ω a) σ₀ : SSet.{u + 1}) :=
    (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  refine ⟨u, ?_, fun r => ?_⟩
  · change AreNaturallyEquivalent T (u ≫ F)
    rw [hT', hu']
    have h₀ : AreNaturallyEquivalent (fromFibre Y ≫ F) (𝟙 _) := fromFibre_toFibre Y
    have e : ∀ s : L ⟶ (fibre (sheafFamily.proj ω a) σ₀ : SSet.{u + 1}),
        AreNaturallyEquivalent s ((s ≫ fromFibre Y) ≫ F) := fun s => by
      have := h₀.symm.comp_left s
      rwa [Category.comp_id, ← Category.assoc] at this
    exact (Operators.areNaturallyEquivalent_lift (e s) (e t)).comp_right Φ
  · obtain ⟨x, pr, v, h⟩ := hr r
    have e : ![(s ≫ fromFibre Y) ≫ positionSheaf hV (.mk₀ Y) r,
        (t ≫ fromFibre Y) ≫ positionSheaf hV (.mk₀ Y) r] =
          fun j => ![s, t] j ≫ colourSheaf hV Y r := by
      funext j
      fin_cases j <;> exact Category.assoc _ _ _
    exact ⟨x, pr, v, e ▸ h⟩

include hV in
/-- **The tensor product of sheaves over a tuple keeps colimits** in one factor, when the other one
is constant up to equivalence. -/
theorem isColimitCocone_sheafTensor
    (hT : T ≫ Subcomplex.ι _ = lift s t ≫ fibrePair _ _ _ ≫ sheafTensor ω a τ)
    (hK : ∀ n, Small.{u} (K.obj n)) {D : K ⊗ Δ[1] ⟶ L} {d : L _⦋0⦌} (hD : ι₁ ≫ D = SSet.const d)
    (i : Fin 2) (hi : InfinityCat.IsColimitCocone (D ≫ ![s, t] i) ((![s, t] i).app _ d))
    (hj : ∀ j ≠ i, HasInvertibleLegs (D ≫ ![s, t] j)) :
    InfinityCat.IsColimitCocone (D ≫ T) (T.app _ d) := by
  obtain ⟨u, hE, hr⟩ := exists_isPointwiseTensorOf_colourSheaf hV τ hT
  have : Quasicategory (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) :=
    (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  have hD' := ι₁_comp_comp_eq_const u hD
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hE hD).2
    ((congrArg (InfinityCat.IsColimitCocone · _) (Category.assoc D u _)).mp ?_)
  have hQ := fun r => Prestack.quasicategory_qcoh (positionPrestack hV (.mk₀ Y) r)
  refine ((isEquivalence_toFibre_sheafFamily ω a Y).isColimitCocone_comp_iff hD').2
    (.of_isLimit_fan (isLimitPositionSheaf hV (.mk₀ Y)) hD' fun r => ?_)
  have := quasicategory_dgAlgebra k
  have := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (positionPrestack hV (.mk₀ Y) r)
  obtain ⟨x, pr, v, h⟩ := hr r
  have key := isColimitCocone_of_isPointwiseTensorOf
    (Prestack.isCompatibleWithColimitsOfShape_qcohProj_field _ K hK) h i hD
    (by
      rw [← Category.assoc]
      exact (preservesSmallColimits_iff.{u} _).1 (preservesSmallColimits_colourSheaf hV Y r) K hK
        _ _ hi) fun j hji => by
      rw [← Category.assoc]
      exact (hj j hji).comp _
  rwa [Category.assoc]

end SatakeTheory

end
