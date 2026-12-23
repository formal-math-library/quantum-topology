import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RepresentationJoins
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CurveAction

/-!
# Joins of sheaves near one point

The product of sheaves near one point, for several points, is the join of these sheaves in the
family of representations.

## Main result

* `MainEquivalence.exists_joinSteps_of_prod`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory AlgebraicGeometry SatakeTheory SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ}

/-- **The product of sheaves near one point** is their join. -/
theorem exists_joinSteps_of_prod
    {N : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {V : Fin (n + 1) → (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass N = ∏ j, pullbackClass (spreadDiagonal X W
      fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} n)) (sheafClass (V j))) :
    ∃ (x : ((truncation 2).obj (representationFamily X W)).HomotopyCategory)
      (θ : x ⟶ representationObject ((fromSpreadSheaves X W n).app _ N)),
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
        (joinSteps n (Equiv.refl _)) θ ∧
        ∀ j, ∃ χ : x ⟶ representationObject ((fromSpreadSheaves X W 0).app _ (V j)),
          (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
            (SatakeTheory.positionMap (steps (n + 1)) j) χ := by
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have := LanglandsSpectral.quasicategory_moduleBase k
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  obtain ⟨w, hw⟩ := exists_heckeColours (X := X) (W := W) (K := Δ[0]) (Y := steps (n + 1))
    (J := fun _ => Labels.{u} 0) (fun _ _ _ => trivial) (fun _ => rfl)
    (fun _ => Equiv.ulift.symm) fun i => SSet.const (V i)
  let l : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have cast {m : ℕ} {M : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
      {f : steps.{u + 1} (n + 1) ⟶ FactorisationOperad.single (heckeColour.{u} m)}
      (h : Carries (representationFamily.proj X W) f w (SSet.const M ≫ fromSpreadSheaves X W m)) :
      ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X W))
          (w.app _ l).1 ⟶ representationObject ((fromSpreadSheaves X W m).app _ M),
        (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian f φ := by
    have e : (SSet.const M ≫ fromSpreadSheaves X W m).app _ l = (fromSpreadSheaves X W m).app _ M :=
      congrArg ((fromSpreadSheaves X W m).app (op ⦋0⦌)) (InfinityCat.const_app_vertex M l)
    exact e ▸ h.exists_isStronglyCocartesian l
  obtain ⟨θ, hθ⟩ := cast (hw (f := joinSteps n (Equiv.refl _)) (N := SSet.const N)
    (φ := fun i _ => (⟨i⟩ : Labels.{u} n)) (fun i h j => rfl) (i₀ := id) strictMono_id
      (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩) (by
        simp only [SSet.const_comp]
        exact isTensorOfSheaves_of_prod (h.trans (Finset.prod_congr rfl fun i _ =>
          pullbackClass_sheafClass _ _))))
  refine ⟨_, θ, hθ, fun i => cast (hw (φ := fun _ => id) (fun a h j => ?_)
    (i₀ := fun _ : Fin 1 => i) (Subsingleton.strictMono _) (fun a => ?_) ?_)⟩
  · exact Subsingleton.elim (α := ULift (Fin 1)) _ _
  · exact ⟨fun h => ⟨0, (eq_of_positionIndex h).symm⟩, fun ⟨_, h⟩ => h ▸ positionIndex_self _ _⟩
  · simp only [SSet.const_comp, spreadDiagonal_id, Prestack.underlyingPullback_id]
    exact isTensorOfSheaves_one (areNaturallyEquivalent_refl _)

end MainEquivalence

end
