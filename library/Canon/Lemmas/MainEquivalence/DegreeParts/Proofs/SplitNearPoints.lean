import Canon.Lemmas.MainEquivalence.Zeros.Proofs.FunctionsNearTuples

/-!
# Maps to the functions of a degree at a point

The functions of an affine family over `V × T` near tuples of points have degrees. A map to those of
one degree, that splits where points of the tuples coincide, gives such a map over `V` at each point
of `T`.

## Main result

* `MainEquivalence.FunctionDegrees.exists_hom_nearPoint`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence
open SSet (hoObj)
open LanglandsTheory.RanTuples (Labels)
open scoped Simplicial

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W' V T : Prestack k} {f : W' ⟶ prod V T} {c : (SheafClasses T)ˣ}
  {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}

/-- **Maps to the functions of a degree at a point** of `T`, split where points coincide. -/
theorem FunctionDegrees.exists_hom_nearPoint (d : FunctionDegrees c β) (π : point k ⟶ T) {m : ℕ}
    {E : qcohHo.obj (op (spreadPrestack X (prod V T) (ULift.{u} (Fin (m + 1)))))}
    {μ : E ⟶ (d.sheaf m).obj} {a : SheafClasses (prod V T)}
    (hE : toSkeleton ((toSheafColours _).obj E) = spreadClass X fun _ => a)
    (hμ : ∀ {κ : Type u} [Finite κ] {q : ULift.{u} (Fin (m + 1)) → κ}, Function.Surjective q →
      IsSplitEpi ((sheafPullback (distinctSpreadInclusion X (prod V T) κ ≫
        spreadDiagonal X (prod V T) q)).map μ)) :
    ∃ (N N' : (QCoh (spreadPrestack X V (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
      (ν : hoObj N ⟶ hoObj N'),
      Prestack.sheafClass N =
        spreadClass X (fun _ => pullbackClass (prod.lift (𝟙 V) (toPoint V ≫ π)) a) ∧
      Prestack.sheafClass N' = toSkeleton (d.nearPoint π m).obj ∧
      ∀ {r : ℕ} {q : Fin (m + 1) → Fin (r + 1)}, Function.Surjective q →
        IsSplitEpi ((sheafPullback (distinctSpreadInclusion X V _ ≫
          spreadDiagonal X V fun i : Labels.{u} m => (⟨q i.down⟩ : Labels.{u} r))).map ν) := by
  let i := prod.lift (𝟙 V) (toPoint V ≫ π)
  let I := spreadMap X i (ULift.{u} (Fin (m + 1)))
  refine ⟨((sheafPullback I).obj E).as.as, ((sheafPullback I).obj (d.sheaf m).obj).as.as,
    (sheafPullback I).map μ, ?_, ?_, fun {r q} hq => ?_⟩
  · refine (Tori.toSkeleton_colourPullback I ((toSheafColours _).obj E)).trans
      ((congrArg (pullbackClass I) hE).trans ?_)
    rw [spreadClass, spreadClass, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, spreadMap_entryValue]
  · rfl
  · let q' (i : Labels.{u} m) : Labels.{u} r := ⟨q i.down⟩
    have hq' : Function.Surjective q' := fun y => (hq y.down).elim fun x hx =>
      ⟨⟨x⟩, ULift.down_injective hx⟩
    have e := (sheafPullback_of_comp (stratum_spreadMap X i q')).trans
      (sheafPullback_of_comp rfl).symm
    have := hμ hq'
    have h : IsSplitEpi ((sheafPullback I ⋙ sheafPullback
        (distinctSpreadInclusion X V _ ≫ spreadDiagonal X V q')).map μ) := by
      rw [e, Functor.comp_map]
      infer_instance
    exact h

end MainEquivalence

end
