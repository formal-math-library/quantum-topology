import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedCells
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Reading

/-!
# Attached cells read along shapes

Let maps `a k` attach a diagram `D` along `O` to a diagram `S`.  This is seen on shapes with other
indices, whenever the maps out of `D` and those out of `O` are the maps out of a shape and of a part
of it.

## Main results

* `Supplements.areAttached_iff_isJointPullback`: attached cells as a joint pullback.
* `Supplements.areAttached_iff_isGeneratedAlong`: attached cells read along shapes.
-/

open CategoryTheory Limits HigherCat
open CobordismLow.Local CobordismSingularities
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace Supplements

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {S S' D O : Diagram N}
  {r : S ⟶ S'} [Mono r] {i : O ⟶ D} {K : Type} {a : K → (D ⟶ S')} {s : K → (O ⟶ S)}

/-- Maps attach cells when a theory on the whole is one on the part with extensions to the cells. -/
theorem areAttached_iff_isJointPullback (hs : ∀ k, s k ≫ r = i ≫ a k) :
    AreAttached C r i a ↔ IsJointPullback (mapSpace.precomp r (model C))
      (fun k => mapSpace.precomp (a k) (model C)) (fun k => mapSpace.precomp (s k) (model C))
        fun _ => mapSpace.precomp i (model C) := by
  have : IsIso (mapSpaceSigma (fun _ : K => O) (model C)) := isIso_mapSpace_sigma _ _
  have : IsIso (mapSpaceSigma (fun _ : K => D) (model C)) := isIso_mapSpace_sigma _ _
  have hP := (Pullback.isHomotopyPullback_iff_of_isWeakEquivalence_right
    (mapSpaceSigma (fun _ : K => D) (model C))
      (mapSpace.precomp (sigmaMap fun _ : K => i) (model C))
        (Limits.Pi.map fun _ => mapSpace.precomp i (model C))
          (isWeakEquivalence_of_isIso (mapSpaceSigma (fun _ : K => O) (model C)))).2
    ⟨(precomp_sigmaMap_mapSpaceSigma _ _).symm, isWeakEquivalence_of_isIso _⟩
  have w : mapSpace.precomp (sigmaDesc a) (model C) ≫ mapSpace.precomp (sigmaMap fun _ => i) _ =
      mapSpace.precomp r _ ≫ mapSpace.precomp (sigmaDesc s) _ :=
    precomp_comm (sigma_hom_ext fun k => (hs k).symm) _
  have h₁ : mapSpace.precomp (sigmaDesc a) (model C) ≫ mapSpaceSigma (fun _ : K => D) (model C) =
      Pi.lift fun k => mapSpace.precomp (a k) (model C) :=
    Pi.hom_ext _ _ fun k => by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π, ← Canon.mapSpace.precomp_comp, sigmaι_desc]
  have h₂ : mapSpace.precomp (sigmaDesc s) (model C) ≫ mapSpaceSigma (fun _ : K => O) (model C) =
      Pi.lift fun k => mapSpace.precomp (s k) (model C) :=
    Pi.hom_ext _ _ fun k => by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π, ← Canon.mapSpace.precomp_comp, sigmaι_desc]
  have h := Pullback.isHomotopyPullback_paste_iff hP w
  rw [h₁, h₂] at h
  exact ⟨fun hA => h.1 (hA.isCocartesianFor hs).flip,
    fun hJ => ⟨s, hs, isCocartesianFor_flip_iff.1 (h.2 hJ)⟩⟩

variable {I : Type} [SmallCategory I] {φ : I ⥤ Index N} {O' X : I ⥤ SSet.{0}} {Y : I ⥤ SSet.{0}}
  {η : φ ⋙ model C ⟶ Y}

/-- **Attached cells along shapes.**  When maps out of `D` and `O` are maps out of a shape and of a
part of it, the maps `a k` attach `D` along `O` exactly when they generate along the shape. -/
theorem areAttached_iff_isGeneratedAlong (hC : IsTarget C) (hY : IsInjectivelyFibrant Y)
    {j : O' ⟶ X} {x : X ⟶ φ ⋙ D} {p : O' ⟶ φ ⋙ O} (w : j ≫ x = p ≫ Functor.whiskerLeft φ i)
    (hx : IsWeakEquivalence (readAlong η x)) (hp : IsWeakEquivalence (readAlong η p))
    (hs : ∀ k, s k ≫ r = i ≫ a k) :
    AreAttached C r i a ↔ IsGeneratedAlong η r j (fun k => x ≫ Functor.whiskerLeft φ (a k))
      fun k => p ≫ Functor.whiskerLeft φ (s k) := by
  have := kanComplex_mapSpace_model hC D
  have := kanComplex_mapSpace_model hC O
  have := Canon.mapSpace.kanComplex (X := X) hY
  have := Canon.mapSpace.kanComplex (X := O') hY
  rw [areAttached_iff_isJointPullback hs]
  simp only [IsGeneratedAlong, ← precomp_readAlong]
  exact isJointPullback_comp_iff (fun _ =>
    (Pullback.isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ hp).2 ⟨readAlong_comm w, hx⟩)
    fun k => precomp_comm (hs k).symm _

end Supplements
