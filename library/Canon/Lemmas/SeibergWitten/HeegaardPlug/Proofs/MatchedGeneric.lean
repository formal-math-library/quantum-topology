/-
An admissible diagram has the homology of a generic one.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.GuardedFinger
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.IsotopicMatched
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.StageEnds
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleIsotopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.GenericDiagram
import Canon.Lemmas.Sutured.Moves.Transport

/-!
# Generic diagrams with the homology of a given one

Winding the upper circles of a diagram that is admissible for one structure makes it admissible, and
another complex structure on the surface makes it generic.  Isotopies keep the homology.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isGenericDiagram_haveMatchedHomologies`
-/

open FloerTheory FloerAnalysis FloerAnalysis.MOV HeegaardFloer Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

/-- A diagram over an admissible stage is admissible. -/
private theorem isAdmissible_of_isDiagramOverStage {M : Canon.ClosedOrientedManifold 3}
    {D : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} {A : Stage M}
    (h : IsDiagramOverStage D A) (hA : A.diagram.IsAdmissible) : D.IsAdmissible := by
  obtain ⟨-, h1, h2, hl, hu, hw⟩ := h
  have : Nonempty (Fin A.diagram.k) := ⟨Fin.cast A.k_eq_one.symm 0⟩
  have key := (Manifold3.isAdmissibleDiagram_image_iff A.placed.isEmbedding (S := univ)
    (b := range A.diagram.w) (α := A.diagram.lower) (β := A.diagram.upper)).2 hA
  rw [image_univ, A.placed.range_eq, A.isOpen_side.frontier_eq, ← range_comp,
    show A.map ∘ A.diagram.w = fun _ => D.inclusion D.basepoint from funext hw, range_const] at key
  have hc {n m : ℕ} {a : Fin n → Circle → M.carrier} {b : Fin m → Circle → M.carrier}
      (h : (range fun i => range (a i)) = range fun i => range (b i)) :
      Manifold3.circleSet a = Manifold3.circleSet b := by
    rw [Manifold3.circleSet, Manifold3.circleSet, ← sUnion_range, ← sUnion_range, h]
  rw [AnalyticDiagram.IsAdmissible, h1, h2]
  exact Sutured.isAdmissibleDiagram_congr (hc hl) (hc hu) key

private theorem exists_isGenericDiagram_aux {M : Canon.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {f : Flavour} {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {D : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} (hD : 0 < D.genus)
    (hs : D.IsAdmissibleFor f s) :
    ∃ E : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation),
      IsGenericDiagram E ∧ HaveMatchedHomologies D E f s := by
  obtain ⟨A, hA, hDA, -⟩ := exists_stage_isDiagramOverStage D hD
  obtain ⟨b, hb, g, -, hg, -⟩ := (Stage.hasPartners_isStronglyAdmissibleFor
    (_root_.Manifold.Orientation.ofOther M.orientation) s).upper A hA A.diagram.lower
      A.diagram.lower A.diagram.upper finite_empty rfl
      (by simpa using (Stage.isSystemPair_self A).lower)
      (by simpa using (Stage.isSystemPair_self A).lower)
      (by simpa using (Stage.isSystemPair_self A).upper)
      A.boundsIn_lower A.boundsIn_lower A.boundsIn_upper
  rw [union_empty] at hb
  have h : StageMatched f s A g.stage := stageMatched_of_isotopic_of_guardedFingers
    (o := _root_.Manifold.Orientation.ofOther M.orientation)
    (fun _ hC => isGuardedFingerInvariant_stageMatched hC) A _ _ _ _ (Stage.isSystemPair_self A) g
    ((hDA.isAdmissibleFor_iff hA).1 hs) (hg.isAdmissibleFor f)
    ((Stage.isSystemPair_self A).lower.isSmoothCircleIsotopy rfl) hb
  obtain ⟨X, hX⟩ := exists_isDiagramOverStage g.stage hg.1
  obtain ⟨E, e, hE, hXE⟩ := exists_isGenericDiagram_over X hX.genus_pos
    (isAdmissible_of_isDiagramOverStage hX hg.2.1)
  have hEB : IsDiagramOverStage E g.stage := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hX
    have he {n m : ℕ} {a : Fin n → Circle → X.Surface} {b : Fin m → Circle → E.Surface}
        (h : (range fun i => range (e ∘ a i)) = range (range ∘ b)) :
        (range fun i => range (E.inclusion ∘ b i)) = range fun i => range (X.inclusion ∘ a i) := by
      have h' := congrArg (image (image E.inclusion)) h
      rw [← range_comp, ← range_comp] at h'
      simpa only [Function.comp_def, ← range_comp, hXE.inclusion_apply] using h'.symm
    exact ⟨hXE.genus_eq.trans h1, hXE.lowerBody_eq.trans h2, hXE.upperBody_eq.trans h3,
      (he hXE.range_lower).trans h4, (he hXE.range_upper).trans h5, fun m => by
        rw [h6, ← hXE.apply_basepoint, hXE.inclusion_apply]⟩
  exact ⟨E, hE, (haveMatchedHomologies_of_stageMatched hs
    ((hEB.isAdmissibleFor_iff hg.1).2 (hg.isAdmissibleFor f)) hDA hEB h).1⟩

/-- **A generic diagram** with the homology of a given one. -/
theorem exists_isGenericDiagram_haveMatchedHomologies {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : _root_.Manifold.Orientation (𝓡 3) Y} {f : Flavour}
    {s : _root_.Manifold.VectorFieldClass (𝓡 3) Y} {D : AnalyticDiagram o} (hD : 0 < D.genus)
    (hs : D.IsAdmissibleFor f s) :
    ∃ E : AnalyticDiagram o, IsGenericDiagram E ∧ HaveMatchedHomologies D E f s :=
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace Y)
  exists_isGenericDiagram_aux (M := M) hD hs

end SeibergWitten.HeegaardPlug
