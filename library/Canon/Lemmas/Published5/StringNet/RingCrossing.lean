import Canon.Lemmas.BordismPresentation.StringNet.Reversed
import Canon.Lemmas.Published5.StringNet.CrossingGraph
import Canon.Lemmas.Published5.StringNet.RingCross
import Canon.Lemmas.Published5.StringNet.StackLegs

/-!
# The crossing on the annulus in a ring round a marked point

The strand down the annulus and the loop around it, squeezed into the lower half and drawn with all
edges reversed in the square ring of a disc, are a crossing in the ring between two squares.

## Main results

* `Published5.StringNet.crossColour_relabel`: the colour of the vertex with all edges reversed.
* `Published5.StringNet.isRingCross_crossingGraph`: the crossing in the ring.
-/

open CategoryTheory MonoidalCategory TensorCat Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- The colour of the vertex with all edges reversed is the crossing for the dual object of the
centre. -/
theorem crossColour_relabel (Y : DrinfeldCenter C) (X : C) :
    crossColour Y X ≫ (relabel (dualLetterIso (D := fun X : C => (Xᘁ : C)) fun _ => Iso.refl _)
      [((DrinfeldCenter.forget C).obj Y, true), (X, true),
        ((DrinfeldCenter.forget C).obj Y, false), (X, false)]).hom =
      letterCrossing (show Center C from (Yᘁ : DrinfeldCenter C)) ((Xᘁ : C), false) := by
  have hD : ∀ Z : C, (dualDualIso (D := fun X : C => (Xᘁ : C)) (fun _ => Iso.refl _) Z).hom =
      (PivotalCategoryB.pivotalIso Z).hom := fun Z => by
    simp [dualDualIso]
  rw [letterCrossing_rightDual]
  congr 1
  set P := (DrinfeldCenter.forget C).obj Y with hP
  change (dualDualIso (D := fun X : C => (Xᘁ : C)) (fun _ => Iso.refl _) P).hom ⊗ₘ
    ((dualDualIso (D := fun X : C => (Xᘁ : C)) (fun _ => Iso.refl _) X).hom ⊗ₘ
      (𝟙 (Pᘁ : C) ⊗ₘ (𝟙 (Xᘁ : C) ⊗ₘ 𝟙 (𝟙_ C)))) = _
  rw [hD, hD, id_tensorHom_id, id_tensorHom_id, tensorHom_id, tensorHom_def]
  rfl

variable [Preadditive C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}

/-- **The crossing on the annulus is a crossing in the ring** between the squares with the ratios
`1 / 4` and `35 / 128`. -/
theorem isRingCross_crossingGraph (hd : IsEmbeddedDisc σ U g) (Y : DrinfeldCenter C) (X : C) :
    IsRingCross g (1 / 4) (ringRadius (1 / 8)) (35 / 128)
      (show Center C from (Yᘁ : DrinfeldCenter C)) (Xᘁ : C)
      (reverseData (D := fun X : C => (Xᘁ : C)) (fun _ => Iso.refl _)
        (mapData (g ∘ squareRing) (lowerGraph (crossingGraph Y X)).toGraphData)) where
  exists_cross := by
    have hr : ringRadius (1 / 8) = 131 / 512 := by
      rw [ringRadius_eq (by norm_num)]
      norm_num
    have hv : ∀ y ∈ Icc (-1 : ℝ) 2, g (squareRing (heightMap squeezeDown (proj ⟨0, y⟩))) =
        straightLeg g (1 / 4 + 3 / 64 * min y (y / 4)) := fun y hy => by
      have h1 : min y (y / 4) ∈ Icc (-2 : ℝ) 2 :=
        ⟨le_min (by linarith [hy.1]) (by linarith [hy.1]), (min_le_left _ _).trans hy.2⟩
      change g (squareRing (proj ⟨0, min y (y / 4)⟩)) = _
      rw [squareRing_proj_zero, ringRadius_eq h1]
      rfl
    refine ⟨(1 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), fun t => 1 / 4 + 3 / 64 *
      min (1 / 2 + 3 / 2 * t) ((1 / 2 + 3 / 2 * t) / 4), fun t => 1 / 4 + 3 / 64 *
      min (-1 + 3 / 2 * t) ((-1 + 3 / 2 * t) / 4), ringTime (1 / 8), ?_, fun w hw => ?_, ?_, rfl,
      ⟨?_, ?_, fun s _ t _ h => ?_, ?_⟩, ⟨?_, ?_, ?_, fun s _ t _ h => ?_, ?_⟩,
      ⟨ringTime_zero, ringTime_one, strictMonoOn_ringTime, continuous_ringTime.continuousOn⟩,
      fun t ht => ⟨?_, ?_, ?_⟩, rfl, ?_⟩
    · refine (hv (1 / 2) (by norm_num)).trans (congrArg (straightLeg g) ?_)
      rw [hr]
      norm_num
    · match w, hw with
      | ⟨0, _⟩, hw =>
        have h : g (squareRing (heightMap squeezeDown (proj ⟨0, 2⟩))) ∈
          openRing g (1 / 4) (35 / 128) := hw
        rw [hv 2 (by norm_num), straightLeg_mem_openRing_iff hd (by norm_num) (by norm_num)] at h
        norm_num at h
      | ⟨1, _⟩, _ => rfl
      | ⟨2, _⟩, hw =>
        have h : g (squareRing (heightMap squeezeDown (proj ⟨0, -1⟩))) ∈
          openRing g (1 / 4) (35 / 128) := hw
        rw [hv (-1) (by norm_num), straightLeg_mem_openRing_iff hd (by norm_num) (by norm_num)] at h
        norm_num at h
    · exact (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2)
    · rw [hr]
      norm_num
    · norm_num
    · have := min_lt_min (show 1 / 2 + 3 / 2 * s < 1 / 2 + 3 / 2 * t by linarith)
        (show (1 / 2 + 3 / 2 * s) / 4 < (1 / 2 + 3 / 2 * t) / 4 by linarith)
      simp only
      linarith
    · fun_prop
    · norm_num
    · norm_num
    · rw [hr]
      norm_num
    · have := min_lt_min (show -1 + 3 / 2 * s < -1 + 3 / 2 * t by linarith)
        (show (-1 + 3 / 2 * s) / 4 < (-1 + 3 / 2 * t) / 4 by linarith)
      simp only
      linarith
    · fun_prop
    · have e : 2 - 3 / 2 * (1 - t) = 1 / 2 + 3 / 2 * t := by ring
      simp only [← e]
      exact hv (2 - 3 / 2 * (1 - t)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have e : 1 / 2 - 3 / 2 * (1 - t) = -1 + 3 / 2 * t := by ring
      simp only [← e]
      exact hv (1 / 2 - 3 / 2 * (1 - t)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have e : proj ⟨1 - t, min (1 / 2) (1 / 2 / 4)⟩ = proj ⟨-t, 1 / 8⟩ :=
        proj_eq_iff.2 ⟨⟨1, by simp⟩, by norm_num⟩
      change g (squareRing (proj ⟨1 - t, min (1 / 2) (1 / 2 / 4)⟩)) = _
      rw [e, squareRing_neg ht]
      rfl
    · refine Eq.trans ?_ (crossColour_relabel Y X)
      change (crossColour Y X ≫ (relabel _ [((DrinfeldCenter.forget C).obj Y, true), (X, true),
        ((DrinfeldCenter.forget C).obj Y, false), (X, false)]).hom ≫ castLine _) ≫ castLine _ = _
      rw [Category.assoc, Category.assoc, eqToHom_trans]
      exact congrArg (crossColour Y X ≫ ·) (Category.comp_id _)

end Published5.StringNet
