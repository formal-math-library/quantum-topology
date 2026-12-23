/-
Pictures of framed curves in a cube that lies inside another cube.
-/
import Canon.Lemmas.Homfly.EmbeddingPath
import Canon.Lemmas.Skein.TwistSurgery

/-!
# A cube in a cube

Framed curves which show in a cube the picture of other curves, drawn in the standard ball, show in
every smaller cube what those curves show there. So a local relation of the framed Homfly skein may
be drawn in the standard ball and carried into space by a chart.

## Main results

* `RefinedNotions.CrossingCurl.isChartIn_comp`: the smaller cube.
* `RefinedNotions.CrossingCurl.showsPicture_comp`: a picture in a picture.
* `RefinedNotions.CrossingCurl.agreeOff_comp`: curves that differ in the smaller cube only.
-/

namespace RefinedNotions.CrossingCurl

open Homfly Set Skein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {ψ χ : R3 → R3} {L₀ L₁ T T' : FramedCurves} {P : Set (R3 × R3 × R3)}

/-- A cube inside the standard ball is carried to a smaller cube of the same region. -/
theorem isChartIn_comp {U : Set R3} (hψ : IsChartIn U ψ)
    (hχ : IsOrientedBall (Manifold.Orientation.euclidean 3) χ)
    (hsub : χ '' standardBall ⊆ standardBall) : IsChartIn U (ψ ∘ χ) :=
  ⟨hψ.1.comp_euclidean hχ hsub, (image_comp ψ χ _).trans_subset ((image_mono hsub).trans hψ.2)⟩

/-- **A picture in a picture**: if `T` shows the curves `L₀` in one cube and `L₀` shows `P` in a
cube inside the standard ball, then `T` shows `P` in the smaller cube. -/
theorem showsPicture_comp (hψ : IsOrientedBall (Manifold.Orientation.euclidean 3) ψ)
    (hχ : IsOrientedBall (Manifold.Orientation.euclidean 3) χ)
    (hsub : χ '' standardBall ⊆ standardBall) (hT : ShowsPicture ψ L₀.points T)
    (hP : ShowsPicture χ P L₀) : ShowsPicture (ψ ∘ χ) P T := by
  have hpush : ∀ q : R3 × R3 × R3, pushPoints (ψ ∘ χ) q = pushPoints ψ (pushPoints χ q) := fun q =>
    pushPoints_comp ((contMDiff_iff_contDiff.1 hψ.1).differentiable (by simp) _)
      ((contMDiff_iff_contDiff.1 hχ.1).differentiable (by simp) _)
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨hq, x, hx, hxq⟩
    have hχx : χ x ∈ standardBall := hsub (mem_image_of_mem χ hx)
    obtain ⟨r, ⟨hr, hrB⟩, rfl⟩ := (show T.points ∩ _ = _ from hT).subset ⟨hq, χ x, hχx, hxq⟩
    have hrx : χ x = r.1 := hψ.2.2 hχx hrB hxq
    obtain ⟨s, hs, rfl⟩ := (show L₀.points ∩ _ = _ from hP).subset ⟨hr, x, hx, hrx⟩
    exact ⟨s, hs, hpush s⟩
  · rintro _ ⟨s, hs, rfl⟩
    have h1 := (show L₀.points ∩ _ = _ from hP).superset (mem_image_of_mem _ hs)
    have h2 := (show T.points ∩ _ = _ from hT).superset
      (mem_image_of_mem _ ⟨h1.1, hsub (mem_image_of_mem χ hs.2)⟩)
    exact ⟨(congrArg (· ∈ T.points) (hpush s)).mpr h2.1, s.1, hs.2, rfl⟩

/-- Curves which agree outside a cube, and show in it two pictures which agree outside a smaller
one, agree outside the smaller one. -/
theorem agreeOff_comp (hT : ShowsPicture ψ L₀.points T) (hT' : ShowsPicture ψ L₁.points T')
    (h : AgreeOff ψ T T') (hL : AgreeOff χ L₀ L₁) : AgreeOff (ψ ∘ χ) T T' := by
  have key : ∀ {L₀ L₁ T T' : FramedCurves}, ShowsPicture ψ L₀.points T →
      ShowsPicture ψ L₁.points T' → AgreeOff ψ T T' → AgreeOff χ L₀ L₁ →
      T.points \ Prod.fst ⁻¹' ((ψ ∘ χ) '' standardBall) ⊆ T'.points := by
    rintro L₀ L₁ T T' hT hT' h hL q ⟨hq, hqn⟩
    by_cases hqB : q.1 ∈ ψ '' standardBall
    · obtain ⟨r, ⟨hr, hrB⟩, rfl⟩ := (show T.points ∩ _ = _ from hT).subset ⟨hq, hqB⟩
      have hrn : r.1 ∉ χ '' standardBall := fun ⟨x, hx, e⟩ => hqn ⟨x, hx, congrArg ψ e⟩
      have hr' := (show L₀.points \ _ = L₁.points \ _ from hL).subset ⟨hr, hrn⟩
      exact ((show T'.points ∩ _ = _ from hT').superset (mem_image_of_mem _ ⟨hr'.1, hrB⟩)).1
    · exact ((show T.points \ _ = T'.points \ _ from h).subset ⟨hq, hqB⟩).1
  exact Subset.antisymm (fun q hq => ⟨key hT hT' h hL hq, hq.2⟩)
    fun q hq => ⟨key hT' hT h.symm hL.symm hq, hq.2⟩

end RefinedNotions.CrossingCurl
