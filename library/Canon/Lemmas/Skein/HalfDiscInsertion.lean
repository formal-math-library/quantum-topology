/-
Inserting the stated tangles of the half-plane through a chart at a boundary point.
-/
import Canon.Lemmas.Skein.StatedInsertion
import Canon.Lemmas.Skein.TangleUnstack

/-!
# Insertion through a chart at a boundary point

Let `ψ` be an orientation-preserving chart of a surface at a boundary point, `f` a change of
heights and `T` a stated tangle of the surface which does not meet the image under `ψ × f` of
the standard half-ball and has no end, over the boundary component of the chart, at a height
between `f (-1/4)` and `f (5/4)`.  Then the stated tangles of the half-plane which lie in the
box `|x₀|, |x₁| ≤ 2`, `-1/4 ≤ h ≤ 5/4`, the box of the standard pictures at the boundary, can
all be put next to `T` through `ψ × f`, and this is induced by one linear map of stated skein
modules.  So every identity of the stated skein module of the half-plane between tangles in
this box holds next to `T`: the local form of the identity.

## Main statements

* `Skein.StatedSkein.exists_linearMap_insert_halfDisc`: the linear map.
* `Skein.StatedSkein.mk_union_image_eq_smul`: a stated tangle of the half-plane in the box whose
  class is a multiple of the class of the empty tangle has, next to `T`, the class which is the
  same multiple of the class of `T`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace StatedSkein

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o' : Manifold.Orientation I' S'}

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **Insertion through a chart at a boundary point.**  Let `ψ` be an orientation-preserving
chart of the surface at a boundary point, `f` a change of heights and `T` a stated tangle which
does not meet the image under `ψ × f` of the standard half-ball and has no end, over the
boundary component of `ψ 0`, at a height in `[f (-1/4), f (5/4)]`.  Then there is a linear map
from the stated skein module of the half-plane to that of the surface which sends the class of
every stated tangle `A` of the half-plane in the box `|x₀|, |x₁| ≤ 2`, `|h - 1/2| ≤ 3/4` to the
class of the union of `T` with the image of `A` under `ψ × f`. -/
theorem exists_linearMap_insert_halfDisc {ψ : EuclideanHalfSpace 2 → S'} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o' ψ) (hf : IsHeightChange f)
    (T : StatedTangle I' (I'.boundary S') ℤˣ)
    (hdisj : Disjoint (Prod.map ψ f '' standardHalfBall) T.1.1)
    (hno : ∀ q ∈ T.1.1, q.1 ∈ I'.boundary S' →
      connectedComponentIn (I'.boundary S') q.1 = connectedComponentIn (I'.boundary S') (ψ 0) →
      q.2 ∉ Icc (f (-1 / 4)) (f (5 / 4))) :
    ∃ F : StatedSkein halfPlaneOrientation R r →ₗ[R] StatedSkein o' R r,
      ∀ (A : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ)
        (V : StatedTangle I' (I'.boundary S') ℤˣ),
        (∀ p ∈ A.1.1, (∀ k, |p.1.val k| ≤ 2) ∧ |p.2 - 1 / 2| ≤ 3 / 4) →
        V.1.1 = T.1.1 ∪ Prod.map ψ f '' A.1.1 →
        (∀ l, V.1.2 l = T.1.2 l ∪ Prod.map ψ f '' A.1.2 l) →
        F (mk halfPlaneOrientation R r A) = mk o' R r V := by
  obtain ⟨hf, hf'⟩ := hf
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf'
  obtain ⟨δ, hδ, hroom⟩ := T.exists_pos_forall_notMem_Icc (ψ 0)
    (hfmono.monotone (by norm_num : (-1 / 4 : ℝ) ≤ 5 / 4)) hno
  -- a compression of the heights into a neighbourhood of `[-1/4, 5/4]` whose image under `f`
  -- stays in `(f (-1/4) - δ, f (5/4) + δ)`
  obtain ⟨η₁, hη₁, hc₁⟩ := Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := -1 / 4))
    δ hδ
  obtain ⟨η₂, hη₂, hc₂⟩ := Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := 5 / 4))
    δ hδ
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < η₁ ∧ ε < η₂ :=
    ⟨min η₁ η₂ / 2, by positivity, by linarith [min_le_left η₁ η₂, lt_min hη₁ hη₂],
      by linarith [min_le_right η₁ η₂, lt_min hη₁ hη₂]⟩
  obtain ⟨ε', hε', hε'1, hε'ε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε :=
    ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, min_le_right _ _⟩
  have hw : (0 : ℝ) < 1 / 4 := by norm_num
  let τ : ℝ → ℝ := scaledCompress (1 / 2) (1 / 4) ε'
  have hτ : ∀ t, |τ t - 1 / 2| < (3 + ε') * (1 / 4) := abs_scaledCompress_sub_lt hw hε'
  have hfa : f (-1 / 4) - δ < f (-1 / 4 - ε' / 4) := by
    have h := hc₁ (x := -1 / 4 - ε' / 4) (by
      rw [Real.dist_eq, show (-1 / 4 - ε' / 4 - -1 / 4 : ℝ) = -(ε' / 4) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).1]
  have hfb : f (5 / 4 + ε' / 4) < f (5 / 4) + δ := by
    have h := hc₂ (x := 5 / 4 + ε' / 4) (by
      rw [Real.dist_eq, show (5 / 4 + ε' / 4 - 5 / 4 : ℝ) = ε' / 4 by ring,
        abs_of_pos (by positivity)]
      linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).2]
  -- the embedding and the change of heights of the insertion
  have hj := hψ.isMarkedEmbedding_comp_halfDiscCompress
  have hg : ContDiff ℝ ∞ (f ∘ τ) := hf.comp (contDiff_scaledCompress _ _ _)
  have hd : ∀ t, 0 < deriv (f ∘ τ) t :=
    StatedStack.deriv_comp_pos (contDiff_scaledCompress _ _ _) hf
      (deriv_scaledCompress_pos hw hε') hf'
  have h0 : halfDiscCompress 0 = 0 := halfDiscCompress_of_abs_le fun k => by
    have : (0 : EuclideanHalfSpace 2).val k = 0 := rfl
    rw [this, abs_zero]
    norm_num
  have hU : IsInsertionRoom (𝓡∂ 2) I' (ψ ∘ halfDiscCompress) (f ∘ τ) T.1.1 := by
    refine ⟨hdisj.mono_left ?_, fun q hq hqb x hx hcomp t t' hh => ?_⟩
    · rintro _ ⟨p, rfl⟩
      refine ⟨(halfDiscCompress p.1, τ p.2), ⟨halfDiscCompress_mem_standardHalfDisc p.1, ?_⟩, rfl⟩
      have h := abs_lt.1 (hτ p.2)
      constructor <;> nlinarith [h.1, h.2]
    · have hbd : ∀ y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2),
          (ψ ∘ halfDiscCompress) y ∈ I'.boundary S' := hj.boundary
      have hpre : IsPreconnected ((ψ ∘ halfDiscCompress) ''
          (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :=
        isPreconnected_boundary_halfPlane.image _ hj.contMDiff.continuous.continuousOn
      have hzero : (0 : EuclideanHalfSpace 2) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
        (Manifold.mem_boundary_euclideanHalfSpace_iff 0).2 rfl
      have hx' : (ψ ∘ halfDiscCompress) x ∈ connectedComponentIn (I'.boundary S') (ψ 0) := by
        have hsubF : (ψ ∘ halfDiscCompress) '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ⊆
            I'.boundary S' := by
          rintro _ ⟨y, hy, rfl⟩
          exact hbd y hy
        have h := hpre.subset_connectedComponentIn (mem_image_of_mem _ hzero) hsubF
          (mem_image_of_mem _ hx)
        rwa [Function.comp_apply, h0] at h
      have hqc : connectedComponentIn (I'.boundary S') q.1 =
          connectedComponentIn (I'.boundary S') (ψ 0) := by
        rw [← hcomp]
        exact (connectedComponentIn_eq hx').symm
      refine hroom q hq hqb hqc ⟨?_, ?_⟩
      · have h := abs_lt.1 (hτ t)
        have h1 : f (-1 / 4 - ε' / 4) < f (τ t) := hfmono (by linarith [h.1])
        have h2 : f (τ t) ≤ q.2 := hh.1
        linarith
      · have h := abs_lt.1 (hτ t')
        have h1 : f (τ t') < f (5 / 4 + ε' / 4) := hfmono (by linarith [h.2])
        have h2 : q.2 ≤ f (τ t') := hh.2
        linarith
  -- on the box nothing is compressed
  have hbox : ∀ p : EuclideanHalfSpace 2 × ℝ, (∀ k, |p.1.val k| ≤ 2) ∧ |p.2 - 1 / 2| ≤ 3 / 4 →
      Prod.map (ψ ∘ halfDiscCompress) (f ∘ τ) p = Prod.map ψ f p := by
    rintro p ⟨hp1, hp2⟩
    refine Prod.ext (congrArg ψ (halfDiscCompress_of_abs_le hp1)) (congrArg f ?_)
    exact scaledCompress_of_abs_le hw hε' (by linarith)
  obtain ⟨F, hF⟩ := exists_linearMap_insert R r hj hg hd T hU
  refine ⟨F, fun A V hA hV hV' => ?_⟩
  have e : V = StatedTangle.insert hj hg hd T hU A := by
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [hV, StatedTangle.insert_fst, union_comm]
      exact congrArg (· ∪ T.1.1) (image_congr fun p hp => (hbox p (hA p hp)).symm)
    · rw [hV' l, StatedTangle.insert_snd, union_comm]
      exact congrArg (· ∪ T.1.2 l)
        (image_congr fun p hp => (hbox p (hA p (StatedTangle.snd_subset_fst A l hp))).symm)
  rw [hF, e]

/-- **The local form of a value in the half-plane.**  In the situation of
`Skein.StatedSkein.exists_linearMap_insert_halfDisc`, if the class of the stated tangle `A` of
the half-plane, which lies in the box of the standard pictures, is `v` times the class of the
empty tangle, then the class of the union of `T` with the image of `A` under `ψ × f` is `v`
times the class of `T`. -/
theorem mk_union_image_eq_smul {ψ : EuclideanHalfSpace 2 → S'} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o' ψ) (hf : IsHeightChange f)
    {T V : StatedTangle I' (I'.boundary S') ℤˣ}
    (hdisj : Disjoint (Prod.map ψ f '' standardHalfBall) T.1.1)
    (hno : ∀ q ∈ T.1.1, q.1 ∈ I'.boundary S' →
      connectedComponentIn (I'.boundary S') q.1 = connectedComponentIn (I'.boundary S') (ψ 0) →
      q.2 ∉ Icc (f (-1 / 4)) (f (5 / 4)))
    {A : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ}
    (hA : ∀ p ∈ A.1.1, (∀ k, |p.1.val k| ≤ 2) ∧ |p.2 - 1 / 2| ≤ 3 / 4)
    (hV : V.1.1 = T.1.1 ∪ Prod.map ψ f '' A.1.1)
    (hV' : ∀ l, V.1.2 l = T.1.2 l ∪ Prod.map ψ f '' A.1.2 l) {v : R}
    (hv : mk halfPlaneOrientation R r A =
      v • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) :
    mk o' R r V = v • mk o' R r T := by
  obtain ⟨F, hF⟩ := exists_linearMap_insert_halfDisc R r hψ hf T hdisj hno
  have h0 : F (mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) = mk o' R r T := by
    refine hF _ T (fun p hp => ?_) ?_ fun l => ?_
    · exact absurd hp (by simp [emptyHalfPlaneTangle])
    · simp [emptyHalfPlaneTangle]
    · simp [emptyHalfPlaneTangle]
  rw [← hF A V hA hV hV', hv, map_smul, h0]

end StatedSkein

end Skein
