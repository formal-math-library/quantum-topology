import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.LevelChart

/-!
# Two level charts of the sphere off the poles

A time and a point of the plane give a point of the sphere whose height is a function of the time
alone. Two such charts, turned to opposite sides, reach all points other than the poles.

## Main definitions

* `Canon.GordonLuecke.levelPoint`, `Canon.GordonLuecke.levelInv`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open ThinPosition

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The two turns of space by which the level charts differ. -/
def levelSide : Bool → E3 ≃ₗᵢ[ℝ] E3
  | false => LinearIsometryEquiv.refl ℝ E3
  | true => LinearIsometryEquiv.neg ℝ

/-- The point of the sphere with the given time and position on its level. -/
def levelPoint (b : Bool) (q : ℝ × ℂ) : SphereThree := chartMap (levelSide b) (q.2, q.1)

/-- The time and the position on its level of a point of the sphere. -/
def levelInv (b : Bool) (x : SphereThree) : ℝ × ℂ :=
  Prod.swap ((levelChart (levelSide b)).symm (ofSphereThree x))

/-- The height of a point of the chart. -/
@[simp] theorem height_levelPoint (b : Bool) (q : ℝ × ℂ) :
    (levelPoint b q).1 3 = levelHeight q.1 :=
  height_chartMap _ _

/-- The charts are open embeddings. -/
theorem isOpenEmbedding_levelPoint (b : Bool) : IsOpenEmbedding (levelPoint b) :=
  (isOpenEmbedding_chartMap _).comp (Homeomorph.prodComm ℝ ℂ).isOpenEmbedding

/-- The charts are smooth. -/
theorem contMDiff_levelPoint (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (levelPoint b) :=
  contMDiff_toSphereThree.comp
    ((contDiff_levelChart _).comp (contDiff_snd.prodMk contDiff_fst)).contMDiff

/-- Reading a point of a chart gives back its coordinates. -/
@[simp] theorem levelInv_levelPoint (b : Bool) (q : ℝ × ℂ) : levelInv b (levelPoint b q) = q := by
  rw [levelInv, levelPoint, chartMap, ofSphereThree_toSphereThree,
    (levelChart (levelSide b)).left_inv (mem_univ _)]
  rfl

/-- The coordinates are smooth on the chart. -/
theorem contMDiffOn_levelInv (b : Bool) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (levelInv b) (range (levelPoint b)) := by
  have h := ((contDiff_snd.prodMk contDiff_fst).comp_contDiffOn
    (contDiffOn_levelChart_symm (levelSide b))).contMDiffOn
  refine h.comp (contMDiffOn_ofSphereThree.mono ?_) ?_
  · rintro _ ⟨q, rfl⟩
    exact toSphereThree_ne_northPole _
  · rintro _ ⟨q, rfl⟩
    show ofSphereThree (chartMap (levelSide b) (q.2, q.1)) ∈ (levelChart (levelSide b)).target
    rw [chartMap, ofSphereThree_toSphereThree]
    exact (levelChart (levelSide b)).map_source (mem_univ _)

/-- The differential of a chart is bijective. -/
theorem bijective_mfderiv_levelPoint (b : Bool) (q : ℝ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (levelPoint b) q) := by
  have h1 := ((contMDiffOn_levelInv b).contMDiffAt
    ((isOpenEmbedding_levelPoint b).isOpen_range.mem_nhds (mem_range_self q))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 := h1.hasMFDerivAt.comp q
    ((contMDiff_levelPoint b).mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
  have h3 : levelInv b ∘ levelPoint b = id := funext (levelInv_levelPoint b)
  rw [h3] at h2
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (levelPoint b) q) :=
    LeftInverse.injective (g := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (levelInv b) (levelPoint b q))
      fun v => DFunLike.congr_fun (hasMFDerivAt_unique h2 (hasMFDerivAt_id q)) v
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (levelPoint b) q
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- Every point other than the poles is in one of the charts. -/
theorem exists_mem_range_levelPoint {x : SphereThree} (hx : x.1 3 ^ 2 ≠ 1) :
    ∃ b, x ∈ range (levelPoint b) := by
  obtain ⟨p, rfl⟩ : x ∈ range toSphereThree := by
    rw [range_toSphereThree]
    intro h
    exact hx (by simp [(SphereThree.eq_northPole_iff x).1 h])
  have hp : p ≠ 0 := fun h => hx (by rw [height_toSphereThree, h]; norm_num)
  have key : ∀ b, (levelSide b).symm p 2 < ‖p‖ → toSphereThree p ∈ range (levelPoint b) :=
    fun b hb => ⟨Prod.swap ((levelChart (levelSide b)).symm p),
      congrArg toSphereThree ((levelChart (levelSide b)).right_inv hb)⟩
  by_cases h : p 2 < ‖p‖
  · exact ⟨false, key false h⟩
  · refine ⟨true, key true ?_⟩
    have := norm_pos_iff.2 hp
    simp [levelSide]
    linarith

end Canon.GordonLuecke

end
