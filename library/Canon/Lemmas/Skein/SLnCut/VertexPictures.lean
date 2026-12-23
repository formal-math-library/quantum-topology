/-
Graphs over the distance from the wall inside a sub-box, and the pictures of the vertex relation.
-/
import Canon.Lemmas.Skein.SLnCut.WallPictures
import Canon.Lemmas.Skein.SLnCut.FanTangle
import Canon.Lemmas.Skein.SLnCut.NearTurn

/-!
# The pictures of the vertex relation in a sub-box

Both pictures of the relation at a vertex next to a wall consist of graphs over the distance from
the wall.  A tangle whose part in a sub-box consists of the images of such graphs shows the picture
there.

## Main results

* `Skein.WallTangle.SubBox.image_graphs`: the image of graphs in a sub-box.
* `Skein.WallTangle.inter_pairsOver_eq`, `Skein.WallTangle.sdiff_pairsOver_congr`: the oriented
  framed points of a family of curves inside and outside a sub-box.
* `Skein.WallTangle.SubBox.image_vertexNearWall`, `image_wallStrands`: the two pictures.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

namespace WebPicture

/-- The edge `i` of `Skein.WebPicture.vertexNearWall` at the distance `t` from the wall. -/
def vertexPoint (n : ℕ) (i : Fin n) (t : ℝ) : ModelVec :=
  (!₂[t, strandPos n i * fan (t - 1)], 0)

/-- An edge of the vertex picture is smooth. -/
theorem contDiff_vertexPoint (n : ℕ) (i : Fin n) : ContDiff ℝ ∞ (vertexPoint n i) := by
  refine ContDiff.prodMk ?_ contDiff_const
  rw [contDiff_euclidean]
  intro l
  fin_cases l
  · exact contDiff_id
  · exact contDiff_const.mul (contDiff_fan.comp (contDiff_id.sub contDiff_const))

/-- An edge of the vertex picture lies in the box. -/
theorem vertexPoint_mem_box {n : ℕ} (i : Fin n) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 3) :
    vertexPoint n i t ∈ WallTangle.box := by
  refine ⟨show 0 ≤ t by linarith [ht.1], fun l => ?_, show |(0 : ℝ)| ≤ 3 by norm_num⟩
  fin_cases l
  · show |t| ≤ 3
    rw [abs_of_nonneg (by linarith [ht.1])]
    exact ht.2
  · show |strandPos n i * fan (t - 1)| ≤ 3
    obtain ⟨h0, h1⟩ := fan_mem (show 0 ≤ t - 1 by linarith [ht.1])
    rw [abs_mul, abs_of_nonneg h0]
    have := mul_le_mul (abs_strandPos_lt_one i).le h1 h0 zero_le_one
    linarith

end WebPicture

namespace WallTangle

open WebPicture

variable {ι : Type*}

/-- Inside a sub-box a family of curves shows the curves that parametrise its part there. -/
theorem inter_pairsOver_eq {K : Set (EuclideanHalfSpace 2 × ℝ)} {D D' : Set ℝ}
    {P P' Q Q' : ι → ℝ → ModelVec} (hQ : ∀ a, ∀ t ∈ D', modelPoint (Q a t) ∈ K)
    (hin : ∀ a, ∀ u ∈ D, modelPoint (P a u) ∈ K →
      ∃ t ∈ D', P a u = Q a t ∧ ∃ r : ℝ, 0 < r ∧ P' a u = r • Q' a t)
    (hout : ∀ a, ∀ t ∈ D', ∃ u ∈ D, P a u = Q a t ∧ ∃ r : ℝ, 0 < r ∧ P' a u = r • Q' a t) :
    (⋃ a, ⋃ u ∈ D, upPairs (P a u) (P' a u)) ∩ pairsOver K =
      ⋃ a, ⋃ t ∈ D', upPairs (Q a t) (Q' a t) := by
  ext x
  constructor
  · rintro ⟨hx, hK⟩
    obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx
    change x.1 ∈ K at hK
    rw [fst_of_mem_upPairs hx] at hK
    obtain ⟨t, ht, h1, r, hr, h2⟩ := hin a u hu hK
    rw [h1, h2, upPairs_smul _ _ hr] at hx
    exact mem_iUnion.2 ⟨a, mem_iUnion₂.2 ⟨t, ht, hx⟩⟩
  · intro hx
    obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨u, hu, h1, r, hr, h2⟩ := hout a t ht
    refine ⟨mem_iUnion.2 ⟨a, mem_iUnion₂.2 ⟨u, hu, ?_⟩⟩, ?_⟩
    · rw [h1, h2, upPairs_smul _ _ hr]
      exact hx
    · show x.1 ∈ K
      rw [fst_of_mem_upPairs hx]
      exact hQ a t ht

/-- Two families of curves with the same part outside a sub-box show the same there. -/
theorem sdiff_pairsOver_congr {K : Set (EuclideanHalfSpace 2 × ℝ)} {D₀ D₁ : Set ℝ}
    {P₀ P₀' P₁ P₁' : ι → ℝ → ModelVec}
    (h₀ : ∀ a, ∀ u ∈ D₀, modelPoint (P₀ a u) ∉ K →
      u ∈ D₁ ∧ P₀ a u = P₁ a u ∧ P₀' a u = P₁' a u)
    (h₁ : ∀ a, ∀ u ∈ D₁, modelPoint (P₁ a u) ∉ K →
      u ∈ D₀ ∧ P₁ a u = P₀ a u ∧ P₁' a u = P₀' a u) :
    (⋃ a, ⋃ u ∈ D₀, upPairs (P₀ a u) (P₀' a u)) \ pairsOver K =
      (⋃ a, ⋃ u ∈ D₁, upPairs (P₁ a u) (P₁' a u)) \ pairsOver K := by
  refine subset_antisymm ?_ ?_ <;> rintro x ⟨hx, hK⟩ <;> refine ⟨?_, hK⟩ <;>
    obtain ⟨a, hx⟩ := mem_iUnion.1 hx <;> obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx <;>
    change x.1 ∉ K at hK <;> rw [fst_of_mem_upPairs hx] at hK
  · obtain ⟨h, e, e'⟩ := h₀ a u hu hK
    exact mem_iUnion.2 ⟨a, mem_iUnion₂.2 ⟨u, h, e ▸ e' ▸ hx⟩⟩
  · obtain ⟨h, e, e'⟩ := h₁ a u hu hK
    exact mem_iUnion.2 ⟨a, mem_iUnion₂.2 ⟨u, h, e ▸ e' ▸ hx⟩⟩

namespace SubBox

variable (B : SubBox)

/-- A sub-box maps the box into its own half-ball. -/
theorem modelPoint_toModel_mem {q : ModelVec} (hq : q ∈ box) :
    modelPoint (B.toModel q) ∈ B.map '' standardHalfBall := by
  rw [B.modelPoint_mem_iff (B.toModel_nonneg hq.1)]
  exact ⟨q, hq, rfl⟩

/-- A sub-box transports velocities by its linear part. -/
theorem hasDerivAt_toModel {g : ℝ → ModelVec} {g' : ModelVec} {t : ℝ}
    (h : HasDerivAt g g' t) : HasDerivAt (fun t => B.toModel (g t)) (B.linear g') t := by
  have h2 : DifferentiableAt ℝ B.toModel (g t) :=
    ((B.contDiff_toPlane.differentiable (by simp) _).comp _ differentiableAt_fst).prodMk
      ((differentiableAt_snd.const_mul B.nu).const_add B.h₀)
  have h3 := h2.hasFDerivAt.comp_hasDerivAt t h
  rwa [B.fderiv_toModel] at h3

/-- The image in a sub-box of graphs over the distance from the wall. -/
theorem image_graphs {g g' : ι → ℝ → ModelVec} {t₀ : ℝ} (h0 : 0 ≤ t₀)
    (hd : ∀ a t, HasDerivAt (g a) (g' a t) t) (hx : ∀ a t, (g a t).1 0 = t)
    (hbox : ∀ a, ∀ t ∈ Icc t₀ 3, g a t ∈ box) (b : Bool) :
    tangentPairMap B.map '' (oriented b (⋃ a, framedPoints (modelCurve (g a) fun _ => (0, 1))
        (Ici t₀)) ∩ pairsOver standardHalfBall) =
      ⋃ a, ⋃ t ∈ Icc t₀ 3, upPairs (B.toModel (g a t))
        ((bif b then (1 : ℝ) else -1) • B.linear (g' a t)) := by
  have hfr : ∀ a, framedPoints (modelCurve (g a) fun _ => (0, 1)) (Ici t₀) =
      ⋃ t ∈ Ici t₀, upPairs (g a t) (g' a t) := fun a =>
    framedPoints_modelCurve_up (fun t _ => (hd a t).hasDerivWithinAt)
      (fun t ht => le_trans h0 (le_of_le_of_eq ht (hx a t).symm)) (uniqueDiffOn_Ici t₀)
  have hor : oriented b (⋃ a, framedPoints (modelCurve (g a) fun _ => (0, 1)) (Ici t₀)) =
      ⋃ a, ⋃ t ∈ Ici t₀, upPairs (g a t) ((bif b then (1 : ℝ) else -1) • g' a t) := by
    ext x
    simp only [hfr, mem_oriented_iff, mem_iUnion, ← oriented_upPairs]
  rw [hor]
  ext x
  simp only [mem_image, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
    obtain ⟨a, hy⟩ := mem_iUnion.1 hy
    obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
    have h0' : 0 ≤ (g a t).1 0 := le_trans h0 (le_of_le_of_eq ht (hx a t).symm)
    have h3 : t ≤ 3 := by
      change y.1 ∈ standardHalfBall at hyK
      rw [fst_of_mem_upPairs hy] at hyK
      have h1 := hyK.1 0
      rw [show (modelPoint (g a t)).1.1 = (g a t).1 from congrArg Prod.fst (coe_modelPoint h0'),
        hx a t] at h1
      exact le_of_abs_le h1
    refine ⟨a, t, ⟨ht, h3⟩, ?_⟩
    rw [← B.linear_smul, ← B.image_upPairs h0']
    exact mem_image_of_mem _ hy
  · rintro ⟨a, t, ht, hy⟩
    have h0' : 0 ≤ (g a t).1 0 := (hbox a t ht).1
    rw [← B.linear_smul, ← B.image_upPairs h0'] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    refine ⟨y, ⟨mem_iUnion.2 ⟨a, mem_iUnion₂.2 ⟨t, ht.1, hy⟩⟩, ?_⟩, rfl⟩
    show y.1 ∈ standardHalfBall
    rw [fst_of_mem_upPairs hy]
    obtain ⟨-, hl, hh⟩ := hbox a t ht
    refine ⟨fun l => ?_, abs_le.1 hh⟩
    rw [show (modelPoint (g a t)).1.1 = (g a t).1 from congrArg Prod.fst (coe_modelPoint h0')]
    exact hl l

/-- The image of the vertex picture in a sub-box. -/
theorem image_vertexNearWall (n : ℕ) (b : Bool) :
    tangentPairMap B.map '' (vertexNearWall n b ∩ pairsOver standardHalfBall) =
      ⋃ i, ⋃ t ∈ Icc (1 : ℝ) 3, upPairs (B.toModel (vertexPoint n i t))
        ((bif b then (1 : ℝ) else -1) • B.linear (deriv (vertexPoint n i) t)) :=
  B.image_graphs (g := vertexPoint n) zero_le_one
    (fun i t => ((contDiff_vertexPoint n i).differentiable (by simp) t).hasDerivAt)
    (fun _ _ => rfl) (fun i _ ht => vertexPoint_mem_box i ht) b

/-- The image of the picture of strands ending on the wall in a sub-box. -/
theorem image_wallStrands (n : ℕ) (b : Bool) :
    tangentPairMap B.map '' (wallStrands n b ∩ pairsOver standardHalfBall) =
      ⋃ i, ⋃ t ∈ Icc (0 : ℝ) 3,
        upPairs (B.toModel (wallStrandPoint (strandPos n i) (strandPos n i) (strandPos n i) t))
          ((bif b then (1 : ℝ) else -1) •
            B.linear (deriv (wallStrandPoint (strandPos n i) (strandPos n i) (strandPos n i)) t)) :=
  B.image_graphs
    (g := fun i => wallStrandPoint (strandPos n i) (strandPos n i) (strandPos n i)) le_rfl
    (fun i t => ((contDiff_wallStrandPoint _ _ _).differentiable (by simp) t).hasDerivAt)
    (fun _ _ => rfl)
    (fun i _ ht => wallStrandPoint_mem_box ((abs_strandPos_lt_one i).le.trans (by norm_num))
      ((abs_strandPos_lt_one i).le.trans (by norm_num))
      ((abs_strandPos_lt_one i).le.trans (by norm_num)) ht) b

end SubBox

end WallTangle

end Skein
