/-
The factor of some of the Euclidean coordinates.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The factor of some of the Euclidean coordinates

Some of the coordinates of a Euclidean factor with values in `Fin m → ℝ` give a Euclidean factor
on the same part.  Its height is the height of the old one above a level, enlarged by the
distance of the other coordinates from a centre beyond a radius, so that it is proper again.

## Main definitions

* `Topology.EuclideanFactor.normalFactor P s c t h`.
-/

open Set Filter

noncomputable section

namespace Topology.EuclideanFactor

variable {m : ℕ} {Y : ConicallySmoothStratifiedSpace}

/-- The coordinates in `s`. -/
def normalCoord (s : Finset (Fin m)) (x : Fin m → ℝ) : Fin s.card → ℝ :=
  fun j => x (s.orderEmbOfFin rfl j)

/-- A vector of the coordinates in `s`, with zero in the others. -/
def normalIncl (s : Finset (Fin m)) : (Fin s.card → ℝ) →ₗ[ℝ] Fin m → ℝ :=
  Function.ExtendByZero.linearMap ℝ (s.orderEmbOfFin rfl)

/-- The distance of the coordinates outside `s` from those of `c`. -/
def tangentDist (s : Finset (Fin m)) (c x : Fin m → ℝ) : ℝ :=
  ‖fun i => if i ∈ s then 0 else x i - c i‖

variable {s : Finset (Fin m)} {c : Fin m → ℝ}

theorem exists_orderEmbOfFin_eq {i : Fin m} (hi : i ∈ s) : ∃ j, s.orderEmbOfFin rfl j = i := by
  have h : i ∈ range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  exact h

theorem normalIncl_apply (w : Fin s.card → ℝ) (j : Fin s.card) :
    normalIncl s w (s.orderEmbOfFin rfl j) = w j :=
  (s.orderEmbOfFin rfl).injective.extend_apply w (0 : Fin m → ℝ) j

theorem normalIncl_of_notMem (w : Fin s.card → ℝ) {i : Fin m} (hi : i ∉ s) :
    normalIncl s w i = 0 :=
  Function.extend_apply' w (0 : Fin m → ℝ) i fun ⟨j, hj⟩ =>
    hi (hj ▸ Finset.orderEmbOfFin_mem s rfl j)

theorem normalCoord_add_incl (x : Fin m → ℝ) (w : Fin s.card → ℝ) :
    normalCoord s (x + normalIncl s w) = normalCoord s x + w := by
  ext j
  simp [normalCoord, normalIncl_apply]

theorem tangentDist_add_incl (x : Fin m → ℝ) (w : Fin s.card → ℝ) :
    tangentDist s c (x + normalIncl s w) = tangentDist s c x := by
  unfold tangentDist
  congr 1
  ext i
  split_ifs with hi
  · rfl
  · simp [normalIncl_of_notMem w hi]

theorem continuous_tangentDist : Continuous (tangentDist s c) := by
  refine continuous_norm.comp (continuous_pi fun i => ?_)
  split_ifs <;> fun_prop

theorem abs_le_tangentDist (x : Fin m → ℝ) {i : Fin m} (hi : i ∉ s) :
    |x i - c i| ≤ tangentDist s c x := by
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm (fun i => if i ∈ s then 0 else x i - c i) i)
  simp [hi, Real.norm_eq_abs]

theorem exists_le_abs_of_le_tangentDist {x : Fin m → ℝ} {t : ℝ} (ht : 0 < t)
    (h : t ≤ tangentDist s c x) : ∃ i ∉ s, t ≤ |x i - c i| := by
  by_contra! hlt
  refine h.not_gt ((pi_norm_lt_iff ht).2 fun i => ?_)
  show ‖if i ∈ s then (0 : ℝ) else x i - c i‖ < t
  split_ifs with hi
  · simpa using ht
  · exact hlt i hi

/-- The factor of the coordinates in `s`.  Its height is the height above the level `h`, or the
distance of the other coordinates from those of `c` beyond `t`, whichever is greater. -/
def normalFactor (P : EuclideanFactor (Fin m → ℝ) Y) (s : Finset (Fin m)) (c : Fin m → ℝ)
    (t h : ℝ) : EuclideanFactor (Fin s.card → ℝ) Y where
  domain := P.domain
  coord y := normalCoord s (P.coord y)
  shift w := P.shift (normalIncl s w)
  height y := max (P.height y - h) (tangentDist s c (P.coord y) - t)
  isOpen_domain := P.isOpen_domain
  continuousOn_coord := continuousOn_pi.2 fun _ =>
    (continuous_apply _).comp_continuousOn P.continuousOn_coord
  continuousOn_height := continuous_max.comp_continuousOn
    ((P.continuousOn_height.sub continuousOn_const).prodMk
      ((continuous_tangentDist.comp_continuousOn P.continuousOn_coord).sub continuousOn_const))
  shift_mem w _ hy := P.shift_mem _ hy
  coord_shift w y hy := by
    show normalCoord s (P.coord _) = _
    rw [P.coord_shift _ hy, normalCoord_add_incl]
  height_shift w y hy := by
    rw [P.height_shift _ hy, P.coord_shift _ hy, tangentDist_add_incl]
  shift_zero hy := by
    rw [map_zero]
    exact P.shift_zero hy
  shift_shift v w _ hy := by
    rw [P.shift_shift _ _ hy, map_add]
  continuousOn_shift := P.continuousOn_shift.comp
    (((normalIncl s).continuous_of_finiteDimensional.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun _ hq => ⟨trivial, hq.2⟩
  smooth_shift := by
    intro E _ _ S θ hS hθ
    have hp : ContDiff ℝ (⊤ : ℕ∞) fun z : E × (Fin m → ℝ) => (z.1, normalCoord s z.2) :=
      contDiff_fst.prodMk
        (contDiff_pi.2 fun _ => (contDiff_apply ℝ ℝ _).comp contDiff_snd)
    exact P.smooth_shift E _ (fun z => normalIncl s (θ (z.1, normalCoord s z.2)))
      (hS.preimage hp.continuous)
      ((normalIncl s).toContinuousLinearMap.contDiff.comp_contDiffOn
        (hθ.comp hp.contDiffOn fun _ hz => hz))
  isCompact_block B hB k := by
    set C : Set (Fin m → ℝ) := (fun p => normalIncl s p.1 + p.2) ''
      (B ×ˢ Metric.closedBall (fun i => if i ∈ s then 0 else c i) (max (k + t) 0))
    have hC : IsCompact C := (hB.prod (isCompact_closedBall _ _)).image
      (((normalIncl s).continuous_of_finiteDimensional.comp continuous_fst).add continuous_snd)
    have hblock := P.isCompact_block C hC (k + h)
    have hQc : ContinuousOn (fun y => (normalCoord s (P.coord y),
        max (P.height y - h) (tangentDist s c (P.coord y) - t)))
        {y | y ∈ P.domain ∧ P.coord y ∈ C ∧ P.height y ≤ k + h} := by
      refine ContinuousOn.prodMk ?_ ?_
      · exact continuousOn_pi.2 fun _ =>
          (continuous_apply _).comp_continuousOn (P.continuousOn_coord.mono fun _ hy => hy.1)
      · exact continuous_max.comp_continuousOn
          (((P.continuousOn_height.sub continuousOn_const).prodMk
            ((continuous_tangentDist.comp_continuousOn P.continuousOn_coord).sub
              continuousOn_const)).mono fun _ hy => hy.1)
    have hsub : ∀ y ∈ {y | y ∈ P.domain ∧ normalCoord s (P.coord y) ∈ B ∧
        max (P.height y - h) (tangentDist s c (P.coord y) - t) ≤ k},
        y ∈ {y | y ∈ P.domain ∧ P.coord y ∈ C ∧ P.height y ≤ k + h} := by
      rintro y ⟨hy, hyB, hyk⟩
      refine ⟨hy, ⟨(normalCoord s (P.coord y), fun i => if i ∈ s then 0 else P.coord y i),
        ⟨hyB, ?_⟩, ?_⟩, by linarith [(le_max_left _ _).trans hyk]⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        refine le_trans (le_of_eq ?_) (le_max_of_le_left
          (show tangentDist s c (P.coord y) ≤ k + t by linarith [(le_max_right _ _).trans hyk]))
        unfold tangentDist
        congr 1
        ext i
        by_cases hi : i ∈ s <;> simp [hi]
      · ext i
        by_cases hi : i ∈ s
        · obtain ⟨j, rfl⟩ := exists_orderEmbOfFin_eq hi
          simp [normalIncl_apply, hi, normalCoord]
        · simp [normalIncl_of_notMem _ hi, hi]
    refine hblock.of_isClosed_subset ?_ hsub
    have h2 := hQc.preimage_isClosed_of_isClosed hblock.isClosed (hB.isClosed.prod isClosed_Iic)
      (t := B ×ˢ Iic k)
    convert h2 using 1
    exact Set.ext fun y => ⟨fun hy => ⟨hsub y hy, hy.2.1, hy.2.2⟩,
      fun hy => ⟨hy.1.1, hy.2.1, hy.2.2⟩⟩

end Topology.EuclideanFactor
