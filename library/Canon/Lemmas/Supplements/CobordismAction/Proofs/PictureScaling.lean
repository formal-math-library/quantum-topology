import Canon.HigherFusion.Ribbon.Proofs.BeadFold
import Canon.Lemmas.Supplements.CobordismAction.BeadHeight
import Canon.Lemmas.Supplements.CobordismAction.PictureFamilyMotion

/-!
# Scaling the pictures to a standard cell

A path of pictures from a standard cell to itself leads from the identity to a picture which
enlarges a small neighbourhood of each core line over the centres of the gaps of the first two
directions, and whose height rests between the beads.  It moves the bordisms with pictures.

## Main definitions

* `Supplements.scalingPath`: the path of pictures.
* `Supplements.scalingMotion`: the motion.

## Main results

* `Supplements.scalingMotion_zero`: the motion starts at the given pictures.
* `Supplements.mem_scalingMotion_one`: the pictures at its end.
-/

open scoped ContDiff Matrix Topology
open Filter Set HigherBord HigherFusion

noncomputable section

namespace Supplements

/-- A map that moves each coordinate by itself has a diagonal derivative. -/
theorem spaceJacobian_eq_diagonal {l : ℕ} {ψ : SpacePoint l → Fin 3 → ℝ} {x : SpacePoint l}
    {φ : Fin 3 → ℝ → ℝ} {d : Fin 3 → ℝ} (h : ∀ i, HasDerivAt (φ i) (d i) (x.1 i))
    (he : (fun y => ψ (y, x.2)) =ᶠ[𝓝 x.1] fun y i => φ i (y i)) :
    spaceJacobian ψ x = Matrix.diagonal d := by
  have hd : HasFDerivAt (fun (y : Fin 3 → ℝ) i => φ i (y i))
      (ContinuousLinearMap.pi fun i => d i • (ContinuousLinearMap.proj i)) x.1 :=
    hasFDerivAt_pi.2 fun i => ((h i).comp_hasFDerivAt x.1
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i x.1) :)
  rw [spaceJacobian, he.fderiv_eq, hd.fderiv]
  ext i j
  simp [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, Pi.single_apply]

variable {n : Fin 3 → ℕ} {S : ℝ}

/-- The strand region of the constant family of standard cells. -/
theorem mem_tubeSpace_standardPath {x : SpacePoint 1} : x ∈ (standardPath n).tubeSpace ↔
    (∃ σ : GapColour n, InGap σ x.1) ∧ -3 < x.1 2 ∧ x.1 2 < 4 * (n 2 : ℝ) - 1 :=
  mem_tubeSpace_standard (y := (x.1, ExtSimplex.map (OrderHom.const (Fin 2) (0 : Fin 1)) x.2))

/-- The intervals of the last direction of the constant family of standard cells. -/
theorem inSlab_two_standardPath {x : SpacePoint 1} : (standardPath n).InSlab 2 x ↔
    ∃ j ≤ n 2, |x.1 2 - (4 * (j : ℝ) - 2)| ≤ 1 :=
  inSlab_two_standard (y := (x.1, ExtSimplex.map (OrderHom.const (Fin 2) (0 : Fin 1)) x.2))

/-- The box of a standard cell. -/
theorem mem_boxFamily_standard {y : SpacePoint (Cell.standard n).dim} :
    y ∈ boxFamily (Cell.standard n).I ↔ ∀ i, y.1 i ∈ Ioo (-3 : ℝ) (4 * (n i : ℝ) - 1) := by
  refine forall_congr' fun i => and_congr_left' ?_
  change 4 * (((0 : Fin (n i + 1)) : ℕ) : ℝ) - 3 < _ ↔ _
  simp

/-- The box of the constant family of standard cells. -/
theorem mem_boxFamily_standardPath {x : SpacePoint 1} :
    x ∈ boxFamily (standardPath n).I ↔ ∀ i, x.1 i ∈ Ioo (-3 : ℝ) (4 * (n i : ℝ) - 1) :=
  mem_boxFamily_standard (y := (x.1, ExtSimplex.map (OrderHom.const (Fin 2) (0 : Fin 1)) x.2))

/-- The offset of a coordinate near the centre of a gap. -/
theorem gapOffset_eq_sub_gapCentre {σ : GapColour n} {i : Fin 2} {z : ℝ}
    (h : |z - gapCentre σ i| < 2) : gapOffset z = z - gapCentre σ i := by
  fin_cases i
  · exact gapOffset_eq (j := (σ.1 : ℕ)) h
  · exact gapOffset_eq (j := (σ.2 : ℕ)) h

/-- The offset of a point near a core line. -/
theorem gapOffset_of_inGap {σ : GapColour n} {y : Fin 3 → ℝ} (h : InGap σ y) (i : Fin 2) :
    gapOffset (y i.castSucc) = y i.castSucc - gapCentre σ i :=
  gapOffset_eq_sub_gapCentre ((h i).trans one_lt_two)

/-- The time at a parameter of the interval. -/
def pathTime (s : ExtSimplex 1) : ℝ := motionTime OrderHom.id s

/-- The time lies in the unit interval. -/
theorem pathTime_mem_Icc (s : ExtSimplex 1) : pathTime s ∈ Icc (0 : ℝ) 1 :=
  motionTime_mem_Icc _ s

/-- The factor of the scaling at a parameter of the interval. -/
def scaleFactor (S : ℝ) (s : ExtSimplex 1) : ℝ := 1 + pathTime s * (4 * S - 1)

/-- The factor of the scaling is at least one. -/
theorem one_le_scaleFactor (hS : 1 ≤ S) (s : ExtSimplex 1) : 1 ≤ scaleFactor S s :=
  le_add_of_nonneg_right (mul_nonneg (pathTime_mem_Icc s).1 (by linarith))

/-- The scaled height. -/
def scaledHeight (S : ℝ) (s : ExtSimplex 1) (z : ℝ) : ℝ :=
  (1 - pathTime s) * z + pathTime s * beadHeight S z

/-- The scaled point. -/
def scaledPoint (S : ℝ) (x : SpacePoint 1) : Fin 3 → ℝ :=
  ![x.1 0 - gapOffset (x.1 0) + scaleFactor S x.2 * gapOffset (x.1 0),
    x.1 1 - gapOffset (x.1 1) + scaleFactor S x.2 * gapOffset (x.1 1), scaledHeight S x.2 (x.1 2)]

variable (n S) in
/-- The points that the scaling keeps over the gaps. -/
def scaledSet : Set (SpacePoint 1) :=
  {x ∈ (standardPath n).tubeSpace |
    ∀ i : Fin 2, |scaleFactor S x.2 * gapOffset (x.1 i.castSucc)| < 1}

/-- The scaling of the coordinates near the core line over the centre of a pair of gaps. -/
def gapScaling (σ : GapColour n) (S : ℝ) (s : ExtSimplex 1) : Fin 3 → ℝ → ℝ :=
  ![fun z => gapCentre σ 0 + scaleFactor S s * (z - gapCentre σ 0),
    fun z => gapCentre σ 1 + scaleFactor S s * (z - gapCentre σ 1), scaledHeight S s]

/-- The scaled point near a core line. -/
theorem scaledPoint_of_inGap {σ : GapColour n} {x : SpacePoint 1} (h : InGap σ x.1) :
    scaledPoint S x = fun i => gapScaling σ S x.2 i (x.1 i) := by
  have h0 := gapOffset_of_inGap h 0
  have h1 := gapOffset_of_inGap h 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
  funext i
  fin_cases i <;> simp [scaledPoint, gapScaling, h0, h1]

/-- The scaling is smooth near a core line. -/
theorem contDiff_gapScaling (hS : 1 ≤ S) (σ : GapColour n) :
    ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin 2 → ℝ) => fun i =>
      gapScaling σ S (spaceRetract v).2 i (v.1 i) := by
  have ht : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin 2 → ℝ) => pathTime (spaceRetract v).2 :=
    (contDiff_ambientTime (l := 1) OrderHom.id).comp
      ((contDiff_retractToSimplex 1).comp contDiff_snd)
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin 2 → ℝ) => v.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have he : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin 2 → ℝ) => scaleFactor S (spaceRetract v).2 :=
    contDiff_const.add (ht.mul contDiff_const)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (he.mul ((hx 0).sub contDiff_const))
  · exact contDiff_const.add (he.mul ((hx 1).sub contDiff_const))
  · exact ((contDiff_const.sub ht).mul (hx 2)).add (ht.mul ((contDiff_beadHeight hS).comp (hx 2)))

/-- The scaling is continuous near a core line. -/
theorem continuous_gapScaling (hS : 1 ≤ S) (σ : GapColour n) :
    Continuous fun x : SpacePoint 1 => fun i => gapScaling σ S x.2 i (x.1 i) := by
  have h := (contDiff_gapScaling hS σ).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
      Continuous fun x : SpacePoint 1 => (x.1, x.2.1))
  exact h.congr fun x => by simp [spaceRetract, retractToSimplex_val]

/-- The factor of the scaling depends continuously on the parameter. -/
theorem continuous_scaleFactor : Continuous (scaleFactor S) :=
  continuous_const.add ((continuous_motionTime _).mul continuous_const)

/-- The set of the scaling is open. -/
theorem isOpen_scaledSet : IsOpen (scaledSet n S) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨σ, hσ⟩ := (mem_tubeSpace_standardPath.1 hx.1).1
  have hc := continuous_scaleFactor (S := S)
  have ho : ∀ i : Fin 2, ∀ᶠ y : SpacePoint 1 in 𝓝 x,
      |scaleFactor S y.2 * (y.1 i.castSucc - gapCentre σ i)| < 1 := fun i =>
    (isOpen_lt (f := fun y : SpacePoint 1 => |scaleFactor S y.2 * (y.1 i.castSucc - gapCentre σ i)|)
      (by fun_prop) continuous_const).mem_nhds (by
        have := hx.2 i
        rwa [gapOffset_of_inGap hσ] at this)
  filter_upwards [(standardPath n).isOpen_tubeSpace.mem_nhds hx.1,
    (continuous_fst.tendsto x).eventually (eventually_inGap hσ), eventually_all.2 ho]
    with y hy hy' h
  exact ⟨hy, fun i => (gapOffset_of_inGap hy' i).symm ▸ h i⟩

variable (S) in
/-- The derivative of the scaling in each direction. -/
def scalingSlope (x : SpacePoint 1) : Fin 3 → ℝ :=
  ![scaleFactor S x.2, scaleFactor S x.2,
    1 - pathTime x.2 + pathTime x.2 * deriv (beadHeight S) (x.1 2)]

/-- The derivative of the scaling. -/
theorem spaceJacobian_scaledPoint (hS : 1 ≤ S) {x : SpacePoint 1} (hx : x ∈ scaledSet n S) :
    spaceJacobian ((scaledSet n S).indicator (scaledPoint S)) x =
      Matrix.diagonal (scalingSlope S x) := by
  obtain ⟨σ, hσ⟩ := (mem_tubeSpace_standardPath.1 hx.1).1
  refine spaceJacobian_eq_diagonal (φ := gapScaling σ S x.2) (fun i => ?_) ?_
  · have h := fun c : ℝ => ((((hasDerivAt_id' (x.1 i)).sub_const c).const_mul
      (scaleFactor S x.2)).const_add c).congr_deriv (mul_one _)
    fin_cases i
    · exact h (gapCentre σ 0)
    · exact h (gapCentre σ 1)
    · have hb := ((contDiff_beadHeight hS).differentiable (by simp) (x.1 2)).hasDerivAt
      exact (((hasDerivAt_id' (x.1 2)).const_mul (1 - pathTime x.2)).add
        (hb.const_mul (pathTime x.2))).congr_deriv (by simp [scalingSlope])
  · filter_upwards [(isOpen_scaledSet.preimage (continuous_id.prodMk
      continuous_const)).mem_nhds (show (x.1, x.2) ∈ scaledSet n S from hx),
      eventually_inGap hσ] with y hy hy'
    exact (indicator_of_mem (show (y, x.2) ∈ scaledSet n S from hy) _).trans
      (scaledPoint_of_inGap (x := (y, x.2)) hy')

/-- The scaled heights stay over the box. -/
theorem scaledHeight_mem_Ioo (hS : 1 ≤ S) (s : ExtSimplex 1) {z : ℝ}
    (h : z ∈ Ioo (-3 : ℝ) (4 * (n 2 : ℝ) - 1)) :
    scaledHeight S s z ∈ Ioo (-3 : ℝ) (4 * (n 2 : ℝ) - 1) := by
  obtain ⟨h₁, h₂⟩ := beadHeight_mem_Icc hS h.1 h.2
  exact convex_Ioo (-3 : ℝ) (4 * (n 2 : ℝ) - 1) h ⟨by linarith, by linarith⟩
    (sub_nonneg.2 (pathTime_mem_Icc s).2) (pathTime_mem_Icc s).1 (sub_add_cancel 1 (pathTime s))

/-- Over the intervals of the last direction the scaling keeps the interval. -/
theorem abs_scaledHeight_sub_le (hS : 1 ≤ S) (s : ExtSimplex 1) {j : ℕ} {z : ℝ}
    (h : |z - (4 * (j : ℝ) - 2)| ≤ 1) : |scaledHeight S s z - (4 * (j : ℝ) - 2)| ≤ 1 := by
  have hb := beadHeight_of_slab (j := j) hS h
  rw [Int.cast_natCast] at hb
  rw [scaledHeight, hb, show (1 - pathTime s) * z + pathTime s * (4 * (j : ℝ) - 2) -
    (4 * (j : ℝ) - 2) = (1 - pathTime s) * (z - (4 * (j : ℝ) - 2)) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.2 (pathTime_mem_Icc s).2)]
  exact mul_le_one₀ (sub_le_self 1 (pathTime_mem_Icc s).1) (abs_nonneg _) h

/-- The scaled height rests only over intervals. -/
theorem exists_abs_scaledHeight_sub_le (hS : 1 ≤ S) {x : SpacePoint 1}
    (hx : x.1 2 ∈ Ioo (-3 : ℝ) (4 * (n 2 : ℝ) - 1)) (h : scalingSlope S x 2 = 0) :
    ∃ j ≤ n 2, |scaledHeight S x.2 (x.1 2) - (4 * (j : ℝ) - 2)| ≤ 1 := by
  obtain ⟨ht₀, ht₁⟩ := pathTime_mem_Icc x.2
  obtain ⟨h0, h0'⟩ := (add_eq_zero_iff_of_nonneg (sub_nonneg.2 ht₁)
    (mul_nonneg ht₀ (deriv_beadHeight_nonneg hS (x.1 2)))).1 h
  have ht : pathTime x.2 = 1 := (sub_eq_zero.1 h0).symm
  rw [ht, one_mul] at h0'
  obtain ⟨j, hj⟩ := exists_beadHeight_eq hS h0'
  obtain ⟨h₁, h₂⟩ := beadHeight_mem_Icc hS hx.1 hx.2
  rw [hj] at h₁ h₂
  have hj0 : 0 ≤ j := Int.cast_nonneg_iff.1 (show (0 : ℝ) ≤ j by linarith)
  lift j to ℕ using hj0
  rw [Int.cast_natCast] at hj h₂
  refine ⟨j, Nat.cast_le.1 (show (j : ℝ) ≤ n 2 by linarith), ?_⟩
  rw [scaledHeight, ht, hj]
  simp

/-- The scaled point on the set of the scaling, near a core line. -/
theorem exists_indicator_scaledPoint {x : SpacePoint 1} (hx : x ∈ scaledSet n S) :
    ∃ σ : GapColour n, InGap σ x.1 ∧
      (∀ i : Fin 2, |scaleFactor S x.2 * (x.1 i.castSucc - gapCentre σ i)| < 1) ∧
      (scaledSet n S).indicator (scaledPoint S) x = fun i => gapScaling σ S x.2 i (x.1 i) := by
  obtain ⟨σ, hσ⟩ := (mem_tubeSpace_standardPath.1 hx.1).1
  exact ⟨σ, hσ, fun i => gapOffset_of_inGap hσ i ▸ hx.2 i,
    (indicator_of_mem hx _).trans (scaledPoint_of_inGap hσ)⟩

/-- The offset of a scaled point. -/
theorem gapScaling_sub (σ : GapColour n) (S : ℝ) (x : SpacePoint 1) (i : Fin 2) :
    gapScaling σ S x.2 i.castSucc (x.1 i.castSucc) - gapCentre σ i =
      scaleFactor S x.2 * (x.1 i.castSucc - gapCentre σ i) := by
  fin_cases i <;> exact add_sub_cancel_left _ _

variable (n) in
/-- The point of the standard cell under a scaled point. -/
def scaledTarget (S : ℝ) (x : SpacePoint 1) : SpacePoint (Cell.standard n).dim :=
  ((scaledSet n S).indicator (scaledPoint S) x,
    ExtSimplex.map (OrderHom.const (Fin 2) (0 : Fin 1)) x.2)

/-- The height of a point of the strand region. -/
theorem mem_Ioo_of_mem_scaledSet {x : SpacePoint 1} (hx : x ∈ scaledSet n S) :
    x.1 2 ∈ Ioo (-3 : ℝ) (4 * (n 2 : ℝ) - 1) :=
  (mem_tubeSpace_standardPath.1 hx.1).2

/-- The scaling maps to the strand region. -/
theorem scaledTarget_mem (hS : 1 ≤ S) {x : SpacePoint 1} (hx : x ∈ scaledSet n S) :
    scaledTarget n S x ∈ (Cell.standard n).tubeSpace := by
  obtain ⟨σ, -, h, e⟩ := exists_indicator_scaledPoint hx
  refine mem_tubeSpace_standard.2 ⟨⟨σ, fun i => ?_⟩, ?_⟩
  · rw [scaledTarget, e, gapScaling_sub]
    exact h i
  · rw [scaledTarget, e]
    exact scaledHeight_mem_Ioo hS x.2 (mem_Ioo_of_mem_scaledSet hx)

/-- The scaled point lies over an interval if its height does. -/
theorem inSlab_scaledTarget {x : SpacePoint 1} (hx : x ∈ scaledSet n S)
    (h : ∃ j ≤ n 2, |scaledHeight S x.2 (x.1 2) - (4 * (j : ℝ) - 2)| ≤ 1) :
    (Cell.standard n).InSlab 2 (scaledTarget n S x) := by
  refine inSlab_two_standard.2 ?_
  rw [scaledTarget, indicator_of_mem hx]
  exact h

/-- The scaling is smooth. -/
theorem contDiffOn_scaledPoint (hS : 1 ≤ S) :
    ContDiffOn ℝ ∞ (fun v => (scaledSet n S).indicator (scaledPoint S) (spaceRetract v))
      (spaceRetract ⁻¹' scaledSet n S) := fun v hv => by
  obtain ⟨σ, hσ⟩ := (mem_tubeSpace_standardPath.1 (mem_preimage.1 hv).1).1
  refine ((contDiff_gapScaling hS σ).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_scaledSet.preimage (continuous_spaceRetract _)).mem_nhds hv,
    (continuous_fst.tendsto v).eventually (eventually_inGap hσ)] with u hu hu'
  exact (indicator_of_mem (mem_preimage.1 hu) _).trans
    (scaledPoint_of_inGap (x := spaceRetract u) hu')

/-- Points at most `1` from the centre of a gap keep off the ends of the box. -/
theorem mem_Icc_of_abs_sub_le {N : ℕ} (j : Fin N) {z : ℝ} (h : |z - 4 * ((j : ℕ) : ℝ)| ≤ 1) :
    z ∈ Icc (-1 : ℝ) (4 * N - 3) := by
  have hj := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt j.2)
  push_cast at hj
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  exact ⟨by linarith [((j : ℕ).cast_nonneg : (0 : ℝ) ≤ (j : ℕ))], by linarith⟩

/-- The scaled height is continuous. -/
theorem continuous_scaledHeight (hS : 1 ≤ S) :
    Continuous fun x : SpacePoint 1 => scaledHeight S x.2 (x.1 2) := by
  have ht : Continuous fun x : SpacePoint 1 => pathTime x.2 :=
    (continuous_motionTime _).comp continuous_snd
  have hz : Continuous fun x : SpacePoint 1 => x.1 2 := (continuous_apply 2).comp continuous_fst
  exact ((continuous_const.sub ht).mul hz).add
    (ht.mul ((contDiff_beadHeight hS).continuous.comp hz))

/-- The scaling takes compact parts of the box to compact parts. -/
theorem exists_isCompact_scaledTarget (hS : 1 ≤ S) {L : Set (SpacePoint 1)}
    (hL : L ⊆ boxFamily (standardPath n).I) (hLc : IsCompact L) :
    ∃ L' ⊆ boxFamily (Cell.standard n).I, IsCompact L' ∧
      ∀ x ∈ scaledSet n S, x ∈ L → scaledTarget n S x ∈ L' := by
  let B : Fin 3 → Set ℝ := ![Icc (-1) (4 * n 0 - 3), Icc (-1) (4 * n 1 - 3),
    (fun x => scaledHeight S x.2 (x.1 2)) '' L]
  have hB : ∀ i, IsCompact (B i) := fun i => by
    fin_cases i
    exacts [isCompact_Icc, isCompact_Icc, hLc.image (continuous_scaledHeight hS)]
  refine ⟨Set.pi univ B ×ˢ univ, fun y hy => mem_boxFamily_standard.2 fun i => ?_,
    (isCompact_univ_pi hB).prod (subsingleton_univ (α := ExtSimplex 0)).isCompact,
    fun x hx hxL => ⟨fun i _ => ?_, trivial⟩⟩
  · have hI : ∀ N : ℕ, Icc (-1 : ℝ) (4 * N - 3) ⊆ Ioo (-3) (4 * N - 1) := fun N =>
      Icc_subset_Ioo (by norm_num) (by linarith)
    have h := hy.1 i trivial
    fin_cases i
    · exact hI _ h
    · exact hI _ h
    · obtain ⟨x, hx, h⟩ := h
      exact h ▸ scaledHeight_mem_Ioo hS x.2 (mem_boxFamily_standardPath.1 (hL hx) 2)
  · obtain ⟨σ, -, h, e⟩ := exists_indicator_scaledPoint hx
    rw [scaledTarget, e]
    have h' := fun i => (congrArg abs (gapScaling_sub σ S x i)).trans_le (h i).le
    fin_cases i
    · exact mem_Icc_of_abs_sub_le σ.1 (h' 0)
    · exact mem_Icc_of_abs_sub_le σ.2 (h' 1)
    · exact ⟨x, hxL, rfl⟩

/-- The scaling is proper over the strand region. -/
theorem isCompact_scaledTarget (hS : 1 ≤ S) {L : Set (SpacePoint 1)}
    (hL : L ⊆ boxFamily (standardPath n).I) (hLc : IsCompact L)
    {W : Set (SpacePoint (Cell.standard n).dim)} (hW : W ⊆ (Cell.standard n).tubeSpace)
    (hWc : IsCompact W) : IsCompact {x ∈ scaledSet n S | x ∈ L ∧ scaledTarget n S x ∈ W} := by
  let g : GapColour n → SpacePoint 1 → SpacePoint (Cell.standard n).dim := fun σ x =>
    (fun i => gapScaling σ S x.2 i (x.1 i), ExtSimplex.map (OrderHom.const (Fin 2) (0 : Fin 1)) x.2)
  have hg : ∀ σ, Continuous (g σ) := fun σ =>
    (continuous_gapScaling hS σ).prodMk ((ExtSimplex.continuous_map _).comp continuous_snd)
  have hc := continuous_scaleFactor (S := S)
  have hclosed : IsClosed (⋃ σ : GapColour n, {x : SpacePoint 1 |
      ∀ i : Fin 2, |scaleFactor S x.2 * (x.1 i.castSucc - gapCentre σ i)| ≤ 1} ∩ g σ ⁻¹' W) := by
    refine isClosed_iUnion_of_finite fun σ => IsClosed.inter ?_ (hWc.isClosed.preimage (hg σ))
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  convert hLc.inter_right hclosed using 1
  ext x
  constructor
  · rintro ⟨hx, hxL, hxW⟩
    obtain ⟨σ, -, h, e⟩ := exists_indicator_scaledPoint hx
    rw [scaledTarget, e] at hxW
    exact ⟨hxL, mem_iUnion.2 ⟨σ, fun i => (h i).le, hxW⟩⟩
  · rintro ⟨hxL, hx⟩
    obtain ⟨σ, h, hxW⟩ := mem_iUnion.1 hx
    obtain ⟨τ, hτ⟩ := (mem_tubeSpace_standard.1 (hW hxW)).1
    have h' : ∀ i : Fin 2, |scaleFactor S x.2 * (x.1 i.castSucc - gapCentre σ i)| < 1 := fun i => by
      have h₁ := (gapOffset_of_inGap hτ i).symm.trans (gapOffset_eq_sub_gapCentre (σ := σ) (i := i)
        ((congrArg abs (gapScaling_sub σ S x i)).trans_lt ((h i).trans_lt one_lt_two)))
      exact ((congrArg abs (h₁.trans (gapScaling_sub σ S x i))).symm.trans_lt (hτ i))
    have hσ : InGap σ x.1 := fun i => by
      refine lt_of_le_of_lt ?_ (h' i)
      rw [abs_mul, abs_of_pos (one_pos.trans_le (one_le_scaleFactor hS x.2))]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_scaleFactor hS x.2)
    have hxs : x ∈ scaledSet n S := ⟨mem_tubeSpace_standardPath.2 ⟨⟨σ, hσ⟩,
      mem_boxFamily_standardPath.1 (hL hxL) 2⟩, fun i => (gapOffset_of_inGap hσ i).symm ▸ h' i⟩
    refine ⟨hxs, hxL, ?_⟩
    rw [scaledTarget, indicator_of_mem hxs, scaledPoint_of_inGap hσ]
    exact hxW

/-- **The scaling is a tube.** -/
theorem isTubeMap_scaledPoint (hS : 1 ≤ S) :
    IsTubeMap (standardPath n) (Cell.standard n) (OrderHom.const _ 0) (scaledSet n S)
      ((scaledSet n S).indicator (scaledPoint S)) := by
  have hrow : ∀ x ∈ scaledSet n S, ∀ v,
      spaceJacobian ((scaledSet n S).indicator (scaledPoint S)) x *ᵥ v =
        fun i => scalingSlope S x i * v i := fun x hx v => by
    rw [spaceJacobian_scaledPoint hS hx]
    exact funext fun i => Matrix.mulVec_diagonal _ _ i
  have hdet : ∀ x ∈ scaledSet n S,
      (spaceJacobian ((scaledSet n S).indicator (scaledPoint S)) x).det =
        scaleFactor S x.2 * scaleFactor S x.2 * scalingSlope S x 2 := fun x hx => by
    rw [spaceJacobian_scaledPoint hS hx, Matrix.det_diagonal, Fin.prod_univ_three]
    rfl
  have hpos : ∀ x : SpacePoint 1, 0 < scaleFactor S x.2 := fun x =>
    one_pos.trans_le (one_le_scaleFactor hS x.2)
  have hsub : ∀ x ∈ scaledSet n S, ∀ w : Fin 3 → ℝ, ∃ v : Fin 3 → ℝ, v 2 = 0 ∧
      (spaceJacobian ((scaledSet n S).indicator (scaledPoint S)) x *ᵥ v) 0 = w 0 ∧
      (spaceJacobian ((scaledSet n S).indicator (scaledPoint S)) x *ᵥ v) 1 = w 1 :=
    fun x hx w => ⟨![w 0 / scaleFactor S x.2, w 1 / scaleFactor S x.2, 0], rfl, by
      rw [hrow x hx]
      exact ⟨mul_div_cancel₀ _ (hpos x).ne', mul_div_cancel₀ _ (hpos x).ne'⟩⟩
  exact ⟨isOpen_scaledSet, fun x hx => hx.1, fun x hx => indicator_of_notMem hx _,
    fun x hx => scaledTarget_mem hS hx, contDiffOn_scaledPoint hS,
    fun x hx w => (hsub x hx w).imp fun v hv => hv.2,
    fun x hx => (hdet x hx).symm ▸ mul_nonneg (mul_nonneg (hpos x).le (hpos x).le)
      (add_nonneg (sub_nonneg.2 (pathTime_mem_Icc x.2).2)
        (mul_nonneg (pathTime_mem_Icc x.2).1 (deriv_beadHeight_nonneg hS _))),
    fun x hx hd => by
      have h := (mul_eq_zero.1 ((hdet x hx).symm.trans hd)).resolve_left
        (mul_pos (hpos x) (hpos x)).ne'
      exact ⟨inSlab_scaledTarget hx (exists_abs_scaledHeight_sub_le hS
        (mem_Ioo_of_mem_scaledSet hx) h), fun v => (congrFun (hrow x hx v) 2).trans (by
          rw [h, zero_mul])⟩,
    fun x hx hs => ⟨inSlab_scaledTarget hx ((inSlab_two_standardPath.1 hs).imp fun j hj =>
      ⟨hj.1, abs_scaledHeight_sub_le hS x.2 hj.2⟩), fun v hv => (congrFun (hrow x hx v) 2).trans (by
        rw [hv, mul_zero]), hsub x hx⟩,
    fun L hL hLc => exists_isCompact_scaledTarget hS hL hLc,
    fun L hL hLc W hW hWc => isCompact_scaledTarget hS hL hLc hW hWc⟩

variable (n) in
/-- The frames of the scaling: the straight path from its derivative to the identity. -/
def scalingFrame (S : ℝ) : SpacePoint 1 → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (scaledSet n S).indicator fun x t =>
    Matrix.diagonal fun i => (1 - (t : ℝ)) * scalingSlope S x i + t

/-- The frames of the scaling frame it for the rotation `1`. -/
theorem isFraming_scalingFrame (hS : 1 ≤ S) : IsFraming
    (⟨(OrderHom.const _ 0, scaledSet n S, (scaledSet n S).indicator (scaledPoint S)),
      isTubeMap_scaledPoint hS⟩ : TubeMap (standardPath n) (Cell.standard n)) 1
    (scalingFrame n S) := by
  have hslope : ∀ i, Continuous fun x : SpacePoint 1 => scalingSlope S x i := fun i => by
    have ht : Continuous fun x : SpacePoint 1 => pathTime x.2 :=
      (continuous_motionTime _).comp continuous_snd
    have hz : Continuous fun x : SpacePoint 1 => x.1 2 := (continuous_apply 2).comp continuous_fst
    have hd := ((contDiff_beadHeight hS).continuous_deriv (by simp)).comp hz
    fin_cases i
    exacts [continuous_scaleFactor.comp continuous_snd, continuous_scaleFactor.comp continuous_snd,
      (continuous_const.sub ht).add (ht.mul hd)]
  have hpos : ∀ (x : SpacePoint 1) i, 0 ≤ scalingSlope S x i := fun x i => by
    have h := one_pos.le.trans (one_le_scaleFactor hS x.2)
    fin_cases i
    exacts [h, h, add_nonneg (sub_nonneg.2 (pathTime_mem_Icc x.2).2)
      (mul_nonneg (pathTime_mem_Icc x.2).1 (deriv_beadHeight_nonneg hS _))]
  have he : ∀ x ∈ scaledSet n S, ∀ t : unitInterval, scalingFrame n S x t =
      Matrix.diagonal fun i => (1 - (t : ℝ)) * scalingSlope S x i + t := fun x hx t =>
    congrFun (indicator_of_mem hx _) t
  refine ⟨fun x hx t => congrFun (indicator_of_notMem hx _) t, ?_, fun x hx => ?_,
    fun x hx t ht => ?_, fun x hx => ?_⟩
  · refine ContinuousOn.congr (f := fun z : SpacePoint 1 × unitInterval => Matrix.diagonal fun i =>
      (1 - (z.2 : ℝ)) * scalingSlope S z.1 i + z.2) ?_ fun z hz => he _ hz.1 _
    refine (Continuous.matrix_diagonal (continuous_pi fun i => ?_)).continuousOn
    have := hslope i
    fun_prop
  · refine (he x hx 0).trans (Eq.trans ?_ (spaceJacobian_scaledPoint hS hx).symm)
    simp
  · rw [he x hx, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 t.2.2) (hpos x i)) ht
  · refine (he x hx 1).trans ?_
    simp [rotationMatrix]

variable (n) in
/-- **The path of pictures that enlarges neighbourhoods of the core lines.** -/
def scalingPath (hS : 1 ≤ S) : Picture (standardPath n) (Cell.standard n) :=
  ⟨(_, 1, scalingFrame n S), isFraming_scalingFrame hS⟩

variable (n) in
/-- The motion of the bordisms with pictures that the scaling gives. -/
def scalingMotion (hS : 1 ≤ S) : PictureMotion (Cell.standard n) :=
  pathMotion (scalingPath n hS)

section Ends

variable {l m : ℕ} {k : Fin 3 → ℕ} (hS : 1 ≤ S) (q : PictureTuple (Cell.standard n) m k l)

/-- The time of the interval at a parameter of a family. -/
theorem pathTime_map (θ : Fin (l + 1) →o Fin 2) (s : ExtSimplex l) :
    pathTime (ExtSimplex.map θ s) = motionTime θ s :=
  (motionTime_comp OrderHom.id θ s).symm

/-- At the time zero the scaling keeps the points of the strand region. -/
theorem scalingPath_of_time_eq_zero {x : SpacePoint 1} (hx : x ∈ (standardPath n).tubeSpace)
    (ht : pathTime x.2 = 0) : x ∈ scaledSet n S ∧ scaledPoint S x = x.1 ∧ scalingSlope S x = 1 := by
  have he : scaleFactor S x.2 = 1 := by simp [scaleFactor, ht]
  obtain ⟨σ, hσ⟩ := (mem_tubeSpace_standardPath.1 hx).1
  refine ⟨⟨hx, fun i => ?_⟩, funext fun i => ?_, funext fun i => ?_⟩
  · rw [he, one_mul, gapOffset_of_inGap hσ]
    exact hσ i
  · fin_cases i <;> simp [scaledPoint, scaledHeight, he, ht]
  · fin_cases i <;> simp [scalingSlope, he, ht]

/-- The scaling starts at the given pictures. -/
theorem scalingMotion_zero : (scalingMotion n hS).move (OrderHom.const _ 0) q = q := by
  have key : ∀ β, ∀ z ∈ q.1.2.2 β,
      z.target (OrderHom.const (Fin (l + 1)) (0 : Fin 2)) ∈ scaledSet n S ∧
      pushPoint (scalingPath n hS) (OrderHom.const (Fin (l + 1)) 0) z = z := fun β z hz => by
    obtain ⟨hmem, hpt, hs⟩ := scalingPath_of_time_eq_zero (S := S)
      (x := z.target (OrderHom.const (Fin (l + 1)) (0 : Fin 2)))
      (((q.withTime (OrderHom.const _ 0)).2 β).mapsTo z hz)
      ((pathTime_map _ _).trans (motionTime_zero _))
    refine ⟨hmem, Prod.ext rfl (Prod.ext ((indicator_of_mem hmem _).trans hpt)
      (ContinuousMap.ext fun t => ?_))⟩
    have hf : scalingFrame n S (z.target (OrderHom.const (Fin (l + 1)) (0 : Fin 2))) t = 1 := by
      refine (congrFun (indicator_of_mem hmem _) t).trans ?_
      simp [hs]
    refine (congrArg (· * z.2.2 t * rotationMatrix (1 : Matrix.rotationGroup 3)⁻¹) hf).trans ?_
    simp [rotationMatrix]
  refine PictureTuple.ext (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
    (StableStrTuple.rotate_one q.1.2.1) (funext fun β => Set.ext fun z => ?_)
  constructor
  · rintro ⟨w, ⟨hw, -⟩, rfl⟩
    exact (key β w hw).2.symm ▸ hw
  · exact fun hz => ⟨z, ⟨hz, (key β z hz).1⟩, (key β z hz).2⟩

/-- The scaling keeps the framed bordisms. -/
theorem scalingMotion_bordism (θ : Fin (l + 1) →o Fin 2) :
    ((scalingMotion n hS).move θ q).1.2.1 = q.1.2.1 :=
  StableStrTuple.rotate_one q.1.2.1

/-- The enlarged point at the end of the scaling. -/
def enlargedPoint (S : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 0 - gapOffset (y 0) + 4 * S * gapOffset (y 0),
    y 1 - gapOffset (y 1) + 4 * S * gapOffset (y 1), beadHeight S (y 2)]

/-- The straight path of matrices from the derivative of the enlargement to the identity. -/
def enlargedPath (S : ℝ) (y : Fin 3 → ℝ) : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) where
  toFun t := Matrix.diagonal fun i =>
    (1 - (t : ℝ)) * ![4 * S, 4 * S, deriv (beadHeight S) (y 2)] i + t
  continuous_toFun := by fun_prop

/-- At the time one the scaling is the enlargement. -/
theorem scalingPath_of_time_eq_one {x : SpacePoint 1} (ht : pathTime x.2 = 1) :
    scaleFactor S x.2 = 4 * S ∧ scaledPoint S x = enlargedPoint S x.1 ∧
      scalingSlope S x = ![4 * S, 4 * S, deriv (beadHeight S) (x.1 2)] := by
  have he : scaleFactor S x.2 = 4 * S := by
    rw [scaleFactor, ht]
    ring
  refine ⟨he, funext fun i => ?_, funext fun i => ?_⟩
  · fin_cases i <;> simp [scaledPoint, enlargedPoint, scaledHeight, he, ht]
  · fin_cases i <;> simp [scalingSlope, he, ht]

/-- **The end of the scaling.** Of each picture a neighbourhood of the core lines remains. -/
theorem mem_scalingMotion_one {β : Fin m} {z : PicturePoint l} :
    z ∈ ((scalingMotion n hS).move (OrderHom.const _ 1) q).1.2.2 β ↔ ∃ w ∈ q.1.2.2 β,
      (∀ i : Fin 2, |4 * S * gapOffset (w.2.1 i.castSucc)| < 1) ∧
        z = (w.1, enlargedPoint S w.2.1, enlargedPath S w.2.1 * w.2.2) := by
  have hone := fun w : PicturePoint l => scalingPath_of_time_eq_one (S := S)
    (x := w.target (OrderHom.const (Fin (l + 1)) (1 : Fin 2)))
    ((pathTime_map _ _).trans (motionTime_one _))
  have key : ∀ w ∈ q.1.2.2 β, (w.target (OrderHom.const (Fin (l + 1)) (1 : Fin 2)) ∈
      scaledSet n S ↔ ∀ i : Fin 2, |4 * S * gapOffset (w.2.1 i.castSucc)| < 1) := fun w hw => by
    rw [← (hone w).1]
    exact and_iff_right (((q.withTime (OrderHom.const _ 1)).2 β).mapsTo w hw)
  have hpush : ∀ w : PicturePoint l, w.target (OrderHom.const (Fin (l + 1)) (1 : Fin 2)) ∈
      scaledSet n S → pushPoint (scalingPath n hS) (OrderHom.const (Fin (l + 1)) 1) w =
        (w.1, enlargedPoint S w.2.1, enlargedPath S w.2.1 * w.2.2) := fun w hw => by
    refine Prod.ext rfl (Prod.ext ((indicator_of_mem hw _).trans (hone w).2.1)
      (ContinuousMap.ext fun t => ?_))
    have e : scalingFrame n S (w.target (OrderHom.const (Fin (l + 1)) (1 : Fin 2))) t =
        enlargedPath S w.2.1 t := by
      refine (congrFun (indicator_of_mem hw _) t).trans ?_
      rw [(hone w).2.2]
      rfl
    refine (congrArg (· * w.2.2 t * rotationMatrix (1 : Matrix.rotationGroup 3)⁻¹) e).trans ?_
    simp [rotationMatrix]
  constructor
  · rintro ⟨w, ⟨hw, hwU⟩, rfl⟩
    exact ⟨w, hw, (key w hw).1 hwU, hpush w hwU⟩
  · rintro ⟨w, hw, h, rfl⟩
    exact ⟨w, ⟨hw, (key w hw).2 h⟩, hpush w ((key w hw).2 h)⟩

end Ends

end Supplements
