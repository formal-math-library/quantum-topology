/-
The scales of sets of points of a model tree and the blow-up map in its coordinates.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTree
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TreeClusters

/-!
# Scales in the coordinates of a model tree

Some points of a model tree are placed in a Euclidean space by a smooth map which keeps distinct
positions apart and, to first order, the relative differences of the points.  Then the scale of a
set of these points is the scale of its least cluster times a positive smooth function of the
coordinates, so the blow-up map extends smoothly to admissible coordinates with vanishing scales
and the logarithm of a scale is a sum of logarithms of coordinates and a smooth function.

## Main definitions

* `QuantisationTheory.BVBFV.differenceQuotient`: the quotient of a difference of values by a scale.
* `QuantisationTheory.BVBFV.ModelTree.hullShape`: a set of points in units of its least cluster.
* `QuantisationTheory.BVBFV.ModelTree.treeBlowup`: the extended blow-up map.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.clusterScale_eq`: the factorisation of the scales.
* `QuantisationTheory.BVBFV.ModelTree.log_clusterScale_eq`: that of their logarithms.
* `QuantisationTheory.BVBFV.ModelTree.blowupMap_eq_treeBlowup`: the extension agrees with the
  blow-up map at positive scales.
* `QuantisationTheory.BVBFV.ModelTree.contDiffAt_treeBlowup`: it is smooth.
-/

open scoped ContDiff
open FieldTheoryResults.BVBFV Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Quotient

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- For `q = (a, R, v)` the quotient `(f (a + R v) - f a) / R`, and the derivative along `v` at
`R = 0`. -/
def differenceQuotient (f : E → F) (q : E × ℝ × E) : F :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ f (q.1 + (s * q.2.1) • q.2.2) q.2.2

theorem contDiff_differenceQuotient [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (differenceQuotient f) := by
  refine contDiff_intervalIntegral_of_contDiff
    (ψ := fun (q : E × ℝ × E) s => fderiv ℝ f (q.1 + (s * q.2.1) • q.2.2) q.2.2) ?_
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (h1.comp (contDiff_fst.fst.add ((contDiff_snd.mul contDiff_fst.snd.fst).smul
    contDiff_fst.snd.snd))).clm_apply contDiff_fst.snd.snd

theorem differenceQuotient_zero [CompleteSpace F] (f : E → F) (a v : E) :
    differenceQuotient f (a, 0, v) = fderiv ℝ f a v := by
  simp [differenceQuotient]

/-- The difference of values is the scale times the quotient. -/
theorem smul_differenceQuotient [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f) (a : E)
    (R : ℝ) (v : E) : R • differenceQuotient f (a, R, v) = f (a + R • v) - f a := by
  have hg : ContDiff ℝ ∞ fun w => f (a + w) := hf.comp (contDiff_const.add contDiff_id)
  have h := Hadamard.meanFDeriv_apply hg (R • v)
  have hc : Continuous fun s : ℝ => fderiv ℝ (fun w => f (a + w)) (s • R • v) :=
    (hg.fderiv_right (m := ∞) (by simp)).continuous.comp (continuous_id.smul continuous_const)
  rw [Hadamard.meanFDeriv, ContinuousLinearMap.intervalIntegral_apply
    (hc.intervalIntegrable 0 1), add_zero] at h
  rw [← h, differenceQuotient, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [fderiv_comp_add_left, smul_smul]

end Quotient

namespace ModelTree

variable {P : Type*} [DecidableEq P] [Fintype P] {wall : Finset P} (𝒯 : ModelTree P wall)
  {n m D : ℕ}

/-- The least cluster containing the selected points with numbers in `S`. -/
def hullCluster (wall : Finset P) (g : Fin m → P) (S : Finset (Fin m)) : PointCluster P :=
  (S.image g, decide (∃ k ∈ S, g k ∈ wall))

omit [Fintype P] in
theorem leafCluster_le_hullCluster {g : Fin m → P} {S : Finset (Fin m)} {k : Fin m}
    (hk : k ∈ S) : leafCluster wall (g k) ≤ hullCluster wall g S :=
  leafCluster_le_iff.2 ⟨Finset.mem_image_of_mem g hk, fun h => decide_eq_true ⟨k, hk, h⟩⟩

omit [Fintype P] in
theorem joinCluster_le_hullCluster {g : Fin m → P} {S : Finset (Fin m)} {k l : Fin m}
    (hk : k ∈ S) (hl : l ∈ S) : joinCluster wall (g k) (g l) ≤ hullCluster wall g S := by
  refine ⟨?_, Bool.le_iff_imp.2 fun h => ?_⟩
  · simp [joinCluster, hullCluster, Finset.insert_subset_iff, Finset.mem_image_of_mem g hk,
      Finset.mem_image_of_mem g hl]
  · simp only [joinCluster, Bool.or_eq_true, decide_eq_true_eq] at h
    exact decide_eq_true (h.elim (fun h => ⟨k, hk, h⟩) fun h => ⟨l, hl, h⟩)

/-- Of at least two selected points two have the scale of all of them. -/
theorem exists_ratio_joinCluster_eq_one {g : Fin m → P} {S : Finset (Fin m)}
    (hS : 2 ≤ S.card) (c : TreeCoords P n) :
    ∃ k ∈ S, ∃ l ∈ S, k ≠ l ∧ 𝒯.ratio (joinCluster wall (g k) (g l))
      (hullCluster wall g S : WithTop (PointCluster P)) c = 1 := by
  obtain ⟨k, hk⟩ : S.Nonempty := Finset.card_pos.1 (zero_lt_two.trans_le hS)
  by_contra hcon
  push Not at hcon
  have key : ∀ l ∈ S, l ≠ k → ∃ B ∈ 𝒯.nodes.filter (fun B =>
      leafCluster wall (g k) ≤ B ∧ ¬hullCluster wall g S ≤ B), g l ∈ B.1 := by
    intro l hl hlk
    by_contra hno
    push Not at hno
    refine hcon k hk l hl hlk.symm (Finset.prod_eq_one fun B hB => absurd hB fun hB' => ?_)
    obtain ⟨hB, h1, h2⟩ := Finset.mem_filter.1 hB'
    exact hno B (Finset.mem_filter.2 ⟨hB, (leafCluster_le_joinCluster_left _ _).trans h1,
      fun h => h2 (WithTop.coe_le_coe.2 h)⟩) (h1.1 (by simp [joinCluster]))
  obtain ⟨l, hl, hlk⟩ : ∃ l ∈ S, l ≠ k := Finset.exists_mem_ne hS k
  obtain ⟨B₀, hB₀, -⟩ := key l hl hlk
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_maximal ⟨B₀, hB₀⟩
  obtain ⟨hMn, hkM, hMh⟩ := Finset.mem_filter.1 hM
  have hsub : S.image g ⊆ M.1 := Finset.image_subset_iff.2 fun l hl => by
    rcases eq_or_ne l k with rfl | hlk
    · exact hkM.1 (Finset.mem_singleton_self _)
    · obtain ⟨B, hB, hlB⟩ := key l hl hlk
      obtain ⟨hBn, hkB, -⟩ := Finset.mem_filter.1 hB
      rcases 𝒯.le_or_le_of_mem (𝒯.node_mem_items hBn) (𝒯.node_mem_items hMn)
        (hkB.1 (Finset.mem_singleton_self _)) (hkM.1 (Finset.mem_singleton_self _)) with h | h
      exacts [h.1 hlB, (hMmax hB h).1 hlB]
  refine hMh ⟨hsub, Bool.le_iff_imp.2 fun h => ?_⟩
  obtain ⟨l, hl, hw⟩ := of_decide_eq_true h
  exact 𝒯.eq_true_of_mem (𝒯.node_mem_items hMn) (hsub (Finset.mem_image_of_mem g hl)) hw

variable (f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin D)) (g : Fin m → P)

/-- The selected points placed by `f`. -/
def placedPoints (c : TreeCoords P n) (k : Fin m) : EuclideanSpace ℝ (Fin D) :=
  f (𝒯.position c (g k))

/-- The points with numbers in `S`, placed by `f`, in units of the scale of their least
cluster. -/
def hullShape (S : Finset (Fin m)) (c : TreeCoords P n) (k : Fin m) :
    EuclideanSpace ℝ (Fin D) :=
  differenceQuotient f (𝒯.offset (hullCluster wall g S) ⊤ c,
    𝒯.ratio (hullCluster wall g S) ⊤ c,
    𝒯.offset (leafCluster wall (g k)) (hullCluster wall g S : WithTop (PointCluster P)) c)

/-- The blow-up map in the coordinates of the tree, extended to vanishing scales. -/
def treeBlowup (c : TreeCoords P n) : BlowupSpace D m :=
  (𝒯.placedPoints f g c, fun S => (blowupMap (𝒯.hullShape f g S c)).2 S)

/-- The placing `f` **separates** the selected points at the coordinates `c`: it takes distinct
positions to distinct points, and its derivative kills no relative difference. -/
def Separates (c : TreeCoords P n) : Prop :=
  ∀ k l, k ≠ l → (𝒯.position c (g k) ≠ 𝒯.position c (g l) →
      f (𝒯.position c (g k)) ≠ f (𝒯.position c (g l))) ∧
    fderiv ℝ f (𝒯.position c (g k)) (𝒯.pairOffset (g k) (g l) c) ≠ 0

variable {f g}

/-- The placed points of a set through its shape. -/
theorem placedPoints_eq (hf : ContDiff ℝ ∞ f) {S : Finset (Fin m)} {k : Fin m} (hk : k ∈ S)
    (c : TreeCoords P n) :
    𝒯.placedPoints f g c k = f (𝒯.offset (hullCluster wall g S) ⊤ c) +
      𝒯.ratio (hullCluster wall g S) ⊤ c • 𝒯.hullShape f g S c k := by
  rw [hullShape, smul_differenceQuotient hf, ← 𝒯.position_eq (leafCluster_le_hullCluster hk) c]
  simp [placedPoints]

theorem contDiff_hullShape (hf : ContDiff ℝ ∞ f) (S : Finset (Fin m)) :
    ContDiff ℝ ∞ (𝒯.hullShape f g S) :=
  contDiff_pi.2 fun _ => (contDiff_differenceQuotient hf).comp
    ((𝒯.contDiff_offset _ _).prodMk ((𝒯.contDiff_ratio _ _).prodMk (𝒯.contDiff_offset _ _)))

/-- The shape of at least two selected points has positive scale. -/
theorem clusterScale_hullShape_pos (hf : ContDiff ℝ ∞ f) {c : TreeCoords P n}
    (hc : 𝒯.IsAdmissible c) (hg : Injective g) (hsep : 𝒯.Separates f g c) {S : Finset (Fin m)}
    (hS : 2 ≤ S.card) : 0 < clusterScale (𝒯.hullShape f g S c) S := by
  obtain ⟨k, hk, l, hl, hkl, hone⟩ := 𝒯.exists_ratio_joinCluster_eq_one hS c
  refine pos_of_mul_pos_right ((norm_pos_iff.2 ?_).trans_le
    (norm_sub_le_two_mul_clusterScale (𝒯.hullShape f g S c) hl hk)) zero_le_two
  intro h0
  rw [sub_eq_zero] at h0
  have hdiff : 𝒯.offset (leafCluster wall (g l)) (hullCluster wall g S : WithTop (PointCluster P)) c -
      𝒯.offset (leafCluster wall (g k)) (hullCluster wall g S : WithTop (PointCluster P)) c =
      𝒯.pairOffset (g k) (g l) c := by
    have hle := WithTop.coe_le_coe.2 (joinCluster_le_hullCluster (wall := wall) (g := g) hk hl)
    rw [← 𝒯.offset_add_ratio_smul_offset (Finset.singleton_nonempty _)
        (leafCluster_le_joinCluster_left (g k) (g l)) hle c,
      ← 𝒯.offset_add_ratio_smul_offset (Finset.singleton_nonempty _)
        (leafCluster_le_joinCluster_right (g k) (g l)) hle c, hone, pairOffset, one_smul, one_smul]
    abel
  rcases eq_or_ne (𝒯.ratio (hullCluster wall g S) ⊤ c) 0 with hR | hR
  · refine (hsep k l hkl).2 ?_
    have ha : 𝒯.position c (g k) = 𝒯.offset (hullCluster wall g S) ⊤ c := by
      rw [𝒯.position_eq (leafCluster_le_hullCluster hk) c, hR, zero_smul, add_zero]
    simp only [hullShape, hR, differenceQuotient_zero] at h0
    rw [ha, ← hdiff, map_sub, h0, sub_self]
  · refine (hsep k l hkl).1 ?_ ?_
    · intro he
      rw [𝒯.position_eq (leafCluster_le_hullCluster hk) c,
        𝒯.position_eq (leafCluster_le_hullCluster hl) c, add_right_inj] at he
      refine hc.2.2 (g k) (g l) (hg.ne hkl) ?_
      rw [← hdiff, smul_right_injective _ hR he, sub_self]
    · have e1 := 𝒯.placedPoints_eq hf (g := g) hk c
      have e2 := 𝒯.placedPoints_eq hf (g := g) hl c
      rw [h0] at e2
      exact e1.trans e2.symm

/-- The scale of a set of selected points is the scale of its least cluster times that of its
shape. -/
theorem clusterScale_eq (hf : ContDiff ℝ ∞ f) {c : TreeCoords P n}
    (hc : ∀ B ∈ 𝒯.nodes, 0 ≤ c.1 B) (S : Finset (Fin m)) :
    clusterScale (𝒯.placedPoints f g c) S =
      𝒯.ratio (hullCluster wall g S) ⊤ c * clusterScale (𝒯.hullShape f g S c) S :=
  (clusterScale_affine fun _ hk => 𝒯.placedPoints_eq hf hk c).trans
    (by rw [abs_of_nonneg (𝒯.ratio_nonneg hc)])

/-- The logarithm of a scale is a sum of logarithms of coordinates and that of a positive smooth
function. -/
theorem log_clusterScale_eq (hf : ContDiff ℝ ∞ f) {c : TreeCoords P n} (hc : 𝒯.IsAdmissible c)
    (ht : ∀ B ∈ 𝒯.nodes, 0 < c.1 B) (hg : Injective g) (hsep : 𝒯.Separates f g c)
    {S : Finset (Fin m)} (hS : 2 ≤ S.card) :
    Real.log (clusterScale (𝒯.placedPoints f g c) S) =
      (∑ B ∈ 𝒯.nodes.filter (fun B => hullCluster wall g S ≤ B), Real.log (c.1 B)) +
        Real.log (clusterScale (𝒯.hullShape f g S c) S) := by
  rw [𝒯.clusterScale_eq hf hc.1, Real.log_mul (𝒯.ratio_pos ht).ne'
    (𝒯.clusterScale_hullShape_pos hf hc hg hsep hS).ne', ratio,
    Real.log_prod fun B hB => (ht B (Finset.mem_filter.1 hB).1).ne']
  congr 1
  exact Finset.sum_congr (Finset.filter_congr fun B _ => by simp) fun _ _ => rfl

theorem contDiffAt_log_clusterScale_hullShape (hf : ContDiff ℝ ∞ f) {c : TreeCoords P n}
    (hc : 𝒯.IsAdmissible c) (hg : Injective g) (hsep : 𝒯.Separates f g c) {S : Finset (Fin m)}
    (hS : 2 ≤ S.card) :
    ContDiffAt ℝ ∞ (fun c => Real.log (clusterScale (𝒯.hullShape f g S c) S)) c := by
  have hpos := 𝒯.clusterScale_hullShape_pos hf hc hg hsep hS
  simp only [clusterScale_eq_norm] at hpos ⊢
  exact ((((clusterCLM S).contDiff.comp (𝒯.contDiff_hullShape hf S)).contDiffAt).norm ℝ
    (norm_pos_iff.1 hpos)).log hpos.ne'

/-- At positive scales the extension is the blow-up map. -/
theorem blowupMap_eq_treeBlowup (hf : ContDiff ℝ ∞ f) {c : TreeCoords P n}
    (ht : ∀ B ∈ 𝒯.nodes, 0 < c.1 B) :
    blowupMap (𝒯.placedPoints f g c) = 𝒯.treeBlowup f g c := by
  exact Prod.ext rfl (funext fun S => funext fun i =>
    normalisedCluster_affine (𝒯.ratio_pos ht) (fun k hk => 𝒯.placedPoints_eq hf hk c) i)

/-- The extended blow-up map is smooth at admissible coordinates. -/
theorem contDiffAt_treeBlowup (hf : ContDiff ℝ ∞ f) {c : TreeCoords P n} (hc : 𝒯.IsAdmissible c)
    (hg : Injective g) (hsep : 𝒯.Separates f g c) : ContDiffAt ℝ ∞ (𝒯.treeBlowup f g) c := by
  exact (contDiffAt_pi.2 fun k => (hf.comp (𝒯.contDiff_position (g k))).contDiffAt).prodMk
    (contDiffAt_pi.2 fun S => (contDiffAt_blowupMap_snd fun hS =>
      𝒯.clusterScale_hullShape_pos hf hc hg hsep hS).comp c
        (𝒯.contDiff_hullShape hf S).contDiffAt)

end ModelTree

end QuantisationTheory.BVBFV

end
