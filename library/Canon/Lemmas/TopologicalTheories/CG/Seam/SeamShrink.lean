/-
Seams avoiding a closed set, and pieces without a closed set.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Glued
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Shrinking a seam

The collar of a seam can be squeezed off a closed set which misses its middle level, for example
a branch set inside a piece, and then the set can be removed from the glued manifold.

## Main results

* `FarTopology.CG.exists_glued_disjoint_collar`: the squeezed collar.
* `FarTopology.CG.exists_glued_removed`: the second piece without a closed set.
-/

open Set Function Topology

noncomputable section

namespace FarTopology.CG

variable {M V W X : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace X] {iV : C(M, V)} {iW : C(M, W)}

/-- The squeeze of the line onto an interval. -/
def lineSqueeze (ε : ℝ) : C(ℝ, ℝ) :=
  ⟨fun s => ε * (orderIsoIooNegOneOne ℝ s : ℝ),
    continuous_const.mul (continuous_subtype_val.comp (orderIsoIooNegOneOne ℝ).continuous)⟩

/-- The squeeze keeps zero. -/
theorem orderIsoIooNegOneOne_zero : (orderIsoIooNegOneOne ℝ 0 : ℝ) = 0 := by
  simp [orderIsoIooNegOneOne, codRestrict]

/-- The squeeze maps into the interval. -/
theorem abs_lineSqueeze_lt {ε : ℝ} (hε : 0 < ε) (s : ℝ) : |lineSqueeze ε s| < ε := by
  obtain ⟨h₁, h₂⟩ := (orderIsoIooNegOneOne ℝ s).2
  show |ε * _| < ε
  rw [abs_mul, abs_of_pos hε]
  exact mul_lt_of_lt_one_right hε (abs_lt.2 ⟨h₁, h₂⟩)

/-- The squeeze keeps signs. -/
theorem lineSqueeze_nonneg_iff {ε : ℝ} (hε : 0 < ε) {s : ℝ} : 0 ≤ lineSqueeze ε s ↔ 0 ≤ s := by
  show 0 ≤ ε * _ ↔ _
  rw [mul_nonneg_iff_of_pos_left hε]
  conv_lhs => rw [← orderIsoIooNegOneOne_zero]
  exact Subtype.coe_le_coe.trans (orderIsoIooNegOneOne ℝ).le_iff_le

/-- The squeeze keeps signs. -/
theorem lineSqueeze_nonpos_iff {ε : ℝ} (hε : 0 < ε) {s : ℝ} : lineSqueeze ε s ≤ 0 ↔ s ≤ 0 := by
  show ε * _ ≤ 0 ↔ _
  have h : (orderIsoIooNegOneOne ℝ s : ℝ) ≤ 0 ↔ s ≤ 0 := by
    conv_lhs => rw [← orderIsoIooNegOneOne_zero]
    exact Subtype.coe_le_coe.trans (orderIsoIooNegOneOne ℝ).le_iff_le
  exact ⟨fun hs => h.1 (nonpos_of_mul_nonpos_right hs hε),
    fun hs => mul_nonpos_of_nonneg_of_nonpos hε.le (h.2 hs)⟩

/-- The squeeze is an open embedding. -/
theorem isOpenEmbedding_lineSqueeze {ε : ℝ} (hε : 0 < ε) : IsOpenEmbedding (lineSqueeze ε) :=
  ((Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding) :)

/-- **Squeezing the collar off a closed set.** -/
theorem exists_glued_disjoint_collar [CompactSpace M] (S : Rho.Glued iV iW X) {C : Set X}
    (hC : IsClosed C) (hd : ∀ m, S.seam.mid m ∉ C) :
    ∃ S' : Rho.Glued iV iW X, S'.eA = S.eA ∧ S'.eB = S.eB ∧ S'.seam.A = S.seam.A ∧
      S'.seam.B = S.seam.B ∧ Disjoint (range S'.seam.collar) C := by
  obtain ⟨u, v, hu, -, h0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_univ (X := M)) (hC.isOpen_compl.preimage S.seam.collar.continuous)
    (by rintro ⟨s, m⟩ ⟨(rfl : s = 0), -⟩; exact hd m)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (h0 rfl)
  let c : C(ℝ × M, X) :=
    S.seam.collar.comp ((lineSqueeze ε).prodMap (ContinuousMap.id M))
  have h0c : ∀ m, c (0, m) = S.seam.collar (0, m) := fun m => by
    show S.seam.collar (ε * _, m) = _
    rw [orderIsoIooNegOneOne_zero, mul_zero]
  refine ⟨{
    seam :=
      { A := S.seam.A
        B := S.seam.B
        collar := c
        isOpenEmbedding :=
          S.seam.isOpenEmbedding.comp ((isOpenEmbedding_lineSqueeze hε).prodMap .id)
        isClosed_A := S.seam.isClosed_A
        isClosed_B := S.seam.isClosed_B
        union := S.seam.union
        inter := fun x hx => by
          obtain ⟨m, rfl⟩ := S.seam.inter hx
          exact ⟨m, h0c m⟩
        mem_A := fun s m => (S.seam.mem_A _ m).trans (lineSqueeze_nonneg_iff hε)
        mem_B := fun s m => (S.seam.mem_B _ m).trans (lineSqueeze_nonpos_iff hε) }
    eA := S.eA
    eB := S.eB
    isEmbedding_eA := S.isEmbedding_eA
    isEmbedding_eB := S.isEmbedding_eB
    range_eA := S.range_eA
    range_eB := S.range_eB
    eA_comp := S.eA_comp.trans (ContinuousMap.ext fun m => (h0c m).symm)
    eB_comp := S.eB_comp.trans (ContinuousMap.ext fun m => (h0c m).symm)
    exists_chart := S.exists_chart }, rfl, rfl, rfl, rfl, disjoint_left.2 ?_⟩
  rintro _ ⟨⟨s, m⟩, rfl⟩ hC'
  refine huv (show (lineSqueeze ε s, m) ∈ u ×ˢ v from ⟨hεu ?_, hv trivial⟩) hC'
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  exact abs_lineSqueeze_lt hε s

/-- **Removing a closed set from the second piece.** -/
theorem exists_glued_removed (S : Rho.Glued iV iW X) {T : Set W} (hT : IsClosed T)
    (hd : Disjoint (range S.seam.collar) (S.eB '' T)) :
    ∃ (hm : ∀ m, iW m ∈ Tᶜ)
      (S' : Rho.Glued iV (⟨fun m => ⟨iW m, hm m⟩, iW.continuous.subtype_mk _⟩ : C(M, ↥Tᶜ))
        ↥(S.eB '' T)ᶜ),
      (∀ v, (S'.eA v : X) = S.eA v) ∧ (∀ w, (S'.eB w : X) = S.eB w) ∧
        S'.seam.A = Subtype.val ⁻¹' S.seam.A ∧ S'.seam.B = Subtype.val ⁻¹' S.seam.B ∧
        ∀ p, (S'.seam.collar p : X) = S.seam.collar p := by
  have hcol : ∀ p, S.seam.collar p ∈ (S.eB '' T)ᶜ := fun p =>
    disjoint_left.1 hd (mem_range_self p)
  have hm : ∀ m, iW m ∈ Tᶜ := fun m h => hcol (0, m) ⟨iW m, h, by
    rw [← ContinuousMap.comp_apply, S.eB_comp, Rho.Seam.mid_apply]⟩
  have hA : ∀ v, S.eA v ∈ (S.eB '' T)ᶜ := by
    rintro v ⟨w, hw, he⟩
    have hAB : S.eA v ∈ S.seam.A ∩ S.seam.B :=
      ⟨S.range_eA ▸ mem_range_self v, S.range_eB ▸ ⟨w, he⟩⟩
    obtain ⟨m, hmm⟩ := S.seam.inter_eq.subset hAB
    exact hcol (0, m) ⟨w, hw, he.trans hmm.symm⟩
  have hB : ∀ w : ↥Tᶜ, S.eB w ∈ (S.eB '' T)ᶜ := fun w ⟨w', hw', he⟩ =>
    w.2 (S.isEmbedding_eB.injective he ▸ hw')
  have hcl : IsClosed (S.eB '' T) := by
    obtain ⟨C, hC, hCT⟩ := S.isEmbedding_eB.isInducing.isClosed_iff.1 hT
    rw [← hCT, image_preimage_eq_inter_range, S.range_eB]
    exact hC.inter S.seam.isClosed_B
  refine ⟨hm, {
    seam :=
      { A := Subtype.val ⁻¹' S.seam.A
        B := Subtype.val ⁻¹' S.seam.B
        collar := ⟨fun p => ⟨S.seam.collar p, hcol p⟩, S.seam.collar.continuous.subtype_mk _⟩
        isOpenEmbedding := IsOpenEmbedding.of_comp _ hcl.isOpen_compl.isOpenEmbedding_subtypeVal
          (S.seam.isOpenEmbedding)
        isClosed_A := S.seam.isClosed_A.preimage continuous_subtype_val
        isClosed_B := S.seam.isClosed_B.preimage continuous_subtype_val
        union := by rw [← preimage_union, S.seam.union, preimage_univ]
        inter := fun x hx => by
          obtain ⟨m, hx'⟩ := S.seam.inter hx
          exact ⟨m, Subtype.ext hx'⟩
        mem_A := S.seam.mem_A
        mem_B := S.seam.mem_B }
    eA := ⟨fun v => ⟨S.eA v, hA v⟩, S.eA.continuous.subtype_mk _⟩
    eB := ⟨fun w => ⟨S.eB w, hB w⟩, (S.eB.continuous.comp continuous_subtype_val).subtype_mk _⟩
    isEmbedding_eA := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val S.isEmbedding_eA
    isEmbedding_eB := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (S.isEmbedding_eB.comp IsEmbedding.subtypeVal)
    range_eA := ?_
    range_eB := ?_
    eA_comp := ContinuousMap.ext fun m => Subtype.ext (congrArg (fun f => f m) S.eA_comp)
    eB_comp := ContinuousMap.ext fun m => Subtype.ext (congrArg (fun f => f m) S.eB_comp)
    exists_chart := fun x => ?_ }, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  · ext x
    rw [mem_preimage, ← S.range_eA]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩
  · ext x
    rw [mem_preimage, ← S.range_eB]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩,
      fun ⟨w, hw⟩ => ⟨⟨w, fun h => x.2 ⟨w, h, hw⟩⟩, Subtype.ext hw⟩⟩
  · obtain ⟨Φ, hΦ⟩ := S.exists_chart x
    exact ⟨Φ.subtypeRestr (s := ⟨_, hcl.isOpen_compl⟩) ⟨x⟩, by simpa using hΦ⟩

end FarTopology.CG
