import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitModel.Cut
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.YGraphClasper
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.BlockTrack
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Box
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero

/-!
# Charts of slots of time

The box of a model is put round the axis into a slot of time, over three consecutive positions. A
compact part of the box extends to a chart of all of space with values in the box.

## Main definitions

* `Canon.YGraphModel.slotMap`: the box put into a slot.

## Main results

* `Canon.YGraphModel.isPositiveEmbeddingOn_slotMap`
* `Canon.YGraphModel.exists_squeeze`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

namespace Canon

open StrandSystem
open UnknotTube (V)

/-- The map of space into the sphere is a positive embedding. -/
theorem isPositiveEmbeddingOn_toSphereThree :
    Clasper.IsPositiveEmbeddingOn (ManifoldOrientation.sphere 3) univ toSphereThree :=
  ⟨isOpenEmbedding_toSphereThree.comp isOpen_univ.isOpenEmbedding_subtypeVal,
    contMDiff_toSphereThree.contMDiffOn, finrank_euclideanSpace_fin, fun p _ =>
      isPositiveFrame_differential_single (preservesOrientationAt_toSphereThree p)⟩

namespace YGraphModel

theorem isOpen_box : IsOpen box :=
  ((isOpen_Ioo (a := (0 : ℝ)) (b := 4)).preimage (by fun_prop : Continuous fun p : V => p 0)).inter
    (((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage
        (by fun_prop : Continuous fun p : V => p 1)).inter
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage (by fun_prop : Continuous fun p : V => p 2)))

/-- The box put round the axis into the slot of time from `a` in the period `L`, over the three
positions after `o`. -/
def slotMap (o : ℕ) (a L : ℝ) (p : V) : V :=
  sweep ((a + p 2) / L) (toBlock o (p 0, p 1))

theorem slotMap_boxPoint (o : ℕ) (a L : ℝ) (v : ℝ × ℝ) (t : ℝ) :
    slotMap o a L (boxPoint v t) = sweep ((a + t) / L) (toBlock o v) := by
  simp [slotMap, boxPoint]

theorem contDiff_slotMap (o : ℕ) (a L : ℝ) : ContDiff ℝ ∞ (slotMap o a L) := by
  have c := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)
  exact contDiff_sweep ((contDiff_const.add (c 2)).div_const L)
    ((contDiff_const.add (c 0)).prodMk (c 1))

/-- A point of a slot is a point of the period. -/
theorem angle_mem {a L t : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (haL : a + 1 ≤ L)
    (ht : t ∈ Ioo (0 : ℝ) 1) : (a + t) / L ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by linarith [ht.1]) hL, (div_lt_one hL).2 (by linarith [ht.2])⟩

theorem sweep_eq_of_mem {θ θ' : ℝ} {v v' : ℝ × ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hθ' : θ' ∈ Ico (0 : ℝ) 1)
    (h : sweep θ v = sweep θ' v') : θ = θ' ∧ v = v' := by
  obtain ⟨hv, k, hk⟩ := sweep_eq_sweep h
  have h₁ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hθ.1, hθ'.2]
  have h₂ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hθ.2, hθ'.1]
  obtain rfl : k = 0 := by
    have := Int.cast_lt.1 h₁
    have := Int.cast_lt.1 h₂
    omega
  exact ⟨by simpa using hk.symm, hv⟩

/-- The map into a slot turns positive frames into positive frames. -/
theorem exists_hasFDerivAt_slotMap (o : ℕ) (a : ℝ) {L : ℝ} (hL : 0 < L) (q : V) :
    ∃ D : V →L[ℝ] V, HasFDerivAt (slotMap o a L) D q ∧ 0 < LinearMap.det D.toLinearMap := by
  have hs := contDiff_slotMap o a L
  refine ⟨fderiv ℝ (slotMap o a L) q, (hs.differentiable (by simp) q).hasFDerivAt, ?_⟩
  set R := exp (-((o : ℝ) + q 0)) with hR
  set θ := (a + q 2) / L with hθ
  have key : ∀ v : V, fderiv ℝ (slotMap o a L) q v =
      !₂[-(v 0) * R * cos (2 * π * θ) - R * sin (2 * π * θ) * (2 * π / L * v 2),
        -(v 0) * R * sin (2 * π * θ) + R * cos (2 * π * θ) * (2 * π / L * v 2), v 1] := by
    intro v
    have hl : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hd := ((hs.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
    have hco : ∀ i, HasDerivAt (fun s : ℝ => (q + s • v) i) (v i) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
    have hE := ((hco 0).const_add (o : ℝ)).fun_neg.exp
    have hT := (((hco 2).const_add a).div_const L).const_mul (2 * π)
    ext i
    refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hd).unique ?_
    fin_cases i
    · refine ((hE.mul hT.cos).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp [θ, R]; ring
      · simp [slotMap, sweep, toBlock]
    · refine ((hE.mul hT.sin).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp [θ, R]; ring
      · simp [slotMap, sweep, toBlock]
    · refine (hco 1).congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp [slotMap, sweep, toBlock]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, key]
  have hB : 0 < 2 * π / L := by positivity
  have hR0 : 0 < R := exp_pos _
  nlinarith [sin_sq_add_cos_sq (2 * π * θ), mul_pos hB (mul_pos hR0 hR0)]

/-- The box is put into the slot as a positive embedding. -/
theorem isPositiveEmbeddingOn_slotMap (o : ℕ) {a L : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (haL : a + 1 ≤ L) :
    Clasper.IsPositiveEmbeddingOn (standardOrientation 3) box (slotMap o a L) := by
  refine Clasper.isPositiveEmbeddingOn_of_det_pos isOpen_box
    (contDiff_slotMap o a L).contDiffOn (fun p hp q hq h => ?_) fun q _ =>
      exists_hasFDerivAt_slotMap o a hL q
  obtain ⟨hθ, hv⟩ := sweep_eq_of_mem (Ioo_subset_Ico_self (angle_mem hL ha haL hp.2.2))
    (Ioo_subset_Ico_self (angle_mem hL ha haL hq.2.2)) h
  rw [div_left_inj' hL.ne', add_right_inj] at hθ
  simp only [toBlock, Prod.mk.injEq, add_right_inj] at hv
  ext i
  fin_cases i
  exacts [hv.1, hv.2, hθ]

/-- Slots after one another are disjoint. -/
theorem disjoint_slotMap {o o' : ℕ} {a a' L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (haL : a + 1 ≤ L)
    (ha' : 0 ≤ a') (haL' : a' + 1 ≤ L) (h : a + 1 ≤ a' ∨ a' + 1 ≤ a) :
    Disjoint (slotMap o a L '' box) (slotMap o' a' L '' box) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  obtain ⟨hθ, -⟩ := sweep_eq_of_mem (Ioo_subset_Ico_self (angle_mem hL ha' haL' hq.2.2))
    (Ioo_subset_Ico_self (angle_mem hL ha haL hp.2.2)) e
  rw [div_left_inj' hL.ne'] at hθ
  rcases h with h | h <;> linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2]

/-- An increasing map of the line into an open interval which fixes a concentric one. -/
theorem exists_lineSqueeze (c : ℝ) {b B : ℝ} (hb : 0 ≤ b) (hB : b < B) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, ∃ d, 0 < d ∧ HasDerivAt f d t) ∧
      (∀ t, f t ∈ Ioo (c - B) (c + B)) ∧ ∀ t, |t - c| ≤ b → f t = t := by
  refine ⟨fun t => c + ClaspModel.clamp b B (t - c),
    contDiff_const.add (ClaspModel.contDiff_clamp.comp (contDiff_id.sub contDiff_const)),
    fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · obtain ⟨d, hd, h⟩ := ClaspModel.exists_hasDerivAt_clamp hb hB (t - c)
    exact ⟨d, hd, by simpa using (h.comp t ((hasDerivAt_id t).sub_const c)).const_add c⟩
  · obtain ⟨h, h'⟩ := abs_lt.1 (ClaspModel.clamp_props hb hB (t - c)).2
    constructor <;> linarith
  · show c + _ = t
    rw [(ClaspModel.clamp_props hb hB (t - c)).1 ht]
    ring

/-- A compact part of the box is fixed by a chart of space with values in the box. -/
theorem exists_squeeze {K : Set V} (hK : IsCompact K) (hKb : K ⊆ box) :
    ∃ G : V → V, Clasper.IsPositiveEmbeddingOn (standardOrientation 3) univ G ∧
      (∀ p, G p ∈ box) ∧ ∀ p ∈ K, G p = p := by
  -- how near the boundary of the box a point is
  set m : V → ℝ := fun p => max (|p 0 - 2| / 2) (max |p 1| (2 * |p 2 - 1 / 2|)) with hm
  obtain ⟨r, hr₀, hr₁, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ p ∈ K, m p ≤ r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, fun p hp => hp.elim⟩
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (f := m) (Continuous.continuousOn (by fun_prop))
    refine ⟨m x, le_max_of_le_right (le_max_of_le_left (abs_nonneg _)), ?_, fun p hp => hmax hp⟩
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, d, d'⟩ := hKb hx
    simp only [hm, max_lt_iff, div_lt_one (two_pos (α := ℝ)), abs_lt]
    refine ⟨⟨?_, ?_⟩, ⟨b, b'⟩, ?_⟩
    · linarith
    · linarith
    · rw [← lt_div_iff₀' (two_pos (α := ℝ)), abs_lt]
      constructor <;> linarith
  obtain ⟨f, cf, hf, f_mem, f_eq⟩ :=
    exists_lineSqueeze 2 (b := 2 * r) (B := 2) (by linarith) (by linarith)
  obtain ⟨g, cg, hg, g_mem, g_eq⟩ := exists_lineSqueeze 0 hr₀ hr₁
  obtain ⟨k, ck, hk, k_mem, k_eq⟩ :=
    exists_lineSqueeze (1 / 2) (b := r / 2) (B := 1 / 2) (by linarith) (by linarith)
  refine ⟨fun p => !₂[f (p 0), g (1 * p 1), k (1 * p 2)],
    SplitModel.isPositiveEmbeddingOn_triangular hf hg hk cf cg ck contDiff_const contDiff_const
      (fun _ => one_pos) fun _ => one_pos, fun p => ?_, fun p hp => ?_⟩
  · obtain ⟨h₀, h₀'⟩ := f_mem (p 0)
    obtain ⟨h₁, h₁'⟩ := g_mem (p 1)
    obtain ⟨h₂, h₂'⟩ := k_mem (p 2)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  · have h := hr p hp
    simp only [hm, max_le_iff, div_le_iff₀ (two_pos (α := ℝ))] at h
    obtain ⟨l₀, l₁, l₂⟩ := h
    ext i
    fin_cases i
    · simpa using f_eq (p 0) (by linarith)
    · simpa using g_eq (p 1) (by simpa using l₁)
    · simpa using k_eq (p 2) (by linarith)

end YGraphModel

end Canon

end
