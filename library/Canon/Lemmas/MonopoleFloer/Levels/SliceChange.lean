/-
Sections over the slice for the data of a family.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.NearCylinders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SlicePairs
import Canon.Lemmas.SeibergWitten.LargeField.SmoothCurve

/-!
# Sections over the slice for a family of data

The data of a family have different metrics on one three-manifold.  At near points the metrics are
near each other, and so at all points the square integrable sections are the same.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.sliceChange s t`: sections over the slice at two points.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.eventually_isNear`: pairs over the cylinders at near
  points.
-/

open scoped ContDiff Topology NNReal
open Set Filter Manifold UniformSpace
open SeibergWitten.LargeField (exists_contDiff_pieces)

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

/-- What holds along all smooth curves through a point holds near this point. -/
private theorem eventually_of_forall_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : V → Prop} {t : V}
    (h : ∀ c : ℝ → V, ContDiff ℝ ∞ c → c 0 = t → ∀ᶠ a in 𝓝 0, p (c a)) : ∀ᶠ s in 𝓝 t, p s := by
  by_contra h1
  have h2 (n : ℕ) : ∃ s, ¬p s ∧ ‖s - t‖ ≤ ((n.factorial : ℝ))⁻¹ := by
    obtain ⟨s, hs, hs'⟩ := ((not_eventually.1 h1).and_eventually
      (Metric.closedBall_mem_nhds t (inv_pos.2 (Nat.cast_pos.2 n.factorial_pos)))).exists
    exact ⟨s, hs, mem_closedBall_iff_norm.1 hs'⟩
  choose s hs hs' using h2
  obtain ⟨c, hc, hc0, h3, -⟩ := exists_contDiff_pieces (J := Unit) (g := fun _ _ => 1)
    (fun _ => contDiff_const) (b := fun n _ => s n - t) fun _ k => by
      refine .of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        (Real.summable_pow_div_factorial (2 ^ k))
      exact (mul_le_mul_of_nonneg_left (hs' n) (by positivity)).trans_eq (div_eq_mul_inv _ _).symm
  have h4 := h (fun a => c a + t) (hc.add contDiff_const) (by simp [hc0])
  have h5 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨n, hn⟩ := (h5.eventually h4).exists
  refine hs n ?_
  have h6 := h3 n 0 (by norm_num)
  simp only [zero_div, add_zero, mul_one] at h6
  simpa [h6] using hn

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- The pairs on the cylinders over the data at two near times. -/
private theorem eventually_isNear_path (P : DataPath Y) (t : ℝ) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 t, (P.datum t).spinc.pairs.IsNear (P.datum s).spinc.pairs δ := by
  obtain ⟨ρ, hρ, h1⟩ := P.exists_isNear t hδ
  filter_upwards [Metric.closedBall_mem_nhds t hρ] with s hs
  have h2 := h1 (σ := fun _ => s) contDiff_const (fun _ => hs) fun _ => by simp [hρ.le]
  have h3 : (P.datum s).spinc.plus.IsIdentification
      (P.comp (σ := fun _ => s) contDiff_const).lineSpinors.plus (.refl (ℝ × Y)) := by
    rw [← OpenPartialHomeomorph.ofSet_univ_eq_refl]
    exact ((P.comp contDiff_const).isIdentification_lineSpinors (Q := P) rfl isOpen_univ
      fun _ _ => rfl).1
  have h4 : δ + 0 + δ * 0 = δ := by simp
  exact h4 ▸ h2.trans (.of_isIdentification (SpincBundle.isIdentification_pairs h3))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **The pairs on the cylinders** over the data at two near points. -/
theorem eventually_isNear (t : V) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 t, (P.datum t).spinc.pairs.IsNear (P.datum s).spinc.pairs δ :=
  eventually_of_forall_curve fun _ hc h => h ▸ (P.comp hc).eventually_isNear_path 0 hδ

/-- Paths of triples on the slice at near points. -/
theorem isNear_cylinder {s t : V} {δ : ℝ≥0}
    (h : (P.datum s).spinc.pairs.IsNear (P.datum t).spinc.pairs δ) :
    (P.datum s).pairs.cylinder.IsNear (P.datum t).pairs.cylinder δ :=
  h.of_isParallel (P.datum s).isParallel_slicePair (P.datum t).isParallel_slicePair

/-- Triples on the slice at all points. -/
theorem exists_isNear_pairs (s t : V) : ∃ δ, (P.datum s).pairs.IsNear (P.datum t).pairs δ := by
  refine isPreconnected_univ.induction₂
    (fun s t => ∃ δ, (P.datum s).pairs.IsNear (P.datum t).pairs δ) (fun s _ => ?_)
      (fun r s t _ _ _ h h' => ?_) (fun s t _ _ h => ?_) (mem_univ s) (mem_univ t)
  · rw [nhdsWithin_univ]
    exact (P.eventually_isNear s one_pos).mono fun t h => ⟨1, (P.isNear_cylinder h).of_cylinder⟩
  · obtain ⟨δ, h⟩ := h
    obtain ⟨δ', h'⟩ := h'
    exact ⟨_, h.trans h'⟩
  · obtain ⟨δ, h⟩ := h
    exact ⟨δ, h.symm⟩

/-- **Sections over the slice** at the points `s` and `t`: the same functions. -/
def sliceChange (s t : V) : Completion (SmoothSection (P.datum s).pairs) ≃L[ℝ]
    Completion (SmoothSection (P.datum t).pairs) :=
  (P.exists_isNear_pairs s t).choose_spec.sliceChange

theorem sliceChange_coe {s t : V} {v : SmoothSection (P.datum s).pairs}
    {w : SmoothSection (P.datum t).pairs} (h : ∀ y, w y = v y) :
    P.sliceChange s t v = (w : Completion (SmoothSection (P.datum t).pairs)) :=
  (P.exists_isNear_pairs s t).choose_spec.sliceChange_coe h

theorem sliceChange_sliceChange (r s t : V) (x : Completion (SmoothSection (P.datum r).pairs)) :
    P.sliceChange s t (P.sliceChange r s x) = P.sliceChange r t x :=
  (P.exists_isNear_pairs r s).choose_spec.sliceChange_sliceChange _ _ x

theorem symm_sliceChange (s t : V) : (P.sliceChange t s).symm = P.sliceChange s t :=
  ContinuousLinearEquiv.ext <| funext fun x => (P.sliceChange t s).symm_apply_eq.2 <|
    ((P.sliceChange s s).injective (P.sliceChange_sliceChange s s s x).symm).trans
      (P.sliceChange_sliceChange s t s x).symm

end FurtherProofs.MonopoleKnot.DataPath
