/-
Every class of a Seifert surface is that of a smooth closed curve of the surface.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Knot.SeifertSmoothPath
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.Surface.PlanarLoops

/-!
# Smooth closed curves in a surface

A loop of a compact surface with boundary can be moved off the boundary, then smoothed relative
to its base point so that it stands still near that point, and then closed up to a smooth periodic
curve.

## Main results

* `StandardForms.Blanchfield.exists_smooth_representsLoop_surface`: the smooth curve.
-/

open Set Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace StandardForms.Blanchfield

/-- A smooth map that is constant, with one value, left of `1/3` and right of `2/3`, repeats
smoothly with period one. -/
theorem contDiff_comp_fract_of_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : ContDiff ℝ ∞ f) {c : V} (h0 : ∀ t : ℝ, t ≤ 1 / 3 → f t = c)
    (h1 : ∀ t : ℝ, 2 / 3 ≤ t → f t = c) : ContDiff ℝ ∞ fun t : ℝ => f (Int.fract t) := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  by_cases hz : Int.fract t₀ = 0
  · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := c)) ?_
    filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ (by norm_num : (0 : ℝ) < 1 / 4))
      (lt_add_of_pos_right t₀ (by norm_num : (0 : ℝ) < 1 / 4))] with t ht
    have ht₀ : (⌊t₀⌋ : ℝ) = t₀ := by linarith [Int.fract_add_floor t₀]
    rcases le_or_gt t₀ t with hle | hlt
    · refine h0 _ ?_
      have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith [ht.2]⟩
      rw [Int.fract, hfl]
      linarith [ht.2]
    · refine h1 _ ?_
      have hfl : ⌊t⌋ = ⌊t₀⌋ - 1 := Int.floor_eq_iff.2
        ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
      rw [Int.fract, hfl]
      push_cast
      linarith [ht.1]
  · have hpos : 0 < Int.fract t₀ := lt_of_le_of_ne (Int.fract_nonneg t₀) (Ne.symm hz)
    refine ContDiffAt.congr_of_eventuallyEq
      ((hf.comp (contDiff_id.sub contDiff_const (g := fun _ : ℝ => (⌊t₀⌋ : ℝ)))).contDiffAt) ?_
    filter_upwards [Ioo_mem_nhds (show (⌊t₀⌋ : ℝ) < t₀ by linarith [Int.fract_add_floor t₀])
      (Int.lt_floor_add_one t₀)] with t ht
    have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
    simp [Int.fract, hfl]

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- **A smooth curve for each class.**  Every element of the fundamental group of a compact
surface of `ℝ³` with boundary `C` is represented by a smooth closed curve of the surface. -/
theorem exists_smooth_representsLoop_surface (hC : IsClosed C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) {g n : ℕ} (hType : Surface.IsOfType F g n 0)
    (hplanar : ∀ p : F, Surface.IsPlanarAt p → (p : EuclideanSpace ℝ (Fin 3)) ∉ C) {x₀ : F}
    (γ : FundamentalGroup F x₀) :
    ∃ a : C(Circle, F), ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      FundamentalGroup.RepresentsLoop γ a := by
  obtain ⟨c, hcpl, hcrep⟩ := hType.exists_representsLoop_isPlanarAt γ
  let c' : C(Circle, ↥(F \ C)) := ⟨fun z => ⟨c z, (c z).2, hplanar _ (hcpl z)⟩,
    (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
  obtain ⟨p, f, hp, hf, hfp, hf0, hf1, -⟩ :=
    exists_smooth_path hC hint (FundamentalGroup.circleLoop c') one_pos
  have hh : ContDiff ℝ ∞ fun t : ℝ => f (Int.fract (t / (2 * Real.pi))) :=
    (contDiff_comp_fract_of_const hf hf0 hf1).comp (contDiff_id.div_const (2 * Real.pi))
  have hmem : ∀ t : ℝ, f (Int.fract t) ∈ F \ C := fun t => by
    have h1 := hfp ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [h1]
    exact (p _).2
  obtain ⟨a', ha'⟩ := exists_circleMap_of_periodic
    (f := fun t : ℝ => (⟨f (Int.fract (t / (2 * Real.pi))), hmem _⟩ : ↥(F \ C)))
    (hh.continuous.subtype_mk _) (fun t => Subtype.ext (by
      show f (Int.fract ((t + 2 * Real.pi) / (2 * Real.pi))) = f (Int.fract (t / (2 * Real.pi)))
      rw [add_div, div_self (by positivity), Int.fract_add_one]))
  have hap : ∀ t : unitInterval, a' (Circle.exp (2 * Real.pi * t)) = p t := fun t => by
    rw [ha']
    refine Subtype.ext ?_
    show f (Int.fract (2 * Real.pi * (t : ℝ) / (2 * Real.pi))) = _
    rw [mul_div_cancel_left₀ _ (by positivity)]
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [h, Int.fract_one, hf0 0 (by norm_num), show t = 1 from Subtype.ext h, p.target]
    · rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩]
      exact hfp t
  have hhom : c'.Homotopic a' :=
    FundamentalGroup.homotopic_of_path_homotopic hp.symm (fun t => rfl) hap
  let incl : C(↥(F \ C), F) := ⟨fun x => ⟨x, x.2.1⟩, by fun_prop⟩
  refine ⟨incl.comp a', ?_, hcrep.of_homotopic ?_⟩
  · have e : (fun t : ℝ => ((incl.comp a') (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        fun t => f (Int.fract (t / (2 * Real.pi))) := funext fun t => by
      show ((a' (Circle.exp t) : ↥(F \ C)) : EuclideanSpace ℝ (Fin 3)) = _
      rw [ha']
    rw [e]
    exact hh
  · exact (ContinuousMap.Homotopic.refl incl).comp hhom

end StandardForms.Blanchfield
