/-
Transversality of lifted curves to the walls.
-/
import Canon.Lemmas.Skein.Punctured.StraightMove
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transversality of lifted curves to the walls

A lifted simple closed curve of the once-punctured torus stays at a positive distance from the
lattice, so every small translation of it is again such a curve and is reached from it by a
straight move.  By Sard's lemma in dimension one, almost every translation makes the curve
transverse to the walls `x ∈ ℤ` and `y ∈ ℤ`.

## Main results

* `Skein.Punctured.IsPLoop.exists_forall_add_notMem_lattice`: a lifted curve stays at a positive
  distance from the lattice.
* `Skein.Punctured.IsPLoop.lMove_add_const`: a translation which keeps the curve off the lattice
  all the way is a straight move.
* `Skein.Punctured.exists_abs_lt_forall_deriv_ne_zero`: a generic small constant added to a
  differentiable function makes all its integer levels regular.
* `Skein.Punctured.exists_isTransverse`: every lifted simple closed curve can be moved to one
  which crosses the walls transversally, and its class changes by a scalar.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set MeasureTheory

/-- A point of the plane lies in the lattice exactly when both its coordinates are integers. -/
theorem mem_lattice_iff_exists_int {p : ℝ × ℝ} :
    p ∈ lattice ↔ (∃ m : ℤ, p.1 = m) ∧ ∃ n : ℤ, p.2 = n := by
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨(m, n), Prod.ext hm.symm hn.symm⟩

/-- The distance to the lattice does not change under a translation by a lattice vector. -/
theorem infDist_add_lattice (x : ℝ × ℝ) {u : ℝ × ℝ} (hu : u ∈ lattice) :
    Metric.infDist (x + u) (lattice : Set (ℝ × ℝ)) = Metric.infDist x (lattice : Set (ℝ × ℝ)) := by
  have hne : (lattice : Set (ℝ × ℝ)).Nonempty := ⟨0, lattice.zero_mem⟩
  have key : ∀ (y v : ℝ × ℝ), v ∈ lattice →
      Metric.infDist (y + v) (lattice : Set (ℝ × ℝ)) ≤ Metric.infDist y (lattice : Set (ℝ × ℝ)) :=
    fun y v hv => (Metric.le_infDist hne).2 fun z hz =>
      (Metric.infDist_le_dist_of_mem (lattice.add_mem hz hv)).trans_eq (dist_add_right _ _ _)
  refine le_antisymm (key x u hu) ?_
  have h := key (x + u) (-u) (lattice.neg_mem hu)
  rwa [add_neg_cancel_right] at h

/-- A lifted simple closed curve stays at a positive distance from the lattice: its translates
by all sufficiently small vectors avoid the lattice. -/
theorem IsPLoop.exists_forall_add_notMem_lattice {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ × ℝ, ‖u‖ < δ → ∀ s, c s + u ∉ lattice := by
  obtain ⟨hsm, hper, -, hoff, -⟩ := hc
  have hne : (lattice : Set (ℝ × ℝ)).Nonempty := ⟨0, lattice.zero_mem⟩
  have hcont : Continuous fun s => Metric.infDist (c s) (lattice : Set (ℝ × ℝ)) :=
    (Metric.continuous_infDist_pt _).comp hsm.continuous
  have hpos : ∀ s, 0 < Metric.infDist (c s) (lattice : Set (ℝ × ℝ)) := fun s =>
    (StraightMove.isClosed_lattice.notMem_iff_infDist_pos hne).1 (hoff s)
  have hperiodic : Function.Periodic (fun s => Metric.infDist (c s) (lattice : Set (ℝ × ℝ))) 1 :=
    fun s => by
      show Metric.infDist (c (s + 1)) _ = Metric.infDist (c s) _
      rw [hper s]
      exact infDist_add_lattice _ ⟨w, rfl⟩
  obtain ⟨s₁, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hcont.continuousOn
  refine ⟨_, hpos s₁, fun u hu s hmem => ?_⟩
  obtain ⟨s', hs', hss'⟩ := hperiodic.exists_mem_Ico₀ one_pos s
  have h1 : Metric.infDist (c s₁) (lattice : Set (ℝ × ℝ)) ≤
      Metric.infDist (c s) (lattice : Set (ℝ × ℝ)) :=
    (hmin (Ico_subset_Icc_self hs')).trans_eq hss'.symm
  have h2 : Metric.infDist (c s) (lattice : Set (ℝ × ℝ)) ≤ dist (c s) (c s + u) :=
    Metric.infDist_le_dist_of_mem hmem
  rw [dist_self_add_right] at h2
  exact absurd hu (not_lt.2 (h1.trans h2))

/-- A translate of a lifted simple closed curve which avoids the lattice is again a lifted
simple closed curve, advancing by the same vector. -/
theorem IsPLoop.add_const {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) {v : ℝ × ℝ}
    (hv : ∀ s, c s + v ∉ lattice) : IsPLoop (fun s => c s + v) w := by
  obtain ⟨hsm, hper, hd, -, hinj⟩ := hc
  refine ⟨hsm.add contDiff_const, fun s => ?_, fun s => ?_, hv, fun s s' h => hinj s s' ?_⟩
  · show c (s + 1) + v = c s + v + ((w.1 : ℝ), (w.2 : ℝ))
    rw [hper s, add_right_comm]
  · rw [deriv_add_const]
    exact hd s
  · rwa [add_sub_add_right_eq_sub] at h

/-- A lifted simple closed curve is joined to its translate by the vector `v` by a straight
move, if the translates by the vectors `t • v`, `0 ≤ t ≤ 1`, all avoid the lattice. -/
theorem IsPLoop.lMove_add_const {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) {v : ℝ × ℝ}
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, c s + t • v ∉ lattice) : LMove c fun s => c s + v := by
  have hc' : IsPLoop (fun s => c s + v) w := hc.add_const fun s => by
    simpa using hv 1 (right_mem_Icc.2 zero_le_one) s
  have hline : ∀ (t s : ℝ), AffineMap.lineMap (k := ℝ) (c s) (c s + v) t = c s + t • v := by
    intro t s
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_comm]
  have hne : deriv c 0 ≠ 0 := hc.2.2.1 0
  let ν : ℝ × ℝ →L[ℝ] ℝ := (deriv c 0).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (deriv c 0).2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hν : 0 < ν (deriv c 0) := by
    have h : ν (deriv c 0) = (deriv c 0).1 * (deriv c 0).1 + (deriv c 0).2 * (deriv c 0).2 := rfl
    rw [h]
    have h1 : (deriv c 0).1 ≠ 0 ∨ (deriv c 0).2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Prod.ext hcon.1 hcon.2)
    rcases h1 with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h1) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h1)
  refine ⟨w, 0, ν, hc, hc', fun t ht s => ?_, hν, ?_, fun t _ s h => ?_⟩
  · rw [hline]
    exact hv t ht s
  · rw [deriv_add_const]
    exact hν
  · rw [hline, hline, add_sub_add_right_eq_sub] at h
    obtain ⟨k, hk⟩ := hc.2.2.2.2 s 0 h
    exact ⟨-k, by rw [Int.cast_neg]; linarith⟩

/-- **Generic levels.**  For a differentiable real function `f` on the line and every `ε > 0`
there is a constant `a` with `|a| < ε` such that the derivative of `f` does not vanish at the
points where `f + a` takes an integer value: the exceptional constants are the differences of
the integers and the critical values of `f`, which form a null set by Sard's lemma. -/
theorem exists_abs_lt_forall_deriv_ne_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) {ε : ℝ}
    (hε : 0 < ε) : ∃ a : ℝ, |a| < ε ∧ ∀ s, (∃ m : ℤ, f s + a = m) → deriv f s ≠ 0 := by
  have hnull : ∀ m : ℤ, volume ((fun s => (m : ℝ) - f s) '' {s | deriv f s = 0}) = 0 := by
    intro m
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
      (fun s hs => ?_) (fun s _ => by simp)
    have hd : HasDerivAt (fun s => (m : ℝ) - f s) (-deriv f s) s :=
      (hf s).hasDerivAt.const_sub _
    rw [show deriv f s = 0 from hs, neg_zero] at hd
    simpa using hd.hasFDerivAt.hasFDerivWithinAt (s := {s | deriv f s = 0})
  have hB : volume (⋃ m : ℤ, (fun s => (m : ℝ) - f s) '' {s | deriv f s = 0}) = 0 :=
    measure_iUnion_null hnull
  obtain ⟨a, ha, haB⟩ : ∃ a ∈ Ioo (-ε) ε,
      a ∉ ⋃ m : ℤ, (fun s => (m : ℝ) - f s) '' {s | deriv f s = 0} := by
    by_contra hcon
    push Not at hcon
    have h := measure_mono (μ := volume) hcon
    rw [hB, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    linarith
  refine ⟨a, abs_lt.2 ha, fun s hm hd => haB ?_⟩
  obtain ⟨m, hm⟩ := hm
  exact mem_iUnion.2 ⟨m, s, hd, by linarith⟩

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- Every lifted simple closed curve can be moved to one which crosses the walls
transversally. -/
theorem exists_isTransverse {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    ∃ c' : ℝ → ℝ × ℝ, IsPLoop c' w ∧ IsTransverse c' ∧
      ∃ r : R, pClass o' R A ![c] = r • pClass o' R A ![c'] := by
  obtain ⟨δ, hδ, hoff⟩ := hc.exists_forall_add_notMem_lattice
  have hdiff : Differentiable ℝ c := hc.1.differentiable (by simp)
  have hd1 : ∀ s, HasDerivAt (fun s => (c s).1) (deriv c s).1 s := fun s =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hdiff s).hasDerivAt
  have hd2 : ∀ s, HasDerivAt (fun s => (c s).2) (deriv c s).2 s := fun s =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hdiff s).hasDerivAt
  obtain ⟨a, ha, hat⟩ := exists_abs_lt_forall_deriv_ne_zero
    (fun s => (hd1 s).differentiableAt) hδ
  obtain ⟨b, hb, hbt⟩ := exists_abs_lt_forall_deriv_ne_zero
    (fun s => (hd2 s).differentiableAt) hδ
  have hab : ‖(a, b)‖ < δ := by
    rw [Prod.norm_def]
    exact max_lt ha hb
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, c s + t • (a, b) ∉ lattice := by
    intro t ht s
    refine hoff _ ?_ s
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hab
  have hmove : LMove c fun s => c s + (a, b) := hc.lMove_add_const hv
  have hc' : IsPLoop (fun s => c s + (a, b)) w := hc.add_const fun s => by
    simpa using hv 1 (right_mem_Icc.2 zero_le_one) s
  refine ⟨fun s => c s + (a, b), hc', fun s => ⟨fun hm => ?_, fun hm => ?_⟩, ?_⟩
  · rw [deriv_add_const, ← (hd1 s).deriv]
    exact hat s hm
  · rw [deriv_add_const, ← (hd2 s).deriv]
    exact hbt s hm
  · refine exists_smul_pClass_of_lMove o' R A (γ := ![c]) (γ' := ![fun s => c s + (a, b)])
      ⟨fun i => ⟨w, ?_⟩, fun i j _ _ _ => Subsingleton.elim i j⟩
      ⟨fun i => ⟨w, ?_⟩, fun i j _ _ _ => Subsingleton.elim i j⟩ fun i => ?_
    · rw [Matrix.cons_val_fin_one]
      exact hc
    · rw [Matrix.cons_val_fin_one]
      exact hc'
    · rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]
      exact hmove

end Skein.Punctured
