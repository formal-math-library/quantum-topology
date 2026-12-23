/-
Spanning disks of dotted unknots.
-/
import Canon.Lemmas.StatementNotions.DiskBoundary
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.StatementNotions.KirbyTangle
import Canon.Tangle.FramedElementary

/-!
# Spanning disks

Examples of spanning disks, and properties of the boundary circles of spanning disks.

## Main results

* `StatementNotions.areSpanningDisks_flat`: flat disks.
* `StatementNotions.areSpanningDisks_slope`: disks pierced by vertical strands.
* `StatementNotions.AreSpanningDisks.circle_injective`: the boundary circles are disjoint from each
  other and from the tangle.
-/

open Metric Set TangleB
open scoped Real ContDiff

namespace StatementNotions

variable {a c m : ℕ} {T : TangleB a c} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}

/-- A flat disk in the open box is a spanning disk when the tangle misses its boundary circle and
crosses its plane transversally. -/
theorem areSpanningDisks_flat (p : ℝ × ℝ × ℝ) (L : ℂ →L[ℝ] ℝ × ℝ × ℝ) (hL : Function.Injective L)
    (hbox : ∀ w ∈ closedBall (0 : ℂ) 1, p + L w ∈ openBox T.width T.height)
    (hT : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ v, (p + L w, v) ∈ T.orientedCarrier →
      ‖w‖ < 1 ∧ v ∉ range L) :
    AreSpanningDisks T fun (_ : Fin 1) w => p + L w := by
  have hd : ∀ w, fderiv ℝ (fun w => p + L w) w = L := fun w => (L.hasFDerivAt.const_add p).fderiv
  refine ⟨fun _ => contDiff_const.add L.contDiff, fun i j w _ w' _ h => ⟨Subsingleton.elim _ _,
    hL (add_left_cancel h)⟩, fun _ w hw => ⟨by rwa [hd], hbox w hw⟩, fun _ w hw v hv => ?_⟩
  rw [hd]
  exact hT w hw v hv

/-- Vertical strands pierce a disk of any small slope. -/
theorem areSpanningDisks_slope (v : List Bool) {b k : ℝ} (hb₀ : b ≠ 0) (hb₁ : |b| ≤ 1 / 2)
    (hk : |k| ≤ 1 / 4) : AreSpanningDisks (strands v) fun (_ : Fin 1) (w : ℂ) =>
      (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re, b * w.im,
        1 / 2 + k * w.im) := by
  have hn : (v.length : ℝ) ≤ max 1 (v.length : ℝ) := le_max_right _ _
  have hW : 1 ≤ max 1 (v.length : ℝ) := le_max_left _ _
  have hw : (strands v).width = max 1 (v.length : ℝ) := rfl
  generalize max 1 (v.length : ℝ) = W at *
  have hR : 0 < W / 2 - 1 / 4 := by linarith
  convert areSpanningDisks_flat (W / 2, 0, 1 / 2) (((W / 2 - 1 / 4) • Complex.reCLM).prod
    ((b • Complex.imCLM).prod (k • Complex.imCLM))) ?_ ?_ ?_ using 3 with _ w
  · simp
  · intro w w' h
    obtain ⟨h1, h2, -⟩ : (W / 2 - 1 / 4) * w.re = (W / 2 - 1 / 4) * w'.re ∧
        b * w.im = b * w'.im ∧ k * w.im = k * w'.im := by
      simpa [-mul_eq_mul_left_iff] using h
    exact Complex.ext (mul_left_cancel₀ hR.ne' h1) (mul_left_cancel₀ hb₀ h2)
  · intro w hw'
    have h := mem_closedBall_zero_iff.1 hw'
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans h)
    have h2 := (Complex.abs_im_le_norm w).trans h
    have hc {c d : ℝ} (h : |c| ≤ d) : |c * w.im| ≤ d * 1 := by
      rw [abs_mul]
      gcongr
      exact (abs_nonneg c).trans h
    have h3 := abs_le.1 (hc hb₁)
    have h4 := abs_le.1 (hc hk)
    rw [hw]
    show (W / 2 + (W / 2 - 1 / 4) * w.re, 0 + b * w.im, 1 / 2 + k * w.im) ∈ openBox W 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> nlinarith
  · intro w hw' v' hv
    obtain ⟨n, hn', h1, h2, -, h4, h5, h6⟩ := (mem_orientedCarrier_strands v _).1 hv
    replace h1 : W / 2 + (W / 2 - 1 / 4) * w.re = 1 / 2 + n := h1
    replace h2 : 0 + b * w.im = 0 := h2
    have him : w.im = 0 := by simpa [hb₀] using h2
    have hn'' : (n : ℝ) + 1 ≤ v.length := by exact_mod_cast hn'
    have hre : |w.re| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨?_, ?_⟩
    · rw [← Complex.re_add_im w, him]
      simpa using hre
    · rintro ⟨u, rfl⟩
      have h7 : u.im = 0 := by simpa [hb₀] using h5
      simp [h7] at h6

/-- Vertical strands pierce a tilted disk, with either of its orientations. -/
theorem areSpanningDisks_strands (v : List Bool) (s : Bool) :
    AreSpanningDisks (strands v) fun (_ : Fin 1) (w : ℂ) =>
      (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re,
        cond s w.im (-w.im) / 2, 1 / 2 + cond s w.im (-w.im) / 4) := by
  obtain ⟨e, he, hs⟩ : ∃ e : ℝ, |e| = 1 ∧ ∀ y : ℝ, cond s y (-y) = e * y := by
    cases s
    exacts [⟨-1, by simp⟩, ⟨1, by simp⟩]
  have he0 : e ≠ 0 := abs_pos.1 (he ▸ one_pos)
  convert areSpanningDisks_slope v (b := e / 2) (k := e / 4) (by positivity) ?_ ?_ using 3
  · simp only [hs, div_mul_eq_mul_div]
  · rw [abs_div, he, abs_two]
  · rw [abs_div, he, abs_of_pos four_pos]

/-! ### Boundary circles -/

/-- What holds for the curves of two families holds for both together. -/
theorem forall_append (P : (ℝ → ℝ × ℝ × ℝ) → Prop) {x : Fin c → ℝ → ℝ × ℝ × ℝ}
    {y : Fin m → ℝ → ℝ × ℝ × ℝ} (hx : ∀ i, P (x i)) (hy : ∀ i, P (y i)) (j : Fin (c + m)) :
    P (Fin.append x y j) := by
  induction j using Fin.addCases with
  | left j => simpa using hx j
  | right j => simpa using hy j

/-- What relates the curves of two pairs of families relates both together. -/
theorem forall_append₂ (P : (ℝ → ℝ × ℝ × ℝ) → (ℝ → ℝ × ℝ × ℝ) → Prop)
    {x x' : Fin c → ℝ → ℝ × ℝ × ℝ} {y y' : Fin m → ℝ → ℝ × ℝ × ℝ} (hx : ∀ i, P (x i) (x' i))
    (hy : ∀ i, P (y i) (y' i)) (j : Fin (c + m)) : P (Fin.append x y j) (Fin.append x' y' j) := by
  induction j using Fin.addCases with
  | left j => simpa using hx j
  | right j => simpa using hy j

namespace AreSpanningDisks

theorem boundary_notMem (h : AreSpanningDisks T Δ) (i : Fin m) (t : ℝ) (v : ℝ × ℝ × ℝ) :
    (Δ i (circleMap 0 1 (2 * π * t)), v) ∉ T.orientedCarrier := fun e =>
  (h.2.2.2 i _ (circleMap_mem_closedBall_one t) v e).1.ne (norm_circleMap_one t)

theorem arc_ne (h : AreSpanningDisks T Δ) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin m)
    (t' : ℝ) : T.arc i t ≠ Δ j (circleMap 0 1 (2 * π * t')) := fun e =>
  h.boundary_notMem j t' (deriv (T.arc i) t) (Or.inl ⟨i, t, ht, 1, one_pos, by rw [one_smul, e]⟩)

theorem circle_ne (h : AreSpanningDisks T Δ) (i : Fin c) (t : ℝ) (j : Fin m) (t' : ℝ) :
    T.circle i t ≠ Δ j (circleMap 0 1 (2 * π * t')) := fun e =>
  h.boundary_notMem j t' (deriv (T.circle i) t) (Or.inr ⟨i, t, 1, one_pos, by rw [one_smul, e]⟩)

/-- The boundary circles are disjoint from each other and from the circles of the tangle. -/
theorem circle_injective (h : AreSpanningDisks T Δ) (j j' : Fin (c + m)) (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (t' : ℝ) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (e : Fin.append T.circle (fun i t => Δ i (circleMap 0 1 (2 * π * t))) j t =
      Fin.append T.circle (fun i t => Δ i (circleMap 0 1 (2 * π * t))) j' t') :
    j = j' ∧ t = t' := by
  induction j using Fin.addCases with
  | left j =>
    induction j' using Fin.addCases with
    | left j' =>
      rw [Fin.append_left, Fin.append_left] at e
      obtain ⟨h1, h2⟩ := T.circle_injective j j' t ht t' ht' e
      exact ⟨h1 ▸ rfl, h2⟩
    | right i' =>
      rw [Fin.append_left, Fin.append_right] at e
      exact absurd e (h.circle_ne j t i' t')
  | right i =>
    induction j' using Fin.addCases with
    | left j' =>
      rw [Fin.append_left, Fin.append_right] at e
      exact absurd e.symm (h.circle_ne j' t' i t)
    | right i' =>
      rw [Fin.append_right, Fin.append_right] at e
      obtain ⟨h1, h2⟩ := h.2.1 i i' _ (circleMap_mem_closedBall_one t) _
        (circleMap_mem_closedBall_one t') e
      exact ⟨h1 ▸ rfl, eq_of_circleMap_two_pi_eq ht ht' h2⟩

theorem contDiff_boundary (h : AreSpanningDisks T Δ) (i : Fin m) :
    ContDiff ℝ ∞ fun t : ℝ => Δ i (circleMap 0 1 (2 * π * t)) :=
  (h.1 i).comp contDiff_circleMap_two_pi

theorem periodic_boundary (_ : AreSpanningDisks T Δ) (i : Fin m) :
    Function.Periodic (fun t : ℝ => Δ i (circleMap 0 1 (2 * π * t))) 1 := fun t =>
  congrArg (Δ i) (circleMap_two_pi_add_one t)

theorem deriv_boundary_ne_zero (h : AreSpanningDisks T Δ) (i : Fin m) (t : ℝ) :
    deriv (fun t : ℝ => Δ i (circleMap 0 1 (2 * π * t))) t ≠ 0 :=
  deriv_comp_circleMap_ne_zero ((h.1 i).differentiable (by simp)) t
    (h.2.2.1 i _ (circleMap_mem_closedBall_one t)).1

theorem boundary_mem_openBox (h : AreSpanningDisks T Δ) (i : Fin m) (t : ℝ) :
    Δ i (circleMap 0 1 (2 * π * t)) ∈ openBox T.width T.height :=
  (h.2.2.1 i _ (circleMap_mem_closedBall_one t)).2

theorem boundary_not_tangent (h : AreSpanningDisks T Δ) (i : Fin m) (t r : ℝ) :
    fderiv ℝ (Δ i) (circleMap 0 1 (2 * π * t)) (circleMap 0 1 (2 * π * t)) ≠
      r • deriv (fun t : ℝ => Δ i (circleMap 0 1 (2 * π * t))) t :=
  fderiv_circleMap_ne_smul_deriv ((h.1 i).differentiable (by simp)) t r
    (h.2.2.1 i _ (circleMap_mem_closedBall_one t)).1

theorem periodic_boundaryFrame (_ : AreSpanningDisks T Δ) (i : Fin m) :
    Function.Periodic (fun t : ℝ =>
      fderiv ℝ (Δ i) (circleMap 0 1 (2 * π * t)) (circleMap 0 1 (2 * π * t))) 1 := fun t =>
  congrArg (fun w => fderiv ℝ (Δ i) w w) (circleMap_two_pi_add_one t)

theorem contDiff_boundaryFrame (h : AreSpanningDisks T Δ) (i : Fin m) :
    ContDiff ℝ ∞ fun t : ℝ =>
      fderiv ℝ (Δ i) (circleMap 0 1 (2 * π * t)) (circleMap 0 1 (2 * π * t)) :=
  (((h.1 i).fderiv_right (by simp)).comp contDiff_circleMap_two_pi).clm_apply
    contDiff_circleMap_two_pi

end AreSpanningDisks

end StatementNotions
