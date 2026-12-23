/-
The double and triple points of the canonical family through a fold at small times.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.FoldFamily

/-!
# The times of the family through a fold

At small times the family through a fold is immersed but at the time of the cusp, its double
points are transversal, and a triple point consists of the two overlapping branches and an edge
`a` crossing the overlap; this fixes the time to `-η (1 - s₀) u`, with `u` the place of `a` on the
folded edge, and the three parameters.

## Main results

* `LowDimensionalTopology.IsFoldTimes`: the family with small constants.
* `LowDimensionalTopology.IsFoldTimes.deriv_eq_zero`, `LowDimensionalTopology.IsFoldTimes.transversal`.
* `LowDimensionalTopology.IsFoldTimes.triple_eq`: the triple points.
-/

open Set Diagram Reidemeister
open scoped ContDiff Topology

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} [DecidableEq κ] {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {v : κ × ZMod m → E} {g : κ × ZMod m}

/-- The projection of the family through a fold. -/
def foldShadow (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : κ × ZMod m → E) (g : κ × ZMod m)
    (ε η τ : ℝ) (i : κ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  π (foldCurve π v g ε τ η i x)

/-- The family through a fold with small constants: `δ` bounds the times, `ρ` the distance to the
polygons in the parameter, `r` the margin of the crossings, `xs` is the turning point of the model
`X`, `S₀`, `H` of the window. -/
structure IsFoldTimes (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : κ × ZMod m → E)
    (g : κ × ZMod m) (s₀ δm δ ρ r ε η xs : ℝ) (X S₀ H : ℝ → ℝ) : Prop where
  position : IsFoldPosition π v g s₀
  margin_pos : 0 < r
  margin : ∀ a b, Crosses π (cyclicNext κ m) v a b →
    r ≤ xParam π (cyclicNext κ m) v a b ∧ r ≤ 1 - xParam π (cyclicNext κ m) v a b
  rho_pos : 0 < ρ
  rho_le : 8 * ρ ≤ (1 - s₀) * r
  rho_le_fold : 2 * ρ ≤ s₀
  rho_le_delta : ρ ≤ δm
  eps_pos : 0 < ε
  eps_le : 2 * ε ≤ ρ
  slope_pos : 0 < η
  smooth : ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ S₀ ∧ ContDiff ℝ ∞ H
  hat : ∀ x, foldHat g ε g.1 (foldParam g + x) = H x
  model : ∀ τ x, foldShadow π v g ε η τ g.1 (foldParam g + x) = π (v (cyclicNext κ m g)) +
    foldFrame π v g !₂[X x, S₀ x + (τ - η * X x) * H x]
  data : ∀ τ, |τ| < δ → IsFoldData δm 1 (1 - s₀) 1 ε τ η X S₀ H
    fun x => !₂[X x, S₀ x + (τ - η * X x) * H x]
  turn_mem : xs ∈ Ioo (-ε) ε
  turn : 1 - (1 + (1 - s₀)) * cornerSlope ε xs = 0
  turn_up : ∀ x, x < xs → 0 < 1 - (1 + (1 - s₀)) * cornerSlope ε x
  turn_down : ∀ x, xs < x → 1 - (1 + (1 - s₀)) * cornerSlope ε x < 0
  deriv_cases : ∀ τ, |τ| < δ → ∀ i x, deriv (foldShadow π v g ε η τ i) x ≠ 0 ∨
    InFold g (-1 + ρ) (1 + ρ) i x
  double_cases : ∀ τ, |τ| < δ → ∀ i j x y,
    foldShadow π v g ε η τ i x = foldShadow π v g ε η τ j y →
    ¬ Reidemeister.SameParam (m : ℝ) i j x y →
    planeDet (deriv (foldShadow π v g ε η τ i) x) (deriv (foldShadow π v g ε η τ j) y) ≠ 0 ∨
      InFold g (-1 + ρ) (1 + ρ) i x ∧ InFold g (-1 + ρ) (1 + ρ) j y
  triple : ∀ τ, |τ| < δ →
    (∀ t ∈ Icc (-1 + ρ) (1 + ρ), ∀ u ∈ Icc (-1 + ρ) (1 + ρ), t < u →
      foldShadow π v g ε η τ g.1 (foldParam g + t) =
        foldShadow π v g ε η τ g.1 (foldParam g + u) → t < xs ∧ xs < u) →
    ∀ i j l x y z, foldShadow π v g ε η τ i x = foldShadow π v g ε η τ j y →
      foldShadow π v g ε η τ j y = foldShadow π v g ε η τ l z →
      ¬ Reidemeister.SameParam (m : ℝ) i j x y → ¬ Reidemeister.SameParam (m : ℝ) j l y z →
      ¬ Reidemeister.SameParam (m : ℝ) i l x z →
      ∃ (a : κ × ZMod m) (t u w : ℝ),
        Crosses π (cyclicNext κ m) v (cyclicNext κ m g) a ∧
        |t + (1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) a| < ρ ∧
        |u - xParam π (cyclicNext κ m) v (cyclicNext κ m g) a| < ρ ∧
        |w - xParam π (cyclicNext κ m) v a g| < ρ ∧
        foldShadow π v g ε η τ g.1 (foldParam g + t) =
          foldShadow π v g ε η τ g.1 (foldParam g + u) ∧
        foldShadow π v g ε η τ g.1 (foldParam g + u) =
          foldShadow π v g ε η τ a.1 (a.2.val + w) ∧
        ∀ p, p = (i, x) ∨ p = (j, y) ∨ p = (l, z) →
          Reidemeister.SameParam (m : ℝ) g.1 p.1 (foldParam g + t) p.2 ∨
          Reidemeister.SameParam (m : ℝ) g.1 p.1 (foldParam g + u) p.2 ∨
          Reidemeister.SameParam (m : ℝ) a.1 p.1 (a.2.val + w) p.2

/-- Derivatives of a curve moved and carried by a linear map. -/
theorem iteratedDeriv_frame {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F)
    (b : F) (K : ℝ) (n : ℕ) :
    iteratedDeriv (n + 1) (fun y => b + L (f (y - K))) =
      fun y => L (iteratedDeriv (n + 1) f (y - K)) := by
  have hd : ∀ g : ℝ → E, Differentiable ℝ g → ∀ y,
      HasDerivAt (fun y => L (g (y - K))) (L (deriv g (y - K))) y := fun g hg y =>
    L.hasFDerivAt.comp_hasDerivAt y ((hg (y - K)).hasDerivAt.comp_sub_const y K)
  induction n with
  | zero =>
    simp only [zero_add, iteratedDeriv_one]
    exact funext fun y => ((hd f (hf.differentiable (by simp)) y).const_add b).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun y => by
      rw [(hd _ (hf.differentiable_iteratedDeriv _
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _))) y).deriv, ← iteratedDeriv_succ]

omit [DecidableEq κ] in
/-- The frame scales the determinant. -/
theorem planeDet_foldFrame (u w : EuclideanSpace ℝ (Fin 2)) :
    planeDet (foldFrame π v g u) (foldFrame π v g w) =
      planeDet (pdir π (cyclicNext κ m) v g)
        (pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g))) * planeDet u w := by
  simp [foldFrame, Diagram.planeDet]
  ring

omit [DecidableEq κ] in
/-- The frame has no kernel. -/
theorem IsFoldPosition.eq_zero_of_foldFrame {s₀ : ℝ} (h : IsFoldPosition π v g s₀)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : foldFrame π v g u = 0) : u = 0 := by
  have h0 := planeDet_foldFrame (π := π) (v := v) (g := g) u !₂[1, 0]
  have h1 := planeDet_foldFrame (π := π) (v := v) (g := g) u !₂[0, 1]
  simp [hu, Diagram.planeDet] at h0 h1
  have hD := h.det_ne_zero
  simp [Diagram.planeDet] at hD
  ext j
  fin_cases j
  · exact h1.resolve_left hD
  · exact h0.resolve_left hD

namespace IsFoldTimes

variable {s₀ δm δ ρ r ε η xs τ : ℝ} {X S₀ H : ℝ → ℝ}

/-- The curves are smooth and periodic. -/
theorem smooth_periodic (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) (τ : ℝ) (i : κ) :
    ContDiff ℝ ∞ (foldShadow π v g ε η τ i) ∧
      Function.Periodic (foldShadow π v g ε η τ i) (m : ℝ) := by
  have := h.position.mem.1; have := h.eps_le; have := h.rho_le_fold; have := h.position.mem.2
  refine ⟨π.contDiff.comp ((contDiff_foldCurve π v g h.eps_pos (by linarith) i).comp
    ((contDiff_const (c := τ)).prodMk ((contDiff_const (c := η)).prodMk contDiff_id))),
    fun x => congrArg π (periodic_foldCurve π v g ε τ η i x)⟩

/-- The model is smooth. -/
theorem contDiff_model (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) (τ : ℝ) :
    ContDiff ℝ ∞ fun x => (!₂[X x, S₀ x + (τ - η * X x) * H x] : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨hX, hS, hH⟩ := h.smooth
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun j => ?_)
  fin_cases j
  · exact hX
  · exact hS.add ((contDiff_const.sub (contDiff_const.mul hX)).mul hH)

/-- The curve in the window. -/
theorem window_eq (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) (τ : ℝ) :
    foldShadow π v g ε η τ g.1 = fun y => π (v (cyclicNext κ m g)) +
      foldFrame π v g !₂[X (y - foldParam g),
        S₀ (y - foldParam g) + (τ - η * X (y - foldParam g)) * H (y - foldParam g)] :=
  funext fun y => by rw [← h.model τ (y - foldParam g), add_sub_cancel]

/-- The velocity in the window. -/
theorem deriv_window (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) (τ t : ℝ) (l : ℤ) :
    deriv (foldShadow π v g ε η τ g.1) (foldParam g + t + l * m) =
      foldFrame π v g (deriv (fun x => !₂[X x, S₀ x + (τ - η * X x) * H x]) t) := by
  rw [(Reidemeister.periodic_deriv (h.smooth_periodic τ g.1).2).int_mul l, h.window_eq τ]
  have e := congrFun (iteratedDeriv_frame (h.contDiff_model τ) (foldFrame π v g)
    (π (v (cyclicNext κ m g))) (foldParam g) 0) (foldParam g + t)
  simpa using e

/-- A double point in the window is one of the model. -/
theorem model_eq (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) {τ t u : ℝ}
    (e : foldShadow π v g ε η τ g.1 (foldParam g + t) =
      foldShadow π v g ε η τ g.1 (foldParam g + u)) :
    (!₂[X t, S₀ t + (τ - η * X t) * H t] : EuclideanSpace ℝ (Fin 2)) =
      !₂[X u, S₀ u + (τ - η * X u) * H u] := by
  rw [h.model, h.model, add_right_inj, ← sub_eq_zero, ← map_sub] at e
  exact sub_eq_zero.1 (h.position.eq_zero_of_foldFrame e)

/-- The window lies in the domain of the model. -/
theorem mem_domain (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) {t : ℝ}
    (ht : t ∈ Icc (-1 + ρ) (1 + ρ)) : t ∈ Icc (-1 + 2 * ε) (1 + δm) :=
  ⟨by linarith [ht.1, h.eps_le], by linarith [ht.2, h.rho_le_delta]⟩

/-- **Velocities vanish only at the cusp.** -/
theorem deriv_eq_zero (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) (hτ : |τ| < δ) {i : κ}
    {x : ℝ} (hx : deriv (foldShadow π v g ε η τ i) x = 0) :
    Reidemeister.SameParam (m : ℝ) g.1 i (foldParam g + xs) x ∧ τ = η * X xs := by
  obtain ⟨rfl, t, ht, l, rfl⟩ := (h.deriv_cases τ hτ i x).resolve_left (not_not.2 hx)
  rw [h.deriv_window] at hx
  obtain ⟨rfl, hτ'⟩ := ((h.data τ hτ).deriv_eq_zero_iff h.turn_mem h.turn h.turn_up h.turn_down
    (h.mem_domain ht)).1 (h.position.eq_zero_of_foldFrame hx)
  exact ⟨⟨rfl, -l, by push_cast; ring⟩, hτ'⟩

/-- **Double points are transversal.** -/
theorem transversal (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) (hτ : |τ| < δ) {i j : κ}
    {x y : ℝ} (e : foldShadow π v g ε η τ i x = foldShadow π v g ε η τ j y)
    (hne : ¬ Reidemeister.SameParam (m : ℝ) i j x y) :
    planeDet (deriv (foldShadow π v g ε η τ i) x) (deriv (foldShadow π v g ε η τ j) y) ≠ 0 := by
  rcases h.double_cases τ hτ i j x y e hne with
    h' | ⟨⟨rfl, t, ht, l, rfl⟩, ⟨rfl, u, hu, l', rfl⟩⟩
  · exact h'
  rw [(h.smooth_periodic τ g.1).2.int_mul l, (h.smooth_periodic τ g.1).2.int_mul l'] at e
  rw [h.deriv_window, h.deriv_window, planeDet_foldFrame]
  refine mul_ne_zero h.position.det_ne_zero ?_
  rcases lt_trichotomy t u with htu | rfl | htu
  · exact ((h.data τ hτ).transversal h.turn_mem h.turn_up h.turn_down (h.mem_domain ht)
      (h.mem_domain hu) htu (h.model_eq e)).1
  · exact absurd ⟨rfl, l - l', by push_cast; ring⟩ hne
  · rw [Reidemeister.planeDet_swap, neg_ne_zero]
    exact ((h.data τ hτ).transversal h.turn_mem h.turn_up h.turn_down (h.mem_domain hu)
      (h.mem_domain ht) htu (h.model_eq e.symm)).1

/-- The crossing edges of the overlap. -/
theorem crossing (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) {a : κ × ZMod m}
    (ha : Crosses π (cyclicNext κ m) v (cyclicNext κ m g) a) :
    xParam π (cyclicNext κ m) v (cyclicNext κ m g) a ∈ Icc r (1 - r) ∧
      xParam π (cyclicNext κ m) v a g ∈ Icc r (1 - r) ∧ Crosses π (cyclicNext κ m) v a g ∧
      xParam π (cyclicNext κ m) v g a =
        1 - (1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) a ∧
      a ≠ cyclicNext κ m g ∧ a ≠ cyclicNext κ m (cyclicNext κ m g) := by
  obtain ⟨hga, e, -⟩ := ha.of_fold h.position.mem h.position.fold
  obtain ⟨b1, b2⟩ := h.margin _ _ ha
  obtain ⟨b3, b4⟩ := h.margin _ _ hga.symm
  refine ⟨⟨b1, by linarith⟩, ⟨b3, by linarith⟩, hga.symm, e, ?_, ?_⟩
  · rintro rfl; exact not_crosses_self v _ ha
  · rintro rfl; exact not_crosses_next v (cyclicNext κ m g) ha

/-- The edge after the folded one and the folded one are crossed at different places by different
edges. -/
theorem crossing_injective (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) {a a' : κ × ZMod m}
    (ha : Crosses π (cyclicNext κ m) v (cyclicNext κ m g) a)
    (ha' : Crosses π (cyclicNext κ m) v (cyclicNext κ m g) a')
    (e : xParam π (cyclicNext κ m) v (cyclicNext κ m g) a =
      xParam π (cyclicNext κ m) v (cyclicNext κ m g) a') : a = a' := by
  by_contra hne
  exact not_crosses_self v _ (fold_only h.position.mem h.position.fold h.position.side
    h.position.only ha ha' hne e).1

/-- The margins of the constants. -/
theorem bounds (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) :
    0 < 1 - s₀ ∧ 1 - s₀ < 1 ∧ (1 - s₀) * r ≤ r := by
  have := h.position.mem.1; have := h.position.mem.2
  exact ⟨by linarith, by linarith, mul_le_of_le_one_left h.margin_pos.le (by linarith)⟩

/-- The model on the straight part of the folded edge and of the edge before it. -/
theorem model_straight (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) (hτ : |τ| < δ) :
    (∀ t ∈ Icc (-1 + ρ) (-ε), X t = t ∧ S₀ t = 0 ∧ H t = 0) ∧
      ∀ t ∈ Icc ε (1 - ε), X t = -((1 - s₀) * t) ∧ S₀ t = 0 ∧ H t = t := by
  have hε := h.eps_pos; have := h.eps_le
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := (h.data τ hτ).first t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [cornerArc_of_le hε ht.2] at e1
    rw [cornerRamp_of_le hε ht.2] at e3
    exact ⟨by simpa using e1, e2, e3⟩
  · obtain ⟨e1, e2, e3⟩ := (h.data τ hτ).first t ⟨by linarith [ht.1], ht.2⟩
    rw [cornerArc_of_ge hε ht.1] at e1
    rw [cornerRamp_of_ge hε ht.1] at e3
    exact ⟨by rw [e1]; simp; ring, e2, e3⟩

omit [DecidableEq κ] in
/-- The line of the fold. -/
theorem frame_line (z : ℝ) : π (v (cyclicNext κ m g)) + foldFrame π v g !₂[z, 0] =
    π (edgePoint (cyclicNext κ m) v g (1 + z)) := by
  rw [map_edgePoint, add_smul, one_smul, ← add_assoc]
  simp [foldFrame, pdir]

variable [NeZero m]

/-- An edge away from the folded one and the one after it rests. -/
theorem resting (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) {a : κ × ZMod m} {w : ℝ}
    (hn₁ : a ≠ cyclicNext κ m g) (hn₂ : a ≠ cyclicNext κ m (cyclicNext κ m g)) (hw₁ : ε ≤ w)
    (hw₂ : w ≤ 1 - ε) (τ : ℝ) :
    foldShadow π v g ε η τ a.1 (a.2.val + w) = π (edgePoint (cyclicNext κ m) v a w) ∧
      foldHat g ε a.1 (a.2.val + w) = 0 := by
  have hε := h.eps_pos
  have hf : ⌊(a.2.val : ℝ) + w⌋ = (a.2.val : ℤ) :=
    Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hd : ε ≤ |(a.2.val : ℝ) + w - round ((a.2.val : ℝ) + w)| := by
    rw [abs_sub_round_eq_min, Int.fract, hf]
    push_cast
    exact le_min (by linarith) (by linarith)
  have hedge : ((a.1, ((⌊(a.2.val : ℝ) + w⌋ : ℤ) : ZMod m)) : κ × ZMod m) = a := by
    rw [hf]; simp
  have h0 : foldHat g ε a.1 (a.2.val + w) = 0 :=
    IsFoldPosition.foldHat_eq_zero hε hd (by rw [hedge]; exact hn₁) (by rw [hedge]; exact hn₂)
  refine ⟨?_, h0⟩
  rw [foldShadow, map_foldCurve, h0, mul_zero, zero_smul, add_zero,
    roundedCurve_eq_polyCurve hε v _ hd, polyCurve_val_add v a ⟨by linarith, by linarith⟩]

/-- **The triple points.** -/
theorem triple_eq (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) (hτ : |τ| < δ) {i j l : κ}
    {x y z : ℝ} (e₁ : foldShadow π v g ε η τ i x = foldShadow π v g ε η τ j y)
    (e₂ : foldShadow π v g ε η τ j y = foldShadow π v g ε η τ l z)
    (n₁ : ¬ Reidemeister.SameParam (m : ℝ) i j x y)
    (n₂ : ¬ Reidemeister.SameParam (m : ℝ) j l y z)
    (n₃ : ¬ Reidemeister.SameParam (m : ℝ) i l x z) :
    ∃ a, Crosses π (cyclicNext κ m) v (cyclicNext κ m g) a ∧
      τ = -(η * (1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) a) ∧
      ∀ p, p = (i, x) ∨ p = (j, y) ∨ p = (l, z) →
        Reidemeister.SameParam (m : ℝ) g.1 p.1
          (foldParam g + -((1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) a)) p.2 ∨
        Reidemeister.SameParam (m : ℝ) g.1 p.1
          (foldParam g + xParam π (cyclicNext κ m) v (cyclicNext κ m g) a) p.2 ∨
        Reidemeister.SameParam (m : ℝ) a.1 p.1
          (a.2.val + xParam π (cyclicNext κ m) v a g) p.2 := by
  obtain ⟨hq, hq1, hqr⟩ := h.bounds
  have hε := h.eps_pos; have := h.eps_le; have := h.rho_le; have := h.rho_le_fold
  obtain ⟨a, t, u, w, ha, ht, hu, hw, ec₁, ec₂, hpts⟩ := h.triple τ hτ
    (fun t ht u hu htu e => by
      obtain ⟨-, h1, h2, -⟩ := (h.data τ hτ).transversal h.turn_mem h.turn_up h.turn_down
        (h.mem_domain ht) (h.mem_domain hu) htu (h.model_eq e)
      exact ⟨h1, h2⟩) i j l x y z e₁ e₂ n₁ n₂ n₃
  obtain ⟨⟨hU₁, hU₂⟩, ⟨hW₁, hW₂⟩, hag, hga, hn₁, hn₂⟩ := h.crossing ha
  set U := xParam π (cyclicNext κ m) v (cyclicNext κ m g) a
  set q := 1 - s₀ with hq_def
  obtain ⟨ht₁, ht₂⟩ := abs_lt.1 ht
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
  obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
  have hqU₁ : q * r ≤ q * U := mul_le_mul_of_nonneg_left hU₁ hq.le
  have hqU₂ : q * U ≤ q := mul_le_of_le_one_right hq.le (by linarith [h.margin_pos])
  have htI : t ∈ Icc (-1 + ρ) (-ε) := ⟨by linarith, by linarith [h.rho_pos]⟩
  have huI : u ∈ Icc ε (1 - ε) := ⟨by linarith [h.rho_pos], by linarith [h.rho_pos]⟩
  have htu : t < u := by linarith [htI.2, huI.1]
  have eP := h.model_eq ec₁
  obtain ⟨-, -, -, hshift⟩ := (h.data τ hτ).transversal h.turn_mem h.turn_up h.turn_down
    (h.mem_domain ⟨htI.1, by linarith [huI.2, h.rho_pos]⟩)
    (h.mem_domain ⟨by linarith [huI.1, htI.1], by linarith [huI.2, h.rho_pos]⟩) htu eP
  obtain ⟨xu, su, -⟩ := (h.model_straight hτ).2 u huI
  obtain ⟨xt, -, -⟩ := (h.model_straight hτ).1 t htI
  have hτu : τ - η * X u = 0 := sub_eq_zero.2 (hshift huI.2)
  have etu : t = -(q * u) := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) eP
    simp [xu, xt] at this
    linarith
  obtain ⟨hz, -⟩ := h.resting hn₁ hn₂ (show ε ≤ w by linarith [h.rho_pos])
    (by linarith [h.rho_pos]) τ
  rw [h.model, hτu, zero_mul, add_zero, su, xu, frame_line, hz] at ec₂
  obtain ⟨q1, q2⟩ := xParam_of_map_edgePoint_eq hag.1 ec₂.symm
  rw [hga] at q2
  have hu'' : u = xParam π (cyclicNext κ m) v (cyclicNext κ m g) a :=
    mul_left_cancel₀ hq.ne' (by linarith)
  rw [xu] at hτu
  refine ⟨a, ha, by rw [← hu'']; linarith, ?_⟩
  rw [← hu'', ← etu, ← q1]
  exact hpts

omit [NeZero m] in
/-- The cusp is at another time than the triple points. -/
theorem cusp_time_ne (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) (hτ : |τ| < δ)
    {a : κ × ZMod m} (ha : Crosses π (cyclicNext κ m) v (cyclicNext κ m g) a) :
    η * X xs ≠ -(η * (1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) a) ∧
      |X xs| ≤ 1 := by
  obtain ⟨hq, hq1, hqr⟩ := h.bounds
  obtain ⟨hxs₁, hxs₂⟩ := h.turn_mem
  have hε := h.eps_pos; have := h.eps_le; have := h.rho_le; have := h.rho_le_fold
  have := h.position.mem.2
  have eX : X xs = xs + cornerRamp ε xs * (-(1 - s₀) - 1) := by
    rw [((h.data τ hτ).first xs ⟨by linarith, by linarith⟩).1, cornerArc]
    simp
  obtain ⟨b1, b2⟩ := cornerRamp_mem hε (abs_le.2 ⟨hxs₁.le, hxs₂.le⟩)
  have b3 : cornerRamp ε xs * (1 - s₀) ≤ ε := (mul_le_of_le_one_right b1 hq1.le).trans b2
  have b4 := mul_nonneg b1 hq.le
  refine ⟨fun e => ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have e' : X xs = -((1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) a) :=
    mul_left_cancel₀ h.slope_pos.ne' (by linarith)
  have := mul_le_mul_of_nonneg_left (h.crossing ha).1.1 hq.le
  linarith [h.rho_pos]

end IsFoldTimes

end LowDimensionalTopology
