/-
Changes of the angles by whole turns are made of single steps.
-/
import Canon.Lemmas.Skein.SLnCounit.Value

/-!
# Steps of the angles

Two adapted choices with the same upward directions whose angles differ by whole turns are joined
by steps, each of which raises the least angle at one vertex by one turn.  So a value of drawings
unchanged by such steps is unchanged by all such changes.

## Main results

* `Skein.SLnCounit.drawingVal_congr`: only the angles of the legs matter.
* `Skein.SLnCounit.drawingVal_eq_of_angle_shift_of_step`: the reduction to steps.
-/

open CategoryTheory Set RibbonGraphB Filter
open scoped Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N : Net n} {D : Drawing N}
  {C C' : Choice N}

omit [NeZero n] in
/-- Choices which agree at the legs order them alike. -/
theorem Choice.legOrder_congr (h : ∀ x c, N.attach x = .inr c → C'.angle x = C.angle x)
    (c : Fin N.vertices) : C'.legOrder c = C.legOrder c := by
  have e : (fun k => C'.angle (N.legEquiv c k).1) = fun k => C.angle (N.legEquiv c k).1 :=
    funext fun k => h _ c (N.legEquiv c k).2
  rw [Choice.legOrder, Choice.legOrder, e]

/-- **Only the angles of the legs matter.** -/
theorem drawingVal_congr (hup : C'.up = C.up)
    (h : ∀ x c, N.attach x = .inr c → C'.angle x = C.angle x) :
    drawingVal v D C' = drawingVal v D C := by
  have hord := Choice.legOrder_congr h
  have hend : ∀ η, endPiece D C' η = endPiece D C η := fun η => funext₂ fun x u => by
    cases hx : N.attach x with
    | inl i => rw [endPiece_of_inl D C' η hx, endPiece_of_inl D C η hx]
    | inr c =>
      rw [endPiece_of_inr D C' η hx, endPiece_of_inr D C η hx]
      simp only [Choice.slope, legSpeed, legLift, hord, hup, h x c hx]
  have key : shapeVal v D C' = shapeVal v D C := funext fun η => by
    obtain ⟨hG, hc⟩ := resolvedColouring_heq (R := R) v hord
    have pair : ∀ {G G' : RibbonGraphB} (_ : G = G') (c : G.Colouring (VectorCat R n v))
        (c' : G'.Colouring (VectorCat R n v)) (a b : Fin G.ribbons → ℝ → ℝ × ℝ × ℝ)
        (a' b' : Fin G'.ribbons → ℝ → ℝ × ℝ × ℝ) (k : Fin G.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)
        (k' : Fin G'.coupons → ℝ × ℝ → ℝ × ℝ × ℝ), HEq c c' → HEq a a' → HEq b b' → HEq k k' →
        (⟨G, c, a, b, k⟩ : Shape (VectorCat R n v)) = ⟨G', c', a', b', k'⟩ := by
      intro G G' e c c' a b a' b' k k' h1 h2 h3 h4
      subst e
      cases h1
      cases h2
      cases h3
      cases h4
      rfl
    have hshape : resolvedShape v D C' η = resolvedShape v D C η := by
      refine pair hG _ _ _ _ _ _ _ _ hc (heq_of_eq ?_) HEq.rfl (heq_of_eq ?_)
      · have hedge : resolvedEdge D C' η = resolvedEdge D C η := funext₂ fun j s => by
          simp only [resolvedEdge, hend η]
        rw [hedge]
      · funext c q
        simp only [resolvedPlaque, hup]
    unfold shapeVal
    rw [hshape]
  unfold drawingVal
  rw [key]

/-- The number of turns between the angles at one end. -/
def turns (C C' : Choice N) (x : Fin N.edges × Bool) : ℕ :=
  match N.attach x with
  | .inl _ => 0
  | .inr _ => Int.natAbs ⌊(C'.angle x - C.angle x) / (2 * Real.pi)⌋

omit [NeZero n] in
/-- The turns at a leg. -/
theorem turns_of_inr {x : Fin N.edges × Bool} {c : Fin N.vertices} (h : N.attach x = .inr c)
    {k : ℤ} (hk : C'.angle x = C.angle x + 2 * Real.pi * k) : turns C C' x = k.natAbs := by
  unfold turns
  rw [h, hk, add_sub_cancel_left, mul_div_cancel_left₀ _ Real.two_pi_pos.ne', Int.floor_intCast]

/-- If one leg at a vertex is turned forward, so is that with the least angle. -/
theorem Choice.IsAdapted.exists_pos_turn_least (hC' : C'.IsAdapted D)
    (hk : ∀ x w, N.attach x = .inr w → ∃ k : ℤ, C'.angle x = C.angle x + 2 * Real.pi * k)
    {x : Fin N.edges × Bool} {c : Fin N.vertices} (hx : N.attach x = .inr c)
    (hlt : C.angle x < C'.angle x) :
    ∃ k : ℤ, 0 < k ∧
      C'.angle (C.legOrder c 0).1 = C.angle (C.legOrder c 0).1 + 2 * Real.pi * k := by
  obtain ⟨k, hka⟩ := hk _ _ (C.legOrder c 0).2
  refine ⟨k, ?_, hka⟩
  obtain ⟨m, hkx⟩ := hk x c hx
  by_contra hle
  have hm : (1 : ℤ) ≤ m := by
    by_contra hm
    have : (m : ℝ) ≤ 0 := by exact_mod_cast (show m ≤ 0 by omega)
    nlinarith [Real.two_pi_pos]
  have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 hle)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hne : x ≠ (C.legOrder c 0).1 := fun e => by
    rw [← e, hkx] at hka
    have : (m : ℝ) = k := by nlinarith [Real.two_pi_pos]
    linarith
  have hmin : C.angle (C.legOrder c 0).1 ≤ C.angle x := by
    have := C.monotone_angle_legOrder c (Fin.zero_le ((C.legOrder c).symm ⟨x, hx⟩))
    simpa using this
  have hwin := (abs_lt.1 (hC'.window x _ c hx (C.legOrder c 0).2 hne).2).2
  rw [hkx, hka] at hwin
  nlinarith [Real.two_pi_pos]

/-- The choice with one angle raised by a turn. -/
def Choice.raise (C : Choice N) (a : Fin N.edges × Bool) : Choice N where
  up := C.up
  angle := Function.update C.angle a (C.angle a + 2 * Real.pi)

/-- Raising the least angle at a vertex keeps the choice adapted. -/
theorem Choice.IsAdapted.raise (hC : C.IsAdapted D) (c : Fin N.vertices) :
    (C.raise (C.legOrder c 0).1).IsAdapted D := by
  set a := (C.legOrder c 0).1 with ha
  have hac : N.attach a = .inr c := (C.legOrder c 0).2
  have hne : ∀ x, x ≠ a → (C.raise a).angle x = C.angle x := fun x hx =>
    Function.update_of_ne hx _ _
  have heq : (C.raise a).angle a = C.angle a + 2 * Real.pi := Function.update_self _ _ _
  have key : ∀ x, N.attach x = .inr c → x ≠ a →
      (C.raise a).angle a ≠ (C.raise a).angle x ∧
        |(C.raise a).angle a - (C.raise a).angle x| < 2 * Real.pi := by
    intro x hx hxa
    have hmin : C.angle a ≤ C.angle x := by
      have := C.monotone_angle_legOrder c (Fin.zero_le ((C.legOrder c).symm ⟨x, hx⟩))
      simpa using this
    obtain ⟨hd, hw⟩ := hC.window a x c hac hx (Ne.symm hxa)
    have hlt : C.angle a < C.angle x := lt_of_le_of_ne hmin hd
    obtain ⟨h1, h2⟩ := abs_lt.1 hw
    rw [hne x hxa, heq]
    exact ⟨fun e => by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨hC.up_pos, hC.cross_ne_zero, hC.speed_pos, fun x w hx => ?_, fun x y w hx hy hxy => ?_⟩
  · rcases eq_or_ne x a with rfl | hxa
    · rw [heq, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact hC.coord_eq _ w hx
    · rw [hne x hxa]
      exact hC.coord_eq x w hx
  · rcases eq_or_ne x a with rfl | hxa
    · obtain rfl : w = c := by rw [hac] at hx; exact (Sum.inr_injective hx).symm
      exact key y hy (Ne.symm hxy)
    · rcases eq_or_ne y a with rfl | hya
      · obtain rfl : w = c := by rw [hac] at hy; exact (Sum.inr_injective hy).symm
        obtain ⟨h1, h2⟩ := key x hx hxa
        exact ⟨Ne.symm h1, abs_sub_comm ((C.raise a).angle a) _ ▸ h2⟩
      · rw [hne x hxa, hne y hya]
        exact hC.window x y w hx hy hxy

omit [NeZero n] in
/-- Raising a leg towards the angle it is to have takes one turn away. -/
theorem sum_turns_raise_lt (hk : ∀ x w, N.attach x = .inr w →
      ∃ k : ℤ, C'.angle x = C.angle x + 2 * Real.pi * k)
    {a : Fin N.edges × Bool} {c : Fin N.vertices} (hac : N.attach a = .inr c) {k : ℤ} (hk0 : 0 < k)
    (hka : C'.angle a = C.angle a + 2 * Real.pi * k) :
    (∑ x, turns (C.raise a) C' x < ∑ x, turns C C' x) ∧
      (∑ x, turns C' (C.raise a) x < ∑ x, turns C' C x) ∧
      ∀ x w, N.attach x = .inr w →
        ∃ m : ℤ, C'.angle x = (C.raise a).angle x + 2 * Real.pi * m := by
  have hra : C'.angle a = (C.raise a).angle a + 2 * Real.pi * ((k - 1 : ℤ) : ℝ) := by
    simp only [Choice.raise, Function.update_self, hka]
    push_cast
    ring
  have hrx : ∀ x, x ≠ a → (C.raise a).angle x = C.angle x := fun x hx =>
    Function.update_of_ne hx _ _
  refine ⟨?_, ?_, fun x w hx => ?_⟩
  · refine Finset.sum_lt_sum (fun x _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
    · rcases eq_or_ne x a with rfl | hxa
      · rw [turns_of_inr hac hra, turns_of_inr hac hka]
        omega
      · unfold turns
        rw [hrx x hxa]
    · rw [turns_of_inr hac hra, turns_of_inr hac hka]
      omega
  · have hra' : (C.raise a).angle a = C'.angle a + 2 * Real.pi * ((1 - k : ℤ) : ℝ) := by
      rw [hra]
      push_cast
      ring
    have hka' : C.angle a = C'.angle a + 2 * Real.pi * ((-k : ℤ) : ℝ) := by
      rw [hka]
      push_cast
      ring
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
    · rcases eq_or_ne x a with rfl | hxa
      · rw [turns_of_inr hac hra', turns_of_inr hac hka']
        omega
      · unfold turns
        rw [hrx x hxa]
    · rw [turns_of_inr hac hra', turns_of_inr hac hka']
      omega
  · rcases eq_or_ne x a with rfl | hxa
    · exact ⟨_, hra⟩
    · rw [hrx x hxa]
      exact hk x w hx

/-- **Whole turns are made of steps**: a value unchanged when the least angle at one vertex is
raised by a turn is unchanged by every adapted change of the angles by whole turns. -/
theorem drawingVal_eq_of_angle_shift_of_step
    (hstep : ∀ (C C' : Choice N) (c : Fin N.vertices), C.IsAdapted D → C'.IsAdapted D →
      C'.up = C.up → C'.angle (C.legOrder c 0).1 = C.angle (C.legOrder c 0).1 + 2 * Real.pi →
      (∀ x, x ≠ (C.legOrder c 0).1 → C'.angle x = C.angle x) →
      drawingVal v D C = drawingVal v D C')
    (hC : C.IsAdapted D) (hC' : C'.IsAdapted D) (hup : C'.up = C.up)
    (hk : ∀ x w, N.attach x = .inr w → ∃ k : ℤ, C'.angle x = C.angle x + 2 * Real.pi * k) :
    drawingVal v D C = drawingVal v D C' := by
  have hraise : ∀ (C : Choice N) (c : Fin N.vertices), C.IsAdapted D →
      drawingVal v D C = drawingVal v D (C.raise (C.legOrder c 0).1) := fun C c h =>
    hstep C _ c h (h.raise c) rfl (Function.update_self _ _ _)
      fun x hx => Function.update_of_ne hx _ _
  induction hM : ∑ x, turns C C' x using Nat.strong_induction_on generalizing C C' with
  | _ M ih =>
    by_cases hall : ∀ x c, N.attach x = .inr c → C'.angle x = C.angle x
    · exact (drawingVal_congr v hup hall).symm
    push Not at hall
    obtain ⟨x, c, hx, hne⟩ := hall
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hk' : ∀ x w, N.attach x = .inr w →
          ∃ k : ℤ, C.angle x = C'.angle x + 2 * Real.pi * k := fun x w h => by
        obtain ⟨k, hk⟩ := hk x w h
        exact ⟨-k, by rw [hk]; push_cast; ring⟩
      obtain ⟨k, hk0, hka⟩ := hC.exists_pos_turn_least hk' hx hlt
      obtain ⟨-, hsum, hk''⟩ := sum_turns_raise_lt hk' (C'.legOrder c 0).2 hk0 hka
      rw [hraise C' c hC']
      refine ih _ (hM ▸ hsum) hC (hC'.raise c) hup (fun y w hy => ?_) rfl
      obtain ⟨m, hm⟩ := hk'' y w hy
      exact ⟨-m, by rw [hm]; push_cast; ring⟩
    · obtain ⟨k, hk0, hka⟩ := hC'.exists_pos_turn_least hk hx hlt
      obtain ⟨hsum, -, hk''⟩ := sum_turns_raise_lt hk (C.legOrder c 0).2 hk0 hka
      rw [hraise C c hC]
      exact ih _ (hM ▸ hsum) (hC.raise c) hC' hup hk'' rfl

end Skein.SLnCounit

end
