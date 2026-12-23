import Canon.Other.Proofs.Lemmas.Knot.Virtual.HandleCurves
import Canon.Other.Proofs.Knot.Virtual.StableEquivalence
import Canon.Other.Proofs.Lemmas.Knot.GaussCircles
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Every Gauss diagram is the diagram of a link in a thickened surface

The segments through the crossings of the handle picture, lifted above and below the middle level
at each crossing, close up to a link in the thickening of the glued surface whose projection has
the given Gauss diagram. The surface is connected, so each of its components lies under the link
as soon as the link has a component.

## Main result

* `Canon.GaussDiagram.exists_linkInThickenedSurface`.
-/

noncomputable section

open Set Filter Function Complex Module
open scoped Topology ContDiff Manifold

namespace Canon.GaussDiagram

variable (G : GaussDiagram)

/-- A bump on the parameter of a segment: one at the crossing, zero from a quarter unit on. -/
def crossingBump (s : ℝ) : ℝ := Real.smoothTransition (1 - 16 * s ^ 2)

/-- The height along the segment of a visit. -/
def visitHeight (v : Fin G.numArrows × Bool) (s : ℝ) : ℝ :=
  1 / 2 + (if v.2 then 1 / 4 else -1 / 4) * crossingBump s

/-- Heights lie strictly between zero and one. -/
theorem visitHeight_mem (v : Fin G.numArrows × Bool) (s : ℝ) :
    G.visitHeight v s ∈ Ioo (0 : ℝ) 1 := by
  have h₀ := Real.smoothTransition.nonneg (1 - 16 * s ^ 2)
  have h₁ := Real.smoothTransition.le_one (1 - 16 * s ^ 2)
  unfold visitHeight crossingBump
  split_ifs <;> constructor <;> linarith

/-- At a crossing the upper visit has height `3/4` and the lower one `1/4`. -/
theorem visitHeight_zero (v : Fin G.numArrows × Bool) :
    G.visitHeight v 0 = if v.2 then 3 / 4 else 1 / 4 := by
  unfold visitHeight crossingBump
  rw [show (1 : ℝ) - 16 * 0 ^ 2 = 1 by norm_num, Real.smoothTransition.one]
  split_ifs <;> norm_num

/-- Away from the crossings the height is one half. -/
theorem visitHeight_of_quarter_le {v : Fin G.numArrows × Bool} {s : ℝ} (h : 1 / 4 ≤ |s|) :
    G.visitHeight v s = 1 / 2 := by
  have : 1 - 16 * s ^ 2 ≤ 0 := by nlinarith [sq_abs s, abs_nonneg s]
  simp [visitHeight, crossingBump, Real.smoothTransition.zero_of_nonpos this]

/-- Heights vary smoothly. -/
theorem contDiff_visitHeight (v : Fin G.numArrows × Bool) : ContDiff ℝ ∞ (G.visitHeight v) := by
  unfold visitHeight crossingBump
  exact contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- A point of a segment, lifted to the thickened surface. -/
def visitLift (v : Fin G.numArrows × Bool) (s : ℝ) : ThickenedSurface G.handleGluing.surface :=
  (G.handlePoint (G.visitLine v s), ⟨G.visitHeight v s, G.visitHeight_mem v s⟩)

/-- The segments strung together, starting from a visit, one unit of parameter for each edge. -/
def visitPath (v : Fin G.numArrows × Bool) (t : ℝ) : ThickenedSurface G.handleGluing.surface :=
  G.visitLift ((G.next ^ ⌊t + 1 / 2⌋) v) (t - ⌊t + 1 / 2⌋)

/-- A lifted segment runs on into the next one. -/
theorem visitLift_next {v : Fin G.numArrows × Bool} {s : ℝ} (h₁ : 1 / 3 < s) (h₂ : s < 2 / 3) :
    G.visitLift v s = G.visitLift (G.next v) (s - 1) := by
  refine Prod.ext (G.handlePoint_visitLine h₁ h₂) (Subtype.ext ?_)
  show G.visitHeight v s = G.visitHeight (G.next v) (s - 1)
  rw [G.visitHeight_of_quarter_le (by rw [abs_of_pos] <;> linarith),
    G.visitHeight_of_quarter_le (by rw [abs_of_neg] <;> linarith)]

/-- The strung segments near a whole number are one lifted segment. -/
theorem visitPath_eq {v : Fin G.numArrows × Bool} {t : ℝ} {j : ℤ} (h : |t - j| < 2 / 3) :
    G.visitPath v t = G.visitLift ((G.next ^ j) v) (t - j) := by
  unfold visitPath
  set j₀ := ⌊t + 1 / 2⌋
  have h₁ := Int.floor_le (t + 1 / 2)
  have h₂ := Int.lt_floor_add_one (t + 1 / 2)
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h
  have hcases : j = j₀ ∨ j = j₀ + 1 ∨ j + 1 = j₀ := by
    have a : (j : ℝ) < (j₀ : ℝ) + 2 := by linarith
    have b : (j₀ : ℝ) < (j : ℝ) + 2 := by linarith
    have a' : j < j₀ + 2 := by exact_mod_cast a
    have b' : j₀ < j + 2 := by exact_mod_cast b
    omega
  have hsucc : ∀ i : ℤ, (G.next ^ (i + 1)) v = G.next ((G.next ^ i) v) := fun i => by
    rw [add_comm, zpow_add, zpow_one]; rfl
  rcases hcases with rfl | rfl | hj
  · rfl
  · push_cast at h₃ h₄ ⊢
    rw [hsucc, ← sub_sub, G.visitLift_next (by linarith) (by linarith)]
  · have hj' : (j₀ : ℝ) = j + 1 := by exact_mod_cast hj.symm
    rw [hj', ← hj, hsucc, ← sub_sub, ← G.visitLift_next (by linarith) (by linarith)]

/-- Near each parameter the strung segments are one lifted segment. -/
theorem visitPath_eventuallyEq (v : Fin G.numArrows × Bool) (t : ℝ) :
    G.visitPath v =ᶠ[𝓝 t] fun u => G.visitLift ((G.next ^ ⌊t + 1 / 2⌋) v) (u - ⌊t + 1 / 2⌋) := by
  have h₁ := Int.floor_le (t + 1 / 2)
  have h₂ := Int.lt_floor_add_one (t + 1 / 2)
  filter_upwards [Ioo_mem_nhds (a := t - 1 / 7) (b := t + 1 / 7) (by linarith) (by linarith)]
    with u hu
  exact G.visitPath_eq (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)

/-- The velocity of a segment run at constant speed. -/
theorem hasDerivAt_visitLine_comp (v : Fin G.numArrows × Bool) (j : ℤ) (k τ : ℝ) :
    HasDerivAt (fun u => G.visitLine v (k * u - j)) ((k : ℂ) * G.visitDir v) τ := by
  have h : HasDerivAt (fun u => ((k * u - j : ℝ) : ℂ)) (k : ℂ) τ :=
    HasDerivAt.ofReal_comp (by simpa using ((hasDerivAt_id τ).const_mul k).sub_const (j : ℝ))
  exact (h.mul_const (G.visitDir v)).const_add (G.crossingPoint v.1)

/-- A segment run at constant speed is smooth. -/
theorem contDiff_visitLine_comp (v : Fin G.numArrows × Bool) (j : ℤ) (k : ℝ) :
    ContDiff ℝ ∞ fun u => G.visitLine v (k * u - j) := by
  unfold visitLine
  exact contDiff_const.add ((ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const : ContDiff ℝ ∞ fun u : ℝ => k * u - j)).mul
      contDiff_const)

/-- The number of edges on the circle of a visit. -/
def circleLength (v : Fin G.numArrows × Bool) : ℕ := minimalPeriod G.next v

/-- Each circle with arrows has at least one edge. -/
theorem circleLength_pos (v : Fin G.numArrows × Bool) : 0 < G.circleLength v := by
  refine IsPeriodicPt.minimalPeriod_pos (n := orderOf G.next) (orderOf_pos _) ?_
  show G.next^[orderOf G.next] v = v
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- Going round returns exactly after multiples of the length. -/
theorem zpow_next_eq_self_iff {v : Fin G.numArrows × Bool} {i : ℤ} :
    (G.next ^ i) v = v ↔ (G.circleLength v : ℤ) ∣ i :=
  MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := G.next) (b := v)

/-- The circles of the Gauss diagram, with and without arrows. -/
abbrev Circles : Type := Quotient G.circleSetoid ⊕ Fin G.numEmptyCircles

/-- The visit from which a circle is followed. -/
def circleBase (q : Quotient G.circleSetoid) : Fin G.numArrows × Bool := q.out

/-- The component of a circle. -/
def componentCurve : G.Circles → ℝ → ThickenedSurface G.handleGluing.surface
  | .inl q => fun τ => G.visitPath (G.circleBase q) (G.circleLength (G.circleBase q) * τ)
  | .inr j => fun τ => (G.handlePoint (G.spareCircle j τ), ⟨1 / 2, by norm_num⟩)

/-- The velocity depends on a curve near the parameter only. -/
theorem curveVelocity_congr {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {γ δ : ℝ → M} {t : ℝ} (h : γ =ᶠ[𝓝 t] δ) :
    (curveVelocity (𝓡 2) γ t : EuclideanSpace ℝ (Fin 2)) = curveVelocity (𝓡 2) δ t := by
  exact DFunLike.congr_fun h.mfderiv_eq (1 : ℝ)

/-- A smooth curve with a smooth height in the unit interval is smooth in the thickening. -/
theorem contMDiffAt_thicken {S : ClosedOrientedManifold 2} {γ : ℝ → S.carrier} {f : ℝ → ℝ}
    (hf : ∀ u, f u ∈ openUnitInterval) {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ γ t)
    (hfs : ContDiffAt ℝ ∞ f t) :
    ContMDiffAt 𝓘(ℝ) thickenedModel ∞
      (fun u => ((γ u, ⟨f u, hf u⟩) : ThickenedSurface S)) t :=
  hγ.prodMk <|
    (openUnitInterval.isLocalDiffeomorph_val ⟨f t, hf t⟩).contMDiffAt_of_comp_o
      (g := fun u => (⟨f u, hf u⟩ : openUnitInterval))
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hfs.continuousAt) hfs.contMDiffAt

/-- A component with arrows is smooth, with the velocity of its segment. -/
theorem visit_component (v : Fin G.numArrows × Bool) (τ : ℝ) :
    ContMDiffAt 𝓘(ℝ) thickenedModel ∞
        (fun u => G.visitPath v (G.circleLength v * u)) τ ∧
      (curveVelocity (𝓡 2) (fun u => (G.visitPath v (G.circleLength v * u)).1) τ :
          EuclideanSpace ℝ (Fin 2)) =
        G.handlePointDeriv
          (G.visitLine ((G.next ^ ⌊(G.circleLength v : ℝ) * τ + 1 / 2⌋) v)
            (G.circleLength v * τ - ⌊(G.circleLength v : ℝ) * τ + 1 / 2⌋))
          ((G.circleLength v : ℂ) *
            G.visitDir ((G.next ^ ⌊(G.circleLength v : ℝ) * τ + 1 / 2⌋) v)) := by
  set k : ℝ := (G.circleLength v : ℝ) with hk
  set j := ⌊k * τ + 1 / 2⌋
  set w := (G.next ^ j) v
  have h₁ := Int.floor_le (k * τ + 1 / 2)
  have h₂ := Int.lt_floor_add_one (k * τ + 1 / 2)
  have he : (fun u => G.visitPath v (k * u)) =ᶠ[𝓝 τ] fun u => G.visitLift w (k * u - j) :=
    (continuous_const_mul k).continuousAt.eventually (G.visitPath_eventuallyEq v (k * τ))
  obtain ⟨hs, hv⟩ := G.handlePoint_comp (t := τ) (c := fun u => G.visitLine w (k * u - j))
    (G.contDiff_visitLine_comp w j k).contDiffAt (G.hasDerivAt_visitLine_comp w j k τ)
    (G.visitLine_mem (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hh : ContDiffAt ℝ ∞ (fun u => G.visitHeight w (k * u - j)) τ :=
    ((G.contDiff_visitHeight w).comp (by fun_prop)).contDiffAt
  refine ⟨(contMDiffAt_thicken (fun u => G.visitHeight_mem w (k * u - j)) hs hh
    ).congr_of_eventuallyEq he, ?_⟩
  refine (curveVelocity_congr (he.fun_comp Prod.fst)).trans (hv.trans ?_)
  simp only [hk, ofReal_natCast]
  rfl

/-- A component without arrows is smooth and immersed. -/
theorem spare_component (j : Fin G.numEmptyCircles) (τ : ℝ) :
    ContMDiffAt 𝓘(ℝ) thickenedModel ∞ (G.componentCurve (.inr j)) τ ∧
      (curveVelocity (𝓡 2) (fun u => (G.componentCurve (.inr j) u).1) τ :
        EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  set d : ℂ := exp (((2 * Real.pi * τ : ℝ) : ℂ) * I) * (((2 * Real.pi : ℝ) : ℂ) * I)
  have hd : HasDerivAt (G.spareCircle j) d τ := by
    refine HasDerivAt.const_add _ (HasDerivAt.cexp (HasDerivAt.mul_const ?_ I))
    exact HasDerivAt.ofReal_comp (by simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi))
  have hc : ContDiff ℝ ∞ (G.spareCircle j) := by
    unfold spareCircle
    exact contDiff_const.add (((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id :
      ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t)).mul contDiff_const).cexp)
  obtain ⟨hs, hv⟩ := G.handlePoint_comp hc.contDiffAt hd (G.spareCircle_mem j τ).1
  refine ⟨contMDiffAt_thicken (S := G.handleGluing.surface)
    (γ := fun u => G.handlePoint (G.spareCircle j u)) (f := fun _ => (1 / 2 : ℝ))
    (fun _ => show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) hs contDiffAt_const, ?_⟩
  show (curveVelocity (𝓡 2) (fun u => G.handlePoint (G.spareCircle j u)) τ :
    EuclideanSpace ℝ (Fin 2)) ≠ 0
  rw [hv]
  refine (map_ne_zero_iff _ (G.injective_handlePointDeriv (G.spareCircle_mem j τ).1)).2 ?_
  simp [d, Real.pi_ne_zero]

/-- The projected components are immersed. -/
theorem componentVelocity_ne_zero (c : G.Circles) (τ : ℝ) :
    (curveVelocity (𝓡 2) (fun u => (G.componentCurve c u).1) τ :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  rcases c with q | j
  · refine (G.visit_component (G.circleBase q) τ).2.symm ▸ ?_
    have h₁ := Int.floor_le ((G.circleLength (G.circleBase q) : ℝ) * τ + 1 / 2)
    have h₂ := Int.lt_floor_add_one ((G.circleLength (G.circleBase q) : ℝ) * τ + 1 / 2)
    refine (map_ne_zero_iff _ (G.injective_handlePointDeriv
      (G.visitLine_mem (abs_lt.2 ⟨by linarith, by linarith⟩)))).2 (mul_ne_zero ?_ ?_)
    · exact_mod_cast (G.circleLength_pos _).ne'
    · exact slotDir_ne_zero _
  · exact (G.spare_component j τ).2

/-- The components have period one. -/
theorem periodic_componentCurve (c : G.Circles) : Periodic (G.componentCurve c) 1 := by
  rcases c with q | j <;> intro τ
  · set v := G.circleBase q
    have hfix : (G.next ^ (G.circleLength v : ℤ)) v = v := G.zpow_next_eq_self_iff.2 dvd_rfl
    show G.visitPath v (G.circleLength v * (τ + 1)) = G.visitPath v (G.circleLength v * τ)
    unfold visitPath
    have hfl : ⌊(G.circleLength v : ℝ) * (τ + 1) + 1 / 2⌋ =
        ⌊(G.circleLength v : ℝ) * τ + 1 / 2⌋ + (G.circleLength v : ℤ) := by
      rw [← Int.floor_add_intCast]
      congr 1
      push_cast
      ring
    rw [hfl, zpow_add, Equiv.Perm.mul_apply, hfix]
    congr 1
    push_cast
    ring
  · refine Prod.ext (congrArg G.handlePoint ?_) rfl
    show G.spareCircle j (τ + 1) = G.spareCircle j τ
    unfold spareCircle
    congr 1
    push_cast
    rw [show (2 * (Real.pi : ℂ) * ((τ : ℂ) + 1)) * I =
      2 * (Real.pi : ℂ) * (τ : ℂ) * I + 2 * (Real.pi : ℂ) * I by ring, exp_add, exp_two_pi_mul_I,
      mul_one]

/-- Where the projections of two components meet: at the same parameters, or at the two visits of
one crossing. -/
theorem component_meet {c c' : G.Circles} {τ τ' : ℝ}
    (h : (G.componentCurve c τ).1 = (G.componentCurve c' τ').1) :
    (c = c' ∧ ∃ m : ℤ, τ' = τ + m) ∨
      ∃ q q' : Quotient G.circleSetoid, c = .inl q ∧ c' = .inl q' ∧ ∃ j j' : ℤ,
        (G.circleLength (G.circleBase q) : ℝ) * τ = j ∧
        (G.circleLength (G.circleBase q') : ℝ) * τ' = j' ∧
        ((G.next ^ j) (G.circleBase q)).1 = ((G.next ^ j') (G.circleBase q')).1 ∧
        ((G.next ^ j) (G.circleBase q)).2 ≠ ((G.next ^ j') (G.circleBase q')).2 := by
  have hsegment : ∀ (v : Fin G.numArrows × Bool) (t : ℝ),
      t - ⌊t + 1 / 2⌋ ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := fun v t =>
    ⟨by linarith [Int.floor_le (t + 1 / 2)], by linarith [Int.lt_floor_add_one (t + 1 / 2)]⟩
  have hmem : ∀ (v : Fin G.numArrows × Bool) (t : ℝ),
      |t - ⌊t + 1 / 2⌋| < 2 / 3 := fun v t =>
    abs_lt.2 ⟨by linarith [(hsegment v t).1], by linarith [(hsegment v t).2]⟩
  have hcross : ∀ (q : Quotient G.circleSetoid) (j : Fin G.numEmptyCircles) (τ τ' : ℝ),
      (G.componentCurve (.inr j) τ').1 ≠ (G.componentCurve (.inl q) τ).1 := fun q j τ τ' h => by
    have he := G.eq_of_handlePoint_spareCircle_eq
      (G.visitLine_mem (hmem (G.circleBase q) _)) h
    have h₁ := (G.spareCircle_spec j τ').1
    rw [he] at h₁
    set t := (G.circleLength (G.circleBase q) : ℝ) * τ
    linarith [(abs_lt.1 (G.three_le_norm_visitLine
      (v := (G.next ^ ⌊t + 1 / 2⌋) (G.circleBase q)) (hmem (G.circleBase q) t)).2.2).2]
  rcases c with q | j <;> rcases c' with q' | j'
  · rcases G.eq_of_handlePoint_visitLine_eq (hsegment (G.circleBase q) _)
      (hsegment (G.circleBase q') _) h with ⟨hw, hs⟩ | ⟨h₁, h₂, hs, hs'⟩
    · left
      set v := G.circleBase q
      set v' := G.circleBase q'
      set j := ⌊(G.circleLength v : ℝ) * τ + 1 / 2⌋
      set j' := ⌊(G.circleLength v' : ℝ) * τ' + 1 / 2⌋
      have hback : (G.next ^ (j - j')) v = v' := by
        apply (G.next ^ j').injective
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, hw]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, G.next^[n] v = v' := by
        obtain ⟨m, hm⟩ : ∃ m : ℕ, (G.circleLength v : ℤ) * |j - j'| + (j - j') = m := by
          refine Int.eq_ofNat_of_zero_le ?_
          have : (1 : ℤ) ≤ G.circleLength v := by exact_mod_cast G.circleLength_pos v
          have : -|j - j'| ≤ j - j' := neg_abs_le _
          nlinarith [abs_nonneg (j - j')]
        refine ⟨m, ?_⟩
        rw [← Equiv.Perm.coe_pow, ← zpow_natCast, ← hm, add_comm, zpow_add, Equiv.Perm.mul_apply,
          G.zpow_next_eq_self_iff.2 (dvd_mul_right _ _), hback]
      obtain rfl : q = q' := by
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        exact Quotient.sound (circleSetoid_iff.2 ⟨n, hn⟩)
      obtain ⟨m, hm⟩ := G.zpow_next_eq_self_iff.1 hback
      refine ⟨rfl, -m, ?_⟩
      have hk : (0 : ℝ) < G.circleLength v := by exact_mod_cast G.circleLength_pos v
      have hm' : (j : ℝ) - j' = G.circleLength v * m := by exact_mod_cast hm
      push_cast
      apply mul_left_cancel₀ hk.ne'
      linarith
    · refine .inr ⟨q, q', rfl, rfl, _, _, ?_, ?_, h₁, h₂⟩
      exacts [sub_eq_zero.1 hs, sub_eq_zero.1 hs']
  · exact absurd h.symm (hcross q j' τ τ')
  · exact absurd h (hcross q' j τ' τ)
  · have he := G.eq_of_handlePoint_spareCircle_eq (G.spareCircle_mem j' τ').1 h
    obtain ⟨rfl, hm⟩ := G.spareCircle_injective he
    exact .inl ⟨rfl, hm⟩

/-- The components are disjoint and simple. -/
theorem component_injective {c c' : G.Circles} {τ τ' : ℝ}
    (h : G.componentCurve c τ = G.componentCurve c' τ') :
    c = c' ∧ ∃ m : ℤ, τ' = τ + m := by
  rcases G.component_meet (congrArg Prod.fst h) with h' | ⟨q, q', rfl, rfl, j, j', hj, hj', h₁, h₂⟩
  · exact h'
  · exfalso
    have hh : (G.componentCurve (.inl q) τ).2 = (G.componentCurve (.inl q') τ').2 :=
      congrArg Prod.snd h
    simp only [componentCurve, hj, hj'] at hh
    rw [G.visitPath_eq (j := j) (by norm_num), G.visitPath_eq (j := j') (by norm_num)] at hh
    have := congrArg Subtype.val hh
    simp only [visitLift, sub_self, visitHeight_zero] at this
    rcases hb : ((G.next ^ j) (G.circleBase q)).2 <;>
      rcases hb' : ((G.next ^ j') (G.circleBase q')).2 <;>
      simp [hb, hb'] at this h₂ <;> norm_num at this

/-- The link of the handle picture. -/
def handleLink : SurfaceLink G.handleGluing.surface where
  numComponents := Nat.card G.Circles
  curve i := G.componentCurve ((Finite.equivFin G.Circles).symm i)
  isFamily := by
    refine ⟨fun i τ => ?_, fun i => G.periodic_componentCurve _, fun i τ h => ?_,
      fun i i' s t h => ?_⟩
    · show ContMDiffAt 𝓘(ℝ) thickenedModel ∞
        (G.componentCurve ((Finite.equivFin G.Circles).symm i)) τ
      rcases (Finite.equivFin G.Circles).symm i with q | j
      · exact (G.visit_component (G.circleBase q) τ).1
      · exact (G.spare_component j τ).1
    · have hsm : ContMDiffAt 𝓘(ℝ) thickenedModel ∞
          (G.componentCurve ((Finite.equivFin G.Circles).symm i)) τ := by
        rcases (Finite.equivFin G.Circles).symm i with q | j
        · exact (G.visit_component (G.circleBase q) τ).1
        · exact (G.spare_component j τ).1
      refine G.componentVelocity_ne_zero ((Finite.equivFin G.Circles).symm i) τ ?_
      show mfderiv 𝓘(ℝ) (𝓡 2)
        (Prod.fst ∘ G.componentCurve ((Finite.equivFin G.Circles).symm i)) τ (1 : ℝ) = 0
      rw [mfderiv_comp τ mdifferentiableAt_fst (hsm.mdifferentiableAt (by simp))]
      refine Eq.trans ?_ (map_zero (mfderiv thickenedModel (𝓡 2) Prod.fst
        (G.componentCurve ((Finite.equivFin G.Circles).symm i) τ)))
      exact congrArg _ h
    · obtain ⟨h₁, h₂⟩ := G.component_injective h
      exact ⟨(Finite.equivFin G.Circles).symm.injective h₁, h₂⟩

/-- The position of a visit on its circle, counted from the base. -/
def visitIndex (x : Fin G.numArrows × Bool) : ℕ :=
  Nat.find (circleSetoid_iff.1 (Quotient.mk_out (s := G.circleSetoid) x))

/-- The position of a visit leads to it. -/
theorem visitIndex_spec (x : Fin G.numArrows × Bool) :
    G.next^[G.visitIndex x] (G.circleBase ⟦x⟧) = x :=
  Nat.find_spec (circleSetoid_iff.1 (Quotient.mk_out (s := G.circleSetoid) x))

/-- The position of a visit is less than the length of its circle. -/
theorem visitIndex_lt (x : Fin G.numArrows × Bool) :
    G.visitIndex x < G.circleLength (G.circleBase ⟦x⟧) := by
  set k := G.circleLength (G.circleBase ⟦x⟧)
  refine (Nat.find_le ?_).trans_lt (Nat.mod_lt (G.visitIndex x) (G.circleLength_pos _))
  show G.next^[G.visitIndex x % minimalPeriod G.next (G.circleBase ⟦x⟧)] (G.circleBase ⟦x⟧) = x
  rw [iterate_mod_minimalPeriod_eq, G.visitIndex_spec]

/-- The position of a visit is unique. -/
theorem visitIndex_eq {x : Fin G.numArrows × Bool} {q : Quotient G.circleSetoid} {n : ℕ}
    (hn : n < G.circleLength (G.circleBase q)) (h : G.next^[n] (G.circleBase q) = x) :
    ⟦x⟧ = q ∧ G.visitIndex x = n := by
  have hq : ⟦x⟧ = q := by
    rw [← Quotient.out_eq q]
    exact (Quotient.sound (circleSetoid_iff.2 ⟨n, h⟩)).symm
  refine ⟨hq, ?_⟩
  subst hq
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (G.visitIndex_lt x) hn).1
    ((G.visitIndex_spec x).trans h.symm)

/-- The place of a visit on the link. -/
def visitPlace (x : Fin G.numArrows × Bool) : Fin G.handleLink.numComponents × ℝ :=
  (Finite.equivFin G.Circles (.inl ⟦x⟧), G.visitIndex x / G.circleLength (G.circleBase ⟦x⟧))

/-- The parameter of a visit lies in the period. -/
theorem visitPlace_mem (x : Fin G.numArrows × Bool) : (G.visitPlace x).2 ∈ Ico (0 : ℝ) 1 := by
  have h := G.visitIndex_lt x
  have hk : (0 : ℝ) < G.circleLength (G.circleBase ⟦x⟧) := by exact_mod_cast G.circleLength_pos _
  exact ⟨div_nonneg (Nat.cast_nonneg _) hk.le, (div_lt_one hk).2 (by exact_mod_cast h)⟩

/-- The position of a visit, as an integer power, leads to it. -/
theorem zpow_visitIndex (x : Fin G.numArrows × Bool) :
    (G.next ^ (G.visitIndex x : ℤ)) (G.circleBase ⟦x⟧) = x := by
  rw [zpow_natCast, Equiv.Perm.coe_pow, G.visitIndex_spec]

/-- The parameter of a visit times the length is its position. -/
theorem mul_visitPlace (x : Fin G.numArrows × Bool) :
    (G.circleLength (G.circleBase ⟦x⟧) : ℝ) * (G.visitPlace x).2 =
      ((G.visitIndex x : ℤ) : ℝ) := by
  have hk : (G.circleLength (G.circleBase ⟦x⟧) : ℝ) ≠ 0 := by
    exact_mod_cast (G.circleLength_pos _).ne'
  simp only [visitPlace, Int.cast_natCast]
  field_simp

/-- The point of the link at a visit. -/
theorem curve_visitPlace (x : Fin G.numArrows × Bool) :
    G.handleLink.curve (G.visitPlace x).1 (G.visitPlace x).2 = G.visitLift x 0 := by
  show G.componentCurve ((Finite.equivFin G.Circles).symm (Finite.equivFin G.Circles (.inl ⟦x⟧)))
    (G.visitPlace x).2 = _
  rw [Equiv.symm_apply_apply]
  show G.visitPath _ _ = _
  rw [G.mul_visitPlace, G.visitPath_eq (j := G.visitIndex x) (by norm_num), sub_self,
    G.zpow_visitIndex]

/-- The projection of a visit is its crossing. -/
theorem shadow_visitPlace (x : Fin G.numArrows × Bool) :
    G.handleLink.shadow (G.visitPlace x).1 (G.visitPlace x).2 =
      G.handlePoint (G.crossingPoint x.1) := by
  show (G.handleLink.curve _ _).1 = _
  rw [curve_visitPlace]
  show G.handlePoint (G.visitLine x 0) = _
  simp [visitLine]

/-- The projected velocity at a visit. -/
theorem shadowVelocity_visitPlace (x : Fin G.numArrows × Bool) :
    G.handleLink.shadowVelocity (G.visitPlace x).1 (G.visitPlace x).2 =
      G.handlePointDeriv (G.crossingPoint x.1)
        ((G.circleLength (G.circleBase ⟦x⟧) : ℂ) * G.visitDir x) := by
  show (curveVelocity (𝓡 2) (fun u => (G.componentCurve
    ((Finite.equivFin G.Circles).symm (Finite.equivFin G.Circles (.inl ⟦x⟧))) u).1)
    (G.visitPlace x).2 : EuclideanSpace ℝ (Fin 2)) = _
  rw [Equiv.symm_apply_apply]
  refine (G.visit_component (G.circleBase ⟦x⟧) (G.visitPlace x).2).2.trans ?_
  rw [G.mul_visitPlace, Int.floor_intCast_add, show ⌊(1 / 2 : ℝ)⌋ = 0 by norm_num, add_zero,
    G.zpow_visitIndex, sub_self]
  simp [visitLine]
  rfl

/-- Different visits have different places. -/
theorem visitPlace_injective : Injective G.visitPlace := fun x y h => by
  have hq : (⟦x⟧ : Quotient G.circleSetoid) = ⟦y⟧ :=
    Sum.inl_injective ((Finite.equivFin G.Circles).injective (congrArg Prod.fst h))
  have h₂ := G.mul_visitPlace x
  rw [hq, congrArg Prod.snd h, G.mul_visitPlace y] at h₂
  rw [← G.zpow_visitIndex x, ← G.zpow_visitIndex y, hq,
    (show (G.visitIndex y : ℤ) = G.visitIndex x by exact_mod_cast h₂)]

/-- The double points are the whole positions on the circles with arrows. -/
theorem isDoublePoint_iff (p : Fin G.handleLink.numComponents × ℝ) :
    G.handleLink.IsDoublePoint p ↔
      ∃ q, (Finite.equivFin G.Circles).symm p.1 = .inl q ∧
        ∃ j : ℤ, (G.circleLength (G.circleBase q) : ℝ) * p.2 = j := by
  constructor
  · rintro ⟨r, -, hne, h⟩
    rcases G.component_meet h with ⟨he, m, hm⟩ | ⟨q, q', -, hq', j, j', -, hj', -⟩
    · exact absurd ⟨(Finite.equivFin G.Circles).symm.injective he, m, hm⟩ hne
    · exact ⟨q', hq', j', hj'⟩
  · rintro ⟨q, hq, j, hj⟩
    obtain ⟨i, τ⟩ := p
    set x := (G.next ^ j) (G.circleBase q)
    set y : Fin G.numArrows × Bool := (x.1, !x.2)
    have hs : G.handleLink.shadow i τ = G.handlePoint (G.crossingPoint x.1) := by
      show (G.componentCurve ((Finite.equivFin G.Circles).symm i) τ).1 = _
      rw [show (Finite.equivFin G.Circles).symm i = _ from hq]
      show (G.visitPath _ _).1 = _
      rw [hj, G.visitPath_eq (j := j) (by norm_num), sub_self]
      show G.handlePoint (G.visitLine _ 0) = _
      simp [visitLine, x]
    refine ⟨G.visitPlace y, G.visitPlace_mem y, ?_, (G.shadow_visitPlace y).trans hs.symm⟩
    rintro ⟨h₁, m, hm⟩
    have hqy : (⟦y⟧ : Quotient G.circleSetoid) = q := by
      apply Sum.inl_injective (β := Fin G.numEmptyCircles)
      apply (Finite.equivFin G.Circles).injective
      exact h₁.trans (((Finite.equivFin G.Circles).apply_symm_apply i).symm.trans
        (congrArg (Finite.equivFin G.Circles) hq))
    have hjy : j = G.visitIndex y + G.circleLength (G.circleBase q) * m := by
      have h₂ := G.mul_visitPlace y
      rw [hqy] at h₂
      have : (j : ℝ) = ((G.visitIndex y : ℤ) : ℝ) + G.circleLength (G.circleBase q) * m := by
        rw [← hj, ← h₂, show τ = (G.visitPlace y).2 + m from hm]; ring
      exact_mod_cast this
    have hxy : x = y := by
      have h₃ := G.zpow_visitIndex y
      rw [hqy] at h₃
      show (G.next ^ j) (G.circleBase q) = y
      rw [hjy, zpow_add, Equiv.Perm.mul_apply, G.zpow_next_eq_self_iff.2 (dvd_mul_right _ _), h₃]
    simpa [y] using congrArg Prod.snd hxy

/-- The visits are exactly the double points in the period. -/
theorem range_visitPlace (p : Fin G.handleLink.numComponents × ℝ) :
    p ∈ range G.visitPlace ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ G.handleLink.IsDoublePoint p := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨G.visitPlace_mem x,
      (G.isDoublePoint_iff _).2 ⟨⟦x⟧, Equiv.symm_apply_apply _ _, _, G.mul_visitPlace x⟩⟩
  · rintro ⟨hp, hd⟩
    obtain ⟨q, hq, j, hj⟩ := (G.isDoublePoint_iff p).1 hd
    have hk : (0 : ℝ) < G.circleLength (G.circleBase q) := by exact_mod_cast G.circleLength_pos _
    have h₀ : (0 : ℝ) ≤ j := hj ▸ mul_nonneg hk.le hp.1
    have h₁ : (j : ℝ) < G.circleLength (G.circleBase q) := by
      rw [← hj]
      nlinarith [hp.2]
    lift j to ℕ using (by exact_mod_cast h₀) with n
    obtain ⟨hx, hix⟩ := G.visitIndex_eq (q := q) (n := n) (by exact_mod_cast h₁) rfl
    refine ⟨G.next^[n] (G.circleBase q), Prod.ext ?_ ?_⟩
    · show Finite.equivFin G.Circles (.inl ⟦_⟧) = p.1
      rw [hx, ← hq]
      exact (Finite.equivFin G.Circles).apply_symm_apply p.1
    · show (G.visitIndex _ : ℝ) / _ = p.2
      rw [hx, hix, div_eq_iff hk.ne', mul_comm]
      exact_mod_cast hj.symm

/-- The crossing points lie in the region. -/
theorem crossingPoint_mem (a : Fin G.numArrows) : G.crossingPoint a ∈ G.handleDomain := by
  have h := G.visitLine_mem (v := (a, true)) (s := 0) (by norm_num)
  simpa [visitLine] using h

/-- The turn from the upper to the lower direction has the sign of the arrow. -/
theorem cross_visitDir (a : Fin G.numArrows) :
    (G.visitDir (a, true)).re * (G.visitDir (a, false)).im -
      (G.visitDir (a, true)).im * (G.visitDir (a, false)).re =
        if G.isPositive a then 1 else -1 := by
  cases h : G.isPositive a <;> simp [visitDir, outEnd, slotDir, h]

/-- The sign of the frame at a crossing. -/
theorem isPositiveFrame_visitPlace {x y : Fin G.numArrows × Bool} (h : x.1 = y.1) :
    IsPositiveFrame (G.handleGluing.surface.orientation.orient
        (G.handleLink.shadow (G.visitPlace x).1 (G.visitPlace x).2))
      (planeFrame (G.handleLink.shadowVelocity (G.visitPlace x).1 (G.visitPlace x).2)
        (G.handleLink.shadowVelocity (G.visitPlace y).1 (G.visitPlace y).2)) ↔
      0 < (G.visitDir x).re * (G.visitDir y).im - (G.visitDir x).im * (G.visitDir y).re := by
  rw [G.shadow_visitPlace, G.shadowVelocity_visitPlace, G.shadowVelocity_visitPlace, ← h,
    G.isPositiveFrame_handlePointDeriv (G.crossingPoint_mem x.1)]
  simp only [mul_re, mul_im, natCast_re, natCast_im, zero_mul, sub_zero, add_zero]
  have hx : (0 : ℝ) < G.circleLength (G.circleBase ⟦x⟧) := by exact_mod_cast G.circleLength_pos _
  have hy : (0 : ℝ) < G.circleLength (G.circleBase ⟦y⟧) := by exact_mod_cast G.circleLength_pos _
  rw [← mul_pos_iff_of_pos_left (mul_pos hx hy)
    (b := (G.visitDir x).re * (G.visitDir y).im - (G.visitDir x).im * (G.visitDir y).re)]
  ring_nf

/-- Two places with one projection are the two visits of a crossing. -/
theorem shadow_meet {p q : Fin G.handleLink.numComponents × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (hne : p ≠ q)
    (h : G.handleLink.shadow p.1 p.2 = G.handleLink.shadow q.1 q.2) :
    ∃ x : Fin G.numArrows × Bool, G.visitPlace x = p ∧ G.visitPlace (x.1, !x.2) = q := by
  rcases G.component_meet h with ⟨he, m, hm⟩ | ⟨c, c', hc, hc', j, j', hj, hj', h₁, h₂⟩
  · have hm0 : m = 0 := by
      have a : (m : ℝ) < 1 := by linarith [hq.2, hp.1]
      have b : (-1 : ℝ) < m := by linarith [hp.2, hq.1]
      have a' : m < 1 := by exact_mod_cast a
      have b' : -1 < m := by exact_mod_cast b
      omega
    subst hm0
    exact absurd (Prod.ext ((Finite.equivFin G.Circles).symm.injective he)
      (by simpa using hm.symm)) hne
  · obtain ⟨x, hx⟩ := (G.range_visitPlace p).2 ⟨hp, (G.isDoublePoint_iff p).2 ⟨c, hc, j, hj⟩⟩
    obtain ⟨y, hy⟩ := (G.range_visitPlace q).2 ⟨hq, (G.isDoublePoint_iff q).2 ⟨c', hc', j', hj'⟩⟩
    have key : ∀ (z : Fin G.numArrows × Bool) (p : Fin G.handleLink.numComponents × ℝ)
        (c : Quotient G.circleSetoid) (j : ℤ), G.visitPlace z = p →
        (Finite.equivFin G.Circles).symm p.1 = .inl c →
        (G.circleLength (G.circleBase c) : ℝ) * p.2 = j →
        z = (G.next ^ j) (G.circleBase c) := by
      rintro z _ c j rfl hc hj
      obtain rfl : ⟦z⟧ = c := Sum.inl_injective ((Equiv.symm_apply_apply _ _).symm.trans hc)
      rw [G.mul_visitPlace z] at hj
      rw [← show ((G.visitIndex z : ℕ) : ℤ) = j by exact_mod_cast hj, G.zpow_visitIndex]
    refine ⟨x, hx, ?_⟩
    rw [← hy]
    congr 1
    rw [key x p c j hx hc hj, key y q c' j' hy hc' hj']
    refine Prod.ext h₁ ?_
    revert h₂
    cases ((G.next ^ j) (G.circleBase c)).2 <;> cases ((G.next ^ j') (G.circleBase c')).2 <;> simp

/-- The projection of the link is regular. -/
theorem handleLink_isGeneric : G.handleLink.IsGeneric where
  immersed i t := G.componentVelocity_ne_zero ((Finite.equivFin G.Circles).symm i) t
  double p q r hp hq hr h h' := by
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨x, hx, hy⟩ := G.shadow_meet hp hq hc.1 h
    obtain ⟨x', hx', hy'⟩ := G.shadow_meet hp hr hc.2.1 h'
    obtain rfl := G.visitPlace_injective (hx'.trans hx.symm)
    exact hc.2.2 (hy.symm.trans hy')
  transverse p q hp hq hne h := by
    obtain ⟨x, rfl, rfl⟩ := G.shadow_meet hp hq hne h
    obtain ⟨a, b⟩ := x
    have hcross := G.cross_visitDir a
    have key : ∀ u v : ℂ, u.re * v.im - u.im * v.re ≠ 0 → ∀ s t : ℝ, s • u + t • v = 0 →
        s = 0 ∧ t = 0 := fun u v huv s t hst => by
      have h₁ := congrArg Complex.re hst
      have h₂ := congrArg Complex.im hst
      simp at h₁ h₂
      constructor
      · apply mul_right_cancel₀ huv; linear_combination v.im * h₁ - v.re * h₂
      · apply mul_right_cancel₀ huv; linear_combination u.re * h₂ - u.im * h₁
    rw [G.shadowVelocity_visitPlace, G.shadowVelocity_visitPlace]
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    rw [← map_smul, ← map_smul, ← map_add, ← map_zero (G.handlePointDeriv (G.crossingPoint a))]
      at hst
    refine key _ _ ?_ s t (G.injective_handlePointDeriv (G.crossingPoint_mem a) hst)
    have hx : (0 : ℝ) < G.circleLength (G.circleBase ⟦(a, b)⟧) := by
      exact_mod_cast G.circleLength_pos _
    have hy : (0 : ℝ) < G.circleLength (G.circleBase ⟦(a, !b)⟧) := by
      exact_mod_cast G.circleLength_pos _
    simp only [mul_re, mul_im, natCast_re, natCast_im, zero_mul, sub_zero, add_zero]
    intro h0
    have h1 : (G.visitDir (a, b)).re * (G.visitDir (a, !b)).im -
        (G.visitDir (a, b)).im * (G.visitDir (a, !b)).re = 0 := by
      apply mul_left_cancel₀ (mul_pos hx hy).ne'
      linear_combination h0
    cases hp : G.isPositive a <;> simp only [hp, if_true, Bool.false_eq_true, if_false] at hcross <;>
      cases b <;> simp only [Bool.not_true, Bool.not_false] at h1 <;> linarith

/-- The link has the given Gauss diagram. -/
theorem isGaussDiagramOf_handleLink : G.IsGaussDiagramOf G.handleLink := by
  refine ⟨G.handleLink_isGeneric, G.visitPlace, G.visitPlace_injective, G.range_visitPlace,
    fun a => ⟨?_, ?_, ?_⟩, fun x => ?_, ?_⟩
  · rw [G.shadow_visitPlace, G.shadow_visitPlace]
  · show ((G.handleLink.curve _ _).2 : ℝ) < ((G.handleLink.curve _ _).2 : ℝ)
    rw [G.curve_visitPlace, G.curve_visitPlace]
    show G.visitHeight (a, false) 0 < G.visitHeight (a, true) 0
    simp [visitHeight_zero]
    norm_num
  · rw [G.isPositiveFrame_visitPlace (x := (a, true)) (y := (a, false)) rfl, G.cross_visitDir]
    cases G.isPositive a <;> simp
  · have hq : (⟦G.next x⟧ : Quotient G.circleSetoid) = ⟦x⟧ :=
      (Quotient.sound (G.circleSetoid_iterate x 1)).symm
    refine ⟨by simp only [visitPlace, hq]; rfl, ?_⟩
    set k := G.circleLength (G.circleBase ⟦x⟧)
    have hkN : 1 ≤ k := G.circleLength_pos _
    have hk : (0 : ℝ) < k := by exact_mod_cast G.circleLength_pos _
    have hnext : (G.next ^ (G.visitIndex (G.next x) : ℤ)) (G.circleBase ⟦x⟧) = G.next x :=
      hq ▸ G.zpow_visitIndex (G.next x)
    obtain ⟨m, hm⟩ : (k : ℤ) ∣ (G.visitIndex x : ℤ) + 1 - G.visitIndex (G.next x) := by
      refine G.zpow_next_eq_self_iff.1 ((G.next ^ (G.visitIndex (G.next x) : ℤ)).injective ?_)
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, hnext, add_comm, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, G.zpow_visitIndex]
    refine ⟨1 / k, by positivity, (div_le_one hk).2 (by exact_mod_cast hkN),
      ⟨m, ?_⟩, fun u hu hd => ?_⟩
    · simp only [visitPlace, hq]
      have hm' : (G.visitIndex x : ℝ) + 1 - G.visitIndex (G.next x) = k * m := by exact_mod_cast hm
      rw [show (G.circleLength (G.circleBase ⟦x⟧) : ℝ) = k from rfl]
      field_simp
      linarith
    · obtain ⟨q, hq', j, hj⟩ := (G.isDoublePoint_iff _).1 hd
      simp only [visitPlace, Equiv.symm_apply_apply, Sum.inl.injEq] at hq'
      subst hq'
      have e : (k : ℝ) * (G.visitPlace x).2 = G.visitIndex x := by
        exact_mod_cast G.mul_visitPlace x
      have a := mul_lt_mul_of_pos_left hu.1 hk
      have b := mul_lt_mul_of_pos_left hu.2 hk
      rw [mul_add, e, mul_one_div_cancel hk.ne'] at b
      rw [e] at a
      change (k : ℝ) * u = j at hj
      rw [hj] at a b
      have a' : (G.visitIndex x : ℤ) < j := by exact_mod_cast a
      have b' : j < (G.visitIndex x : ℤ) + 1 := by exact_mod_cast b
      omega
  · calc G.numEmptyCircles = Nat.card (Fin G.numEmptyCircles) := (Nat.card_fin _).symm
      _ = _ := Nat.card_eq_of_bijective
          (fun j => (⟨Finite.equivFin G.Circles (.inr j), fun x h =>
              Sum.inl_ne_inr ((Finite.equivFin G.Circles).injective h)⟩ :
            {i : Fin G.handleLink.numComponents // ∀ x, (G.visitPlace x).1 ≠ i}))
          ⟨fun j j' h => Sum.inr_injective
              ((Finite.equivFin G.Circles).injective (congrArg Subtype.val h)),
            fun ⟨i, hi⟩ => by
              obtain ⟨c, rfl⟩ := (Finite.equivFin G.Circles).surjective i
              rcases c with q | j
              · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
                exact absurd rfl (hi x)
              · exact ⟨j, rfl⟩⟩

/-- A segment inside the region joins its ends. -/
theorem joinedIn_of_segment {a b : ℂ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, a + u • (b - a) ∈ G.handleDomain) :
    JoinedIn G.handleDomain a b :=
  (((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).joinedIn a
    (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)).mono
      (segment_eq_image' ℝ a b ▸ image_subset_iff.2 h)

/-- The coordinates of a port. -/
theorem port_re_im (h : Fin G.numArrows × Fin 4) :
    ((G.port h).im = 0 ∧ |(G.port h).re - 4 * (h.1 : ℕ)| = 1) ∨
      ((G.port h).re = 4 * (h.1 : ℕ) ∧ ((G.port h).im = 1 ∨ (G.port h).im = -1)) := by
  obtain ⟨a, t⟩ := h
  fin_cases t <;> simp [port, crossingPoint, slotDir]

/-- A bound on one coordinate bounds the distance. -/
theorem lt_norm_sub {z w : ℂ} {r : ℝ}
    (h : r < |z.re - w.re| ∨ r < |z.im - w.im|) : r < ‖z - w‖ := by
  rcases h with h | h
  · exact lt_of_lt_of_le h (sub_re z w ▸ abs_re_le_norm (z - w))
  · exact lt_of_lt_of_le h (sub_im z w ▸ abs_im_le_norm (z - w))

/-- A point at height three, in the inner half of the disc, is in the region. -/
theorem mem_of_high {w : ℂ} (hw : ‖w‖ < 2 * G.outerRadius) (h : 3 ≤ |w.im|) :
    w ∈ G.handleDomain := by
  refine ⟨hw, ?_, fun k => lt_norm_sub (.inr ?_)⟩
  · refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
    simp
    linarith
  · have h₁ : |(G.port k).im| ≤ 1 := by
      rcases G.port_re_im k with ⟨h', -⟩ | ⟨-, h' | h'⟩ <;> simp [h']
    linarith [abs_sub_abs_le_abs_sub w.im (G.port k).im]

/-- A point of the region can be moved within it to a point at height three or minus three, less
than three quarters of the large radius away from the origin horizontally. -/
theorem exists_joinedIn_high {z : ℂ} (hz : z ∈ G.handleDomain) (hsmall : ‖z‖ ≤ G.outerRadius / 2) :
    ∃ x y : ℝ, |x| ≤ 3 / 4 * G.outerRadius ∧ |y| = 3 ∧
      JoinedIn G.handleDomain z ((x : ℂ) + (y : ℂ) * I) := by
  have hR := G.sixteen_le_outerRadius
  have hre := (abs_re_le_norm z).trans hsmall
  have him := (abs_im_le_norm z).trans hsmall
  -- move sideways out of a column between two vertical ports
  obtain ⟨x, hx, hfree, hstep⟩ : ∃ x : ℝ, |x| ≤ 3 / 4 * G.outerRadius ∧
      (|z.im| < 1 → ∀ a : Fin G.numArrows, 1 / 2 ≤ |x - 4 * (a : ℕ)|) ∧
      JoinedIn G.handleDomain z ((x : ℂ) + (z.im : ℂ) * I) := by
    by_cases hcol : |z.im| < 1 ∧ ∃ a : Fin G.numArrows, |z.re - 4 * (a : ℕ)| < 1 / 2
    · obtain ⟨hy, a, ha⟩ := hcol
      obtain ⟨x, hx, hmid⟩ : ∃ x : ℝ, |x - 4 * (a : ℕ)| = 1 / 2 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
          |z.re + u * (x - z.re) - 4 * (a : ℕ)| ≤ 1 / 2 ∧
            |z.re - 4 * (a : ℕ)| ≤ |z.re + u * (x - z.re) - 4 * (a : ℕ)| := by
        have ha' := abs_lt.1 ha
        rcases le_total 0 (z.re - 4 * (a : ℕ)) with hs | hs
        · refine ⟨4 * (a : ℕ) + 1 / 2, by simp, fun u hu => ?_⟩
          have h0 : 0 ≤ u * (4 * ((a : ℕ) : ℝ) + 1 / 2 - z.re) :=
            mul_nonneg hu.1 (by linarith)
          have h1 : u * (4 * ((a : ℕ) : ℝ) + 1 / 2 - z.re) ≤ 4 * ((a : ℕ) : ℝ) + 1 / 2 - z.re :=
            mul_le_of_le_one_left (by linarith) hu.2
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hs]
          exact ⟨by linarith, by linarith⟩
        · refine ⟨4 * (a : ℕ) - 1 / 2, by simp, fun u hu => ?_⟩
          have h0 : u * (4 * ((a : ℕ) : ℝ) - 1 / 2 - z.re) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hu.1 (by linarith)
          have h1 : 4 * ((a : ℕ) : ℝ) - 1 / 2 - z.re ≤ u * (4 * ((a : ℕ) : ℝ) - 1 / 2 - z.re) := by
            nlinarith [hu.2]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos hs]
          exact ⟨by linarith, by linarith⟩
      have ha4 : 4 * ((a : ℕ) : ℝ) ≤ 4 * G.numArrows := by
        have : ((a : ℕ) : ℝ) ≤ G.numArrows := by exact_mod_cast a.2.le
        linarith
      have hR4 : 4 * (G.numArrows : ℝ) + 8 ≤ G.outerRadius / 2 := by
        have : (0 : ℝ) ≤ G.numEmptyCircles := Nat.cast_nonneg _
        unfold outerRadius
        push_cast
        linarith
      have ha0 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
      refine ⟨x, ?_, fun _ b => ?_, G.joinedIn_of_segment fun u hu => ?_⟩
      · have := abs_le.1 hx.le
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rcases eq_or_ne b a with rfl | hb
        · exact hx.ge
        · have h1 : (1 : ℝ) ≤ |((b : ℕ) : ℝ) - (a : ℕ)| := by
            have : ((b : ℕ) : ℤ) ≠ (a : ℕ) := by simpa [Fin.val_inj] using hb
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)
          have h2 := abs_sub_le (4 * ((b : ℕ) : ℝ)) x (4 * (a : ℕ))
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hx,
            abs_sub_comm (4 * ((b : ℕ) : ℝ)) x] at h2
          linarith
      · obtain ⟨hw, hfar⟩ := hmid u hu
        set w := z + u • ((x : ℂ) + (z.im : ℂ) * I - z)
        have hwr : w.re = z.re + u * (x - z.re) := by simp [w]
        have hwi : w.im = z.im := by simp [w]
        rw [← hwr] at hw hfar
        have hw' := abs_le.1 hw
        have hy' := abs_lt.1 hy
        refine ⟨?_, ?_, fun h => ?_⟩
        · have := norm_le_abs_re_add_abs_im w
          rw [hwi] at this
          have : |w.re| ≤ G.outerRadius := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        · refine lt_of_lt_of_le ?_ (re_le_norm _)
          simp
          linarith
        · have hz2 := hz.2.2 h
          rcases eq_or_ne h.1 a with rfl | hb
          · rcases G.port_re_im h with ⟨-, h'⟩ | ⟨h', -⟩
            · refine lt_norm_sub (.inl ?_)
              have := abs_sub_abs_le_abs_sub ((G.port h).re - 4 * (h.1 : ℕ))
                (w.re - 4 * (h.1 : ℕ))
              rw [h', sub_sub_sub_cancel_right] at this
              linarith [abs_sub_comm w.re (G.port h).re]
            · refine hz2.trans_le (Real.sqrt_le_sqrt ?_)
              simp only [normSq_apply, sub_re, sub_im, hwi, h', ← sq]
              have := (sq_le_sq.2 hfar)
              linarith
          · refine lt_norm_sub (.inl ?_)
            have h1 : (1 : ℝ) ≤ |((h.1 : ℕ) : ℝ) - (a : ℕ)| := by
              have : ((h.1 : ℕ) : ℤ) ≠ (a : ℕ) := by simpa [Fin.val_inj] using hb
              exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)
            have h3 : |(G.port h).re - 4 * (h.1 : ℕ)| ≤ 1 := by
              rcases G.port_re_im h with ⟨-, h'⟩ | ⟨h', -⟩ <;> simp [h']
            have h4 := abs_sub_le (4 * ((h.1 : ℕ) : ℝ)) (G.port h).re (4 * (a : ℕ))
            have h5 := abs_sub_le (G.port h).re w.re (4 * (a : ℕ))
            rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_sub_comm (4 * ((h.1 : ℕ) : ℝ)) (G.port h).re] at h4
            rw [abs_sub_comm (G.port h).re w.re] at h5
            linarith
    · refine ⟨z.re, by linarith, fun hy a => le_of_not_gt fun ha => hcol ⟨hy, a, ha⟩, ?_⟩
      rw [re_add_im]
      exact JoinedIn.refl hz
  refine ⟨x, if 0 ≤ z.im then 3 else -3, hx, by split_ifs <;> norm_num,
    hstep.trans (G.joinedIn_of_segment fun u hu => ?_)⟩
  have hmem : (x : ℂ) + (z.im : ℂ) * I ∈ G.handleDomain := hstep.target_mem
  set w := (x : ℂ) + (z.im : ℂ) * I +
    u • ((x : ℂ) + ((if 0 ≤ z.im then 3 else -3 : ℝ) : ℂ) * I - ((x : ℂ) + (z.im : ℂ) * I))
  have hwr : w.re = x := by simp [w]
  have hwi : w.im = z.im + u * ((if 0 ≤ z.im then 3 else -3) - z.im) := by simp [w]
  have hwi' : |w.im| ≤ G.outerRadius / 2 := by
    rw [abs_le] at him ⊢
    rw [hwi]
    split_ifs <;> constructor <;> nlinarith [hu.1, hu.2]
  by_cases hhigh : 3 ≤ |w.im|
  · refine G.mem_of_high ?_ hhigh
    have := norm_le_abs_re_add_abs_im w
    rw [hwr] at this
    linarith
  have hsame : 0 ≤ z.im * (w.im - z.im) := by
    rw [hwi]
    rw [not_le, abs_lt, hwi] at hhigh
    split_ifs at hhigh ⊢ with hs
    · rcases le_or_gt z.im 3 with hc | hc
      · exact mul_nonneg hs (by rw [add_sub_cancel_left]; exact mul_nonneg hu.1 (by linarith))
      · exfalso; nlinarith [hu.1, hu.2, hhigh.2]
    · push Not at hs
      rcases le_or_gt (-3) z.im with hc | hc
      · exact mul_nonneg_of_nonpos_of_nonpos hs.le
          (by rw [add_sub_cancel_left]; exact mul_nonpos_of_nonneg_of_nonpos hu.1 (by linarith))
      · exfalso; nlinarith [hu.1, hu.2, hhigh.1]
  refine ⟨?_, ?_, fun h => ?_⟩
  · have := norm_le_abs_re_add_abs_im w
    rw [hwr] at this
    linarith
  · refine hmem.2.1.trans_le (Real.sqrt_le_sqrt ?_)
    simp [normSq_apply, hwr]
    nlinarith
  · rcases G.port_re_im h with ⟨h', -⟩ | ⟨h', h''⟩
    · refine (hmem.2.2 h).trans_le (Real.sqrt_le_sqrt ?_)
      simp [normSq_apply, hwr, h']
      nlinarith
    · rcases lt_or_ge |z.im| 1 with hy | hy
      · refine lt_norm_sub (.inl ?_)
        rw [hwr, h']
        linarith [hfree hy h.1]
      · refine (hmem.2.2 h).trans_le (Real.sqrt_le_sqrt ?_)
        simp only [normSq_apply, sub_re, sub_im, hwr, add_re, add_im, mul_re, mul_im, ofReal_re,
          ofReal_im, I_re, I_im]
        rcases le_or_gt 0 z.im with hs | hs
        · rw [abs_of_nonneg hs] at hy
          have hwz : z.im ≤ w.im := by nlinarith
          rcases h'' with h'' | h'' <;> rw [h''] <;> nlinarith
        · rw [abs_of_neg hs] at hy
          have hwz : w.im ≤ z.im := by nlinarith
          rcases h'' with h'' | h'' <;> rw [h''] <;> nlinarith

/-- Every point of the region is joined to `2 + 3i` within it. -/
theorem joinedIn_handleDomain {z : ℂ} (hz : z ∈ G.handleDomain) :
    JoinedIn G.handleDomain z ((2 : ℝ) + ((3 : ℝ) : ℂ) * I) := by
  have hR := G.sixteen_le_outerRadius
  obtain ⟨w, hw, hzw⟩ : ∃ w, ‖w‖ ≤ G.outerRadius / 2 ∧ JoinedIn G.handleDomain z w := by
    rcases le_or_gt ‖z‖ (G.outerRadius / 2) with h | h
    · exact ⟨z, h, JoinedIn.refl hz⟩
    have hz0 : 0 < ‖z‖ := by linarith
    refine ⟨(G.outerRadius / 2 / ‖z‖) • z, ?_, G.joinedIn_of_segment fun u hu => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hz0.ne']
    · have hc0 : G.outerRadius / 2 / ‖z‖ ≤ 1 := (div_le_one hz0).2 h.le
      have hpos : 0 < G.outerRadius / 2 / ‖z‖ := by positivity
      set c := 1 + u * (G.outerRadius / 2 / ‖z‖ - 1) with hc
      rw [show z + u • ((G.outerRadius / 2 / ‖z‖) • z - z) = c • z by
        simp only [hc, add_smul, one_smul, smul_sub, smul_smul, mul_sub, mul_one, sub_smul]]
      have hc1 : c ≤ 1 := by nlinarith [hu.1]
      have hc2 : G.outerRadius / 2 / ‖z‖ ≤ c := by nlinarith [hu.2, hc0]
      have hn : ‖c • z‖ = c * ‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos.trans_le hc2)]
      have hlow : G.outerRadius / 2 ≤ ‖c • z‖ := by
        rw [hn, ← div_le_iff₀ hz0]; exact hc2
      refine ⟨?_, ?_, fun k => ?_⟩
      · rw [hn]; nlinarith [hz.1]
      · have := norm_sub_le (c • z + 4) 4
        rw [add_sub_cancel_right, Complex.norm_ofNat] at this
        linarith
      · have h₁ := G.norm_crossingPoint_le k.1
        have h₂ := norm_add_le (G.crossingPoint k.1) (slotDir k.2)
        rw [norm_slotDir] at h₂
        have h₃ : (0 : ℝ) ≤ G.numEmptyCircles := Nat.cast_nonneg _
        have h₄ := norm_le_norm_add_norm_sub' (c • z) (G.port k)
        have h₅ : 4 * (G.numArrows : ℝ) + 8 ≤ G.outerRadius / 2 := by
          unfold outerRadius
          push_cast
          linarith
        rw [show G.port k = G.crossingPoint k.1 + slotDir k.2 from rfl] at h₄ ⊢
        linarith
  obtain ⟨x, y, hx, hy, hwy⟩ := G.exists_joinedIn_high hzw.target_mem hw
  refine (hzw.trans hwy).trans ((G.joinedIn_of_segment (b := ((2 : ℝ) : ℂ) + (y : ℂ) * I)
    fun u hu => G.mem_of_high ?_ (le_of_eq ?_)).trans (G.joinedIn_of_segment fun u hu => ?_))
  · refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp
    have := abs_le.1 hx
    have h1 : |x + u * (2 - x)| ≤ 3 / 4 * G.outerRadius := by
      rw [abs_le]
      constructor <;> nlinarith [hu.1, hu.2]
    linarith
  · simp [hy]
  · have hy' : |y + u * (3 - y)| ≤ 3 := by
      rcases eq_or_eq_neg_of_abs_eq hy with rfl | rfl <;> rw [abs_le] <;>
        constructor <;> nlinarith [hu.1, hu.2]
    refine ⟨?_, ?_, fun k => lt_norm_sub (.inl ?_)⟩
    · refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp
      linarith
    · refine lt_of_lt_of_le ?_ (re_le_norm _)
      simp
      norm_num
    · have ha : (1 : ℝ) ≤ |2 - 4 * ((k.1 : ℕ) : ℝ)| - 1 := by
        rcases Nat.eq_zero_or_pos (k.1 : ℕ) with h0 | h0
        · rw [h0]; norm_num
        · have : (1 : ℝ) ≤ (k.1 : ℕ) := by exact_mod_cast h0
          rw [abs_of_neg (by linarith)]
          linarith
      have hk : |(G.port k).re - 4 * (k.1 : ℕ)| ≤ 1 := by
        rcases G.port_re_im k with ⟨-, h'⟩ | ⟨h', -⟩ <;> simp [h']
      have h₂ := abs_sub_le (2 : ℝ) (G.port k).re (4 * (k.1 : ℕ))
      simp
      linarith

/-- The glued surface is connected. -/
theorem preconnectedSpace_handleSurface : PreconnectedSpace G.handleGluing.Space := by
  have hmem : (((2 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I) ∈ G.handleDomain :=
    (G.joinedIn_handleDomain G.ten_mul_I_mem).target_mem
  have hpc : IsPathConnected G.handleDomain :=
    ⟨_, hmem, fun {z} hz => (G.joinedIn_handleDomain hz).symm⟩
  have hdom : IsPreconnected (G.handleGluing.domain : Set (EuclideanSpace ℝ (Fin 2))) := by
    have h := hpc.isConnected.isPreconnected.image toPlane toPlane.continuous.continuousOn
    refine (congrArg IsPreconnected ?_).mp h
    ext w
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ G.toPlane_mem hz,
      fun hw => ⟨_, hw, toPlane.apply_symm_apply w⟩⟩
  have := Subtype.preconnectedSpace hdom
  exact ⟨G.handleGluing.surjective_fold.range_eq ▸
    isPreconnected_range G.handleGluing.continuous_fold⟩

/-- Every Gauss diagram is that of some link in a thickened closed oriented surface with all
components of the surface under the link. -/
theorem exists_linkInThickenedSurface :
    ∃ L : LinkInThickenedSurface, G.IsGaussDiagramOf L.link := by
  rcases isEmpty_or_nonempty G.Circles with h | h
  · obtain ⟨hq, hj⟩ := isEmpty_sum.1 h
    have hG : IsEmpty (Fin G.numArrows × Bool) := ⟨fun x => hq.elim ⟦x⟧⟩
    let L : SurfaceLink (ClosedOrientedManifold.empty 2) :=
      ⟨0, fun i => i.elim0,
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
    refine ⟨⟨ClosedOrientedManifold.empty 2, L, fun x => isEmptyElim x⟩,
      ⟨fun i => i.elim0, fun p => p.1.elim0, fun p => p.1.elim0⟩, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun p => p.1.elim0,
      fun a => isEmptyElim ((a, true) : Fin G.numArrows × Bool), fun x => isEmptyElim x, ?_⟩
    rw [← Nat.card_fin G.numEmptyCircles, Nat.card_of_isEmpty]
    exact (Nat.card_eq_zero.2 (.inl ⟨fun i => i.1.elim0⟩)).symm
  · refine ⟨⟨G.handleGluing.surface, G.handleLink, fun x =>
      ⟨Finite.equivFin G.Circles (Classical.arbitrary _), 0, ?_⟩⟩, G.isGaussDiagramOf_handleLink⟩
    have := G.preconnectedSpace_handleSurface
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _

end Canon.GaussDiagram

end
