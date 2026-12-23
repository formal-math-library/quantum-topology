/-
The axes of a pants system in the logarithms of lambda lengths.
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.PantsAxes
import Canon.Lemmas.Teichmuller.Penner.WPFootField
import Canon.Lemmas.Teichmuller.Penner.WPFrame

/-!
# The axes of a pants system at every point

At every choice of lambda lengths the deck elements of the curves of a pants system are
hyperbolic, their axes and the translates of these are unlinked and share no end, and the length
of a curve is read from the trace of its element.

## Main statements

* `Teichmuller.Penner.exists_lift_frame`: a translate of a lift in a model.
* `Teichmuller.Penner.exists_curve_elements`: the elements and their axes.
* `Teichmuller.Penner.axisMat_of_dil`, `axisForm_dil_pos`: an axis read in a coordinate.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing Topology Set
open scoped MatrixGroups UpperHalfPlane ContDiff

/-- An element acting as a dilation in a coordinate has the generator of the coordinate. -/
theorem axisMat_of_dil {N g : SL(2, ℝ)} {t : ℝ} (ht : 0 < t)
    (h : ∀ w : ℍ, N • g • w = g • dil t • w) :
    axisMat (N : Matrix (Fin 2) (Fin 2) ℝ) = (g : Matrix (Fin 2) (Fin 2) ℝ) *
      !![2⁻¹, 0; 0, -2⁻¹] * (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate := by
  simpa [one_div] using axisMat_of_frame ht h

/-- Unlinked coordinates: the form of one axis has the same sign at the ends of the other. -/
theorem axisForm_dil_pos {g q : SL(2, ℝ)}
    (h : 0 < (g⁻¹ * q) 0 0 * (g⁻¹ * q) 0 1 * (g⁻¹ * q) 1 0 * (g⁻¹ * q) 1 1) {e e' : Fin 2 → ℝ}
    (he : e ≠ 0) (he' : e' ≠ 0)
    (hA : ((g : Matrix (Fin 2) (Fin 2) ℝ) * !![2⁻¹, 0; 0, -2⁻¹] *
      (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate) *ᵥ e = (1 / 2 : ℝ) • e)
    (hA' : ((g : Matrix (Fin 2) (Fin 2) ℝ) * !![2⁻¹, 0; 0, -2⁻¹] *
      (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate) *ᵥ e' = (-(1 / 2) : ℝ) • e') :
    0 < axisForm ((q : Matrix (Fin 2) (Fin 2) ℝ) * !![2⁻¹, 0; 0, -2⁻¹] *
        (q : Matrix (Fin 2) (Fin 2) ℝ).adjugate) e *
      axisForm ((q : Matrix (Fin 2) (Fin 2) ℝ) * !![2⁻¹, 0; 0, -2⁻¹] *
        (q : Matrix (Fin 2) (Fin 2) ℝ).adjugate) e' := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ)
  set D : Matrix (Fin 2) (Fin 2) ℝ := !![2⁻¹, 0; 0, -2⁻¹] with hDdef
  have hM : M.det = 1 := g.det_coe
  set v := M.adjugate *ᵥ e with hv
  set v' := M.adjugate *ᵥ e' with hv'
  have back : ∀ x, M *ᵥ (M.adjugate *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, Matrix.mul_adjugate, hM, one_smul, one_mulVec]
  have hDv : ∀ {x} {s : ℝ}, (M * D * M.adjugate) *ᵥ x = s • x →
      D *ᵥ (M.adjugate *ᵥ x) = s • (M.adjugate *ᵥ x) := fun {x s} hx => by
    have := congrArg (M.adjugate *ᵥ ·) hx
    simp only [mulVec_mulVec, mulVec_smul, ← Matrix.mul_assoc, Matrix.adjugate_mul, hM, one_smul,
      Matrix.one_mul] at this
    rw [mulVec_mulVec, this]
  have h1 : v 1 = 0 := by
    have := congrFun (hDv hA) 1
    simp [hDdef, mulVec_pair, ← hv] at this
    linarith
  have h0 : v' 0 = 0 := by
    have := congrFun (hDv hA') 0
    simp [hDdef, mulVec_pair, ← hv'] at this
    linarith
  have hv0 : v 0 ≠ 0 := fun h' => he (by
    rw [← back e, ← hv, show v = 0 from funext fun i => by fin_cases i <;> simp [h', h1],
      mulVec_zero])
  have hv1 : v' 1 ≠ 0 := fun h' => he' (by
    rw [← back e', ← hv', show v' = 0 from funext fun i => by fin_cases i <;> simp [h', h0],
      mulVec_zero])
  set H : Matrix (Fin 2) (Fin 2) ℝ := ((g⁻¹ * q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) with hH
  have hq : (q : Matrix (Fin 2) (Fin 2) ℝ) = M * H := by
    rw [hH, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  have hform : ∀ x, axisForm ((q : Matrix (Fin 2) (Fin 2) ℝ) * D *
      (q : Matrix (Fin 2) (Fin 2) ℝ).adjugate) x = axisForm (H * D * H.adjugate)
        (M.adjugate *ᵥ x) := fun x => by
    have e := axisForm_conj hM (H * D * H.adjugate) (M.adjugate *ᵥ x) (one_mul (1 : ℝ))
    rw [one_smul, back] at e
    rw [← e, hq, Matrix.adjugate_mul_distrib]
    simp only [Matrix.mul_assoc]
  have hval : axisForm (H * D * H.adjugate) v * axisForm (H * D * H.adjugate) v' =
      (v 0 * v' 1) ^ 2 * ((g⁻¹ * q) 0 0 * (g⁻¹ * q) 0 1 * (g⁻¹ * q) 1 0 * (g⁻¹ * q) 1 1) := by
    show _ = (v 0 * v' 1) ^ 2 * (H 0 0 * H 0 1 * H 1 0 * H 1 1)
    simp [hDdef, axisForm, det_pair, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two, h1, h0]
    ring
  rw [hform, hform, ← hv, ← hv', hval]
  exact mul_pos (by positivity) h

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
  {κ : Type*} [Finite κ] {c : κ → C(Circle, S)}

omit [Fintype ι] [Finite κ] in
/-- One turn along a lift of a closed curve is its deck element, and so for all turns. -/
theorem lift_add_intCast (T : FareySet.IdealTriangulation G p cusp ι) {d : C(Circle, S)} {l : C(ℝ, E)}
    (hl : ∀ s : ℝ, p (l s) = d (Circle.exp (2 * Real.pi * s))) {a : G} (ha : a • l 0 = l 1)
    (m : ℤ) (s : ℝ) : l (s + m) = a ^ m • l s := by
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  have hpsmul : ∀ (b : G) (e : E), p (b • e) = p e := fun b e =>
    T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨b, rfl⟩
  have hturn : ∀ s : ℝ, l (s + 1) = a • l s := by
    have h := T.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq
      (g₁ := fun s => l (s + 1)) (g₂ := fun s => a • l s)
      (l.continuous.comp (continuous_add_const 1)) ((continuous_const_smul a).comp
        l.continuous) (funext fun s => by
        simp only [Function.comp_apply, hpsmul, hl]
        rw [mul_add, mul_one, Circle.exp_add_two_pi]) 0 (by simp [ha])
    exact fun s => congrFun h s
  induction m using Int.induction_on generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hturn, ih, smul_smul, _root_.zpow_add_one,
      (Commute.self_zpow a m).eq]
  | pred m ih =>
    have h := hturn (s + ((-(m : ℤ) - 1 : ℤ) : ℝ))
    rw [show s + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring, ih,
      eq_comm, ← eq_inv_smul_iff] at h
    rw [h, smul_smul, ← _root_.zpow_neg_one, ← _root_.zpow_add, neg_add_eq_sub]

omit [Fintype ι] [Finite κ] in
/-- Two translates of lifts that meet lift one curve and differ by turns. -/
theorem eq_of_smul_lift_eq (T : FareySet.IdealTriangulation G p cusp ι) (hc : IsPantsSystem c)
    {l : κ → C(ℝ, E)} (hl : ∀ i (s : ℝ), p (l i s) = c i (Circle.exp (2 * Real.pi * s)))
    {γ : κ → G} (hγ : ∀ i, γ i • l i 0 = l i 1) {i i' : κ} {a a' : G} {s s' : ℝ}
    (h : a • l i s = a' • l i' s') :
    i = i' ∧ (a : G ⧸ Subgroup.zpowers (γ i)) = a' := by
  have hpsmul : ∀ (b : G) (e : E), p (b • e) = p e := fun b e =>
    T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨b, rfl⟩
  have hp0 := congrArg p h
  rw [hpsmul, hpsmul, hl, hl] at hp0
  have hii : i = i' := by
    by_contra hne'
    exact Set.disjoint_left.1 (hc.2.1 hne') ⟨_, rfl⟩ ⟨_, hp0.symm⟩
  subst hii
  refine ⟨rfl, ?_⟩
  obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 ((hc.1 i).injective hp0)
  have hs : s = s' + (z : ℝ) := by
    have hpi := Real.two_pi_pos
    nlinarith
  rw [hs, lift_add_intCast T (hl i) (hγ i), smul_smul] at h
  obtain ⟨U, hU, hfree⟩ := T.isQuotientCoveringMap.disjoint (l i s')
  have h1 : a'⁻¹ * (a * γ i ^ z) = 1 := hfree _ ⟨l i s', ⟨l i s', mem_of_mem_nhds hU, by
    show _ • l i s' = l i s'
    rw [mul_smul, h, inv_smul_smul]⟩, mem_of_mem_nhds hU⟩
  rw [inv_mul_eq_one] at h1
  rw [QuotientGroup.eq, h1, inv_mul_cancel_left]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z

omit [Fintype ι] in
/-- **A translate of a lift in a model.**  It stays in a cone about the axis of a hyperbolic deck
element, and this axis is the translate of the axis of the element of the lift. -/
theorem exists_lift_frame (hS : Surface.IsPuncturedSurface j g₀ k₀) (hc : IsPantsSystem c)
    {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} (hdet : ∀ g y, (ρ g y).det = 1)
    (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))
    {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j}
    (hx : IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x)
    {Δ : Subgroup SL(2, ℝ)} (hΔ : IsUniformization Δ (p ∘ Φ.symm))
    (hmem : ∀ N, N ∈ Δ ↔ ∃ a : G, ∀ d, mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
        pennerVec T (fun i => Real.exp (y i)) B (a • d) ∨
      mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
        -pennerVec T (fun i => Real.exp (y i)) B (a • d))
    {i : κ} {l : C(ℝ, E)} (hl : ∀ s : ℝ, p (l s) = c i (Circle.exp (2 * Real.pi * s))) {g : G}
    (hg : g • l 0 = l 1) (a : G) :
    ∃ (m : C(ℝ, ℍ)) (N q : SL(2, ℝ)) (t k : ℝ), N ∈ Δ ∧ 0 < t ∧
      (∀ s, (p ∘ Φ.symm) (m s) = turns (c i) s) ∧ (∀ s, m s = Φ (a • l s)) ∧
      (∀ (z : ℤ) s, m (s + z) = N ^ z • m s) ∧
      (∀ w : ℍ, N • q • w = q • dil t • w) ∧
      (∀ z ∈ range m, |(q⁻¹ • z).re| ≤ k * (q⁻¹ • z).im) ∧
      2 < |ρ g y 0 0 + ρ g y 1 1| ∧
      (q : Matrix (Fin 2) (Fin 2) ℝ) * !![2⁻¹, 0; 0, -2⁻¹] *
          (q : Matrix (Fin 2) (Fin 2) ℝ).adjugate =
        ρ a y * axisMat (ρ g y) * (ρ a y).adjugate := by
  have : T2Space S := hS.isOfType.t2Space
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  let R : G → SL(2, ℝ) := fun b => ⟨ρ b y, hdet b y⟩
  have hact : ∀ (b : G) (e : E), Φ (b • e) = R b • Φ e := holonomy_smul_eq hdet hsgn hx
  let m : C(ℝ, ℍ) := ⟨fun s => Φ (a • l s),
    Φ.continuous.comp ((continuous_const_smul a).comp l.continuous)⟩
  have hmΔ : ∀ b, R b ∈ Δ := fun b => (hmem _).2 ⟨b, mobVec_holonomy hdet hsgn b y⟩
  set N := R a * R g * (R a)⁻¹
  have hN : N ∈ Δ := Δ.mul_mem (Δ.mul_mem (hmΔ a) (hmΔ _)) (Δ.inv_mem (hmΔ a))
  have hm : ∀ s, (p ∘ Φ.symm) (m s) = turns (c i) s := fun s => by
    simp only [m, turns, ContinuousMap.coe_mk, Function.comp_apply, Φ.symm_apply_apply]
    rw [T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨a, rfl⟩, hl]
  have hm1 : ∀ (z : ℤ) s, m (s + z) = N ^ z • m s := by
    have hpow : ∀ (z : ℤ) (e : E), Φ (g ^ z • e) = R g ^ z • Φ e := by
      intro z
      induction z using Int.induction_on with
      | zero => simp
      | succ z ih =>
        intro e
        rw [_root_.zpow_add_one, _root_.zpow_add_one, mul_smul, mul_smul, ih, hact]
      | pred z ih =>
        intro e
        rw [_root_.zpow_sub_one, _root_.zpow_sub_one, mul_smul, mul_smul, ih]
        congr 1
        rw [eq_inv_smul_iff, ← hact, smul_inv_smul]
    intro z s
    simp only [m, ContinuousMap.coe_mk, lift_add_intCast T hl hg, N, conj_zpow]
    rw [hact a, hpow, hact a, mul_smul, mul_smul, inv_smul_smul]
  obtain ⟨h2, q, t, ht, hq, k, hk⟩ := exists_axis_coordinate hΔ hc hm hN hm1
  have hNcoe : (N : Matrix (Fin 2) (Fin 2) ℝ) = ρ a y * ρ g y * (ρ a y).adjugate := by
    simp only [N, R, Matrix.SpecialLinearGroup.coe_mul]
    rfl
  refine ⟨m, N, q, t, k, hN, ht, hm, fun s => rfl, hm1, hq, hk, ?_, ?_⟩
  · have h2' : 2 < |(N : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        (N : Matrix (Fin 2) (Fin 2) ℝ) 1 1| := h2
    rwa [hNcoe, conj_trace (hdet a y)] at h2'
  · rw [← axisMat_of_dil ht hq, hNcoe, axisMat_conj (hdet a y)]

/-- **The elements of the curves of a pants system.**  They lift the curves, are hyperbolic at
every choice of lambda lengths, their axes are unlinked without common ends, and the lengths are
those of the curves. -/
theorem exists_curve_elements (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (hc : IsPantsSystem c) {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : ∀ g y, (ρ g y).det = 1)
    (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d)) :
    ∃ γ : κ → G,
      (∀ i, ∃ l : C(ℝ, E), (∀ s : ℝ, p (l s) = c i (Circle.exp (2 * Real.pi * s))) ∧
        γ i • l 0 = l 1) ∧
      (∀ i y, 2 < |ρ (γ i) y 0 0 + ρ (γ i) y 1 1|) ∧
      (∀ i y (x : DecoratedSpace j),
        (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = Real.exp (y e)) →
        FiniteAreaSpace.lengthFunction (c i) x.forget = axisLength ρ (γ i) y) ∧
      ∀ i i' y (b : C) (k : G ⧸ Subgroup.zpowers (γ i)),
        (i = i' → k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) →
        0 < axisForm (axisAt ρ (γ i) y k) (endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) *
          axisForm (axisAt ρ (γ i) y k) (endMinus (axisMat (ρ (γ i') y)) (logVec T B y b)) := by
  have : T2Space S := hS.isOfType.t2Space
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  choose l γ hl hγ using fun i => T.isQuotientCoveringMap.exists_deck_of_closedCurve (c i)
  -- the model at a point
  have hmodel : ∀ y : ι → ℝ, ∃ (Φ : E ≃ₜ ℍ) (x : DecoratedSpace j) (Δ : Subgroup SL(2, ℝ)),
      IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x ∧
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = Real.exp (y e)) ∧
      IsUniformization Δ (p ∘ Φ.symm) ∧
      ∀ N, N ∈ Δ ↔ ∃ a : G, ∀ d, mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
          pennerVec T (fun i => Real.exp (y i)) B (a • d) ∨
        mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
          -pennerVec T (fun i => Real.exp (y i)) B (a • d) := fun y => by
    obtain ⟨Φ, x, hx, hxe⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B
      (lam := fun i => Real.exp (y i)) fun i => Real.exp_pos _
    obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed T Φ hx.map_smul hx.exists_matrix
    exact ⟨Φ, x, Δ, hx, hxe, hΔ, hmem⟩
  have hR : ∀ (a : G) (y : ι → ℝ) (d : C), mobVec ⟨ρ a y, hdet a y⟩
        (pennerVec T (fun i => Real.exp (y i)) B d) =
        pennerVec T (fun i => Real.exp (y i)) B (a • d) ∨
      mobVec ⟨ρ a y, hdet a y⟩ (pennerVec T (fun i => Real.exp (y i)) B d) =
        -pennerVec T (fun i => Real.exp (y i)) B (a • d) := fun a y =>
    mobVec_holonomy hdet hsgn a y
  refine ⟨γ, fun i => ⟨l i, hl i, hγ i⟩, ?_⟩
  have key := fun (i : κ) (y : ι → ℝ) Φ (x : DecoratedSpace j) Δ hx hΔ hmem a =>
    exists_lift_frame (B := B) (y := y) (Φ := Φ) (x := x) (Δ := Δ) hS hc hdet hsgn hx hΔ hmem
      (hl i) (hγ i) a
  have hhyp : ∀ i y, 2 < |ρ (γ i) y 0 0 + ρ (γ i) y 1 1| := fun i y => by
    obtain ⟨Φ, x, Δ, hx, -, hΔ, hmem⟩ := hmodel y
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h2, _⟩ := key i y Φ x Δ hx hΔ hmem 1
    exact h2
  refine ⟨hhyp, fun i y x hxe => ?_, fun i i' y b k hk => ?_⟩
  · obtain ⟨Φ, x', Δ, hx, hxe', -, -⟩ := hmodel y
    obtain rfl : x = x' := eq_of_signedLength_eq hS T hπ hL fun e => by
      linarith [Real.exp_injective ((hxe e).trans (hxe' e).symm)]
    rw [hx.lengthFunction_eq (hl i) (hγ i) (hR (γ i) y), axisLength,
      max_eq_right (by
        show 1 ≤ |ρ (γ i) y 0 0 + ρ (γ i) y 1 1| / 2
        linarith [hhyp i y])]
  obtain ⟨Φ, x, Δ, hx, -, hΔ, hmem⟩ := hmodel y
  obtain ⟨m, N, q, s, k₁, hN, hs, hm, hmv, -, hq, hk₁, -, hqA⟩ := key i y Φ x Δ hx hΔ hmem k.out
  obtain ⟨m', N', g, t, k₂, hN', ht, hm', hmv', -, hg, hk₂, -, hgA⟩ :=
    key i' y Φ x Δ hx hΔ hmem 1
  have hne : range m' ≠ range m := by
    intro hr
    obtain ⟨s₀, hs₀⟩ : m 0 ∈ range m' := hr ▸ mem_range_self 0
    rw [hmv, hmv', Φ.injective.eq_iff] at hs₀
    obtain ⟨rfl, hk'⟩ := eq_of_smul_lift_eq T hc hl hγ hs₀
    exact hk rfl ((QuotientGroup.out_eq' k).symm.trans hk'.symm)
  have h := axes_unlinked hΔ hc hm' hm hne hN' hN ht.ne' hs.ne' hg hq hk₂ hk₁
  have hQ := axisForm_ne_zero hdet hsgn (hhyp i') y b
  obtain ⟨he, he'⟩ := endPlus_ne_zero hQ
  obtain ⟨-, -, -, -, -, -, -, hA2, -⟩ := exists_hyperbolic_decomp (hdet (γ i') y) (hhyp i' y)
  have hA1 : (g : Matrix (Fin 2) (Fin 2) ℝ) * !![2⁻¹, 0; 0, -2⁻¹] *
      (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate = axisMat (ρ (γ i') y) := by
    rw [hgA, ← axisMat_holonomy_conj hdet hsgn 1 (γ i') (γ i') (by rw [one_mul, mul_one]) y]
  have hpos := axisForm_dil_pos h he he' (by rw [hA1]; exact mulVec_endPlus (axisMat_trace _) hA2 _)
    (by rw [hA1]; exact mulVec_endMinus (axisMat_trace _) hA2 _)
  rwa [hqA] at hpos

end Teichmuller.Penner
