/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.AngleLift
import Canon.Lemmas.Skein.Wall.ExactEquiv
import Canon.Lemmas.Skein.Wall.FieldHomotopy
import Canon.Lemmas.Skein.Wall.Hybrid
import Canon.Lemmas.Skein.Wall.TangencyShift
import Canon.Lemmas.Skein.Wall.TwistClass

/-!
# Unwinding a family of framings which is stationary off an arc

A family of germs of tangles with constant cores is a homotopy of framings.  If it is
stationary off an arc of one core, if its two ends are exactly vertical at the wall, and if the
arc has a single wall parameter `s₀`, then the two ends differ, up to the moves of the wall
presentation, by full turns of the transversal about the core at `s₀`: they are equivalent to
two germs which are affine along a window about `s₀`, over a wall chart, with fields `α` and
`α` turned by an angle which vanishes near the ends of the window and is a multiple of the full
turn at `s₀`.

## Main results

* `Skein.KRel.exists_contDiff_periodic_bump_window`: a bump of period `1` about the translates
  of a parameter by the integers, with small support.
* `Skein.KRel.IsWallChart.eq_smul_single_of_isExactAtWall`: the transversal derivative of a
  germ which is exactly vertical at the wall is vertical and upward at a wall parameter.
* `Skein.KRel.IsTangleGermFamily.exists_hybrid_component`: the hybrids of a family with
  constant cores whose time depends on the parameter of one core.
* `Skein.KRel.exists_twist_of_local_family`: the unwinding.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Linear algebra, bumps and parameters -/

/-- A vector with vanishing first coordinate which is `J` modulo a vector `v` with nonzero
first coordinate is `J - (J 0 / v 0) • v`. -/
theorem eq_sub_smul_of_apply_zero {b v J : EuclideanSpace ℝ (Fin 3)} (hb : b 0 = 0)
    (hv : v 0 ≠ 0) {r : ℝ} (h : b = J + r • v) : b = J - (J 0 / v 0) • v := by
  have h0 : J 0 + r * v 0 = 0 := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
    simp only [hb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have hr : r = -(J 0 / v 0) := by
    field_simp
    linarith
  rw [h, hr, neg_smul, sub_eq_add_neg]

/-- A smooth bump of period `1` about the translates of `s₀` by the integers, equal to `1` at
`s₀`, which vanishes at the parameters at distance at least `δ` from these translates. -/
theorem exists_contDiff_periodic_bump_window (s₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ s, β (s + 1) = β s) ∧ β s₀ = 1 ∧
      (∀ s, δ ≤ |s - s₀| → |s - s₀| ≤ 1 / 2 → β s = 0) ∧
      ∀ s, β s ≠ 0 → ∃ z : ℤ, |s - z - s₀| < δ := by
  have hpi := Real.pi_pos
  have hη : 0 < 1 - Real.cos (2 * Real.pi * δ) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * δ) le_rfl
      (by nlinarith) (by positivity)
    rw [Real.cos_zero] at this
    linarith
  obtain ⟨β, hβ, hper, -, h1, h0⟩ := exists_contDiff_periodic_bump s₀ hη
  have hzero : ∀ s, δ ≤ |s - s₀| → |s - s₀| ≤ 1 / 2 → β s = 0 := by
    intro s hs1 hs2
    refine h0 s ?_
    rw [sub_sub_cancel, ← Real.cos_abs (2 * Real.pi * (s - s₀)), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      (by nlinarith)
  refine ⟨β, hβ, hper, h1 s₀ (by rw [sub_self, mul_zero, Real.cos_zero]; linarith), hzero,
    fun s hs => ?_⟩
  by_contra hcon
  push Not at hcon
  have hperz : β (s - round (s - s₀)) = β s := by
    simpa using (show Function.Periodic β 1 from hper).sub_int_mul_eq (x := s)
      (round (s - s₀))
  refine hs ?_
  rw [← hperz]
  refine hzero _ (hcon _) ?_
  have := abs_sub_round (s - s₀)
  rwa [show s - round (s - s₀) - s₀ = s - s₀ - round (s - s₀) by ring]

/-- A parameter of a component and its translate by an integer into an arc of interior
parameters are the same point of the tangle. -/
theorem sameParam_sub_int {n m : ℕ} {k : Fin n ⊕ Fin m} {p q : ℝ}
    (hpq : Icc p q ⊆ interior (coreDom (n := n) (m := m) k)) {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) {z : ℤ} (hz : s - z ∈ Icc p q) :
    SameParam k k s (s - z) := by
  rcases k with i | j
  · exact ⟨rfl, Or.inr ⟨rfl, -z, by push_cast; ring⟩⟩
  · have h1 := hpq hz
    rw [coreDom_inr, interior_Icc] at h1
    rw [coreDom_inr] at hs
    have hz0 : z = 0 := by
      have h2 : (-1 : ℝ) < z := by linarith [h1.2, hs.1]
      have h3 : (z : ℝ) < 1 := by linarith [h1.1, hs.2]
      have h2' : (-1 : ℤ) < z := by exact_mod_cast h2
      have h3' : z < 1 := by exact_mod_cast h3
      omega
    subst hz0
    exact ⟨rfl, Or.inl (by simp)⟩

/-- Two germs with the same band maps are equal. -/
theorem eq_of_elim_eq {M : Type*} {n m : ℕ} {c c' : Fin n → ℝ × ℝ → M}
    {a a' : Fin m → ℝ × ℝ → M} (h : ∀ k x, Sum.elim c a k x = Sum.elim c' a' k x) :
    c = c' ∧ a = a' :=
  ⟨funext fun i => funext fun x => h (Sum.inl i) x,
    funext fun j => funext fun x => h (Sum.inr j) x⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-! ### The transversal derivative at a wall parameter -/

/-- The transversal derivative, read in a wall chart, of a germ which is exactly vertical at
the wall is vertical and upward at a wall parameter, if it does not vanish. -/
theorem IsWallChart.eq_smul_single_of_isExactAtWall (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hex : IsExactAtWall W c a τ) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hW : (core c a k s).1 ∈ W)
    (hsrc : (core c a k s).1 ∈ e.source) {J : EuclideanSpace ℝ (Fin 3)}
    (hJ : HasDerivAt (fun t => Fibred.fibreInv ψ (Sum.elim c a k (s, t))) J 0) (hJ0 : J ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ J = κ • EuclideanSpace.single 2 1 := by
  obtain ⟨h1, h2⟩ := hex k s hs hW
  have hnhds : Icc (-τ) τ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hτ
  have hsrc' : ∀ t ∈ Icc (-τ) τ, (Sum.elim c a k (s, t)).1 ∈ e.source := fun t ht => by
    rw [h1 t (abs_le.2 ht)]
    exact hsrc
  have hcoord : ∀ i : Fin 3,
      HasDerivAt (fun t => Fibred.fibreInv ψ (Sum.elim c a k (s, t)) i) (J i) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hJ
  have hJ0' : J 0 = 0 := by
    refine (hcoord 0).unique
      ((hasDerivAt_const (0 : ℝ) (e (core c a k s).1 0)).congr_of_eventuallyEq ?_)
    filter_upwards [hnhds] with t ht
    rw [hψ.fibreInv_apply_zero (hsrc' t ht), h1 t (abs_le.2 ht)]
  have hJ1' : J 1 = 0 := by
    refine (hcoord 1).unique
      ((hasDerivAt_const (0 : ℝ) (e (core c a k s).1 1)).congr_of_eventuallyEq ?_)
    filter_upwards [hnhds] with t ht
    rw [hψ.fibreInv_apply_one (hsrc' t ht), h1 t (abs_le.2 ht)]
  have hJ2 : 0 ≤ J 2 := by
    have hd : HasDerivAt (fun t => (Sum.elim c a k (s, t)).2) (J 2) 0 := by
      refine (hcoord 2).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with t ht
      rw [hψ.fibreInv_apply_two (hsrc' t ht)]
    have h3 : derivWithin (fun t => (Sum.elim c a k (s, t)).2) (Icc (-τ) τ) 0 = J 2 :=
      hd.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by linarith : -τ < τ) 0 ⟨by linarith, hτ.le⟩)
    rw [← h3]
    exact h2.monotoneOn.derivWithin_nonneg
  have hJeq : J = J 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [hJ0', hJ1']
  refine ⟨J 2, lt_of_le_of_ne hJ2 fun h => hJ0 ?_, hJeq⟩
  rw [hJeq, ← h, zero_smul]

/-! ### Hybrids on one component -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Hybrids of a family with constant cores, on one component.**  The time of the family is
made to depend on the parameter of the core of the component `k₀`, through the smooth step of a
profile `p v`, of period `1`, which depends smoothly on a time `v`; on the other components
the time is the smooth step of `r v`.  These hybrids form a family of germs of tangles with
the same cores. -/
theorem IsTangleGermFamily.exists_hybrid_component {G : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {B : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hG : IsTangleGermFamily I X G B)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, SameCores (G u) (G 0) (B u) (B 0)) (k₀ : Fin n ⊕ Fin m)
    {p : ℝ → ℝ → ℝ} (hp : ContDiff ℝ ∞ fun q : ℝ × ℝ => p q.1 q.2)
    (hper : ∀ v s, p v (s + 1) = p v s) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    ∃ (K : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X K A ∧ (∀ v, SameCores (K v) (G 0) (A v) (B 0)) ∧
      (∀ v s t, Sum.elim (K v) (A v) k₀ (s, t) =
        Sum.elim (G (Fibred.step (p v s))) (B (Fibred.step (p v s))) k₀ (s, t)) ∧
      ∀ v k, k ≠ k₀ → ∀ x, Sum.elim (K v) (A v) k x =
        Sum.elim (G (Fibred.step (r v))) (B (Fibred.step (r v))) k x := by
  obtain ⟨hfam, hsame⟩ := hG.isTangleGermFamily_hybrid_step hcore
    (Lc := fun v i s => if Sum.inl i = k₀ then p v s else r v)
    (La := fun v j s => if Sum.inr j = k₀ then p v s else r v)
    (fun i => by
      by_cases h : Sum.inl i = k₀
      · simpa only [h, if_true] using hp
      · simp only [h, if_false]
        exact hr.comp contDiff_fst)
    (fun v i s => by
      by_cases h : Sum.inl i = k₀
      · simpa only [h, if_true] using hper v s
      · simp only [h, if_false])
    (fun j => by
      by_cases h : Sum.inr j = k₀
      · simpa only [h, if_true] using hp
      · simp only [h, if_false]
        exact hr.comp contDiff_fst)
  refine ⟨_, _, hfam, hsame, fun v s t => ?_, fun v k hk x => ?_⟩
  · rcases k₀ with i | j
    · simp
    · simp
  · rcases k with i | j
    · simp [hk]
    · simp [hk]

/-! ### The unwinding -/

/-- **The unwinding of a local family.**  Let `G u`, `B u` be a family of germs of tangles with
constant cores, in good position with respect to the wall, which is stationary off an arc
`[s₁, s₂]` of the core `k₀` and whose two ends are exactly vertical at the wall.  Let `s₀` be
the only wall parameter of the arc, in a window `|s - s₀| ≤ δ` of the core which lies over a
wall chart `ψ` and along which the shadow of the core is transverse to the lines parallel to
the wall.  Then there are two germs `(c₁, a₁)`, `(c₂, a₂)` with the cores of the family, equal
off a smaller window `|s - s₀| ≤ δ'` and affine along it, `ψ (γ s + t • α s)` and
`ψ (γ s + t • axisRot (Θ s) (α s))` with `γ` the core read in the chart, such that: the first
germ is exactly vertical at the wall; the field `α` has vanishing first coordinate, does not
vanish on the window and is vertical and upward at `s₀`; the angle `Θ` vanishes at the distance
`δ₁ < δ'` from `s₀` and beyond, and `Θ s₀` is a multiple of the full turn; and the thin bands
of `(G 0, B 0)` and `(c₂, a₂)`, and those of `(c₁, a₁)` and `(G 1, B 1)`, are equivalent under
the moves of the wall presentation.

So the two ends of the family differ, up to these moves, by full turns of the transversal
about the core at the wall parameter.

The hybrids of the family with the profiles `v (1 - β s)`, for a bump `β` of period `1` about
`s₀`, are frozen at the time `0` near `s₀` and stationary at the other wall parameters, hence
exactly vertical at the wall at all times (`IsTangleGermFamily.thinWallEquiv`); they end at the
hybrid `K 0` of the family `K v` with the profiles `1 - (1 - v) β s`, which ends at `G 1`.  The
transversal derivative of `K v`, read in the chart modulo the velocity of the core, is a field
which at `s₀` is the transversal of the time `v`; turning it back by a continuous choice `φ` of
the angle of this transversal (`exists_continuousOn_angle`), cut off by a bump about `s₀`,
gives a homotopy of fields which are vertical and upward at `s₀`, from the field of `K 0` to
the field of `G 1` turned by `-φ 1`, a multiple of the full turn.  The germs `c₁`, affine with
the field of `G 1` (`exists_affine_germ`), and `c₂`, with the turned field
(`exists_affine_germ_of_field`), are then related to the two ends by
`thinWallEquiv_of_convex` and `thinWallEquiv_of_field_homotopy`. -/
theorem exists_twist_of_local_family [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {G : ℝ → Fin n → ℝ × ℝ → S × ℝ} {B : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) G B)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, SameCores (G u) (G 0) (B u) (B 0))
    (hgood : IsCoreGood o W (G 0) (B 0))
    {k₀ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ}
    (hstat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s') →
      ∀ t, Sum.elim (G u) (B u) k (s, t) = Sum.elim (G 0) (B 0) k (s, t))
    {s₀ δ τ : ℝ} (h0 : (core (G 0) (B 0) k₀ s₀).1 ∈ W)
    (hone : ∀ s ∈ Icc s₁ s₂, (core (G 0) (B 0) k₀ s).1 ∈ W → s = s₀)
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core (G 0) (B 0) k₀ s).1 ∈ e.source)
    (htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
      deriv (fun s' => e (core (G 0) (B 0) k₀ s').1 0) s ≠ 0)
    (hτ : 0 < τ) (hex0 : IsExactAtWall W (G 0) (B 0) τ)
    (hex1 : IsExactAtWall W (G 1) (B 1) τ) :
    ∃ (δ' δ₁ τ' κ : ℝ) (c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ) (a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ)
      (α : ℝ → EuclideanSpace ℝ (Fin 3)) (Θ : ℝ → ℝ) (M : ℤ),
      0 < δ₁ ∧ δ₁ < δ' ∧ δ' ≤ δ ∧ 0 < τ' ∧ 0 < κ ∧
      IsTangleGerm I (I.boundary S) c₁ a₁ ∧ IsTangleGerm I (I.boundary S) c₂ a₂ ∧
      SameCores c₁ (G 0) a₁ (B 0) ∧ SameCores c₂ (G 0) a₂ (B 0) ∧
      EqOffArc c₂ c₁ a₂ a₁ k₀ (s₀ - δ') (s₀ + δ') ∧ IsExactAtWall W c₁ a₁ τ' ∧
      ContDiff ℝ ∞ α ∧ (∀ s, α s 0 = 0) ∧ (∀ s ∈ Icc (s₀ - δ') (s₀ + δ'), α s ≠ 0) ∧
      α s₀ = κ • EuclideanSpace.single 2 1 ∧
      ContDiff ℝ ∞ Θ ∧ (∀ s, δ₁ ≤ |s - s₀| → Θ s = 0) ∧ Θ s₀ = M * (2 * Real.pi) ∧
      (∀ s t, |s - s₀| ≤ δ' → |t| ≤ τ' → Sum.elim c₁ a₁ k₀ (s, t) =
        ψ (Fibred.fibreInv ψ (core (G 0) (B 0) k₀ s) + t • α s)) ∧
      (∀ s t, |s - s₀| ≤ δ' → |t| ≤ τ' → Sum.elim c₂ a₂ k₀ (s, t) =
        ψ (Fibred.fibreInv ψ (core (G 0) (B 0) k₀ s) + t • axisRot (Θ s) (α s))) ∧
      ThinWallEquiv o W (G 0) c₂ (B 0) a₂ ∧ ThinWallEquiv o W c₁ (G 1) a₁ (B 1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hg0 := hG.isTangleGerm h01
  have hg1 := hG.isTangleGerm h11
  have hst0 : Fibred.step 0 = 0 := Fibred.step_eq_zero (by norm_num)
  have hst1 : Fibred.step 1 = 1 := Fibred.step_eq_one (by norm_num)
  -- the windows
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = δ / 2 := ⟨_, rfl⟩
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = δ / 4 := ⟨_, rfl⟩
  have hδ₁pos : 0 < δ₁ := by rw [hδ₁]; positivity
  have hδ₁lt : δ₁ < δ' := by rw [hδ₁, hδ']; linarith
  have hδ'lt : δ' < δ := by rw [hδ']; linarith
  have hδ'pos : 0 < δ' := hδ₁pos.trans hδ₁lt
  have hwin' : Icc (s₀ - δ') (s₀ + δ') ⊆ Icc (s₀ - δ) (s₀ + δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hwin₁ : Icc (s₀ - δ₁) (s₀ + δ₁) ⊆ Icc (s₀ - δ) (s₀ + δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hs₀w : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hs₀' : |s₀ - s₀| ≤ δ' := by rw [sub_self, abs_zero]; exact hδ'pos.le
  have hdom : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), s ∈ coreDom (n := n) (m := m) k₀ := fun s hs =>
    interior_subset (hwin hs)
  -- transfer of the window hypotheses to germs with the same cores
  have hsrcT : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      SameCores c (G 0) a (B 0) → ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k₀ s).1 ∈ e.source :=
    fun hc s hs => by
      rw [hc k₀ s (hdom s hs)]
      exact hsrc s hs
  have htrT : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      SameCores c (G 0) a (B 0) → ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
        deriv (fun s' => e (core c a k₀ s').1 0) s ≠ 0 := fun hc s hs => by
      rw [hc.deriv_chart_core_eq (hwin hs)]
      exact htr s hs
  -- the jets of the family along the window
  obtain ⟨J, vel, hJc, hvc, hjet⟩ := hG.exists_chart_jets hψ (k₀ := k₀) hwin
    (fun u hu s hs => hsrcT (hcore u hu) s hs)
  have hV : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
      HasDerivAt (fun s' => Fibred.fibreInv ψ (core (G 0) (B 0) k₀ s')) (vel 0 s) s :=
    fun s hs => (hjet 0 h01 s hs).2.1
  have hVT : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      SameCores c (G 0) a (B 0) → ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
        HasDerivAt (fun s' => Fibred.fibreInv ψ (core c a k₀ s')) (vel 0 s) s :=
    fun hc s hs => (hV s hs).congr_of_eventuallyEq (by
      filter_upwards [hc.eventuallyEq (hwin hs)] with s' hs'
      rw [hs'])
  have hV0 : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), vel 0 s 0 ≠ 0 := fun s hs => by
    rw [← hψ.deriv_chart_core_zero hg0 (hdom s hs) (hsrc s hs) (hV s hs)]
    exact htr s hs
  have hvel : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), vel u s = vel 0 s :=
    fun u hu s hs => (hjet u hu s hs).2.1.unique (hVT (hcore u hu) s hs)
  -- the transversal derivative modulo the velocity
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ∀ u s, N u s = J u s - (J u s 0 / vel 0 s 0) • vel 0 s := ⟨_, fun _ _ => rfl⟩
  have hN0 : ∀ u, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), N u s 0 = 0 := fun u s hs => by
    have := hV0 s hs
    rw [hN]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hNne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), N u s ≠ 0 := by
    intro u hu s hs hzero
    have hind := (hjet u hu s hs).2.2
    rw [hvel u hu s hs] at hind
    have := (LinearIndependent.pair_iff.1 hind) (-(J u s 0 / vel 0 s 0)) 1 (by
      rw [hN] at hzero
      rw [one_smul, neg_smul, neg_add_eq_sub]
      exact hzero)
    exact one_ne_zero this.2
  have hNc : ContinuousOn (fun q : ℝ × ℝ => N q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)) := by
    have hVc : ContinuousOn (fun q : ℝ × ℝ => vel 0 q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)) :=
      hvc.comp (continuous_const.prodMk continuous_snd).continuousOn
        fun q hq => ⟨h01, hq.2⟩
    have hp0 := (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    have hJ0c : ContinuousOn (fun q : ℝ × ℝ => J q.1 q.2 0)
        (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)) := hp0.comp_continuousOn hJc
    have hV0c : ContinuousOn (fun q : ℝ × ℝ => vel 0 q.2 0)
        (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ) (s₀ + δ)) := hp0.comp_continuousOn hVc
    have := hJc.sub ((hJ0c.div hV0c fun q hq => hV0 q.2 hq.2).smul hVc)
    refine this.congr fun q _ => ?_
    rw [hN]
    rfl
  -- the two ends are vertical and upward at the wall parameter
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, IsExactAtWall W (G u) (B u) τ →
      ∃ κ : ℝ, 0 < κ ∧ N u s₀ = κ • EuclideanSpace.single 2 1 := by
    intro u hu hex
    have hind := (hjet u hu s₀ hs₀w).2.2
    obtain ⟨κ, hκ, hJκ⟩ := hψ.eq_smul_single_of_isExactAtWall hτ hex (hdom s₀ hs₀w)
      (by rw [hcore u hu k₀ s₀ (hdom s₀ hs₀w)]; exact h0) (hsrcT (hcore u hu) s₀ hs₀w)
      (hjet u hu s₀ hs₀w).1 (by simpa using hind.ne_zero 1)
    refine ⟨κ, hκ, ?_⟩
    rw [hN, hJκ]
    simp
  obtain ⟨κ₀, hκ₀, hN0s⟩ := hend 0 h01 hex0
  obtain ⟨κ₁, hκ₁, hN1s⟩ := hend 1 h11 hex1
  -- the angle of the transversal at the wall parameter
  have hNs₀c : ContinuousOn (fun u : ℝ => N u s₀) (Icc (0 : ℝ) 1) :=
    hNc.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hu, hs₀w⟩
  obtain ⟨φ, hφc, hφ0, hφ⟩ := exists_continuousOn_angle (y := fun u => N u s₀ 1)
    (z := fun u => N u s₀ 2)
    ((EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn hNs₀c)
    ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn hNs₀c)
    (fun u hu => by
      by_contra hcon
      push Not at hcon
      refine hNne u hu s₀ hs₀w ?_
      ext i
      fin_cases i
      · exact hN0 u s₀ hs₀w
      · exact hcon.1
      · exact hcon.2)
    (by simp [hN0s]) (by simpa [hN0s] using hκ₀)
  have hrot : ∀ u ∈ Icc (0 : ℝ) 1, ∃ κ : ℝ, 0 < κ ∧
      axisRot (-φ u) (N u s₀) = κ • EuclideanSpace.single 2 1 := by
    intro u hu
    have hR : 0 < Real.sqrt (N u s₀ 1 ^ 2 + N u s₀ 2 ^ 2) := by
      refine Real.sqrt_pos.2 ?_
      by_contra hcon
      have h1 : N u s₀ 1 = 0 := by nlinarith [sq_nonneg (N u s₀ 1), sq_nonneg (N u s₀ 2)]
      have h2 : N u s₀ 2 = 0 := by nlinarith [sq_nonneg (N u s₀ 1), sq_nonneg (N u s₀ 2)]
      refine hNne u hu s₀ hs₀w ?_
      ext i
      fin_cases i
      · exact hN0 u s₀ hs₀w
      · exact h1
      · exact h2
    refine ⟨_, hR, ?_⟩
    rw [← axisRot_neg_sin_cos]
    congr 1
    ext i
    fin_cases i
    · exact hN0 u s₀ hs₀w
    · exact (hφ u hu).1
    · exact (hφ u hu).2
  obtain ⟨M, hM⟩ : ∃ M : ℤ, (M : ℝ) * (2 * Real.pi) = φ 1 := by
    rw [← Real.cos_eq_one_iff]
    have hy1 : N 1 s₀ 1 = 0 := by rw [hN1s]; simp
    have hz1 : N 1 s₀ 2 = κ₁ := by rw [hN1s]; simp
    have h2 := (hφ 1 h11).2
    simp only [hy1, hz1] at h2
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hκ₁.le] at h2
    have h3 : κ₁ * (Real.cos (φ 1) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hκ₁.ne'
    · linarith
  -- the bumps
  obtain ⟨β, hβ, hβper, hβ1, hβ0, hβz⟩ :=
    exists_contDiff_periodic_bump_window s₀ hδ₁pos (by linarith : δ₁ < 1 / 2)
  obtain ⟨ρ, hρ, -, hρ1, hρ0⟩ := exists_contDiff_bump_abs_sub s₀ (half_pos hδ₁pos)
  have hρs₀ : ρ s₀ = 1 := hρ1 s₀ (by rw [sub_self, abs_zero]; linarith)
  have hρend : ∀ s, δ₁ ≤ |s - s₀| → ρ s = 0 := fun s hs => hρ0 s (by linarith)
  have hβend : ∀ s, δ₁ ≤ |s - s₀| → |s - s₀| ≤ δ → β s = 0 := fun s h1 h2 =>
    hβ0 s h1 (by linarith)
  -- the hybrids frozen at the time `0` near the wall parameter
  obtain ⟨Hc, Ha, hHfam, hHcore, hHk₀, hHk⟩ := hG.exists_hybrid_component hcore k₀
    (p := fun v s => v * (1 - β s))
    (contDiff_fst.mul (contDiff_const.sub (hβ.comp contDiff_snd)))
    (fun v s => by simp only [hβper]) (r := fun v => v) contDiff_id
  -- the hybrids which are the time `1` off the support of the bump
  obtain ⟨K, A, hKfam, hKcore, hKk₀, hKk⟩ := hG.exists_hybrid_component hcore k₀
    (p := fun v s => 1 - (1 - v) * β s)
    (contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul (hβ.comp contDiff_snd)))
    (fun v s => by simp only [hβper]) (r := fun _ => 1) contDiff_const
  have hH0 : Hc 0 = G 0 ∧ Ha 0 = B 0 := eq_of_elim_eq fun k x => by
    obtain ⟨s, t⟩ := x
    by_cases hk : k = k₀
    · rw [hk, hHk₀ 0 s t, zero_mul, hst0]
    · rw [hHk 0 k hk (s, t), hst0]
  have hH1 : Hc 1 = K 0 ∧ Ha 1 = A 0 := eq_of_elim_eq fun k x => by
    obtain ⟨s, t⟩ := x
    by_cases hk : k = k₀
    · rw [hk, hHk₀ 1 s t, hKk₀ 0 s t, one_mul, sub_zero, one_mul]
    · rw [hHk 1 k hk (s, t), hKk 0 k hk (s, t)]
  have hK1 : K 1 = G 1 ∧ A 1 = B 1 := eq_of_elim_eq fun k x => by
    obtain ⟨s, t⟩ := x
    by_cases hk : k = k₀
    · rw [hk, hKk₀ 1 s t, sub_self, zero_mul, sub_zero, hst1]
    · rw [hKk 1 k hk (s, t), hst1]
  have hHeq : ∀ v, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core (G 0) (B 0) k s).1 ∈ W →
      ∀ t, Sum.elim (Hc v) (Ha v) k (s, t) = Sum.elim (G 0) (B 0) k (s, t) := by
    intro v k s hs hWk t
    by_cases hk : k = k₀
    · have hk' : k₀ = k := hk.symm
      subst hk'
      rw [hHk₀ v s t]
      by_cases hin : ∃ s' ∈ Icc s₁ s₂, SameParam k₀ k₀ s s'
      · obtain ⟨s', hs', hp⟩ := hin
        have hcs : core (G 0) (B 0) k₀ s = core (G 0) (B 0) k₀ s' := hp.core_eq hg0
        have hs'0 : s' = s₀ := hone s' hs' (by rw [← hcs]; exact hWk)
        have hβs : β s = 1 := by
          obtain ⟨-, h | ⟨-, z, hz⟩⟩ := hp
          · rw [h, hs'0, hβ1]
          · rw [← hβ1, ← hs'0, hz]
            simpa using ((show Function.Periodic β 1 from hβper).int_mul z s).symm
        rw [hβs, sub_self, mul_zero, hst0]
      · exact hstat _ (Fibred.step_mem_Icc _) k₀ s hs hin t
    · rw [hHk v k hk (s, t)]
      exact hstat _ (Fibred.step_mem_Icc _) k s hs (fun ⟨s', _, hp⟩ => hk hp.1) t
  have hexH : ∀ v ∈ Icc (0 : ℝ) 1, IsExactAtWall W (Hc v) (Ha v) τ := by
    intro v _ k s hs hWk
    have hcs : core (Hc v) (Ha v) k s = core (G 0) (B 0) k s := hHcore v k s hs
    rw [hcs] at hWk ⊢
    have heq := hHeq v k s hs hWk
    obtain ⟨h1, h2⟩ := hex0 k s hs hWk
    refine ⟨fun t ht => by rw [heq]; exact h1 t ht, ?_⟩
    have : (fun t => (Sum.elim (Hc v) (Ha v) k (s, t)).2) =
        fun t => (Sum.elim (G 0) (B 0) k (s, t)).2 := funext fun t => by rw [heq]
    rw [this]
    exact h2
  have hGK0 : ThinWallEquiv o W (G 0) (K 0) (B 0) (A 0) := by
    have := hHfam.thinWallEquiv hE o hW
      (fun v _ => IsCoreGood.of_sameCores_on hg0 hgood (hHcore v)) hτ hexH
    rwa [hH0.1, hH0.2, hH1.1, hH1.2] at this
  have hexK0 : IsExactAtWall W (K 0) (A 0) τ := by
    have := hexH 1 h11
    rwa [hH1.1, hH1.2] at this
  have hKg : ∀ r ∈ Icc (0 : ℝ) 1, IsTangleGerm I (I.boundary S) (K r) (A r) := fun r hr =>
    hKfam.isTangleGerm hr
  have hKoff : ∀ r, EqOffArc (K r) (G 1) (A r) (B 1) k₀ (s₀ - δ₁) (s₀ + δ₁) := by
    intro r k s hs hn t
    by_cases hk : k = k₀
    · have hk' : k₀ = k := hk.symm
      subst hk'
      have hβs : β s = 0 := by
        by_contra hne
        obtain ⟨z, hz⟩ := hβz s hne
        have hmem : s - z ∈ Icc (s₀ - δ₁) (s₀ + δ₁) := abs_sub_le_iff_mem_Icc.1 hz.le
        exact hn ⟨s - z, hmem, sameParam_sub_int (hwin₁.trans hwin) hs hmem⟩
      rw [hKk₀ r s t, hβs, mul_zero, sub_zero, hst1]
    · rw [hKk r k hk (s, t), hst1]
  have hKJ : ∀ r, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ),
      HasDerivAt (fun t => Fibred.fibreInv ψ (Sum.elim (K r) (A r) k₀ (s, t)))
        (J (Fibred.step (1 - (1 - r) * β s)) s) 0 := by
    intro r s hs
    refine (hjet _ (Fibred.step_mem_Icc _) s hs).1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    show Fibred.fibreInv ψ (Sum.elim (K r) (A r) k₀ (s, t)) = _
    rw [hKk₀ r s t]
  -- the hybrids made affine along the inner window
  have haff1 := fun r (hr : r ∈ Icc (0 : ℝ) 1) =>
    exists_affine_germ hψ (hKg r hr) hδ'pos hδ'lt hδ2 hwin (hsrcT (hKcore r)) (htrT (hKcore r))
  have : Nonempty S := ⟨(core (G 0) (B 0) k₀ s₀).1⟩
  choose! cf af αf τf hτf hgf hcoref hofff hαf hαf0 hafff hjetf using haff1
  have hαN : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, |s - s₀| ≤ δ' →
      αf r s = N (Fibred.step (1 - (1 - r) * β s)) s := by
    intro r hr s hs
    have hsw : s ∈ Icc (s₀ - δ) (s₀ + δ) := hwin' (abs_sub_le_iff_mem_Icc.1 hs)
    obtain ⟨x, hx⟩ := hjetf r hr s hsw _ _ (hVT (hKcore r) s hsw) (hKJ r s hsw)
    have h2 : HasDerivAt (fun t => Fibred.fibreInv ψ (Sum.elim (cf r) (af r) k₀ (s, t)))
        (αf r s) 0 :=
      hψ.hasDerivAt_fibreInv_of_affine (hτf r hr) fun t ht => hafff r hr s t hs ht
    rw [hN]
    exact eq_sub_smul_of_apply_zero (hαf0 r hr s) (hV0 s hsw) (h2.unique hx)
  -- the base germ: the time `1` made affine
  have hg₁ := hgf 1 h11
  have hcore₁ : SameCores (cf 1) (G 0) (af 1) (B 0) := (hcoref 1 h11).trans (hKcore 1)
  have hoff₁ : EqOffArc (cf 1) (G 1) (af 1) (B 1) k₀ (s₀ - δ) (s₀ + δ) := by
    have := hofff 1 h11
    rwa [hK1.1, hK1.2] at this
  have hα1 : ∀ s, |s - s₀| ≤ δ' → αf 1 s = N 1 s := fun s hs => by
    rw [hαN 1 h11 s hs, sub_self, zero_mul, sub_zero, hst1]
  have hαs₀ : αf 1 s₀ = κ₁ • EuclideanSpace.single 2 1 := by rw [hα1 s₀ hs₀', hN1s]
  have hcore₁' : ∀ s, |s - s₀| ≤ δ' → core (cf 1) (af 1) k₀ s = core (G 0) (B 0) k₀ s :=
    fun s hs => hcore₁ k₀ s (hdom s (hwin' (abs_sub_le_iff_mem_Icc.1 hs)))
  have haff₁c : ∀ s t, |s - s₀| ≤ δ' → |t| ≤ τf 1 → Sum.elim (cf 1) (af 1) k₀ (s, t) =
      ψ (Fibred.fibreInv ψ (core (cf 1) (af 1) k₀ s) + t • αf 1 s) := fun s t hs ht => by
    rw [hafff 1 h11 s t hs ht, hcoref 1 h11 k₀ s (hdom s (hwin' (abs_sub_le_iff_mem_Icc.1 hs)))]
  have haff₁ : ∀ s t, |s - s₀| ≤ δ' → |t| ≤ τf 1 → Sum.elim (cf 1) (af 1) k₀ (s, t) =
      ψ (Fibred.fibreInv ψ (core (G 0) (B 0) k₀ s) + t • αf 1 s) := fun s t hs ht => by
    rw [haff₁c s t hs ht, hcore₁' s hs]
  have hcoreG1 : SameCores (G 1) (G 0) (B 1) (B 0) := hcore 1 h11
  have he0 : e (core (G 0) (B 0) k₀ s₀).1 0 = 0 := (hψ.mem_wall_iff _ (hsrc s₀ hs₀w)).1 h0
  have hex₁ : IsExactAtWall W (cf 1) (af 1) (min τ (τf 1)) := by
    refine isExactAtWall_of_affine hψ hg₁ hex1 (hcore₁.trans hcoreG1.symm) hδ.le hoff₁
      (hwin.trans interior_subset) (hsrcT hcoreG1) (htrT hcoreG1) ?_ hκ₁ fun t ht => ?_
    · rw [hcoreG1 k₀ s₀ (hdom s₀ hs₀w)]
      exact he0
    · rw [haff₁ s₀ t hs₀' ht, hαs₀, hcoreG1 k₀ s₀ (hdom s₀ hs₀w)]
  -- the fields
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ∀ r s, F r s = axisRot (-φ (Fibred.step r) * ρ s) (αf r s) := ⟨_, fun _ _ => rfl⟩
  have hFsm : ∀ r ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ (F r) := fun r hr => by
    have : F r = fun s => axisRot (-φ (Fibred.step r) * ρ s) (αf r s) := funext (hFdef r)
    rw [this]
    exact ContDiff.axisRot (contDiff_const.mul hρ) (hαf r hr)
  have hFN : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, |s - s₀| ≤ δ' → F r s =
      axisRot (-φ (Fibred.step r) * ρ s) (N (Fibred.step (1 - (1 - r) * β s)) s) :=
    fun r hr s hs => by rw [hFdef, hαN r hr s hs]
  have hFc : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ') (s₀ + δ')) := by
    have hang : ContinuousOn (fun q : ℝ × ℝ => -φ (Fibred.step q.1) * ρ q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ') (s₀ + δ')) :=
      ((hφc.comp (Fibred.contDiff_step.continuous.comp continuous_fst).continuousOn
        fun q _ => Fibred.step_mem_Icc _).neg).mul
          (hρ.continuous.comp continuous_snd).continuousOn
    have hvec : ContinuousOn (fun q : ℝ × ℝ => N (Fibred.step (1 - (1 - q.1) * β q.2)) q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ') (s₀ + δ')) :=
      hNc.comp (f := fun q : ℝ × ℝ => (Fibred.step (1 - (1 - q.1) * β q.2), q.2))
        ((Fibred.contDiff_step.continuous.comp (continuous_const.sub
          ((continuous_const.sub continuous_fst).mul
            (hβ.continuous.comp continuous_snd)))).prodMk continuous_snd).continuousOn
        fun q hq => ⟨Fibred.step_mem_Icc _, hwin' hq.2⟩
    exact (hang.axisRot hvec).congr fun q hq =>
      hFN q.1 hq.1 q.2 (abs_sub_le_iff_mem_Icc.2 hq.2)
  have hF0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, F r s 0 = 0 := fun r hr s => by
    rw [hFdef, axisRot_apply_zero, hαf0 r hr s]
  have hFne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (s₀ - δ') (s₀ + δ'), F r s ≠ 0 :=
    fun r hr s hs h => by
      rw [hFN r hr s (abs_sub_le_iff_mem_Icc.2 hs)] at h
      exact hNne _ (Fibred.step_mem_Icc _) s (hwin' hs) (axisRot_eq_zero_iff.1 h)
  have hFend : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, δ₁ ≤ |s - s₀| → |s - s₀| ≤ δ' → F r s = αf 1 s :=
    fun r hr s h1 h2 => by
      rw [hFN r hr s h2, hρend s h1, hβend s h1 (h2.trans hδ'lt.le), hα1 s h2, mul_zero,
        mul_zero, sub_zero, hst1, axisRot_zero]
  have hFs₀ : ∀ r ∈ Icc (0 : ℝ) 1, ∃ κ : ℝ, 0 < κ ∧ F r s₀ = κ • EuclideanSpace.single 2 1 :=
    fun r hr => by
      rw [hFN r hr s₀ hs₀', hρs₀, hβ1, mul_one, mul_one, sub_sub_cancel]
      exact hrot _ (Fibred.step_mem_Icc r)
  have hF1 : ∀ s, F 1 s = axisRot (-φ 1 * ρ s) (αf 1 s) := fun s => by rw [hFdef, hst1]
  have hF0' : ∀ s, F 0 s = αf 0 s := fun s => by
    rw [hFdef, hst0, hφ0, neg_zero, zero_mul, axisRot_zero]
  -- the two germs over the base germ
  have hwinI : Icc (s₀ - δ') (s₀ + δ') ⊆ interior (coreDom (n := n) (m := m) k₀) :=
    hwin'.trans hwin
  have hsrc₁ : ∀ s ∈ Icc (s₀ - δ') (s₀ + δ'), (core (cf 1) (af 1) k₀ s).1 ∈ e.source :=
    fun s hs => hsrcT hcore₁ s (hwin' hs)
  have htr₁ : ∀ s ∈ Icc (s₀ - δ') (s₀ + δ'),
      deriv (fun s' => e (core (cf 1) (af 1) k₀ s').1 0) s ≠ 0 := fun s hs =>
    htrT hcore₁ s (hwin' hs)
  have hδ'2 : δ' < 1 / 2 := hδ'lt.trans hδ2
  obtain ⟨c', a', τ', hτ', hg', hcore', hoff', haff'⟩ := exists_affine_germ_of_field hψ hg₁
    hδ₁pos hδ₁lt hδ'2 (hτf 1 h11) hwinI hsrc₁ htr₁ haff₁c (hFsm 0 h01) (hF0 0 h01)
    (hFne 0 h01) (hFend 0 h01)
  obtain ⟨c₂, a₂, τ₂, hτ₂, hg₂, hcore₂, hoff₂, haff₂⟩ := exists_affine_germ_of_field hψ hg₁
    hδ₁pos hδ₁lt hδ'2 (hτf 1 h11) hwinI hsrc₁ htr₁ haff₁c (hFsm 1 h11) (hF0 1 h11)
    (hFne 1 h11) (hFend 1 h11)
  obtain ⟨κ', hκ', hF0s₀⟩ := hFs₀ 0 h01
  have he0₁ : e (core (cf 1) (af 1) k₀ s₀).1 0 = 0 := by rw [hcore₁' s₀ hs₀']; exact he0
  have hexc' : IsExactAtWall W c' a' (min (min τ (τf 1)) τ') :=
    isExactAtWall_of_affine hψ hg' hex₁ hcore' hδ'pos.le hoff' (hwinI.trans interior_subset)
      hsrc₁ htr₁ he0₁ hκ' fun t ht => by rw [haff' s₀ t hs₀' ht, hF0s₀]
  -- the frozen hybrid and the first germ
  have hmix1 : ThinWallEquiv o W (K 0) c' (A 0) a' := by
    refine thinWallEquiv_of_convex hE o hW hψ (hKg 0 h01) hg'
      ((hKcore 0).trans (hcore'.trans hcore₁).symm)
      (IsCoreGood.of_sameCores_on hg0 hgood (hKcore 0)) (by linarith : s₀ - δ ≤ s₀ + δ)
      (by linarith) hwin (hsrcT (hKcore 0)) ?_ (lt_min (lt_min hτ (hτf 1 h11)) hτ')
      (hexK0.mono ((min_le_left _ _).trans (min_le_left _ _))) hexc' ?_
    · exact ((hKoff 0).mono (by linarith) (by linarith)).trans
        (((hoff'.mono (by linarith) (by linarith)).trans hoff₁).symm)
    · intro s hs v J₀ J' hv hJ₀ hJ' r _
      have hind : LinearIndependent ℝ ![v, J₀] := hψ.linearIndependent_of_hasDerivAt
        (hKg 0 h01) (hwin hs) (hsrcT (hKcore 0) s hs) hv hJ₀
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, J' = J₀ + x • v := by
        by_cases hin : |s - s₀| ≤ δ'
        · have h1 : HasDerivAt (fun t => Fibred.fibreInv ψ (Sum.elim c' a' k₀ (s, t)))
              (F 0 s) 0 :=
            hψ.hasDerivAt_fibreInv_of_affine hτ' fun t ht => haff' s t hin ht
          obtain ⟨x, hx⟩ := hjetf 0 h01 s hs v J₀ hv hJ₀
          have h3 : HasDerivAt
              (fun t => Fibred.fibreInv ψ (Sum.elim (cf 0) (af 0) k₀ (s, t))) (αf 0 s) 0 :=
            hψ.hasDerivAt_fibreInv_of_affine (hτf 0 h01) fun t ht => hafff 0 h01 s t hin ht
          exact ⟨x, by rw [hJ'.unique h1, hF0', h3.unique hx]⟩
        · push Not at hin
          have hsa := abs_sub_le_iff_mem_Icc.2 hs
          have hn : ¬∃ s' ∈ Icc (s₀ - δ') (s₀ + δ'), SameParam k₀ k₀ s s' :=
            not_exists_sameParam_Icc (by linarith) hsa hin
          have hn₁ : ¬∃ s' ∈ Icc (s₀ - δ₁) (s₀ + δ₁), SameParam k₀ k₀ s s' :=
            not_exists_sameParam_Icc (by linarith) hsa (hδ₁lt.trans hin)
          have e1 : ∀ t, Sum.elim c' a' k₀ (s, t) = Sum.elim (cf 1) (af 1) k₀ (s, t) :=
            hoff' k₀ s (hdom s hs) hn
          have e2 : ∀ t, Sum.elim (K 0) (A 0) k₀ (s, t) = Sum.elim (K 1) (A 1) k₀ (s, t) :=
            fun t => (hKoff 0 k₀ s (hdom s hs) hn₁ t).trans (hKoff 1 k₀ s (hdom s hs) hn₁ t).symm
          have hv1 : HasDerivAt (fun s' => Fibred.fibreInv ψ (core (K 1) (A 1) k₀ s')) v s := by
            rw [hv.unique (hVT (hKcore 0) s hs)]
            exact hVT (hKcore 1) s hs
          simp only [e2] at hJ₀
          simp only [e1] at hJ'
          obtain ⟨x, hx⟩ := hjetf 1 h11 s hs v J₀ hv1 hJ₀
          exact ⟨x, hJ'.unique hx⟩
      have : (1 - r) • J₀ + r • (J₀ + x • v) = J₀ + (r * x) • v := by module
      rw [this]
      exact linearIndependent_pair_add_smul hind _
  -- the time `1` and the base germ
  have hmix2 : ThinWallEquiv o W (G 1) (cf 1) (B 1) (af 1) := by
    have hj1 := hjetf 1 h11
    rw [hK1.1, hK1.2] at hj1
    refine thinWallEquiv_of_convex hE o hW hψ hg1 hg₁ (hcoreG1.trans hcore₁.symm)
      (IsCoreGood.of_sameCores_on hg0 hgood hcoreG1) (by linarith : s₀ - δ ≤ s₀ + δ)
      (by linarith) hwin (hsrcT hcoreG1) hoff₁.symm (lt_min hτ (hτf 1 h11))
      (hex1.mono (min_le_left _ _)) hex₁ ?_
    intro s hs v J₀ J' hv hJ₀ hJ' r _
    have hind : LinearIndependent ℝ ![v, J₀] := hψ.linearIndependent_of_hasDerivAt hg1
      (hwin hs) (hsrcT hcoreG1 s hs) hv hJ₀
    obtain ⟨x, hx⟩ := hj1 s hs v J₀ hv hJ₀
    rw [hJ'.unique hx]
    have : (1 - r) • J₀ + r • (J₀ + x • v) = J₀ + (r * x) • v := by module
    rw [this]
    exact linearIndependent_pair_add_smul hind _
  -- the homotopy of the fields
  have hfh : ThinWallEquiv o W c' c₂ a' a₂ :=
    thinWallEquiv_of_field_homotopy hE o hW hψ hg₁
      (IsCoreGood.of_sameCores_on hg0 hgood hcore₁) hδ₁pos hδ₁lt hδ'2
      (lt_min hτ (hτf 1 h11)) hwinI hsrc₁ htr₁ (by rw [hcore₁' s₀ hs₀']; exact h0) hex₁
      (fun s t hs ht => haff₁c s t hs (ht.trans (min_le_right _ _))) hFsm hFc hF0 hFne hFend
      hFs₀ hg' hg₂ hcore' hcore₂ hoff' hoff₂ hτ' hτ₂ haff' haff₂
  refine ⟨δ', δ₁, min (min τ (τf 1)) τ₂, κ₁, cf 1, c₂, af 1, a₂, αf 1, fun s => -φ 1 * ρ s,
    -M, hδ₁pos, hδ₁lt, hδ'lt.le, lt_min (lt_min hτ (hτf 1 h11)) hτ₂, hκ₁, hg₁, hg₂, hcore₁,
    hcore₂.trans hcore₁, hoff₂, hex₁.mono (min_le_left _ _), hαf 1 h11, hαf0 1 h11,
    fun s hs => ?_, hαs₀, contDiff_const.mul hρ, fun s hs => ?_, ?_, fun s t hs ht => ?_,
    fun s t hs ht => ?_, ?_, hmix2.symm⟩
  · rw [hα1 s (abs_sub_le_iff_mem_Icc.2 hs)]
    exact hNne 1 h11 s (hwin' hs)
  · show -φ 1 * ρ s = 0
    rw [hρend s hs, mul_zero]
  · show -φ 1 * ρ s₀ = ((-M : ℤ) : ℝ) * (2 * Real.pi)
    rw [hρs₀, mul_one, ← hM]
    push_cast
    ring
  · exact haff₁ s t hs (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  · rw [haff₂ s t hs (ht.trans (min_le_right _ _)), hcore₁' s hs, hF1]
  · exact (hGK0.trans (hKg 0 h01) hmix1).trans hg' hfh

end Skein.KRel
