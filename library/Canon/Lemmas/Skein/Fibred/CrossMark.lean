/-
The marked corners of a shadow diagram at a crossing of two straight branches.
-/
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Lemmas.SurfaceDiagram.BigonModel
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# The marked corners at a crossing of two straight branches

At a crossing of the shadows of two curves of a fibred three-manifold, a shadow diagram marks the
pair of opposite corners swept counterclockwise from the upper branch to the lower one
(`Skein.Fibred.cornerSet`).  This file reads that pair in an affine chart in which the two
branches run along the lines `y = ε (x - 6)` and `y = -ε (x - 6)` through the point `(6, 0)`,
`ε = ±1`, the position of the crossing of the model kink and of the right crossing of the model
bigon (`Skein.SurfaceDiagram.bigonGap`): it is the set where `ε (y² - (x - 6)²)` is positive, the
two corners containing the vertical direction if the upper branch runs along the increasing
line and the two corners containing the horizontal direction otherwise.

## Main results

* `Skein.Fibred.exists_forall_eventually_mem_cornerSet_iff`: the corners at a crossing of two
  straight branches, as a sign condition.
* `Skein.Fibred.IsShadowDiagram.mark_eq_of_cross`: the marked corners of a shadow diagram at such
  a crossing, in the form of the hypothesis of the model kink.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

/-- A linear map of the plane with positive determinant is injective. -/
theorem injective_of_planeDet_pos {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1))) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have h0 := planeDet_map L v (EuclideanSpace.single 0 1)
  have h1 := planeDet_map L v (EuclideanSpace.single 1 1)
  rw [hv, planeDet_zero_left] at h0 h1
  have h0' : planeDet v (EuclideanSpace.single 0 1) = 0 := by
    rcases mul_eq_zero.1 h0.symm with h | h
    · exact absurd h hL.ne'
    · exact h
  have h1' : planeDet v (EuclideanSpace.single 1 1) = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact absurd h hL.ne'
    · exact h
  simp only [planeDet] at h0' h1'
  ext i
  fin_cases i
  · simpa using h1'
  · simpa using h0'

variable {F : Type*} [TopologicalSpace F]

/-- **The corners at a crossing of two straight branches.**  Let the chart `e'` of the surface be
the chart `e` followed by an affine map of the plane with positive determinant, and let two
plane curves `γ₁`, `γ₂`, read in `e`, cross at the point `y`, the first running along the line
of slope `ε` through the point `P = e' y` in the chart `e'` and the second along the line of
slope `-ε`, where `ε = ±1`.  Then near `y` the small pairs of opposite corners swept
counterclockwise from `γ₁` to `γ₂` are the set where `ε` times the difference of the squares of
the second and the first coordinate of `e'` relative to `P` is positive: for `ε = 1` the two
corners containing the vertical direction, for `ε = -1` those containing the horizontal one. -/
theorem exists_forall_eventually_mem_cornerSet_iff
    {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)))
    (he' : ∀ q ∈ e'.source, q ∈ e.source ∧ e' q = L (e q) + t)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ} {d₁ d₂ : EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : HasStrictDerivAt γ₁ d₁ s₁) (hγ₂ : HasStrictDerivAt γ₂ d₂ s₂) (hd₁ : d₁ ≠ 0)
    (hd₂ : d₂ ≠ 0) {y : F} (hy : y ∈ e'.source) {P : EuclideanSpace ℝ (Fin 2)}
    (hyP : e' y = P) (hP₁ : L (γ₁ s₁) + t = P) (hP₂ : L (γ₂ s₂) + t = P) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hl₁ : ∀ᶠ s in 𝓝 s₁, (L (γ₁ s) + t) 1 - P 1 = ε * ((L (γ₁ s) + t) 0 - P 0))
    (hl₂ : ∀ᶠ s in 𝓝 s₂, (L (γ₂ s) + t) 1 - P 1 = -(ε * ((L (γ₂ s) + t) 0 - P 0))) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, ∀ᶠ q in 𝓝 y,
      (q ∈ cornerSet e γ₁ γ₂ s₁ s₂ η ↔
        0 < ε * ((e' q 1 - P 1) ^ 2 - (e' q 0 - P 0) ^ 2)) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  set κ := planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) with hκ
  have hLinj := injective_of_planeDet_pos hL
  -- the coordinates of the two branches relative to `P`
  have hPk : ∀ k, P k = (L (γ₁ s₁)) k + t k := fun k => by rw [← hP₁]; rfl
  have hPk' : ∀ k, P k = (L (γ₂ s₂)) k + t k := fun k => by rw [← hP₂]; rfl
  have hcoord : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {d : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
      (k : Fin 2), HasStrictDerivAt γ d s →
      HasStrictDerivAt (fun s => (L (γ s) + t) k - P k) ((L d) k) s := by
    intro γ d s k h
    have h1 : HasStrictDerivAt (fun s => L (γ s)) (L d) s :=
      L.hasStrictFDerivAt.comp_hasStrictDerivAt s h
    have h2 : HasStrictDerivAt (fun s => (L (γ s)) k) ((L d) k) s :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasStrictFDerivAt
        |>.comp_hasStrictDerivAt s h1
    have h3 : HasStrictDerivAt (fun s => (L (γ s)) k + (t k - P k)) ((L d) k) s :=
      h2.add_const _
    have h4 : (fun s => (L (γ s) + t) k - P k) = fun s => (L (γ s)) k + (t k - P k) := by
      funext s
      simp only [PiLp.add_apply]
      ring
    rw [h4]
    exact h3
  set α : ℝ → ℝ := fun s => (L (γ₁ s) + t) 0 - P 0 with hα
  set β : ℝ → ℝ := fun s => (L (γ₂ s) + t) 0 - P 0 with hβ
  have hα0 : α s₁ = 0 := by simp only [hα, hP₁, sub_self]
  have hβ0 : β s₂ = 0 := by simp only [hβ, hP₂, sub_self]
  have hα' : HasStrictDerivAt α ((L d₁) 0) s₁ := hcoord 0 hγ₁
  have hβ' : HasStrictDerivAt β ((L d₂) 0) s₂ := hcoord 0 hγ₂
  have hd₁1 : (L d₁) 1 = ε * (L d₁) 0 := by
    have h1 : HasDerivAt (fun s => ε * α s) (ε * (L d₁) 0) s₁ := hα'.hasDerivAt.const_mul ε
    have h2 : HasDerivAt (fun s => ε * α s) ((L d₁) 1) s₁ :=
      (hcoord 1 hγ₁).hasDerivAt.congr_of_eventuallyEq (by
        filter_upwards [hl₁] with s hs
        exact hs.symm)
    exact h2.unique h1
  have hd₂1 : (L d₂) 1 = -(ε * (L d₂) 0) := by
    have h1 : HasDerivAt (fun s => -(ε * β s)) (-(ε * (L d₂) 0)) s₂ :=
      (hβ'.hasDerivAt.const_mul ε).neg
    have h2 : HasDerivAt (fun s => -(ε * β s)) ((L d₂) 1) s₂ :=
      (hcoord 1 hγ₂).hasDerivAt.congr_of_eventuallyEq (by
        filter_upwards [hl₂] with s hs
        exact hs.symm)
    exact h2.unique h1
  have ha' : (L d₁) 0 ≠ 0 := by
    intro h
    apply hd₁
    apply hLinj
    rw [map_zero]
    ext k
    fin_cases k
    · simpa using h
    · simpa [h] using hd₁1
  have hb' : (L d₂) 0 ≠ 0 := by
    intro h
    apply hd₂
    apply hLinj
    rw [map_zero]
    ext k
    fin_cases k
    · simpa using h
    · simpa [h] using hd₂1
  set a' := (L d₁) 0 with ha'def
  set b' := (L d₂) 0 with hb'def
  have hpd : κ * planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) = -(2 * ε * a' * b') := by
    rw [hγ₁.hasDerivAt.deriv, hγ₂.hasDerivAt.deriv, hκ, ← planeDet_map]
    simp only [planeDet]
    rw [hd₁1, hd₂1]
    ring
  set pd := planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) with hpddef
  -- the local data of the two coordinates
  obtain ⟨δ₁, hδ₁, hsgn₁⟩ := exists_pos_forall_mul_pos_of_hasDerivAt hα'.hasDerivAt ha'
  obtain ⟨δ₂, hδ₂, hsgn₂⟩ := exists_pos_forall_mul_pos_of_hasDerivAt hβ'.hasDerivAt hb'
  obtain ⟨ν₁, hν₁, hline₁⟩ := Metric.eventually_nhds_iff.1 hl₁
  obtain ⟨ν₂, hν₂, hline₂⟩ := Metric.eventually_nhds_iff.1 hl₂
  refine ⟨min (min δ₁ δ₂) (min ν₁ ν₂), lt_min (lt_min hδ₁ hδ₂) (lt_min hν₁ hν₂), fun η hη => ?_⟩
  have hηδ₁ : η ≤ δ₁ := hη.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηδ₂ : η ≤ δ₂ := hη.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hην₁ : η ≤ ν₁ := hη.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hην₂ : η ≤ ν₂ := hη.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δC₁, hδC₁, hsur₁⟩ := exists_pos_forall_exists_of_hasStrictDerivAt hα' ha' hη.1
  obtain ⟨δC₂, hδC₂, hsur₂⟩ := exists_pos_forall_exists_of_hasStrictDerivAt hβ' hb' hη.1
  set m := min δC₁ δC₂ with hm
  have hmpos : 0 < m := lt_min hδC₁ hδC₂
  -- the coordinates of a point of the corner shape
  have hsum : ∀ (k : Fin 2) (x z : ℝ),
      (L (γ₁ (s₁ + x) + γ₂ (s₂ + z) - γ₁ s₁) + t) k - P k =
        ((L (γ₁ (s₁ + x)) + t) k - P k) + ((L (γ₂ (s₂ + z)) + t) k - P k) := by
    intro k x z
    simp only [map_add, map_sub, PiLp.add_apply, PiLp.sub_apply, hPk k]
    ring
  have hl₁' : ∀ x : ℝ, |x| < η → (L (γ₁ (s₁ + x)) + t) 1 - P 1 = ε * α (s₁ + x) := by
    intro x hx
    exact hline₁ (by rw [Real.dist_eq, add_sub_cancel_left]; exact hx.trans_le hην₁)
  have hl₂' : ∀ z : ℝ, |z| < η → (L (γ₂ (s₂ + z)) + t) 1 - P 1 = -(ε * β (s₂ + z)) := by
    intro z hz
    exact hline₂ (by rw [Real.dist_eq, add_sub_cancel_left]; exact hz.trans_le hην₂)
  -- the neighbourhood of the crossing
  have hc0 : ContinuousAt (fun q => e' q 0 - P 0) y :=
    ((continuous_apply 0).continuousAt.comp
      ((PiLp.continuous_ofLp 2 _).continuousAt.comp (e'.continuousAt hy))).sub continuousAt_const
  have hc1 : ContinuousAt (fun q => e' q 1 - P 1) y :=
    ((continuous_apply 1).continuousAt.comp
      ((PiLp.continuous_ofLp 2 _).continuousAt.comp (e'.continuousAt hy))).sub continuousAt_const
  have hn0 : ∀ᶠ q in 𝓝 y, |e' q 0 - P 0| < m :=
    hc0.abs.eventually_lt continuousAt_const (by simp only [hyP, sub_self, abs_zero]; exact hmpos)
  have hn1 : ∀ᶠ q in 𝓝 y, |e' q 1 - P 1| < m :=
    hc1.abs.eventually_lt continuousAt_const (by simp only [hyP, sub_self, abs_zero]; exact hmpos)
  filter_upwards [e'.open_source.mem_nhds hy, hn0, hn1] with q hqs hq0 hq1
  obtain ⟨hqe, hqL⟩ := he' q hqs
  constructor
  · rintro ⟨-, x, z, hx, hz, hpos, heq⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hpos
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hpos
    have hA := hsgn₁ x (hx.trans_le hηδ₁) hx0
    have hB := hsgn₂ z (hz.trans_le hηδ₂) hz0
    rw [hα0, sub_zero] at hA
    rw [hβ0, sub_zero] at hB
    set α₁ := α (s₁ + x) with hα₁
    set β₂ := β (s₂ + z) with hβ₂
    have hX : e' q 0 - P 0 = α₁ + β₂ := by
      rw [hqL, heq, hsum 0 x z]
    have hY : e' q 1 - P 1 = ε * (α₁ - β₂) := by
      rw [hqL, heq, hsum 1 x z, hl₁' x hx, hl₂' z hz]
      ring
    have h1 : 0 < α₁ * (a' * x) * (β₂ * (b' * z)) * (κ * (x * (pd * z))) :=
      mul_pos (mul_pos hA hB) (mul_pos hL hpos)
    have h2 : α₁ * (a' * x) * (β₂ * (b' * z)) * (κ * (x * (pd * z))) =
        -(ε * α₁ * β₂) * (2 * (a' * b') ^ 2 * x ^ 2 * z ^ 2) := by
      linear_combination (α₁ * a' * x * β₂ * b' * z * x * z) * hpd
    rw [h2] at h1
    have h3 : 0 < -(ε * α₁ * β₂) := by
      refine pos_of_mul_pos_left h1 ?_
      positivity
    rw [hX, hY]
    have h4 : ε * ((ε * (α₁ - β₂)) ^ 2 - (α₁ + β₂) ^ 2) = 4 * -(ε * α₁ * β₂) := by
      linear_combination (ε * (α₁ - β₂) ^ 2) * hε2
    rw [h4]
    positivity
  · intro hpos
    set X := e' q 0 - P 0 with hX
    set Y := e' q 1 - P 1 with hY
    have hεY : |ε * Y| < m := by rw [abs_mul, hεabs, one_mul]; exact hq1
    have hu : |(X + ε * Y) / 2| < δC₁ := by
      have h1 : |(X + ε * Y) / 2| ≤ (|X| + |ε * Y|) / 2 := by
        rw [abs_div, abs_two]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      have h2 : m ≤ δC₁ := min_le_left _ _
      linarith
    have hv : |(X - ε * Y) / 2| < δC₂ := by
      have h1 : |(X - ε * Y) / 2| ≤ (|X| + |ε * Y|) / 2 := by
        rw [abs_div, abs_two]
        exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      have h2 : m ≤ δC₂ := min_le_right _ _
      linarith
    obtain ⟨x, hx, hαx⟩ := hsur₁ _ hu
    obtain ⟨z, hz, hβz⟩ := hsur₂ _ hv
    rw [hα0, zero_add] at hαx
    rw [hβ0, zero_add] at hβz
    set u := (X + ε * Y) / 2 with hudef
    set v := (X - ε * Y) / 2 with hvdef
    have huv : -(ε * u * v) * 4 = ε * (Y ^ 2 - X ^ 2) := by
      rw [hudef, hvdef]
      linear_combination (ε * Y ^ 2) * hε2
    have hneg : 0 < -(ε * u * v) := by
      have : 0 < -(ε * u * v) * 4 := by rw [huv]; exact hpos
      linarith
    have hu0 : u ≠ 0 := by
      rintro h
      rw [h] at hneg
      simp at hneg
    have hv0 : v ≠ 0 := by
      rintro h
      rw [h] at hneg
      simp at hneg
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [add_zero, hα0] at hαx
      exact hu0 hαx.symm
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [add_zero, hβ0] at hβz
      exact hv0 hβz.symm
    have hA := hsgn₁ x (hx.trans_le hηδ₁) hx0
    have hB := hsgn₂ z (hz.trans_le hηδ₂) hz0
    rw [hα0, sub_zero, hαx] at hA
    rw [hβ0, sub_zero, hβz] at hB
    refine ⟨hqe, x, z, hx, hz, ?_, ?_⟩
    · have h1 : 0 < u * (a' * x) * (v * (b' * z)) * -(ε * u * v) :=
        mul_pos (mul_pos hA hB) hneg
      have h2 : u * (a' * x) * (v * (b' * z)) * -(ε * u * v) * 2 =
          u ^ 2 * v ^ 2 * κ * (x * (pd * z)) := by
        linear_combination (-(u ^ 2 * v ^ 2 * x * z)) * hpd
      have h3 : 0 < u ^ 2 * v ^ 2 * κ * (x * (pd * z)) := by
        rw [← h2]
        positivity
      have h4 : 0 < u ^ 2 * v ^ 2 * κ := by positivity
      exact (mul_pos_iff_of_pos_left h4).1 h3
    · apply hLinj
      ext k
      have h5 : (L (e q)) k = e' q k - t k := by
        rw [hqL]
        simp only [PiLp.add_apply]
        ring
      have h6 := hsum k x z
      fin_cases k
      · have h7 : (L (γ₁ (s₁ + x) + γ₂ (s₂ + z) - γ₁ s₁) + t) 0 - P 0 = u + v := by
          rw [hsum 0 x z]
          exact congrArg₂ (· + ·) hαx hβz
        have h8 : u + v = X := by rw [hudef, hvdef]; ring
        simp only [PiLp.add_apply] at h7
        simp only [Fin.zero_eta] at h5 ⊢
        rw [h5]
        linarith
      · have h7 : (L (γ₁ (s₁ + x) + γ₂ (s₂ + z) - γ₁ s₁) + t) 1 - P 1 = ε * (u - v) := by
          rw [hsum 1 x z, hl₁' x hx, hl₂' z hz, hαx, hβz]
          ring
        have h8 : ε * (u - v) = Y := by
          rw [hudef, hvdef]
          linear_combination Y * hε2
        simp only [PiLp.add_apply] at h7
        simp only [Fin.mk_one] at h5 ⊢
        rw [h5]
        linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The marked corners of a shadow diagram at a crossing of two straight branches.**  Let `D`
be a shadow diagram of the curves `c`, and let the chart `e'` of the surface be the base chart
`e` of a fibre chart followed by an affine map of the plane with positive determinant.  Let two
different parameter points have the same shadow, at the point `(6, 0)` of the chart `e'`, the
shadow of the first branch running along the line `y = ε (x - 6)` and that of the second along
the line `y = -ε (x - 6)`, where `ε = ±1`, and let the first branch be the upper one.  Then the
marked pair of corners of `D` at the crossing is the set where `ε (y² - bigonGap x ²)` is
positive: the two corners containing the vertical direction if the upper branch runs along the
increasing line, the two corners containing the horizontal direction if it runs along the
decreasing line. -/
theorem IsShadowDiagram.mark_eq_of_cross [IsManifold (𝓡∂ 2) ∞ F] {n : ℕ} {c : Fin n → ℝ → M}
    {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D)
    (hψ : IsFibreChart o p e ψ) {e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)))
    (he' : ∀ q ∈ e'.source, q ∈ e.source ∧ e' q = L (e q) + t) {i j : Fin n} {a b : ℝ}
    (hne : ¬ (i = j ∧ ∃ k : ℤ, b = a + k)) (hy : p (c i a) ∈ e'.source)
    (hab : p (c i a) = p (c j b)) (ha : e' (p (c i a)) = !₂[6, 0])
    {d₁ d₂ : EuclideanSpace ℝ (Fin 2)} (hγ₁ : HasStrictDerivAt (fun s => e (p (c i s))) d₁ a)
    (hγ₂ : HasStrictDerivAt (fun s => e (p (c j s))) d₂ b) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hl₁ : ∀ᶠ s in 𝓝 a,
      (L (e (p (c i s))) + t) 1 = ε * ((L (e (p (c i s))) + t) 0 - 6))
    (hl₂ : ∀ᶠ s in 𝓝 b,
      (L (e (p (c j s))) + t) 1 = -(ε * ((L (e (p (c j s))) + t) 0 - 6)))
    (hh : chartHeight ψ (c j b) < chartHeight ψ (c i a)) :
    D.mark (p (c i a)) = ((fun q => 0 < ε * (e' q 1 ^ 2 - bigonGap (e' q 0) ^ 2) : F → Prop) :
      Filter.Germ (𝓝 (p (c i a))) Prop) := by
  have hye : p (c i a) ∈ e.source := (he' _ hy).1
  obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ hψ i j a b hab hye hne hh
  have hP₁ : L (e (p (c i a))) + t = !₂[6, 0] := by rw [← (he' _ hy).2, ha]
  have hP₂ : L (e (p (c j b))) + t = !₂[6, 0] := by rw [← hab]; exact hP₁
  obtain ⟨η₁, hη₁, hcs⟩ := exists_forall_eventually_mem_cornerSet_iff hL he' hγ₁ hγ₂ hd₁ hd₂ hy
    ha hP₁ hP₂ hε
    (by
      filter_upwards [hl₁] with s hs
      simpa using hs)
    (by
      filter_upwards [hl₂] with s hs
      simpa using hs)
  have hη : min η₀ η₁ / 2 ∈ Ioo 0 η₀ ∧ min η₀ η₁ / 2 ∈ Ioo 0 η₁ := by
    have h1 : 0 < min η₀ η₁ := lt_min hη₀ hη₁
    have h2 : min η₀ η₁ ≤ η₀ := min_le_left _ _
    have h3 : min η₀ η₁ ≤ η₁ := min_le_right _ _
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hm _ hη.1, germ_eq_iff]
  have hcont : ContinuousAt (fun q => e' q 0) (p (c i a)) :=
    (continuous_apply 0).continuousAt.comp
      ((PiLp.continuous_ofLp 2 _).continuousAt.comp (e'.continuousAt hy))
  have hnear : ∀ᶠ q in 𝓝 (p (c i a)), 2 < e' q 0 := by
    refine hcont.eventually (lt_mem_nhds ?_)
    change (2 : ℝ) < e' (p (c i a)) 0
    rw [ha]
    norm_num
  filter_upwards [hcs _ hη.2, hnear] with q hq h2
  rw [hq]
  have hb : bigonGap (e' q 0) = e' q 0 - 6 := by
    rw [bigonGap_of_two_le_abs (by rw [abs_of_pos (by linarith)]; exact h2.le),
      abs_of_pos (by linarith)]
  rw [hb]
  simp

end Skein.Fibred
