/-
A disc of a surface lies in a larger disc.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.DiscChart
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.MarkedSurface.StateSum.Reduction
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Thickening a disc

Let `B` be a closed disc with boundary circle `C` and open interior in a Hausdorff space `S`,
and `F` a finite set of points of `C`, the corners.  Suppose that the points of `C` off the
corners are not marked and have planar charts of `S`, and that the corners have planar or
half-planar charts of `S`.  Then `B` lies in a closed disc `D` with open interior whose boundary
circle meets `C` exactly in the corners, and which contains no marked point outside `B`
(`MarkedSurface.IsDisk.exists_thickening`).

The disc `D` is the image of `B` under a homeomorphism `h` of `S` with `B ⊆ h '' B` which fixes
the corners and the marked points and moves every other point of `C` out of `B`.  It is a
composite of finitely many pushes (`MarkedSurface.IsDiscChart.exists_push`).  Around a point `y`
of `C` take a closed round disc in a planar chart; the arc of `C` through `y` between its first
exits from the disc is a crosscut, which the Schoenflies theorem makes a straight chord, and the
pushes across the two parts of the chord on either side of `y`, or across the whole chord if
`y` is not a corner, move the points of the arc other than the corner out of `B`.  At a corner
on the boundary of `S` the same is done in a half-disc of a half-planar chart for the two arcs
of `C` that start at the corner: the other points of `C` are interior points of `S`, by the
invariance of domain.  Finitely many such arcs cover `C`.

## Main definitions and statements

* `MarkedSurface.IsCircleParam C c`: the map `c` parametrises the circle `C` by the angle.
* `MarkedSurface.HasPush T₀ B C K`: some homeomorphism fixes `T₀`, enlarges `B` and moves the
  points of `K` on `C` off `T₀` out of `B`.
* `MarkedSurface.IsDisk.exists_thickening`: the theorem.
-/

open Set Topology Real

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### Parametrisations of a circle -/

/-- The map `c` is a *parametrisation of the circle* `C` by the angle: it is continuous with
period `2π`, it takes the same value only at angles which differ by a multiple of `2π`, and its
range is `C`. -/
structure IsCircleParam (C : Set S) (c : ℝ → S) : Prop where
  /-- The parametrisation is continuous. -/
  continuous : Continuous c
  /-- The parametrisation has period `2π`. -/
  periodic : Function.Periodic c (2 * π)
  /-- Equal values are taken at angles which differ by a multiple of `2π`. -/
  eq_imp : ∀ τ τ', c τ = c τ' → ∃ n : ℤ, τ - τ' = n * (2 * π)
  /-- The range is the circle. -/
  range_eq : range c = C

/-- The boundary circle of a closed disc has a parametrisation which starts at a given point. -/
theorem IsDisk.exists_isCircleParam {B C : Set S} (hB : IsDisk B C) {y : S} (hy : y ∈ C) :
    ∃ c : ℝ → S, IsCircleParam C c ∧ c 0 = y := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  obtain ⟨u, hu, rfl⟩ := hy
  have hu' : ‖(u : ℂ)‖ = 1 := hu
  have hmem : ∀ τ : ℝ, (u : ℂ) * Complex.exp (τ * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun τ => by
      rw [mem_closedBall_zero_iff, norm_mul, hu', Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu0 : (u : ℂ) ≠ 0 := fun h => by
    rw [h, norm_zero] at hu'
    exact zero_ne_one hu'
  refine ⟨fun τ => f ⟨(u : ℂ) * Complex.exp (τ * Complex.I), hmem τ⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hf.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  · intro τ
    have e : Complex.exp (((τ + 2 * π : ℝ) : ℂ) * Complex.I) = Complex.exp (τ * Complex.I) := by
      have h := Complex.exp_periodic ((τ : ℂ) * Complex.I)
      rw [← h]
      congr 1
      push_cast
      ring
    simp only [e]
  · intro τ τ' h
    have h1 : (u : ℂ) * Complex.exp (τ * Complex.I) = (u : ℂ) * Complex.exp (τ' * Complex.I) :=
      congrArg Subtype.val (hf.injective h)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hu0 h1)
    refine ⟨n, ?_⟩
    have h2 : ((τ : ℂ) - τ' - n * (2 * π)) * Complex.I = 0 := by
      linear_combination hn
    have h3 : (τ : ℂ) - τ' - n * (2 * π) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h Complex.I_ne_zero
    have h4 : ((τ - τ' - n * (2 * π) : ℝ) : ℂ) = 0 := by
      push_cast
      exact h3
    have h5 := Complex.ofReal_eq_zero.1 h4
    linarith
  · ext x
    constructor
    · rintro ⟨τ, rfl⟩
      refine ⟨_, ?_, rfl⟩
      change ‖(u : ℂ) * Complex.exp (τ * Complex.I)‖ = 1
      rw [norm_mul, hu', Complex.norm_exp_ofReal_mul_I, mul_one]
    · rintro ⟨v, hv, rfl⟩
      have hv' : ‖(v : ℂ)‖ = 1 := hv
      have h1 : ‖(v : ℂ) / u‖ = 1 := by rw [norm_div, hv', hu', div_one]
      obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h1
      refine ⟨θ, congrArg f (Subtype.ext ?_)⟩
      change (u : ℂ) * Complex.exp (θ * Complex.I) = v
      rw [hθ, mul_div_cancel₀ _ hu0]
  · have e : (⟨(u : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I), hmem 0⟩ :
        Metric.closedBall (0 : ℂ) 1) = u := Subtype.ext (by simp)
    change f ⟨(u : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I), hmem 0⟩ = f u
    rw [e]

namespace IsCircleParam

variable {C : Set S} {c : ℝ → S}

/-- The parametrisation in the opposite direction. -/
theorem neg (hc : IsCircleParam C c) : IsCircleParam C fun τ => c (-τ) := by
  refine ⟨hc.continuous.comp continuous_neg, fun τ => ?_, fun τ τ' h => ?_, ?_⟩
  · have h := hc.periodic (-(τ + 2 * π))
    rw [← h]
    congr 1
    ring
  · obtain ⟨n, hn⟩ := hc.eq_imp _ _ h
    refine ⟨-n, ?_⟩
    push_cast
    linarith
  · rw [← hc.range_eq]
    ext x
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨-τ, rfl⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨-τ, by simp⟩

theorem image_subset (hc : IsCircleParam C c) (s : Set ℝ) : c '' s ⊆ C :=
  hc.range_eq ▸ image_subset_range c s

/-- Two angles at which the parametrisation takes the same value and which differ by less than
`2π` are equal. -/
theorem eq_of_abs_sub_lt (hc : IsCircleParam C c) {τ τ' : ℝ} (h : c τ = c τ')
    (hlt : |τ - τ'| < 2 * π) : τ = τ' := by
  obtain ⟨n, hn⟩ := hc.eq_imp _ _ h
  have hπ := Real.pi_pos
  rw [hn, abs_lt] at hlt
  have h1 : (n : ℝ) < 1 := by nlinarith [hlt.2]
  have h2 : (-1 : ℝ) < n := by nlinarith [hlt.1]
  have h3 : n < 1 := by exact_mod_cast h1
  have h4 : -1 < n := by exact_mod_cast h2
  have h5 : n = 0 := by omega
  rw [h5] at hn
  simp only [Int.cast_zero, zero_mul] at hn
  linarith

theorem injOn (hc : IsCircleParam C c) {α β : ℝ} (hβ : β < α + 2 * π) : InjOn c (Icc α β) := by
  intro τ hτ τ' hτ' h
  refine hc.eq_of_abs_sub_lt h (abs_lt.2 ⟨?_, ?_⟩)
  · linarith [hτ.1, hτ'.2]
  · linarith [hτ.2, hτ'.1]

/-- The circle is covered by an open arc and the complementary closed arc. -/
theorem subset_union (hc : IsCircleParam C c) {α β : ℝ} (hβ : β ≤ α + 2 * π) :
    C ⊆ c '' Ioo α β ∪ c '' Icc β (α + 2 * π) := by
  rw [← hc.range_eq]
  rintro _ ⟨τ, rfl⟩
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hmem := toIcoMod_mem_Ico hp α τ
  have e : c (toIcoMod hp α τ) = c τ := by
    rw [← self_sub_toIcoDiv_zsmul hp α τ]
    exact hc.periodic.sub_zsmul_eq _
  rw [← e]
  rcases hmem.1.eq_or_lt with h0 | h0
  · refine Or.inr ⟨α + 2 * π, ⟨hβ, le_rfl⟩, ?_⟩
    rw [hc.periodic α]
    exact congrArg c h0
  rcases lt_or_ge (toIcoMod hp α τ) β with h1 | h1
  · exact Or.inl ⟨_, ⟨h0, h1⟩, rfl⟩
  · exact Or.inr ⟨_, ⟨h1, hmem.2.le⟩, rfl⟩

/-- A point of an arc which also lies on the complementary arc is an end point. -/
theorem eq_or_eq_of_mem_image (hc : IsCircleParam C c) {α β : ℝ} (hαβ : α ≤ β)
    (hβ : β ≤ α + 2 * π) {y : S} (h1 : y ∈ c '' Icc α β) (h2 : y ∈ c '' Icc β (α + 2 * π)) :
    y = c α ∨ y = c β := by
  obtain ⟨τ, hτ, rfl⟩ := h1
  obtain ⟨τ', hτ', h⟩ := h2
  obtain ⟨n, hn⟩ := hc.eq_imp _ _ h
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) ≤ n * (2 * π) := by linarith [hτ.2, hτ'.1]
  have h2 : (n : ℝ) * (2 * π) ≤ 2 * π := by linarith [hτ.1, hτ'.2]
  have h3 : (-1 : ℝ) < n := by nlinarith
  have h4 : (n : ℝ) < 2 := by nlinarith
  have h5 : -1 < n := by exact_mod_cast h3
  have h6 : n < 2 := by exact_mod_cast h4
  have h7 : n = 0 ∨ n = 1 := by omega
  rcases h7 with h7 | h7
  · rw [h7] at hn
    simp only [Int.cast_zero, zero_mul] at hn
    have e : τ = β := le_antisymm hτ.2 (by linarith [hτ'.1])
    exact Or.inr (by rw [e])
  · rw [h7] at hn
    simp only [Int.cast_one, one_mul] at hn
    have e : τ = α := le_antisymm (by linarith [hτ'.2]) hτ.1
    exact Or.inl (by rw [e])

end IsCircleParam

/-- A path which starts in an open set and is outside it at the time `b` leaves the set for the
first time at some time `τ ≤ b`. -/
theorem exists_first_exit {c : ℝ → S} (hc : Continuous c) {V : Set S} (hV : IsOpen V)
    (h0 : c 0 ∈ V) {b : ℝ} (hb : 0 ≤ b) (hbV : c b ∉ V) :
    ∃ τ ∈ Ioc 0 b, c τ ∉ V ∧ ∀ s ∈ Ico 0 τ, c s ∈ V := by
  have hE : IsClosed (Icc 0 b ∩ c ⁻¹' Vᶜ) := isClosed_Icc.inter (hV.isClosed_compl.preimage hc)
  have hne : (Icc 0 b ∩ c ⁻¹' Vᶜ).Nonempty := ⟨b, ⟨hb, le_rfl⟩, hbV⟩
  have hbd : BddBelow (Icc 0 b ∩ c ⁻¹' Vᶜ) := ⟨0, fun s hs => hs.1.1⟩
  have hmem := hE.csInf_mem hne hbd
  have hpos : 0 < sInf (Icc 0 b ∩ c ⁻¹' Vᶜ) := by
    rcases hmem.1.1.eq_or_lt with h | h
    · exact absurd h0 (h ▸ hmem.2)
    · exact h
  refine ⟨_, ⟨hpos, hmem.1.2⟩, hmem.2, fun s hs => ?_⟩
  by_contra hsV
  exact absurd (csInf_le hbd ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hsV⟩) (not_le.2 hs.2)

/-! ### Homeomorphisms which push a circle out of its disc -/

/-- Some homeomorphism of the space fixes the points of `T₀`, maps the disc `B` onto a set that
contains it, leaves each point of the circle `C` fixed or moves it out of `B`, and moves the
points of `K` on `C` off `T₀` out of `B`. -/
def HasPush (T₀ B C K : Set S) : Prop :=
  ∃ h : S ≃ₜ S, (∀ x ∈ T₀, h x = x) ∧ B ⊆ h '' B ∧ (∀ y ∈ C, h y = y ∨ h y ∉ B) ∧
    ∀ y ∈ K, y ∈ C → y ∉ T₀ → h y ∉ B

variable {T₀ B C K K' : Set S}

theorem hasPush_empty : HasPush T₀ B C ∅ :=
  ⟨Homeomorph.refl S, fun _ _ => rfl, fun y hy => ⟨y, hy, rfl⟩, fun _ _ => Or.inl rfl,
    fun y hy => absurd hy (notMem_empty y)⟩

theorem HasPush.mono (h : HasPush T₀ B C K) (hK : ∀ y ∈ K', y ∈ C → y ∉ T₀ → y ∈ K) :
    HasPush T₀ B C K' := by
  obtain ⟨g, h1, h2, h3, h4⟩ := h
  exact ⟨g, h1, h2, h3, fun y hy hyC hyT => h4 y (hK y hy hyC hyT) hyC hyT⟩

theorem HasPush.union (h : HasPush T₀ B C K) (h' : HasPush T₀ B C K') :
    HasPush T₀ B C (K ∪ K') := by
  obtain ⟨g, h1, h2, h3, h4⟩ := h
  obtain ⟨g', h1', h2', h3', h4'⟩ := h'
  have hout : ∀ z, z ∉ B → g' z ∉ B := by
    intro z hz hgz
    obtain ⟨b, hb, hbz⟩ := h2' hgz
    exact hz (g'.injective hbz ▸ hb)
  refine ⟨g.trans g', fun x hx => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy hyC hyT => ?_⟩
  · rw [Homeomorph.trans_apply, h1 x hx, h1' x hx]
  · obtain ⟨b, hb, rfl⟩ := h2' hy
    obtain ⟨a, ha, rfl⟩ := h2 hb
    exact ⟨a, ha, rfl⟩
  · rw [Homeomorph.trans_apply]
    rcases h3 y hy with e | e
    · rw [e]
      exact h3' y hy
    · exact Or.inr (hout _ e)
  · rw [Homeomorph.trans_apply]
    rcases hy with hy | hy
    · exact hout _ (h4 y hy hyC hyT)
    · rcases h3 y hyC with e | e
      · rw [e]
        exact h4' y hy hyC hyT
      · exact hout _ e

/-! ### The pushes along an arc of the circle -/

/-- In a disc chart in which an arc of the circle `C` is the straight chord from `p` to `q`, the
points of the arc on the part `a < s < b` of the chord are moved out of the disc by a push,
provided that the points of `T₀` on the arc are not on that part of the chord. -/
theorem IsDiscChart.hasPush_of_segment [T2Space S] {G : Set S} {φ : S → ℂ} {Q : Set ℂ}
    (hφ : IsDiscChart G φ Q) (hB : IsDisk B C) (hBo : IsOpen (B \ C)) {c : ℝ → S}
    (hc : IsCircleParam C c) {α β : ℝ} (hαβ : α ≤ β) (hβ : β ≤ α + 2 * π)
    (hG : c '' Icc α β ⊆ G) {p q : ℂ} (hpq : p ≠ q)
    (hseg : φ '' (c '' Icc α β) = segment ℝ p q) (hsegQ : openSegment ℝ p q ⊆ interior Q)
    (hα : φ (c α) = p) (hβ' : φ (c β) = q) (hT₀ : IsClosed T₀) {s₀ : ℝ}
    (hT₀c : ∀ x ∈ T₀ ∩ c '' Icc α β, φ x = p + s₀ • (q - p)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hs₀ : s₀ ∉ Ioo a b) :
    HasPush T₀ B C {x | x ∈ c '' Icc α β ∧ ∃ s ∈ Ioo a b, φ x = p + s • (q - p)} := by
  have hχ : ∀ s s' : ℝ, p + s • (q - p) = p + s' • (q - p) → s = s' := fun s s' h =>
    smul_left_injective ℝ (sub_ne_zero.2 hpq.symm) (add_left_cancel h)
  have k1 : ∀ x ∈ G, ∀ s ∈ Icc (0 : ℝ) 1, φ x = p + s • (q - p) → x ∈ c '' Icc α β := by
    intro x hx s hs e
    have h1 : φ x ∈ φ '' (c '' Icc α β) := by
      rw [hseg, segment_eq_image', e]
      exact ⟨s, hs, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1
    rw [← hφ.injOn (hG hy) hx hyx]
    exact hy
  have k2 : ∀ x ∈ c '' Icc α β, ∃ s ∈ Icc (0 : ℝ) 1, φ x = p + s • (q - p) := by
    intro x hx
    have h1 : φ x ∈ segment ℝ p q := hseg ▸ mem_image_of_mem φ hx
    rw [segment_eq_image'] at h1
    obtain ⟨s, hs, e⟩ := h1
    exact ⟨s, hs, e.symm⟩
  have hZ : IsClosed ((fun s : ℝ => p + s • (q - p)) '' (Icc 0 1 \ Ioo a b)) :=
    ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image (by fun_prop)).isClosed
  have hT : IsClosed (c '' Icc β (α + 2 * π) ∪
      G ∩ φ ⁻¹' ((fun s : ℝ => p + s • (q - p)) '' (Icc 0 1 \ Ioo a b)) ∪ T₀) :=
    (((isCompact_Icc.image hc.continuous).isClosed.union
      (hφ.continuousOn.preimage_isClosed_of_isClosed hφ.isCompact.isClosed hZ)).union hT₀)
  have hCT : ∀ x ∈ C, x ∈ c '' Icc β (α + 2 * π) ∪
      G ∩ φ ⁻¹' ((fun s : ℝ => p + s • (q - p)) '' (Icc 0 1 \ Ioo a b)) ∪ T₀ ∨
      x ∈ G ∧ ∃ s ∈ Ioo a b, φ x = p + s • (q - p) := by
    intro x hx
    rcases hc.subset_union hβ hx with h | h
    · have hxL : x ∈ c '' Icc α β := image_mono Ioo_subset_Icc_self h
      obtain ⟨s, hs, e⟩ := k2 x hxL
      by_cases hsab : s ∈ Ioo a b
      · exact Or.inr ⟨hG hxL, s, hsab, e⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hG hxL, s, ⟨hs, hsab⟩, e.symm⟩))
    · exact Or.inl (Or.inl (Or.inl h))
  obtain ⟨h, h1, h2, h3⟩ := hφ.exists_push hB hBo hpq hab
    (fun s hs => hsegQ (by
      rw [openSegment_eq_image']
      exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩)) hT
    (by
      rintro x ⟨hxT, hxG⟩ s hs e
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hxL := k1 x hxG s hs' e
      rcases hxT with (hx1 | ⟨-, s', hs', e'⟩) | hx1
      · rcases hc.eq_or_eq_of_mem_image hαβ hβ hxL hx1 with rfl | rfl
        · have h0 : s = 0 := hχ s 0 (by rw [← e, hα, zero_smul, add_zero])
          linarith [hs.1]
        · have h1 : s = 1 := hχ s 1 (by rw [← e, hβ', one_smul, add_sub_cancel])
          linarith [hs.2]
      · have h0 : s' = s := hχ s' s (e'.trans e)
        exact hs'.2 (h0 ▸ hs)
      · exact hs₀ (hχ s s₀ (e.symm.trans (hT₀c x ⟨hx1, hxL⟩)) ▸ hs))
    hCT
    (fun x hx s hs e => hc.image_subset _
      (k1 x hx s ⟨by linarith [hs.1], by linarith [hs.2]⟩ e))
  refine ⟨h, fun x hx => h1 x (Or.inr hx), h2, fun y hy => ?_, ?_⟩
  · rcases hCT y hy with hT' | ⟨hyG, s, hs, e⟩
    · exact Or.inl (h1 y hT')
    · exact Or.inr (h3 y hyG s hs e)
  · rintro x ⟨hxL, s, hs, e⟩ - -
    exact h3 x (hG hxL) s hs e

/-- **The pushes along an arc of the circle.**  Let an arc of the circle `C`, with angles in
`[α, β]`, be a crosscut in a disc chart with convex image whose end points see each other in
the image, and let `T₀` be a closed set which meets the arc at most in its point of angle `τ₀`.
Then all other points of the open arc are moved out of the disc by pushes which fix `T₀`. -/
theorem IsDiscChart.hasPush_arc [T2Space S] {G : Set S} {φ : S → ℂ} {Q : Set ℂ}
    (hφ : IsDiscChart G φ Q) (hQc : Convex ℝ Q) (hQi : (interior Q).Nonempty)
    (hB : IsDisk B C) (hBo : IsOpen (B \ C)) {c : ℝ → S} (hc : IsCircleParam C c) {α β : ℝ}
    (hαβ : α < β) (hβ : β < α + 2 * π) (hG : c '' Icc α β ⊆ G)
    (hα : φ (c α) ∈ frontier Q) (hβ' : φ (c β) ∈ frontier Q)
    (hint : ∀ τ ∈ Ioo α β, φ (c τ) ∈ interior Q)
    (hseg : openSegment ℝ (φ (c α)) (φ (c β)) ⊆ interior Q) (hT₀ : IsClosed T₀) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Icc α β) (hT₀c : T₀ ∩ c '' Icc α β ⊆ {c τ₀}) :
    HasPush T₀ B C (c '' Ioo α β \ {c τ₀}) := by
  have hinj : InjOn c (Icc α β) := hc.injOn hβ
  have hmaps : MapsTo c (Icc α β) G := fun τ hτ => hG (mem_image_of_mem c hτ)
  have hL : Jordan.IsArc (φ '' (c '' Icc α β)) (φ (c α)) (φ (c β)) := by
    rw [← image_comp]
    exact Jordan.IsArc.of_Icc hαβ (γ := φ ∘ c)
      (hφ.continuousOn.comp hc.continuous.continuousOn hmaps) (hφ.injOn.comp hinj hmaps)
  have hLQ : φ '' (c '' Icc α β) ⊆ interior Q ∪ {φ (c α), φ (c β)} := by
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    rcases hτ.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl (by rw [h]))
    rcases hτ.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr (by rw [h']; exact mem_singleton _))
    · exact Or.inl (hint τ ⟨h, h'⟩)
  obtain ⟨φ', hφ', hseg', hfr⟩ := hφ.exists_straight hQc hQi hα hβ' hL hLQ hseg
  have hα' : φ' (c α) = φ (c α) := hfr _ hα
  have hβ'' : φ' (c β) = φ (c β) := hfr _ hβ'
  have hmem : ∀ x ∈ c '' Icc α β, ∃ s ∈ Icc (0 : ℝ) 1,
      φ' x = φ (c α) + s • (φ (c β) - φ (c α)) := by
    intro x hx
    have h1 : φ' x ∈ segment ℝ (φ (c α)) (φ (c β)) := hseg' ▸ mem_image_of_mem φ' hx
    rw [segment_eq_image'] at h1
    obtain ⟨s, hs, e⟩ := h1
    exact ⟨s, hs, e.symm⟩
  obtain ⟨s₀, hs₀, hs₀e⟩ := hmem _ (mem_image_of_mem c hτ₀)
  have hT₀c' : ∀ x ∈ T₀ ∩ c '' Icc α β, φ' x = φ (c α) + s₀ • (φ (c β) - φ (c α)) :=
    fun x hx => by rw [mem_singleton_iff.1 (hT₀c hx), hs₀e]
  have H : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → s₀ ∉ Ioo a b → HasPush T₀ B C
      {x | x ∈ c '' Icc α β ∧ ∃ s ∈ Ioo a b, φ' x = φ (c α) + s • (φ (c β) - φ (c α))} := by
    intro a b ha hb hs
    rcases lt_or_ge a b with hab | hab
    · exact hφ'.hasPush_of_segment hB hBo hc hαβ.le hβ.le hG hL.ne hseg' hseg hα' hβ'' hT₀
        hT₀c' ha hab hb hs
    · refine hasPush_empty.mono ?_
      rintro y ⟨-, s, hs', -⟩
      exact absurd (hs'.1.trans hs'.2) (not_lt.2 hab)
  refine ((H 0 s₀ le_rfl hs₀.2 fun h => lt_irrefl _ h.2).union
    (H s₀ 1 hs₀.1 le_rfl fun h => lt_irrefl _ h.1)).mono ?_
  rintro y ⟨⟨τ, hτ, rfl⟩, hne⟩ - -
  have hxL : c τ ∈ c '' Icc α β := mem_image_of_mem c (Ioo_subset_Icc_self hτ)
  obtain ⟨s, hs, hse⟩ := hmem _ hxL
  have key : ∀ τ' ∈ Icc α β, φ' (c τ) = φ' (c τ') → τ = τ' := fun τ' hτ' e =>
    hinj (Ioo_subset_Icc_self hτ) hτ' (hφ'.injOn (hG hxL) (hG (mem_image_of_mem c hτ')) e)
  have hs0 : s ≠ s₀ := fun e => hne (by
    rw [mem_singleton_iff]
    exact congrArg c (key τ₀ hτ₀ (by rw [hse, hs₀e, e])))
  have hsa : 0 < s := lt_of_le_of_ne hs.1 fun e => by
    have h1 := key α ⟨le_rfl, hαβ.le⟩ (by rw [hse, hα', ← e, zero_smul, add_zero])
    exact hτ.1.ne' h1
  have hsb : s < 1 := lt_of_le_of_ne hs.2 fun e => by
    have h1 := key β ⟨hαβ.le, le_rfl⟩ (by rw [hse, hβ'', e, one_smul, add_sub_cancel])
    exact hτ.2.ne h1
  rcases lt_or_gt_of_ne hs0 with h | h
  · exact Or.inl ⟨hxL, s, ⟨hsa, h⟩, hse⟩
  · exact Or.inr ⟨hxL, s, ⟨h, hsb⟩, hse⟩

/-! ### A point of the circle with a planar chart -/

/-- A point of the circle which has a planar chart has a neighbourhood whose points on the
circle, off the finite set `T₀`, are moved out of the disc by pushes which fix `T₀`. -/
theorem IsDisk.exists_hasPush_of_chart [T2Space S] (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hT₀ : T₀.Finite) {y : S} (hy : y ∈ C) (e : OpenPartialHomeomorph S ℂ)
    (hye : y ∈ e.source) : ∃ U ∈ 𝓝 y, HasPush T₀ B C U := by
  obtain ⟨c, hc, hc0⟩ := hB.exists_isCircleParam hy
  have hπ := Real.pi_pos
  have hcπ : c π ≠ y := by
    rw [← hc0]
    intro h
    have h1 := hc.eq_of_abs_sub_lt h (by rw [sub_zero, abs_of_pos hπ]; linarith)
    linarith
  -- a round disc of the chart which avoids the other points of `T₀` and the opposite point
  have hN : IsClosed ((T₀ ∪ {c π}) \ {y}) :=
    ((hT₀.union (finite_singleton _)).subset sdiff_subset).isClosed
  have hmem : e y ∈ e.target ∩ e.symm ⁻¹' ((T₀ ∪ {c π}) \ {y})ᶜ :=
    ⟨e.map_source hye, by rw [mem_preimage, e.left_inv hye]; exact fun h => h.2 rfl⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((e.isOpen_inter_preimage_symm hN.isOpen_compl).mem_nhds hmem)
  have hQt : Metric.closedBall (e y) r ⊆ e.target := fun z hz => (hrsub hz).1
  have hφ := isDiscChart_of_chart e (isCompact_closedBall (e y) r) hQt
  have hGN : ∀ x ∈ e.symm '' Metric.closedBall (e y) r, x ∉ (T₀ ∪ {c π}) \ {y} := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrsub hz).2
  have hGs : e.symm '' Metric.closedBall (e y) r ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hQt hz)
  have hGQ : ∀ x ∈ e.symm '' Metric.closedBall (e y) r, e x ∈ Metric.closedBall (e y) r := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [e.right_inv (hQt hz)]
  have hV : IsOpen (e.symm '' Metric.ball (e y) r) :=
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hQt)
  have hVG : e.symm '' Metric.ball (e y) r ⊆ e.symm '' Metric.closedBall (e y) r :=
    image_mono Metric.ball_subset_closedBall
  have hyV : y ∈ e.symm '' Metric.ball (e y) r := ⟨e y, Metric.mem_ball_self hr, e.left_inv hye⟩
  have hVball : ∀ x ∈ e.symm '' Metric.ball (e y) r, e x ∈ Metric.ball (e y) r := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [e.right_inv (hQt (Metric.ball_subset_closedBall hz))]
  have hfr : ∀ x ∈ e.symm '' Metric.closedBall (e y) r, x ∉ e.symm '' Metric.ball (e y) r →
      e x ∈ frontier (Metric.closedBall (e y) r) := by
    intro x hx hxV
    rw [frontier_closedBall _ hr.ne', mem_sphere_iff_norm, ← dist_eq_norm]
    refine le_antisymm (Metric.mem_closedBall.1 (hGQ x hx)) (not_lt.1 fun hlt => ?_)
    exact hxV ⟨e x, Metric.mem_ball.2 hlt, e.left_inv (hGs hx)⟩
  -- the first exits of the circle from the disc, in both directions
  have hexit : ∀ c' : ℝ → S, Continuous c' → c' 0 = y → c' π = c π →
      ∃ τ ∈ Ioo 0 π, c' τ ∈ e.symm '' Metric.closedBall (e y) r ∧
        c' τ ∉ e.symm '' Metric.ball (e y) r ∧
        ∀ s ∈ Ico 0 τ, c' s ∈ e.symm '' Metric.ball (e y) r := by
    intro c' hc' h0 hπ'
    obtain ⟨τ, hτ, hτV, hτs⟩ := exists_first_exit hc' hV (h0 ▸ hyV) hπ.le
      (hπ' ▸ fun h => hGN _ (hVG h) ⟨Or.inr rfl, hcπ⟩)
    have hτG : c' τ ∈ e.symm '' Metric.closedBall (e y) r := by
      have h1 : c' '' closure (Ico 0 τ) ⊆ closure (e.symm '' Metric.closedBall (e y) r) :=
        (image_closure_subset_closure_image hc').trans (closure_mono (by
          rintro _ ⟨s, hs, rfl⟩
          exact hVG (hτs s hs)))
      rw [closure_Ico hτ.1.ne, hφ.isCompact.isClosed.closure_eq] at h1
      exact h1 ⟨τ, ⟨hτ.1.le, le_rfl⟩, rfl⟩
    refine ⟨τ, ⟨hτ.1, lt_of_le_of_ne hτ.2 fun h => ?_⟩, hτG, hτV, hτs⟩
    rw [h, hπ'] at hτG
    exact hGN _ hτG ⟨Or.inr rfl, hcπ⟩
  obtain ⟨τ₁, hτ₁, h₁G, h₁V, h₁s⟩ := hexit c hc.continuous hc0 rfl
  obtain ⟨τ₂, hτ₂, h₂G, h₂V, h₂s⟩ := hexit (fun τ => c (-τ)) hc.neg.continuous
    (by simp [hc0]) (by
      have h := hc.periodic (-π)
      rw [← h]
      congr 1
      ring)
  have hV' : ∀ τ ∈ Ioo (-τ₂) τ₁, c τ ∈ e.symm '' Metric.ball (e y) r := by
    intro τ hτ
    rcases le_or_gt 0 τ with h | h
    · exact h₁s τ ⟨h, hτ.2⟩
    · have h' := h₂s (-τ) ⟨by linarith, by linarith [hτ.1]⟩
      simpa using h'
  have hG' : c '' Icc (-τ₂) τ₁ ⊆ e.symm '' Metric.closedBall (e y) r := by
    rintro _ ⟨τ, hτ, rfl⟩
    rcases hτ.1.eq_or_lt with h | h
    · rw [← h]
      exact h₂G
    rcases hτ.2.eq_or_lt with h' | h'
    · rw [h']
      exact h₁G
    · exact hVG (hV' τ ⟨h, h'⟩)
  have hαβ : -τ₂ < τ₁ := by linarith [hτ₂.1, hτ₁.1]
  have hβ : τ₁ < -τ₂ + 2 * π := by linarith [hτ₂.2, hτ₁.2]
  have hne : e (c (-τ₂)) ≠ e (c τ₁) := fun h => by
    have h1 := hc.injOn hβ ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ (e.injOn (hGs h₂G) (hGs h₁G) h)
    linarith
  have hint : interior (Metric.closedBall (e y) r) = Metric.ball (e y) r :=
    interior_closedBall _ hr.ne'
  have hT₀G : ∀ x ∈ T₀ ∩ c '' Icc (-τ₂) τ₁, x = y := by
    rintro x ⟨hxT, hxG⟩
    by_contra hxy
    exact hGN x (hG' hxG) ⟨Or.inl hxT, hxy⟩
  have hpush : ∃ τ₀ ∈ Icc (-τ₂) τ₁, (c τ₀ ∈ T₀ ∨ τ₀ = -τ₂) ∧
      HasPush T₀ B C (c '' Ioo (-τ₂) τ₁ \ {c τ₀}) := by
    have hmain : ∀ τ₀ ∈ Icc (-τ₂) τ₁, T₀ ∩ c '' Icc (-τ₂) τ₁ ⊆ {c τ₀} →
        HasPush T₀ B C (c '' Ioo (-τ₂) τ₁ \ {c τ₀}) := fun τ₀ hτ₀ hsub =>
      hφ.hasPush_arc (convex_closedBall _ _) ⟨e y, by rw [hint]; exact Metric.mem_ball_self hr⟩
        hB hBo hc hαβ hβ hG' (hfr _ h₂G h₂V) (hfr _ h₁G h₁V)
        (fun τ hτ => by rw [hint]; exact hVball _ (hV' τ hτ))
        (by rw [hint]; exact openSegment_subset_ball_of_ne (hGQ _ h₂G) (hGQ _ h₁G) hne)
        hT₀.isClosed hτ₀ hsub
    by_cases hyT : y ∈ T₀
    · exact ⟨0, ⟨by linarith [hτ₂.1], hτ₁.1.le⟩, Or.inl (hc0 ▸ hyT),
        hmain 0 ⟨by linarith [hτ₂.1], hτ₁.1.le⟩ fun x hx => by
          rw [mem_singleton_iff, hc0]
          exact hT₀G x hx⟩
    · exact ⟨-τ₂, ⟨le_rfl, hαβ.le⟩, Or.inr rfl, hmain (-τ₂) ⟨le_rfl, hαβ.le⟩ fun x hx =>
        absurd (hT₀G x hx ▸ hx.1) hyT⟩
  obtain ⟨τ₀, hτ₀, hor, hpush⟩ := hpush
  refine ⟨(c '' Icc τ₁ (-τ₂ + 2 * π))ᶜ,
    (isCompact_Icc.image hc.continuous).isClosed.isOpen_compl.mem_nhds ?_,
    hpush.mono fun y' hy'U hy'C hy'T => ?_⟩
  · rintro ⟨τ, hτ, h⟩
    rw [← hc0] at h
    have h1 := hc.eq_of_abs_sub_lt h (abs_lt.2
      ⟨by linarith [hτ.1, hτ₁.1], by linarith [hτ.2, hτ₂.1]⟩)
    linarith [hτ.1, hτ₁.1]
  · rcases hc.subset_union hβ.le hy'C with h | h
    · refine ⟨h, fun h0 => ?_⟩
      rw [mem_singleton_iff] at h0
      rcases hor with hyT | rfl
      · exact hy'T (h0 ▸ hyT)
      · obtain ⟨τ, hτ, rfl⟩ := h
        have h1 := hc.injOn hβ (Ioo_subset_Icc_self hτ) ⟨le_rfl, hαβ.le⟩ h0
        exact hτ.1.ne' h1
    · exact absurd h hy'U

/-! ### A corner on the boundary of the surface -/

/-- A point with a planar chart is mapped by a half-planar chart into the open upper
half-plane: by the invariance of domain, it is not a boundary point. -/
theorem im_pos_of_mem_source (e : OpenPartialHomeomorph S halfPlane)
    (e' : OpenPartialHomeomorph S ℂ) {y : S} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    0 < (e y : ℂ).im := by
  have hU : IsOpen (e'.target ∩ e'.symm ⁻¹' e.source) :=
    e'.isOpen_inter_preimage_symm e.open_source
  have hc : ContinuousOn (fun z => (e (e'.symm z) : ℂ)) (e'.target ∩ e'.symm ⁻¹' e.source) :=
    continuous_subtype_val.comp_continuousOn
      (e.continuousOn.comp (e'.continuousOn_symm.mono inter_subset_left) fun z hz => hz.2)
  have hinj : InjOn (fun z => (e (e'.symm z) : ℂ)) (e'.target ∩ e'.symm ⁻¹' e.source) := by
    intro z hz z' hz' h
    exact e'.symm.injOn hz.1 hz'.1 (e.injOn hz.2 hz'.2 (Subtype.ext h))
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn hU hc hinj
  have hsub : (fun z => (e (e'.symm z) : ℂ)) '' (e'.target ∩ e'.symm ⁻¹' e.source) ⊆
      {z : ℂ | 0 ≤ z.im} := by
    rintro _ ⟨z, -, rfl⟩
    exact (e (e'.symm z)).2
  have hmem : (e y : ℂ) ∈ interior {z : ℂ | 0 ≤ z.im} :=
    interior_maximal hsub hopen
      ⟨e' y, ⟨e'.map_source hy', by rw [mem_preimage, e'.left_inv hy']; exact hy⟩,
        by simp only [e'.left_inv hy']⟩
  rwa [Complex.interior_setOfPred_le_im] at hmem

/-- At a point of the circle which a half-planar chart maps to the boundary line, all other
points of the circle having planar charts, the points of an arc of the circle which starts at
the point are moved out of the disc by a push which fixes `T₀`. -/
theorem IsDisk.exists_hasPush_of_halfChart_aux [T2Space S] (hB : IsDisk B C)
    (hBo : IsOpen (B \ C)) (hT₀ : T₀.Finite) {c : ℝ → S} (hc : IsCircleParam C c)
    (hcT : c 0 ∈ T₀)
    (hpl : ∀ y ∈ C, y ∉ T₀ → ∃ e' : OpenPartialHomeomorph S ℂ, y ∈ e'.source)
    (e : OpenPartialHomeomorph S halfPlane) (hxe : c 0 ∈ e.source)
    (him : (e (c 0) : ℂ).im = 0) : ∃ τ₁ ∈ Ioo 0 π, HasPush T₀ B C (c '' Ioo 0 τ₁) := by
  have hπ := Real.pi_pos
  have hcπ : c π ≠ c 0 := fun h => by
    have h1 := hc.eq_of_abs_sub_lt h (by rw [sub_zero, abs_of_pos hπ]; linarith)
    linarith
  have hcl : IsClosed halfPlane := isClosed_le continuous_const Complex.continuous_im
  -- a half-disc of the chart which avoids the other points of `T₀` and the opposite point
  have hN : IsClosed ((T₀ ∪ {c π}) \ {c 0}) :=
    ((hT₀.union (finite_singleton _)).subset sdiff_subset).isClosed
  have hmem : e (c 0) ∈ e.target ∩ e.symm ⁻¹' ((T₀ ∪ {c π}) \ {c 0})ᶜ :=
    ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact fun h => h.2 rfl⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((e.isOpen_inter_preimage_symm hN.isOpen_compl).mem_nhds hmem)
  have hpre : ∀ z : halfPlane, (z : ℂ) ∈ Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane →
      z ∈ Metric.closedBall (e (c 0)) r := fun z hz => hz.1
  have hQt : (Subtype.val : halfPlane → ℂ) ⁻¹' (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane) ⊆
      e.target := fun z hz => (hrsub (hpre z hz)).1
  have hQ : IsCompact (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane) :=
    (isCompact_closedBall _ _).inter_right hcl
  have hφ := isDiscChart_of_halfChart e hQ inter_subset_right hQt
  have hGN : ∀ x ∈ e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹'
      (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane)), x ∉ (T₀ ∪ {c π}) \ {c 0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrsub (hpre z hz)).2
  have hGs : e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹'
      (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane)) ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hQt hz)
  have hGQ : ∀ x ∈ e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹'
      (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane)),
      (e x : ℂ) ∈ Metric.closedBall (e (c 0) : ℂ) r := by
    rintro _ ⟨z, hz, rfl⟩
    rw [e.right_inv (hQt hz)]
    exact hz.1
  have hballt : (Subtype.val : halfPlane → ℂ) ⁻¹' Metric.ball (e (c 0) : ℂ) r ⊆ e.target :=
    fun z hz => hQt ⟨Metric.ball_subset_closedBall hz, z.2⟩
  have hV : IsOpen (e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹' Metric.ball (e (c 0) : ℂ) r)) :=
    e.isOpen_image_symm_of_subset_target (Metric.isOpen_ball.preimage continuous_subtype_val)
      hballt
  have hVG : e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹' Metric.ball (e (c 0) : ℂ) r) ⊆
      e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹'
        (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane)) :=
    image_mono fun z hz => ⟨Metric.ball_subset_closedBall hz, z.2⟩
  have hxV : c 0 ∈ e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹' Metric.ball (e (c 0) : ℂ) r) :=
    ⟨e (c 0), Metric.mem_ball_self hr, e.left_inv hxe⟩
  have hVball : ∀ x ∈ e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹'
      Metric.ball (e (c 0) : ℂ) r), (e x : ℂ) ∈ Metric.ball (e (c 0) : ℂ) r := by
    rintro _ ⟨z, hz, rfl⟩
    rw [e.right_inv (hballt hz)]
    exact hz
  -- the first exit of the circle from the half-disc
  obtain ⟨τ₁, hτ₁, hτV, hτs⟩ := exists_first_exit hc.continuous hV hxV hπ.le
    fun h => hGN _ (hVG h) ⟨Or.inr rfl, hcπ⟩
  have hτG : c τ₁ ∈ e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹'
      (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane)) := by
    have h1 : c '' closure (Ico 0 τ₁) ⊆ closure (e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹'
        (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane))) :=
      (image_closure_subset_closure_image hc.continuous).trans (closure_mono (by
        rintro _ ⟨s, hs, rfl⟩
        exact hVG (hτs s hs)))
    rw [closure_Ico hτ₁.1.ne, hφ.isCompact.isClosed.closure_eq] at h1
    exact h1 ⟨τ₁, ⟨hτ₁.1.le, le_rfl⟩, rfl⟩
  have hτπ : τ₁ < π := lt_of_le_of_ne hτ₁.2 fun h => by
    rw [h] at hτG
    exact hGN _ hτG ⟨Or.inr rfl, hcπ⟩
  have hG' : c '' Icc 0 τ₁ ⊆ e.symm '' ((Subtype.val : halfPlane → ℂ) ⁻¹'
      (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane)) := by
    rintro _ ⟨τ, hτ, rfl⟩
    rcases hτ.2.eq_or_lt with h | h
    · rw [h]
      exact hτG
    · exact hVG (hτs τ ⟨hτ.1, h⟩)
  -- the interior of the half-disc
  have hint_sub : Metric.ball (e (c 0) : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆
      interior (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane) :=
    interior_maximal
      (fun z hz => ⟨Metric.ball_subset_closedBall hz.1, show 0 ≤ z.im from le_of_lt hz.2⟩)
      (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
  have hint_ball : interior (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane) ⊆
      Metric.ball (e (c 0) : ℂ) r :=
    (interior_mono inter_subset_left).trans (interior_closedBall _ hr.ne').subset
  have hint_im : interior (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane) ⊆
      {z : ℂ | 0 < z.im} :=
    (interior_mono inter_subset_right).trans (Complex.interior_setOfPred_le_im 0).subset
  -- the other points of the arc are interior points of the surface
  have hpos : ∀ τ ∈ Ioc 0 τ₁, 0 < (e (c τ) : ℂ).im := by
    intro τ hτ
    have hτG' := hG' (mem_image_of_mem c (⟨hτ.1.le, hτ.2⟩ : τ ∈ Icc 0 τ₁))
    have hτT : c τ ∉ T₀ := fun hT => by
      have h1 : c τ = c 0 := by
        by_contra hne
        exact hGN _ hτG' ⟨Or.inl hT, hne⟩
      have h2 := hc.eq_of_abs_sub_lt h1 (by
        rw [sub_zero, abs_of_pos hτ.1]
        linarith [hτ.2])
      exact hτ.1.ne' h2
    obtain ⟨e', he'⟩ := hpl _ (hc.image_subset univ (mem_image_of_mem c (mem_univ τ))) hτT
    exact im_pos_of_mem_source e e' (hGs hτG') he'
  have hfr0 : (e (c 0) : ℂ) ∈ frontier (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane) :=
    ⟨subset_closure ⟨Metric.mem_closedBall_self hr.le, (e (c 0)).2⟩, fun h => by
      have h1 : 0 < (e (c 0) : ℂ).im := hint_im h
      rw [him] at h1
      exact lt_irrefl 0 h1⟩
  have hfr1 : (e (c τ₁) : ℂ) ∈ frontier (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane) :=
    ⟨subset_closure ⟨hGQ _ hτG, (e (c τ₁)).2⟩, fun h =>
      hτV ⟨e (c τ₁), hint_ball h, e.left_inv (hGs hτG)⟩⟩
  have hseg : openSegment ℝ (e (c 0) : ℂ) (e (c τ₁) : ℂ) ⊆
      interior (Metric.closedBall (e (c 0) : ℂ) r ∩ halfPlane) := by
    rw [openSegment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    refine hint_sub ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1]
      have h1 : ‖(e (c τ₁) : ℂ) - (e (c 0) : ℂ)‖ ≤ r := by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.1 (hGQ _ hτG)
      nlinarith [ht.1, ht.2, norm_nonneg ((e (c τ₁) : ℂ) - (e (c 0) : ℂ))]
    · have h1 := hpos τ₁ ⟨hτ₁.1, le_rfl⟩
      change 0 < ((e (c 0) : ℂ) + t • ((e (c τ₁) : ℂ) - (e (c 0) : ℂ))).im
      rw [Complex.add_im, Complex.smul_im, Complex.sub_im, him, smul_eq_mul, zero_add, sub_zero]
      exact mul_pos ht.1 h1
  have hpush := hφ.hasPush_arc ((convex_closedBall _ _).inter (convex_halfSpace_im_ge 0))
    ⟨(e (c 0) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I, hint_sub ⟨by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith, by
      change 0 < ((e (c 0) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.add_im, him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im, Complex.I_re]
      linarith⟩⟩
    hB hBo hc hτ₁.1 (by linarith) hG' hfr0 hfr1
    (fun τ hτ => hint_sub ⟨hVball _ (hτs τ ⟨hτ.1.le, hτ.2⟩), hpos τ ⟨hτ.1, hτ.2.le⟩⟩) hseg
    hT₀.isClosed (⟨le_rfl, hτ₁.1.le⟩ : (0 : ℝ) ∈ Icc 0 τ₁) (by
      rintro x ⟨hxT, hxL⟩
      by_contra hne
      exact hGN x (hG' hxL) ⟨Or.inl hxT, hne⟩)
  exact ⟨τ₁, ⟨hτ₁.1, hτπ⟩, hpush.mono fun y hy _ hyT => ⟨hy, fun h => hyT (h ▸ hcT)⟩⟩

/-- A point of `T₀` on the circle which a half-planar chart maps to the boundary line, all
points of the circle off `T₀` having planar charts, has a neighbourhood whose points on the
circle, off `T₀`, are moved out of the disc by pushes which fix `T₀`. -/
theorem IsDisk.exists_hasPush_of_halfChart [T2Space S] (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hT₀ : T₀.Finite) {x : S} (hx : x ∈ C) (hxT : x ∈ T₀)
    (hpl : ∀ y ∈ C, y ∉ T₀ → ∃ e' : OpenPartialHomeomorph S ℂ, y ∈ e'.source)
    (e : OpenPartialHomeomorph S halfPlane) (hxe : x ∈ e.source) (him : (e x : ℂ).im = 0) :
    ∃ U ∈ 𝓝 x, HasPush T₀ B C U := by
  obtain ⟨c, hc, rfl⟩ := hB.exists_isCircleParam hx
  obtain ⟨τ₁, hτ₁, h₁⟩ := hB.exists_hasPush_of_halfChart_aux hBo hT₀ hc hxT hpl e hxe him
  obtain ⟨τ₂, hτ₂, h₂⟩ := hB.exists_hasPush_of_halfChart_aux hBo hT₀ hc.neg
    (by simpa using hxT) hpl e (by simpa using hxe) (by simpa using him)
  have hπ := Real.pi_pos
  have hβ : τ₁ < -τ₂ + 2 * π := by linarith [hτ₂.2, hτ₁.2]
  refine ⟨(c '' Icc τ₁ (-τ₂ + 2 * π))ᶜ,
    (isCompact_Icc.image hc.continuous).isClosed.isOpen_compl.mem_nhds ?_,
    (h₁.union h₂).mono fun y' hy'U hy'C hy'T => ?_⟩
  · rintro ⟨τ, hτ, h⟩
    have h1 := hc.eq_of_abs_sub_lt h (abs_lt.2
      ⟨by linarith [hτ.1, hτ₁.1], by linarith [hτ.2, hτ₂.1]⟩)
    linarith [hτ.1, hτ₁.1]
  · rcases hc.subset_union hβ.le hy'C with ⟨τ, hτ, rfl⟩ | h
    · rcases lt_trichotomy τ 0 with h0 | h0 | h0
      · exact Or.inr ⟨-τ, ⟨by linarith, by linarith [hτ.1]⟩, by simp⟩
      · exact absurd (h0 ▸ hxT) hy'T
      · exact Or.inl ⟨τ, ⟨h0, hτ.2⟩, rfl⟩
    · exact absurd h hy'U

/-! ### The theorem -/

/-- **Thickening a disc.**  Let `B` be a closed disc with boundary circle `C` and open interior
in a Hausdorff space `S` with finitely many marked points, and `F` a finite set of points of
`C`, the corners.  If the points of `C` off the corners are not marked and have planar charts of
`S`, and the corners have planar or half-planar charts of `S`, then `B` lies in a closed disc
`D` with open interior whose boundary circle meets `C` exactly in the corners, and all marked
points of `D` lie in `B`. -/
theorem IsDisk.exists_thickening [T2Space S] {M F : Set S} (hM : M.Finite) (hB : IsDisk B C)
    (hBo : IsOpen (B \ C)) (hF : F.Finite) (hFC : F ⊆ C)
    (hflat : ∀ x ∈ C, x ∉ F → x ∉ M ∧ ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source)
    (hcorner : ∀ x ∈ F, (∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) ∨
      ∃ e : OpenPartialHomeomorph S halfPlane, x ∈ e.source) :
    ∃ D C' : Set S, IsDisk D C' ∧ IsOpen (D \ C') ∧ B ⊆ D ∧ C ∩ C' = F ∧ D ∩ M ⊆ B := by
  have hT₀ : (F ∪ M).Finite := hF.union hM
  have hCB : C ⊆ B := by
    obtain ⟨f, -, rfl, rfl⟩ := hB
    exact image_subset_range _ _
  have hpl : ∀ y ∈ C, y ∉ F ∪ M → ∃ e' : OpenPartialHomeomorph S ℂ, y ∈ e'.source :=
    fun y hy hyT => (hflat y hy fun h => hyT (Or.inl h)).2
  have hloc : ∀ y ∈ C, ∃ t ∈ 𝓝[C] y, HasPush (F ∪ M) B C t := by
    intro y hy
    by_cases hpy : ∃ e : OpenPartialHomeomorph S ℂ, y ∈ e.source
    · obtain ⟨e, he⟩ := hpy
      obtain ⟨U, hU, hpush⟩ := hB.exists_hasPush_of_chart hBo hT₀ hy e he
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hpush⟩
    · have hyF : y ∈ F := by
        by_contra h
        exact hpy (hflat y hy h).2
      rcases hcorner y hyF with h | ⟨e, he⟩
      · exact absurd h hpy
      · have him : (e y : ℂ).im = 0 := by
          by_contra hne
          have hpos : 0 < (e y : ℂ).im := lt_of_le_of_ne (e y).2 (Ne.symm hne)
          exact hpy ⟨e.trans upperChart, he, hpos⟩
        obtain ⟨U, hU, hpush⟩ := hB.exists_hasPush_of_halfChart hBo hT₀ hy (Or.inl hyF) hpl e
          he him
        exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hpush⟩
  obtain ⟨h, h1, h2, -, h4⟩ := hB.isCompact_circle.induction_on (p := HasPush (F ∪ M) B C)
    hasPush_empty (fun s t hst h => h.mono fun y hy _ _ => hst hy) (fun s t hs ht => hs.union ht)
    hloc
  refine ⟨h '' B, h '' C, hB.image h, ?_, h2, ?_, ?_⟩
  · rw [← image_sdiff h.injective]
    exact h.isOpenMap _ hBo
  · ext y
    constructor
    · rintro ⟨hyC, c', hc', rfl⟩
      by_contra hyF
      by_cases hc'F : c' ∈ F
      · exact hyF (by rw [h1 c' (Or.inl hc'F)]; exact hc'F)
      · exact h4 c' hc' hc' (fun hT => hT.elim hc'F (hflat c' hc' hc'F).1) (hCB hyC)
    · intro hyF
      exact ⟨hFC hyF, y, hFC hyF, h1 y (Or.inl hyF)⟩
  · rintro _ ⟨⟨b, hb, rfl⟩, hm⟩
    have e := h.injective (h1 (h b) (Or.inr hm))
    rw [e]
    exact hb

end MarkedSurface
