import Canon.Lemmas.MarkedSurface.Parallel.BridgeRegion
import Canon.Lemmas.MarkedSurface.Parallel.RectangleParam

/-!
# The bridge between two strip ends in the plane

Two disjoint strips in the plane, the second further along the real axis than the first, are
joined by a *bridge*: a map of the rectangle `[0, 1] × [-1, 1]` that is continuous and
injective, runs along the segment of the real axis between the two strip ends, and has the end
edge of the first strip as its left edge and the end edge of the second strip as its right
edge, once the two strips are made thin enough.

* `MarkedSurface.exists_bridge_of`: the bridge, from the Jordan cell between the two strip ends
  and from the parametrisation of a Jordan cell with a crosscut by a rectangle, both taken as
  hypotheses.
* `MarkedSurface.exists_bridge`: the bridge, inside a given neighbourhood of the segment.
-/

open Set

namespace MarkedSurface

/-- **The bridge between two strip ends in the plane**, for every small enough thinning `η` of
the two strips, from

* `hR`: a Jordan cell between the right end of the strip `ψ₀` and the left end of the strip
  `ψ₂`, inside `Ω`, of which the segment of the real axis between the two ends is a crosscut and
  which meets the two thinned strips exactly in their end edges;
* `hQ`: a Jordan cell with a crosscut is parametrised by the rectangle `[0, 1] × [-1, 1]`, with
  prescribed maps of the left edge, of the right edge and of the axis.

The left edge is `y ↦ ψ₀ (1, η y)`, the right edge `y ↦ ψ₂ (0, η y)`, and the axis is mapped
affinely onto the segment. -/
theorem exists_bridge_of {ψ₀ ψ₂ : ℝ × ℝ → ℂ} {Ω : Set ℂ} (h₀ : IsPlaneStrip ψ₀)
    (h₂ : IsPlaneStrip ψ₂) (hlt : (ψ₀ (1, 0)).re < (ψ₂ (0, 0)).re)
    (hd : Disjoint (ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1)) (ψ₂ '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hR : ∃ J J₁ J₂ : Set ℂ,
      Jordan.IsCut J J₁ J₂ ((fun x : ℝ => (x : ℂ)) '' Icc (ψ₀ (1, 0)).re (ψ₂ (0, 0)).re)
        (ψ₀ (1, 0)) (ψ₂ (0, 0)) ∧
      Jordan.cell J ⊆ Ω ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioc 0 η₀,
        (fun y : ℝ => ψ₀ (1, η * y)) '' Icc 0 1 ⊆ J₁ ∧
        (fun y : ℝ => ψ₀ (1, η * y)) '' Icc (-1) 0 ⊆ J₂ ∧
        (fun y : ℝ => ψ₂ (0, η * y)) '' Icc 0 1 ⊆ J₁ ∧
        (fun y : ℝ => ψ₂ (0, η * y)) '' Icc (-1) 0 ⊆ J₂ ∧
        Jordan.cell J ∩ ψ₀ '' (Icc 0 1 ×ˢ Icc (-η) η) = ψ₀ '' ({1} ×ˢ Icc (-η) η) ∧
        Jordan.cell J ∩ ψ₂ '' (Icc 0 1 ×ˢ Icc (-η) η) = ψ₂ '' ({0} ×ˢ Icc (-η) η))
    (hQ : ∀ {J J₁ J₂ A : Set ℂ} {a b : ℂ}, Jordan.IsCut J J₁ J₂ A a b → ∀ {ℓ r α : ℝ → ℂ},
      ContinuousOn ℓ (Icc (-1) 1) → InjOn ℓ (Icc (-1) 1) →
      ℓ '' Icc 0 1 ⊆ J₁ → ℓ '' Icc (-1) 0 ⊆ J₂ → ℓ 0 = a →
      ContinuousOn r (Icc (-1) 1) → InjOn r (Icc (-1) 1) →
      r '' Icc 0 1 ⊆ J₁ → r '' Icc (-1) 0 ⊆ J₂ → r 0 = b →
      Disjoint (ℓ '' Icc (-1) 1) (r '' Icc (-1) 1) →
      ContinuousOn α (Icc 0 1) → InjOn α (Icc 0 1) → α '' Icc 0 1 = A → α 0 = a → α 1 = b →
      ∃ Ψ : ℝ × ℝ → ℂ, ContinuousOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        InjOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) = Jordan.cell J ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, Ψ (0, y) = ℓ y ∧ Ψ (1, y) = r y) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, Ψ (t, 0) = α t) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioc 0 η₀, ∃ Ψ : ℝ × ℝ → ℂ,
      ContinuousOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧ InjOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, Ψ (0, y) = ψ₀ (1, η * y) ∧ Ψ (1, y) = ψ₂ (0, η * y)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Ψ (t, 0) = (((1 - t) * (ψ₀ (1, 0)).re + t * (ψ₂ (0, 0)).re : ℝ) : ℂ)) ∧
      Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ Ω ∧
      Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ ψ₀ '' (Icc 0 1 ×ˢ Icc (-η) η) =
        ψ₀ '' ({1} ×ˢ Icc (-η) η) ∧
      Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ ψ₂ '' (Icc 0 1 ×ˢ Icc (-η) η) =
        ψ₂ '' ({0} ×ˢ Icc (-η) η) := by
  obtain ⟨J, J₁, J₂, hcut, hJΩ, η₀, hη₀, hη₀1, hη⟩ := hR
  refine ⟨η₀, hη₀, hη₀1, fun η hηm => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hη η hηm
  have hη0 : 0 < η := hηm.1
  have hη1 : η ≤ 1 := hηm.2.trans hη₀1
  have hmap : ∀ y ∈ Icc (-1 : ℝ) 1, η * y ∈ Icc (-1 : ℝ) 1 := fun y hy =>
    ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩
  have hm₁ : ∀ y ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), η * y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun y hy => ⟨right_mem_Icc.2 zero_le_one, hmap y hy⟩
  have hm₀ : ∀ y ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), η * y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun y hy => ⟨left_mem_Icc.2 zero_le_one, hmap y hy⟩
  have hx₀ : ψ₀ (1, 0) = (((ψ₀ (1, 0)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [h₀.im_eq_zero (right_mem_Icc.2 zero_le_one)])
  have hx₂ : ψ₂ (0, 0) = (((ψ₂ (0, 0)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [h₂.im_eq_zero (left_mem_Icc.2 zero_le_one)])
  have hℓ : ContinuousOn (fun y : ℝ => ψ₀ (1, η * y)) (Icc (-1) 1) :=
    h₀.continuousOn.comp (f := fun y : ℝ => ((1 : ℝ), η * y)) (by fun_prop) hm₁
  have hr : ContinuousOn (fun y : ℝ => ψ₂ (0, η * y)) (Icc (-1) 1) :=
    h₂.continuousOn.comp (f := fun y : ℝ => ((0 : ℝ), η * y)) (by fun_prop) hm₀
  have hℓi : InjOn (fun y : ℝ => ψ₀ (1, η * y)) (Icc (-1) 1) := fun y hy y' hy' e =>
    mul_left_cancel₀ hη0.ne' (congrArg Prod.snd (h₀.injOn (hm₁ y hy) (hm₁ y' hy') e))
  have hri : InjOn (fun y : ℝ => ψ₂ (0, η * y)) (Icc (-1) 1) := fun y hy y' hy' e =>
    mul_left_cancel₀ hη0.ne' (congrArg Prod.snd (h₂.injOn (hm₀ y hy) (hm₀ y' hy') e))
  have hd' : Disjoint ((fun y : ℝ => ψ₀ (1, η * y)) '' Icc (-1) 1)
      ((fun y : ℝ => ψ₂ (0, η * y)) '' Icc (-1) 1) := by
    refine hd.mono ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hm₁ y hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hm₀ y hy, rfl⟩
  have hα : ContinuousOn
      (fun t : ℝ => (((1 - t) * (ψ₀ (1, 0)).re + t * (ψ₂ (0, 0)).re : ℝ) : ℂ)) (Icc 0 1) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
  have hαi : InjOn
      (fun t : ℝ => (((1 - t) * (ψ₀ (1, 0)).re + t * (ψ₂ (0, 0)).re : ℝ) : ℂ)) (Icc 0 1) := by
    intro s _ t _ e
    have e' : (1 - s) * (ψ₀ (1, 0)).re + s * (ψ₂ (0, 0)).re =
        (1 - t) * (ψ₀ (1, 0)).re + t * (ψ₂ (0, 0)).re := Complex.ofReal_injective e
    have h : (s - t) * ((ψ₂ (0, 0)).re - (ψ₀ (1, 0)).re) = 0 := by linear_combination e'
    rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (sub_pos.2 hlt).ne'
  have hαA : (fun t : ℝ => (((1 - t) * (ψ₀ (1, 0)).re + t * (ψ₂ (0, 0)).re : ℝ) : ℂ)) '' Icc 0 1
      = (fun x : ℝ => (x : ℂ)) '' Icc (ψ₀ (1, 0)).re (ψ₂ (0, 0)).re := by
    have hpos : 0 < (ψ₂ (0, 0)).re - (ψ₀ (1, 0)).re := sub_pos.2 hlt
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x - (ψ₀ (1, 0)).re) / ((ψ₂ (0, 0)).re - (ψ₀ (1, 0)).re),
        ⟨div_nonneg (sub_nonneg.2 hx.1) hpos.le, (div_le_one hpos).2 (by linarith [hx.2])⟩, ?_⟩
      show (((1 - (x - (ψ₀ (1, 0)).re) / ((ψ₂ (0, 0)).re - (ψ₀ (1, 0)).re)) * (ψ₀ (1, 0)).re +
        (x - (ψ₀ (1, 0)).re) / ((ψ₂ (0, 0)).re - (ψ₀ (1, 0)).re) * (ψ₂ (0, 0)).re : ℝ) : ℂ) = x
      congr 1
      field_simp
      ring
  obtain ⟨Ψ, hΨc, hΨi, hΨim, hΨe, hΨa⟩ := hQ hcut hℓ hℓi h1 h2
    (show ψ₀ (1, η * 0) = ψ₀ (1, 0) by rw [mul_zero]) hr hri h3 h4
    (show ψ₂ (0, η * 0) = ψ₂ (0, 0) by rw [mul_zero]) hd' hα hαi hαA
    (show (((1 - 0) * (ψ₀ (1, 0)).re + 0 * (ψ₂ (0, 0)).re : ℝ) : ℂ) = ψ₀ (1, 0) by
      rw [sub_zero, one_mul, zero_mul, add_zero]
      exact hx₀.symm)
    (show (((1 - 1) * (ψ₀ (1, 0)).re + 1 * (ψ₂ (0, 0)).re : ℝ) : ℂ) = ψ₂ (0, 0) by
      rw [sub_self, zero_mul, one_mul, zero_add]
      exact hx₂.symm)
  refine ⟨Ψ, hΨc, hΨi, hΨe, hΨa, ?_, ?_, ?_⟩
  · rw [hΨim]
    exact hJΩ
  · rw [hΨim]
    exact h5
  · rw [hΨim]
    exact h6

/-- **The bridge between two strip ends in the plane.**  Let `ψ₀` and `ψ₂` be disjoint strips
in the plane, the second further along the real axis than the first, and `Ω` an open set round
the segment of the axis between the right end of `ψ₀` and the left end of `ψ₂`.  For every
small enough thinning `η` of the two strips there is a continuous injective map of the rectangle
`[0, 1] × [-1, 1]` into `Ω` with left edge `y ↦ ψ₀ (1, η y)` and right edge `y ↦ ψ₂ (0, η y)`,
which maps the axis affinely onto the segment and meets the thinned strips exactly in these two
edges. -/
theorem exists_bridge {ψ₀ ψ₂ : ℝ × ℝ → ℂ} {Ω : Set ℂ} (h₀ : IsPlaneStrip ψ₀)
    (h₂ : IsPlaneStrip ψ₂) (hlt : (ψ₀ (1, 0)).re < (ψ₂ (0, 0)).re)
    (hd : Disjoint (ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1)) (ψ₂ '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hΩ : IsOpen Ω)
    (hseg : ∀ x : ℝ, (ψ₀ (1, 0)).re ≤ x → x ≤ (ψ₂ (0, 0)).re → (x : ℂ) ∈ Ω) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioc 0 η₀, ∃ Ψ : ℝ × ℝ → ℂ,
      ContinuousOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧ InjOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, Ψ (0, y) = ψ₀ (1, η * y) ∧ Ψ (1, y) = ψ₂ (0, η * y)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Ψ (t, 0) = (((1 - t) * (ψ₀ (1, 0)).re + t * (ψ₂ (0, 0)).re : ℝ) : ℂ)) ∧
      Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ Ω ∧
      Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ ψ₀ '' (Icc 0 1 ×ˢ Icc (-η) η) =
        ψ₀ '' ({1} ×ˢ Icc (-η) η) ∧
      Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ ψ₂ '' (Icc 0 1 ×ˢ Icc (-η) η) =
        ψ₂ '' ({0} ×ˢ Icc (-η) η) :=
  exists_bridge_of h₀ h₂ hlt hd (exists_bridge_region h₀ h₂ hlt hd hΩ hseg)
    Jordan.IsCut.exists_rectangle_param

end MarkedSurface
