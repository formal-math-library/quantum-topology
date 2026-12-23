/-
The labelled Markov theorem for polygonal links: a stabilisation in the half-planes of the axis.
-/
import Canon.Lemmas.Braid.ConfLoop.FingerBefore
import Canon.Lemmas.Braid.ConfLoop.LabelledFinger
import Canon.Lemmas.PLMarkov.Mirror

/-!
# A stabilisation in the half-planes bounded by the axis

A stabilisation of a positive polygonal link replaces an edge `A B` by `A C`, `C B` across a free
triangle (the move triangle) and then the negative edge `C B` by a tooth `C D`, `D B`; the axis
pierces the triangle of the tooth in a point `Q`.  The labelled braids of the two links are
compared in the half-planes bounded by the axis.  This file holds the facts about the sections
of the two triangles and of the tetrahedron `Q A C B` by such a half-plane, in the coordinates
(distance from the axis, height) of the half-plane, and derives from them and the finger lemma
that a stabilisation of polygonal links is a stabilisation of labelled braids.

* `Braid.exists_of_cyl_mem_segment`: a point of a segment in a half-plane, in coordinates.
* `Braid.tetrahedron`, `Braid.slice_inside`, `Braid.slice_outside`: the section of the tetrahedron
  `Q A C B` is the triangle spanned by `Q` and the points of the edges `A C` and `B C`.
* `Braid.slice_det_ne_zero`, `Braid.slice_ray`: when `A` is off the plane of the tooth, the
  section of the move triangle is not on a ray from `Q` in the plane of the tooth.
* `Braid.slice_collinear`: when `A` is in the plane of the tooth, the base of the tooth lies
  between `Q` and the edge `A C`.
* `Braid.coeff_neg_of_tooth_right`: in that case `A` lies beyond the base of the tooth.
* `Braid.exists_cyl_of_cross2`: the polar angles of the corners of a triangle move whose second
  edge runs clockwise increase in the order `A`, `B`, `C`, within a half turn.
* `Braid.IsStrands.exists_forall_mem_segment_after`: the strand through the starting point of a
  counterclockwise edge stays on the edge for a while.
* `Braid.lStabEquiv_of_isRightStab`: the labelled holonomy of the strands after a stabilisation
  is, up to conjugation, one labelled stabilisation of that of the strands before.
* `Braid.LBraidsStabEquiv.of_stab`: a triangle move followed by a tooth stabilises the labelled
  braid of a positive embedded polygonal link once.
* `Braid.LBraidsMarkovEquiv.of_stab`: a triangle move followed by a tooth relates positive
  embedded polygonal links with labelled Markov equivalent labelled braids.
-/

open PolyLink Real Set

namespace Braid

/-! ### Coordinates with respect to a half-plane -/

/-- The signed distance from a vertical plane through the axis is additive. -/
theorem turn_add (X Y : R3) (θ : ℝ) : turn (X + Y) θ = turn X θ + turn Y θ := by
  simp only [turn, PiLp.add_apply]
  ring

/-- The signed distance from a vertical plane through the axis of a difference. -/
theorem turn_sub (X Y : R3) (θ : ℝ) : turn (X - Y) θ = turn X θ - turn Y θ := by
  simp only [turn, PiLp.sub_apply]
  ring

/-- The signed distance from a vertical plane through the axis is homogeneous. -/
theorem turn_smul (c : ℝ) (X : R3) (θ : ℝ) : turn (c • X) θ = c * turn X θ := by
  simp only [turn, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The coordinate along a horizontal direction is additive. -/
theorem along_add (X Y : R3) (θ : ℝ) : along (X + Y) θ = along X θ + along Y θ := by
  simp only [along, PiLp.add_apply]
  ring

/-- The coordinate along a horizontal direction of a difference. -/
theorem along_sub (X Y : R3) (θ : ℝ) : along (X - Y) θ = along X θ - along Y θ := by
  simp only [along, PiLp.sub_apply]
  ring

/-- The coordinate along a horizontal direction is homogeneous. -/
theorem along_smul (c : ℝ) (X : R3) (θ : ℝ) : along (c • X) θ = c * along X θ := by
  simp only [along, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The points of the axis lie in every vertical plane through the axis. -/
theorem turn_axisPt (q θ : ℝ) : turn (axisPt q) θ = 0 := by
  simp [turn]

/-- The points of the axis have no horizontal coordinate. -/
theorem along_axisPt (q θ : ℝ) : along (axisPt q) θ = 0 := by
  simp [along]

/-- A point of the half-plane at the angle `θ` lies in the vertical plane at this angle. -/
theorem turn_cyl_self (p : ℝ × ℝ) (θ : ℝ) : turn (ClosedBraid.cyl p θ) θ = 0 := by
  rw [turn_cyl]
  simp

/-- The horizontal coordinate of a point of the half-plane at the angle `θ` along this angle is
its distance from the axis. -/
theorem along_cyl_self (p : ℝ × ℝ) (θ : ℝ) : along (ClosedBraid.cyl p θ) θ = p.1 := by
  rw [along_cyl]
  simp

/-- A point of a segment in the half-plane at the angle `ψ`, in the coordinates of the
half-plane. -/
theorem exists_of_cyl_mem_segment {U V : R3} {ρ ζ ψ : ℝ}
    (h : ClosedBraid.cyl (ρ, ζ) ψ ∈ segment ℝ U V) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ClosedBraid.cyl (ρ, ζ) ψ = U + s • (V - U) ∧
      (1 - s) * turn U ψ + s * turn V ψ = 0 ∧ ρ = (1 - s) * along U ψ + s * along V ψ ∧
      ζ = (1 - s) * U 2 + s * V 2 := by
  obtain ⟨s, hs0, hs1, hs⟩ := mem_segment_iff.1 h
  refine ⟨s, hs0, hs1, hs, ?_, ?_, ?_⟩
  · have := congrArg (fun X => turn X ψ) hs
    simp only [turn_cyl_self, turn_add, turn_smul, turn_sub] at this
    linarith
  · have := congrArg (fun X => along X ψ) hs
    simp only [along_cyl_self, along_add, along_smul, along_sub] at this
    linarith
  · have := congrArg (fun X : R3 => X 2) hs
    have h2 : (ClosedBraid.cyl (ρ, ζ) ψ) 2 = ζ := rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
    rw [h2] at this
    linarith

/-- Two vectors whose horizontal parts are linearly independent: a combination of them with
vanishing horizontal part is trivial. -/
theorem eq_zero_of_smul_add_smul {u v W : R3} {a b : ℝ} (hκ : cross2 u v ≠ 0)
    (h : W = a • u + b • v) (h0 : W 0 = 0) (h1 : W 1 = 0) : a = 0 ∧ b = 0 := by
  have e0 : a * u 0 + b * v 0 = 0 := by
    have := congrArg (fun X : R3 => X 0) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have e1 : a * u 1 + b * v 1 = 0 := by
    have := congrArg (fun X : R3 => X 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have ha : a * cross2 u v = 0 := by
    simp only [cross2]
    linear_combination (v 1) * e0 - (v 0) * e1
  have hb : b * cross2 u v = 0 := by
    simp only [cross2]
    linear_combination (u 0) * e1 - (u 1) * e0
  exact ⟨(mul_eq_zero.1 ha).resolve_right hκ, (mul_eq_zero.1 hb).resolve_right hκ⟩

/-- The solid tetrahedron with the vertices `Q`, `A`, `C`, `B`. -/
def tetrahedron (Q A C B : R3) : Set R3 :=
  {y | ∃ α β γ δ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + β + γ + δ = 1 ∧
    y = α • Q + β • A + γ • C + δ • B}

/-- **The section of a tetrahedron.**  The tetrahedron with one vertex on the axis and the
vertices `A`, `C`, `B`, where `C` is off the vertical plane at the angle `ψ`: a point of the
tetrahedron in the half-plane at the angle `ψ` lies in the triangle spanned, in this half-plane,
by the axis point and the points of the edges `A C` and `B C`. -/
theorem slice_inside {A B C : R3} {q ψ ρx ζx ρ ζ ρy ζy : ℝ} (hC : turn C ψ ≠ 0)
    (hx : ClosedBraid.cyl (ρx, ζx) ψ ∈ segment ℝ A C)
    (hp : ClosedBraid.cyl (ρ, ζ) ψ ∈ segment ℝ B C)
    (hy : ClosedBraid.cyl (ρy, ζy) ψ ∈ tetrahedron (axisPt q) A C B) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ ρy = u * ρx + v * ρ ∧
      ζy - q = u * (ζx - q) + v * (ζ - q) := by
  obtain ⟨s, hs0, hs1, -, τx, ax, zx⟩ := exists_of_cyl_mem_segment hx
  obtain ⟨t, ht0, ht1, -, τp, ap, zp⟩ := exists_of_cyl_mem_segment hp
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hsum, hy⟩ := hy
  have τy : β * turn A ψ + γ * turn C ψ + δ * turn B ψ = 0 := by
    have := congrArg (fun X => turn X ψ) hy
    simp only [turn_cyl_self, turn_add, turn_smul, turn_axisPt] at this
    linarith
  have ay : ρy = β * along A ψ + γ * along C ψ + δ * along B ψ := by
    have := congrArg (fun X => along X ψ) hy
    simp only [along_cyl_self, along_add, along_smul, along_axisPt] at this
    linarith
  have zy : ζy = α * q + β * A 2 + γ * C 2 + δ * B 2 := by
    have := congrArg (fun X : R3 => X 2) hy
    have h2 : (ClosedBraid.cyl (ρy, ζy) ψ) 2 = ζy := rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axisPt_two] at this
    rw [h2] at this
    linarith
  have hs : 0 < 1 - s := by
    rcases hs1.eq_or_lt with h | h
    · exfalso
      apply hC
      rw [h] at τx
      linarith
    · linarith
  have ht : 0 < 1 - t := by
    rcases ht1.eq_or_lt with h | h
    · exfalso
      apply hC
      rw [h] at τp
      linarith
    · linarith
  obtain ⟨u, hu0, e1⟩ : ∃ u : ℝ, 0 ≤ u ∧ u * (1 - s) = β :=
    ⟨β / (1 - s), div_nonneg hβ hs.le, div_mul_cancel₀ _ hs.ne'⟩
  obtain ⟨v, hv0, e2⟩ : ∃ v : ℝ, 0 ≤ v ∧ v * (1 - t) = δ :=
    ⟨δ / (1 - t), div_nonneg hδ ht.le, div_mul_cancel₀ _ ht.ne'⟩
  have e3 : u * s + v * t = γ := by
    have : (u * s + v * t - γ) * turn C ψ = 0 := by
      linear_combination u * τx + v * τp - τy - turn A ψ * e1 - turn B ψ * e2
    linarith [(mul_eq_zero.1 this).resolve_right hC]
  refine ⟨u, v, hu0, hv0, ?_, ?_, ?_⟩
  · have : u + v = β + γ + δ := by linear_combination e1 + e2 + e3
    linarith
  · linear_combination ay - u * ax - v * ap - along A ψ * e1 - along B ψ * e2 - along C ψ * e3
  · linear_combination zy - u * zx - v * zp - A 2 * e1 - C 2 * e3 - B 2 * e2 + q * hsum +
      q * (e1 + e2 + e3)

/-- A point of the triangle spanned, in the half-plane at the angle `ψ`, by the axis point and
points of the edges `A C` and `B C` lies in the tetrahedron. -/
theorem slice_outside {A B C : R3} {q ψ ρx ζx ρ ζ ρy ζy u v : ℝ}
    (hx : ClosedBraid.cyl (ρx, ζx) ψ ∈ segment ℝ A C)
    (hp : ClosedBraid.cyl (ρ, ζ) ψ ∈ segment ℝ B C)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) (h1 : ρy = u * ρx + v * ρ)
    (h2 : ζy - q = u * (ζx - q) + v * (ζ - q)) :
    ClosedBraid.cyl (ρy, ζy) ψ ∈ tetrahedron (axisPt q) A C B := by
  obtain ⟨s, hs0, hs1, hxs, -, -, -⟩ := exists_of_cyl_mem_segment hx
  obtain ⟨t, ht0, ht1, hpt, -, -, -⟩ := exists_of_cyl_mem_segment hp
  have key : ClosedBraid.cyl (ρy, ζy) ψ = (1 - u - v) • axisPt q +
      u • ClosedBraid.cyl (ρx, ζx) ψ + v • ClosedBraid.cyl (ρ, ζ) ψ := by
    ext i
    fin_cases i
    · simp [ClosedBraid.cyl, h1]
      ring
    · simp [ClosedBraid.cyl, h1]
      ring
    · simp [ClosedBraid.cyl]
      linarith
  refine ⟨1 - u - v, u * (1 - s), u * s + v * t, v * (1 - t), by linarith,
    mul_nonneg hu (by linarith), by positivity, mul_nonneg hv (by linarith), by ring, ?_⟩
  rw [key, hxs, hpt]
  module

/-- The point `A` off the plane through `C`, `B`, `D` that contains the axis point: in a
half-plane that does not contain `C`, the axis point and the points of the edges `A C` and `B C`
are not collinear. -/
theorem slice_det_ne_zero {A B C D : R3} {q β γ ψ ρx ζx ρ ζ : ℝ}
    (hQ : axisPt q = C + β • (B - C) + γ • (D - C))
    (hA : ∀ a b : ℝ, A - C ≠ a • (B - C) + b • (D - C)) (hC : turn C ψ ≠ 0) (hρ : ρ ≠ 0)
    (hx : ClosedBraid.cyl (ρx, ζx) ψ ∈ segment ℝ A C)
    (hp : ClosedBraid.cyl (ρ, ζ) ψ ∈ segment ℝ B C) :
    ρx * (ζ - q) - (ζx - q) * ρ ≠ 0 := by
  intro hdet
  obtain ⟨s, hs0, hs1, hxs, τx, -, -⟩ := exists_of_cyl_mem_segment hx
  obtain ⟨t, ht0, ht1, hpt, -, -, -⟩ := exists_of_cyl_mem_segment hp
  have hs : 1 - s ≠ 0 := by
    intro h
    apply hC
    have : s = 1 := by linarith
    rw [this] at τx
    linarith
  have key : ρ • (ClosedBraid.cyl (ρx, ζx) ψ - axisPt q) =
      ρx • (ClosedBraid.cyl (ρ, ζ) ψ - axisPt q) := by
    ext i
    fin_cases i
    · simp [ClosedBraid.cyl]
      ring
    · simp [ClosedBraid.cyl]
      ring
    · simp [ClosedBraid.cyl]
      linarith
  have h1 : (ρ * (1 - s)) • (A - C) =
      ((ρ - ρx) * β + ρx * (1 - t)) • (B - C) + ((ρ - ρx) * γ) • (D - C) := by
    rw [hxs, hpt, hQ] at key
    linear_combination (norm := module) key
  have hne : ρ * (1 - s) ≠ 0 := mul_ne_zero hρ hs
  apply hA (((ρ - ρx) * β + ρx * (1 - t)) / (ρ * (1 - s))) (((ρ - ρx) * γ) / (ρ * (1 - s)))
  apply smul_right_injective R3 hne
  simp only
  rw [h1, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]

/-- The point `A` off the plane through `C`, `B`, `D` that contains the axis point: in a
half-plane that does not contain `C`, the ray from the axis point through a point of the plane
does not meet the segment between the points of the edges `A C` and `A B`, except possibly in
its end on `A B`. -/
theorem slice_ray {A B C D : R3} {q β γ ψ ρx ζx ρk ζk ρy ζy c s : ℝ}
    (hQ : axisPt q = C + β • (B - C) + γ • (D - C))
    (hA : ∀ a b : ℝ, A - C ≠ a • (B - C) + b • (D - C)) (hC : turn C ψ ≠ 0)
    (hx : ClosedBraid.cyl (ρx, ζx) ψ ∈ segment ℝ A C)
    (hk : ClosedBraid.cyl (ρk, ζk) ψ ∈ segment ℝ A B)
    (hy : ∃ a b : ℝ, ClosedBraid.cyl (ρy, ζy) ψ - C = a • (B - C) + b • (D - C))
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hs : 0 < s)
    (h1 : ρy = s * ((1 - c) * ρx + c * ρk))
    (h2 : ζy - q = s * ((1 - c) * ζx + c * ζk - q)) : False := by
  obtain ⟨s₁, hs₁0, hs₁1, hxs, τx, -, -⟩ := exists_of_cyl_mem_segment hx
  obtain ⟨s₂, hs₂0, hs₂1, hks, -, -, -⟩ := exists_of_cyl_mem_segment hk
  obtain ⟨a, b, hyr⟩ := hy
  have hs₁ : 0 < 1 - s₁ := by
    rcases hs₁1.eq_or_lt with h | h
    · exfalso
      apply hC
      rw [h] at τx
      linarith
    · linarith
  have key : ClosedBraid.cyl (ρy, ζy) ψ - axisPt q =
      s • ((1 - c) • ClosedBraid.cyl (ρx, ζx) ψ + c • ClosedBraid.cyl (ρk, ζk) ψ - axisPt q) := by
    ext i
    fin_cases i
    · simp [ClosedBraid.cyl, h1]
      ring
    · simp [ClosedBraid.cyl, h1]
      ring
    · simp [ClosedBraid.cyl]
      linarith
  have hμ : 0 < (1 - c) * (1 - s₁) + c * (1 - s₂) :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) hs₁) (mul_nonneg hc0 (by linarith))
  have h3 : (s * ((1 - c) * (1 - s₁) + c * (1 - s₂))) • (A - C) =
      (a + (s - 1) * β - s * c * s₂) • (B - C) + (b + (s - 1) * γ) • (D - C) := by
    rw [hxs, hks, hQ] at key
    linear_combination (norm := module) (-1 : ℝ) • key + hyr
  have hne : s * ((1 - c) * (1 - s₁) + c * (1 - s₂)) ≠ 0 := (mul_pos hs hμ).ne'
  apply hA ((a + (s - 1) * β - s * c * s₂) / (s * ((1 - c) * (1 - s₁) + c * (1 - s₂))))
    ((b + (s - 1) * γ) / (s * ((1 - c) * (1 - s₁) + c * (1 - s₂))))
  apply smul_right_injective R3 hne
  simp only
  rw [h3, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]

/-- The point `A` in the plane through `C`, `B`, `D` that contains the axis point, not on the
side of `D` of the line `C B`: in every half-plane the point of the edge `B C` lies between the
axis point and the point of the edge `A C`. -/
theorem slice_collinear {A B C D : R3} {q β γ a b ψ ρx ζx ρ ζ : ℝ}
    (hκ : cross2 (B - C) (D - C) ≠ 0)
    (hQ : axisPt q = C + β • (B - C) + γ • (D - C)) (hγ : 0 < γ)
    (hA : A - C = a • (B - C) + b • (D - C)) (hb : b ≤ 0) (hρ : 0 ≤ ρ) (hρx : 0 < ρx)
    (hx : ClosedBraid.cyl (ρx, ζx) ψ ∈ segment ℝ A C)
    (hp : ClosedBraid.cyl (ρ, ζ) ψ ∈ segment ℝ B C) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ρ = c * ρx ∧ ζ - q = c * (ζx - q) := by
  obtain ⟨s, hs0, hs1, hxs, -, -, -⟩ := exists_of_cyl_mem_segment hx
  obtain ⟨t, ht0, ht1, hpt, -, -, -⟩ := exists_of_cyl_mem_segment hp
  have hW : ρ • (ClosedBraid.cyl (ρx, ζx) ψ - axisPt q) -
      ρx • (ClosedBraid.cyl (ρ, ζ) ψ - axisPt q) =
      (ρ * (1 - s) * a + (ρx - ρ) * β - ρx * (1 - t)) • (B - C) +
        (ρ * (1 - s) * b + (ρx - ρ) * γ) • (D - C) := by
    rw [hxs, hpt, hQ]
    have hA' : A = C + (a • (B - C) + b • (D - C)) := by
      rw [← hA]
      abel
    rw [hA']
    module
  have h0 : (ρ • (ClosedBraid.cyl (ρx, ζx) ψ - axisPt q) -
      ρx • (ClosedBraid.cyl (ρ, ζ) ψ - axisPt q)) 0 = 0 := by
    simp [ClosedBraid.cyl]
    ring
  have h1 : (ρ • (ClosedBraid.cyl (ρx, ζx) ψ - axisPt q) -
      ρx • (ClosedBraid.cyl (ρ, ζ) ψ - axisPt q)) 1 = 0 := by
    simp [ClosedBraid.cyl]
    ring
  obtain ⟨ha', hb'⟩ := eq_zero_of_smul_add_smul hκ hW h0 h1
  have h2 : ρ * (ζx - q) = ρx * (ζ - q) := by
    have := congrArg (fun X : R3 => X 2) hW
    rw [ha', hb'] at this
    simp [ClosedBraid.cyl] at this
    linarith
  have hle : ρ ≤ ρx := by
    by_contra hlt
    have h3 : (ρx - ρ) * γ < 0 := mul_neg_of_neg_of_pos (by linarith) hγ
    have h4 : ρ * (1 - s) * b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρ (by linarith)) hb
    linarith
  refine ⟨ρ / ρx, div_nonneg hρ hρx.le, (div_le_one hρx).2 hle, (div_mul_cancel₀ _ hρx.ne').symm,
    ?_⟩
  field_simp
  linarith

/-- The horizontal parts of two sides of a triangle that the axis pierces are linearly
independent. -/
theorem cross2_sub_sub_ne_zero {B C D : R3} (hCB : cross2 C B < 0) (hCD : 0 < cross2 C D)
    (hDB : 0 < cross2 D B) : cross2 (B - C) (D - C) ≠ 0 := by
  have h : cross2 (B - C) (D - C) = -cross2 D B + cross2 C B - cross2 C D := by
    simp only [cross2, PiLp.sub_apply]
    ring
  rw [h]
  linarith

/-- A tetrahedron contains the segments from its last vertex to its points. -/
theorem add_smul_sub_mem_tetrahedron {Q A C B y : R3} (hy : y ∈ tetrahedron Q A C B) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : B + t • (y - B) ∈ tetrahedron Q A C B := by
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hsum, rfl⟩ := hy
  refine ⟨t * α, t * β, t * γ, 1 - t + t * δ, by positivity, by positivity, by positivity,
    add_nonneg (by linarith) (by positivity), by linear_combination t * hsum, ?_⟩
  module

section Stab

variable {n : ℕ} {P : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3}

/-- **The move triangle in the plane of the tooth.**  After a triangle move that replaces the
edge `A B` of an embedded link by a positive edge `A C` and a negative edge `C B`, followed by a
tooth on `C B` with the apex `D`: if `A` lies in the plane of the tooth, it lies strictly on the
other side of the line `C B` than `D`. -/
theorem coeff_neg_of_tooth_right (hP : P.Embedded) (hrot : (P i).IsRotated (A :: B :: l))
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) (hAC : 0 < cross2 A C) (hCB : cross2 C B < 0)
    (hCD : 0 < cross2 C D) (hDB : 0 < cross2 D B)
    (hT : ∀ x ∈ triangle C B D, x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
      x ∈ segment ℝ C B)
    {a b : ℝ} (hA : A - C = a • (B - C) + b • (D - C)) : b < 0 := by
  have hAB : A ≠ B := hP.fst_ne_snd (e := (A, B)) (mem_edges_of_isRotated hrot)
  have hAoff : ∀ t : ℝ, A ≠ C + t • (B - C) := ne_line_left_of_ne_line hAB hC
  have hDoff : ∀ t : ℝ, D ≠ C + t • (B - C) := ne_line_of_cross2 hCB.le hCD hDB
  have hCneB : C ≠ B := by
    rintro rfl
    rw [cross2_self] at hCB
    exact lt_irrefl _ hCB
  by_contra hb
  rcases (not_lt.1 hb).eq_or_lt with hb0 | hb0
  · apply hAoff a
    rw [← hb0, zero_smul, add_zero] at hA
    rw [← hA]
    abel
  · -- a common point of the two triangles off the common edge
    obtain ⟨x, ε, hε, hx1, hx2, c₁, hxe⟩ : ∃ (x : R3) (ε : ℝ), 0 < ε ∧ x ∈ triangle A B C ∧
        x ∈ triangle C B D ∧ ∃ c₁ : ℝ, x = C + c₁ • (B - C) + (ε * b) • (D - C) := by
      rcases le_or_gt 0 a with ha | ha
      · have hK : 0 < 1 + a + b := by linarith
        refine ⟨C + (1 / (1 + a + b)) • (A - C), 1 / (1 + a + b), by positivity, ?_, ?_,
          1 / (1 + a + b) * a, ?_⟩
        · refine ⟨1 / (1 + a + b), 0, 1 - 1 / (1 + a + b), by positivity, le_refl _, ?_, by ring,
            by module⟩
          rw [sub_nonneg, div_le_one hK]
          linarith
        · refine ⟨1 - 1 / (1 + a + b) * a - 1 / (1 + a + b) * b, 1 / (1 + a + b) * a,
            1 / (1 + a + b) * b, ?_, by positivity, by positivity, by ring, ?_⟩
          · have : 1 / (1 + a + b) * a + 1 / (1 + a + b) * b = (a + b) / (1 + a + b) := by ring
            rw [sub_sub, this, sub_nonneg, div_le_one hK]
            linarith
          · rw [hA]
            module
        · rw [hA]
          module
      · have hK : 0 < 1 - a + b := by linarith
        refine ⟨C + (1 / (1 - a + b) * b) • (D - C), 1 / (1 - a + b), by positivity, ?_, ?_, 0,
          by module⟩
        · refine ⟨1 / (1 - a + b), 1 / (1 - a + b) * (-a),
            1 - 1 / (1 - a + b) - 1 / (1 - a + b) * (-a), by positivity,
            mul_nonneg (by positivity) (by linarith), ?_, by ring, ?_⟩
          · have : 1 / (1 - a + b) + 1 / (1 - a + b) * (-a) = (1 - a) / (1 - a + b) := by ring
            rw [sub_sub, this, sub_nonneg, div_le_one hK]
            linarith
          · have hA' : A = C + (a • (B - C) + b • (D - C)) := by
              rw [← hA]
              abel
            rw [hA']
            module
        · refine ⟨1 - 1 / (1 - a + b) * b, 0, 1 / (1 - a + b) * b, ?_, le_refl _, by positivity,
            by ring, by module⟩
          have : 1 / (1 - a + b) * b = b / (1 - a + b) := by ring
          rw [this, sub_nonneg, div_le_one hK]
          linarith
    obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1
      (mem_segment_of_mem_triangle_of_mem_tooth_right hP hrot hC hAC hCB hCD hDB hT hx1 hx2)
    have key : (ε * b) • (D - C) + (c₁ - r) • (B - C) = 0 := by
      have : (ε * b) • (D - C) + (c₁ - r) • (B - C) =
          (C + c₁ • (B - C) + (ε * b) • (D - C)) - (C + r • (B - C)) := by module
      rw [this, ← hxe, ← hr, sub_self]
    exact (mul_pos hε hb0).ne' (eq_zero_of_off_line hCneB hDoff key).1

end Stab

/-! ### Polar angles and the strand after a vertex -/

/-- **Polar angles of three points in counterclockwise position.** If `B` and `C` both lie
counterclockwise from `A` (as seen from the vertical axis) and `B` lies clockwise from `C`, then
the three points have polar angles `θA < θB < θC < θA + π`. -/
theorem exists_cyl_of_cross2 {A B C : R3} (hAB : 0 < cross2 A B) (hAC : 0 < cross2 A C)
    (hCB : cross2 C B < 0) :
    ∃ ρA θA ρB θB ρC θC : ℝ, 0 < ρA ∧ 0 < ρB ∧ 0 < ρC ∧ A = ClosedBraid.cyl (ρA, A 2) θA ∧
      B = ClosedBraid.cyl (ρB, B 2) θB ∧ C = ClosedBraid.cyl (ρC, C 2) θC ∧
      θA < θB ∧ θB < θC ∧ θC < θA + π := by
  have hA : A 0 ≠ 0 ∨ A 1 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [cross2, hcon.1, hcon.2] at hAB
    simp at hAB
  obtain ⟨ρA, θA, hρA, hA'⟩ := exists_cyl hA
  obtain ⟨ρB, θB, hρB, hB', hB1, hB2⟩ :=
    exists_cyl_of_cross2_pos (pX := (ρA, A 2)) hρA hA' hAB
  obtain ⟨ρC, θC, hρC, hC', hC1, hC2⟩ :=
    exists_cyl_of_cross2_pos (pX := (ρA, A 2)) hρA hA' hAC
  refine ⟨ρA, θA, ρB, θB, ρC, θC, hρA, hρB, hρC, hA', hB', hC', hB1, ?_, hC2⟩
  by_contra hcon
  rw [not_lt] at hcon
  rw [hC', hB', cross2_cyl] at hCB
  have h1 : 0 ≤ sin (θB - θC) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  exact absurd hCB (not_lt.2 (mul_nonneg (mul_pos hρC hρB).le h1))

/-- **The strand through the starting point of an edge runs along the edge.** If the strand `a`
of a point set passes, at the angle `θB`, through the starting point `B` of an edge `B B'` of the
point set that runs counterclockwise around the axis, then it stays on this edge over an interval
of angles after `θB`. -/
theorem IsStrands.exists_forall_mem_segment_after {m : ℕ} {S : Set R3}
    {r z : Fin (m + 1) → ℝ → ℝ} (h : IsStrands S r z) {B B' : R3} (hBB' : 0 < cross2 B B')
    (hS : segment ℝ B B' ⊆ S) {ρB θB : ℝ} (hρB : 0 < ρB)
    (hB : B = ClosedBraid.cyl (ρB, B 2) θB) {a : Fin (m + 1)} (hr : r a θB = ρB)
    (hz : z a θB = B 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ < π ∧
      ∀ θ ∈ Icc θB (θB + δ), ClosedBraid.cyl (r a θ, z a θ) θ ∈ segment ℝ B B' := by
  -- the polar angle of the end point is less than a half turn after that of the starting point
  obtain ⟨ρ', θ', hρ', hB', h1, h2⟩ :=
    exists_cyl_of_cross2_pos (pX := (ρB, B 2)) (θX := θB) hρB hB hBB'
  have hδ : 0 < θ' - θB := by linarith
  -- on the angles between the two, the edge is in its angular range
  have hrange : ∀ θ ∈ Icc θB θ', 0 ≤ turn B θ ∧ turn B' θ ≤ 0 := by
    intro θ hθ
    constructor
    · rw [hB]
      exact turn_nonneg_of_mem hρB.le hθ.1 (by linarith [hθ.2])
    · rw [hB']
      exact turn_nonpos_of_mem hρ'.le (by linarith [hθ.1]) hθ.2
  obtain ⟨b, hb⟩ := h.exists_edge hBB' hS h1.le hrange
  -- at the angle of the starting point, the point of the edge is the starting point
  have hA0 : turn B θB = 0 := by
    rw [hB, turn_cyl]
    simp
  have hB0 : turn B' θB ≠ 0 := by
    rw [hB']
    exact (turn_neg_of_mem hρ' (by linarith) h1).ne
  have hpt : ClosedBraid.cyl (edgeRadius B B' θB, edgeHeight B B' θB) θB
      = ClosedBraid.cyl (ρB, B 2) θB := by
    rw [cyl_edge_of_turn_left hA0 hB0]
    exact hB
  have hpair := cyl_injective θB hpt
  have hrad : edgeRadius B B' θB = ρB := congrArg Prod.fst hpair
  have hhei : edgeHeight B B' θB = B 2 := congrArg Prod.snd hpair
  -- so the strand along the edge is the strand `a`
  have hba : b = a := by
    have hb0 := hb θB ⟨le_rfl, h1.le⟩
    exact h.injective θB b a (by rw [hb0.1, hrad, hr]) (by rw [hb0.2, hhei, hz])
  subst hba
  refine ⟨θ' - θB, hδ, by linarith, fun θ hθ => ?_⟩
  have hθ' : θ ∈ Icc θB θ' := ⟨hθ.1, by linarith [hθ.2]⟩
  rw [(hb θ hθ').1, (hb θ hθ').2]
  exact cyl_edge_mem_segment hBB' (hrange θ hθ').1 (hrange θ hθ').2

/-! ### The stabilisation -/

section Assembly

variable {n : ℕ} {P : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3}

/-- **A stabilisation of polygonal links stabilises the labelled braid.**  Let a positive
embedded polygonal link be changed by a triangle move across a free triangle `A B C` and a tooth
`C D`, `D B` on the negative edge `C B`, with a positive embedded result, and let the strands of
the two links be labelled by the numbers of the components on which they run.  Then the labelled
holonomy of the strands of the new link, a braid on one strand more, is, up to conjugation, one
stabilisation of the labelled holonomy of the strands of the old link.  The two systems of strands
are compared in the half-planes bounded by the axis: they form a finger, whose tether is the
section of the move triangle, and the three forms of the finger lemma cover the positions of the
edge that follows `B` with respect to the tetrahedron spanned by the move triangle and the point
where the axis pierces the tooth. -/
theorem lStabEquiv_of_isRightStab
    (h : IsRightStab P (Function.update P i (A :: C :: D :: B :: l)) i A B C D l) {m : ℕ}
    {r z : Fin (m + 1) → ℝ → ℝ} {r₂ z₂ : Fin (m + 2) → ℝ → ℝ} {g : BraidGroup (m + 1)}
    {g₂ : BraidGroup (m + 2)} (hS : IsStrands P.carrier r z) (hg : Holonomy r z 0 (2 * π) g)
    (hS₂ : IsStrands (carrier (Function.update P i (A :: C :: D :: B :: l))) r₂ z₂)
    (hg₂ : Holonomy r₂ z₂ 0 (2 * π) g₂) {L : Fin (m + 1) → Fin n} {L₂ : Fin (m + 2) → Fin n}
    (hL : ∀ a θ, ClosedBraid.cyl (r a θ, z a θ) θ ∈ P.componentCarrier (L a))
    (hL₂ : ∀ a θ, ClosedBraid.cyl (r₂ a θ, z₂ a θ) θ ∈
      componentCarrier (Function.update P i (A :: C :: D :: B :: l)) (L₂ a)) :
    LStabEquiv (lbraid r₂ z₂ 0 g₂ L₂) (lbraid r z 0 g L) := by
  have hpi := pi_pos
  obtain ⟨ρA, θA, ρB, θB, ρC, θC, hρA, hρB, hρC, hA, hB, hC, hAB, hBC, hCA⟩ :=
    exists_cyl_of_cross2 h.pos_AB h.pos_AC h.neg_CB
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = θA - π := ⟨_, rfl⟩
  have hφA : φ < θA := by linarith
  have hCφ : θC < φ + 2 * π := by linarith
  obtain ⟨k, X, Y, e, he, hek, heY, hoth, hbef, hkAB, haft, hXAC, hXtooth, hYtooth, hXYr,
      hXYz⟩ :=
    exists_strands_of_tooth' h.embedded h.isRotated h.pos_CD h.pos_DB h.embedded₂ hS hS₂ hρA hρB
      hρC hA hB hC hφA hAB hBC hCφ hCA
  obtain ⟨q, β, γ, hβ, hγ, hβγ, hQ⟩ := exists_axisPt_tooth h.neg_CB h.pos_CD h.pos_DB
  have hBCpos : 0 < cross2 B C := by
    rw [cross2_antisymm C B]
    linarith [h.neg_CB]
  -- the signed distances of `A`, `B`, `C` from the vertical planes
  have tA : ∀ ψ, turn A ψ = ρA * sin (ψ - θA) := fun ψ => by rw [hA, turn_cyl]
  have tB : ∀ ψ, turn B ψ = ρB * sin (ψ - θB) := fun ψ => by rw [hB, turn_cyl]
  have tC : ∀ ψ, turn C ψ = ρC * sin (ψ - θC) := fun ψ => by rw [hC, turn_cyl]
  have tA0 : ∀ ψ, θA ≤ ψ → ψ ≤ θA + π → 0 ≤ turn A ψ := fun ψ h1 h2 => by
    rw [tA]
    exact mul_nonneg hρA.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have tB0 : ∀ ψ, θB ≤ ψ → ψ ≤ θB + π → 0 ≤ turn B ψ := fun ψ h1 h2 => by
    rw [tB]
    exact mul_nonneg hρB.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have tB0' : ∀ ψ, θB - π ≤ ψ → ψ ≤ θB → turn B ψ ≤ 0 := fun ψ h1 h2 => by
    rw [tB]
    exact mul_nonpos_of_nonneg_of_nonpos hρB.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have tC0 : ∀ ψ, θC - π ≤ ψ → ψ ≤ θC → turn C ψ ≤ 0 := fun ψ h1 h2 => by
    rw [tC]
    exact mul_nonpos_of_nonneg_of_nonpos hρC.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have tC1 : ∀ ψ, θC - π < ψ → ψ < θC → turn C ψ ≠ 0 := fun ψ h1 h2 => by
    rw [tC]
    exact (mul_neg_of_pos_of_neg hρC
      (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))).ne
  -- the strands on the edges
  have hXmem : ∀ ψ ∈ Icc θA θC, ClosedBraid.cyl (r₂ X ψ, z₂ X ψ) ψ ∈ segment ℝ A C := by
    intro ψ hψ
    rw [(hXAC ψ hψ).1, (hXAC ψ hψ).2]
    exact cyl_edge_mem_segment h.pos_AC (tA0 ψ hψ.1 (by linarith [hψ.2]))
      (tC0 ψ (by linarith [hψ.1]) hψ.2)
  have hkmem : ∀ ψ ∈ Icc θA θB, ClosedBraid.cyl (r k ψ, z k ψ) ψ ∈ segment ℝ A B := by
    intro ψ hψ
    rw [(hkAB ψ hψ).1, (hkAB ψ hψ).2]
    exact cyl_edge_mem_segment h.pos_AB (tA0 ψ hψ.1 (by linarith [hψ.2]))
      (tB0' ψ (by linarith [hψ.1]) hψ.2)
  have hbmem : ∀ ψ ∈ Icc θB θC,
      ClosedBraid.cyl (edgeRadius B C ψ, edgeHeight B C ψ) ψ ∈ segment ℝ B C := fun ψ hψ =>
    cyl_edge_mem_segment hBCpos (tB0 ψ hψ.1 (by linarith [hψ.2]))
      (tC0 ψ (by linarith [hψ.1]) hψ.2)
  have hbpos : ∀ ψ ∈ Icc θB θC, 0 < edgeRadius B C ψ := fun ψ hψ =>
    edgeRadius_pos hBCpos (tB0 ψ hψ.1 (by linarith [hψ.2])) (tC0 ψ (by linarith [hψ.1]) hψ.2)
  have hbne : ∀ ψ ∈ Icc θB θC, turn B ψ - turn C ψ ≠ 0 := fun ψ hψ =>
    (turn_sub_pos hBCpos (tB0 ψ hψ.1 (by linarith [hψ.2]))
      (tC0 ψ (by linarith [hψ.1]) hψ.2)).ne'
  -- the corners
  have hturnBB : turn B θB = 0 := by
    rw [tB]
    simp
  have hturnCC : turn C θC = 0 := by
    rw [tC]
    simp
  have hturnAB : turn A θB ≠ 0 := by
    rw [tA]
    exact (mul_pos hρA (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))).ne'
  have hturnAC : turn A θC ≠ 0 := by
    rw [tA]
    exact (mul_pos hρA (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))).ne'
  have hturnBC : turn B θC ≠ 0 := by
    rw [tB]
    exact (mul_pos hρB (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))).ne'
  have hturnCB : turn C θB ≠ 0 := tC1 θB (by linarith) hBC
  have hkB : r k θB = ρB ∧ z k θB = B 2 := by
    have e1 := (cyl_edge_of_turn_right hturnAB hturnBB).trans hB
    have e2 := cyl_injective θB e1
    rw [(hkAB θB ⟨hAB.le, le_rfl⟩).1, (hkAB θB ⟨hAB.le, le_rfl⟩).2]
    exact ⟨congrArg Prod.fst e2, congrArg Prod.snd e2⟩
  have hYB : r₂ Y θB = ρB ∧ z₂ Y θB = B 2 := by
    rw [← (haft θB ⟨le_rfl, by linarith⟩).1, ← (haft θB ⟨le_rfl, by linarith⟩).2]
    exact hkB
  have hbB : edgeRadius B C θB = ρB ∧ edgeHeight B C θB = B 2 := by
    have e1 := (cyl_edge_of_turn_left hturnBB hturnCB).trans hB
    have e2 := cyl_injective θB e1
    exact ⟨congrArg Prod.fst e2, congrArg Prod.snd e2⟩
  have hXC : r₂ X θC = edgeRadius B C θC ∧ z₂ X θC = edgeHeight B C θC := by
    have e1 : ClosedBraid.cyl (edgeRadius A C θC, edgeHeight A C θC) θC =
        ClosedBraid.cyl (edgeRadius B C θC, edgeHeight B C θC) θC :=
      (cyl_edge_of_turn_right hturnAC hturnCC).trans
        (cyl_edge_of_turn_right hturnBC hturnCC).symm
    have e2 := cyl_injective θC e1
    rw [(hXAC θC ⟨by linarith, le_rfl⟩).1, (hXAC θC ⟨by linarith, le_rfl⟩).2]
    exact ⟨congrArg Prod.fst e2, congrArg Prod.snd e2⟩
  -- the section of the move triangle is free
  have hteth : ∀ ψ ∈ Icc θA θC, ∀ ρ₂ ζ₂ : ℝ, ClosedBraid.cyl (ρ₂, ζ₂) ψ ∈ triangle A B C →
      ∀ b, b ≠ X → ∀ c : ℝ, 0 ≤ c → c ≤ 1 → r₂ b ψ = (1 - c) * r₂ X ψ + c * ρ₂ →
      z₂ b ψ = (1 - c) * z₂ X ψ + c * ζ₂ → b = Y ∧ ψ = θB := by
    intro ψ hψ ρ₂ ζ₂ hκ b hb c hc0 hc1 hr hz
    rcases eq_or_eq_of_isStrands_tether_stab_right h.embedded h.isRotated h.ne_line h.free
      h.pos_AC h.neg_CB h.pos_CD h.pos_DB h.free' hS₂ (hXmem ψ hψ) hκ (hS₂.radius_pos X ψ) b hc0
      hc1 hr hz with h1 | h1
    · exact absurd (hS₂.injective ψ b X h1.1 h1.2) hb
    · have hψB : ψ = θB := eq_of_cyl_eq_cyl (p := (r₂ b ψ, z₂ b ψ)) (p' := (ρB, B 2))
        (hS₂.radius_pos b ψ) hρB (h1.trans hB) (by linarith [hψ.1]) (by linarith [hψ.2])
      refine ⟨?_, hψB⟩
      rw [hψB] at h1
      apply hS₂.eq_of_cyl_eq (θ := θB)
      rw [h1, hYB.1, hYB.2]
      exact hB
  obtain ⟨τ₂, hτ₂⟩ := hS₂.exists_perm_add_two_pi
  obtain ⟨τ, hτ⟩ := hS.exists_perm_add_two_pi
  have hF : FingerSlices (fun a θ => r₂ a (θ + φ)) (fun a θ => z₂ a (θ + φ))
      (fun j θ => r j (θ + φ)) (fun j θ => z j (θ + φ)) e k X Y q (θA - φ) (θB - φ) (θC - φ)
      (fun θ => edgeRadius B C (θ + φ)) (fun θ => edgeHeight B C (θ + φ)) :=
    { continuous_radius := fun a =>
        (hS₂.continuous_radius a).comp (continuous_id.add continuous_const)
      continuous_height := fun a =>
        (hS₂.continuous_height a).comp (continuous_id.add continuous_const)
      radius_pos := fun a θ _ => hS₂.radius_pos a _
      loop := fun a => ⟨τ₂ a, by
        have := hτ₂ a φ
        simp only [zero_add]
        rw [add_comm (2 * π) φ]
        exact this⟩
      loop_finger := by
        simp only [zero_add]
        rw [add_comm (2 * π) φ]
        exact ⟨hXYr, hXYz⟩
      continuous_radius' := fun j =>
        (hS.continuous_radius j).comp (continuous_id.add continuous_const)
      continuous_height' := fun j =>
        (hS.continuous_height j).comp (continuous_id.add continuous_const)
      loop' := fun j => ⟨τ j, by
        have := hτ j φ
        simp only [zero_add]
        rw [add_comm (2 * π) φ]
        exact this⟩
      injective := he
      map_eq := hek
      map_ne := heY
      pos_A := by linarith
      lt_AB := by linarith
      lt_BC := by linarith
      lt_C := by linarith
      other := fun j hj θ hθ => hoth j hj (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      before_A := fun θ hθ => hbef (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      after_B := fun θ hθ => haft (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      continuousOn_base_radius :=
        (continuousOn_edgeRadius B C hbne).comp (continuous_id.add continuous_const).continuousOn
          (fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      continuousOn_base_height :=
        (continuousOn_edgeHeight B C hbne).comp (continuous_id.add continuous_const).continuousOn
          (fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      base_pos := fun θ hθ => hbpos (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      base_B := by
        simp only [sub_add_cancel]
        exact ⟨hbB.1.trans hYB.1.symm, hbB.2.trans hYB.2.symm⟩
      base_C := by
        simp only [sub_add_cancel]
        exact ⟨hXC.1.symm, hXC.2.symm⟩
      visible_Y := fun θ hθ b _ c hc0 hc1 hr hz =>
        false_of_isStrands_visible_stab_right h.embedded h.isRotated h.ne_line h.free h.neg_CB
          h.pos_CD h.pos_DB h.free' hS₂ hβ hγ hβγ hQ
          (Or.inl (hYtooth (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)) b hc0 hc1 hr hz
      visible_X := fun θ hθ b _ c hc0 hc1 hr hz =>
        false_of_isStrands_visible_stab_right h.embedded h.isRotated h.ne_line h.free h.neg_CB
          h.pos_CD h.pos_DB h.free' hS₂ hβ hγ hβγ hQ
          (Or.inl (hXtooth (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)) b hc0 hc1 hr hz
      visible_base := fun θ hθ b c hc0 hc1 hr hz =>
        false_of_isStrands_visible_stab_right h.embedded h.isRotated h.ne_line h.free h.neg_CB
          h.pos_CD h.pos_DB h.free' hS₂ hβ hγ hβγ hQ
          (Or.inr (segment_symm ℝ B C ▸
            hbmem (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)) b hc0 hc1 hr hz
      tether_AB := fun θ hθ b hb c hc0 hc1 hr hz => by
        have hψ : θ + φ ∈ Icc θA θB := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        obtain ⟨h1, h2⟩ := hteth (θ + φ) ⟨hψ.1, by linarith [hψ.2]⟩ (r k (θ + φ))
          (z k (θ + φ)) (segment_subset_triangle A B C (hkmem _ hψ)) b hb c hc0 hc1 hr hz
        exact ⟨h1, by linarith⟩
      tether_BC := fun θ hθ b hb c hc0 hc1 hr hz => by
        have hψ : θ + φ ∈ Icc θB θC := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        obtain ⟨h1, h2⟩ := hteth (θ + φ) ⟨by linarith [hψ.1], hψ.2⟩
          (edgeRadius B C (θ + φ)) (edgeHeight B C (θ + φ))
          (segment_right_subset_triangle A B C (segment_symm ℝ B C ▸ hbmem _ hψ)) b hb c hc0 hc1
          hr hz
        exact ⟨h1, by linarith⟩ }
  -- the holonomies from the base angle
  have hinj₂ : ∀ θ ∈ Icc 0 (2 * π), ∀ a b, a ≠ b →
      r₂ a (θ + φ) ≠ r₂ b (θ + φ) ∨ z₂ a (θ + φ) ≠ z₂ b (θ + φ) := fun θ _ a b hab => by
    by_contra hcon
    push Not at hcon
    exact hab (hS₂.injective _ a b hcon.1 hcon.2)
  have hinj₁ : ∀ θ ∈ Icc 0 (2 * π), ∀ a b, a ≠ b →
      r a (θ + φ) ≠ r b (θ + φ) ∨ z a (θ + φ) ≠ z b (θ + φ) := fun θ _ a b hab => by
    by_contra hcon
    push Not at hcon
    exact hab (hS.injective _ a b hcon.1 hcon.2)
  obtain ⟨γ₂, hγ₂⟩ := exists_holonomy (r := fun a θ => r₂ a (θ + φ))
    (z := fun a θ => z₂ a (θ + φ)) hF.continuous_radius hF.continuous_height hinj₂
  obtain ⟨γ₁, hγ₁⟩ := exists_holonomy (r := fun j θ => r j (θ + φ))
    (z := fun j θ => z j (θ + φ)) hF.continuous_radius' hF.continuous_height' hinj₁
  -- a point lies on one component only
  have hcomp : ∀ {x : R3} {c c' : Fin n}, x ∈ P.componentCarrier c →
      x ∈ P.componentCarrier c' → c = c' := by
    intro x c c' hx hx'
    by_contra hne
    exact Set.disjoint_left.1 (h.embedded.disjoint_componentCarrier hne) hx hx'
  have hcomp₂B : ∀ {x : R3} {c c' : Fin n},
      x ∈ componentCarrier (Function.update P i (A :: C :: D :: B :: l)) c →
      x ∈ componentCarrier (Function.update P i (A :: C :: D :: B :: l)) c' → c = c' := by
    intro x c c' hx hx'
    by_contra hne
    exact Set.disjoint_left.1 (h.embedded₂.disjoint_componentCarrier hne) hx hx'
  -- the edges of the move lie on the component `i`
  have hsegAB : segment ℝ A B ⊆ P.componentCarrier i := fun x hx =>
    ⟨(A, B), (mem_edgeList_of_isRotated h.isRotated).2 (by simp [edgeList_cons_cons]), hx⟩
  have hsegAC : segment ℝ A C ⊆
      componentCarrier (Function.update P i (A :: C :: D :: B :: l)) i := fun x hx =>
    ⟨(A, C), by simp [edgeList_cons_cons], hx⟩
  have hsegCD : segment ℝ C D ⊆
      componentCarrier (Function.update P i (A :: C :: D :: B :: l)) i := fun x hx =>
    ⟨(C, D), by simp [edgeList_cons_cons], hx⟩
  have hsegDB : segment ℝ D B ⊆
      componentCarrier (Function.update P i (A :: C :: D :: B :: l)) i := fun x hx =>
    ⟨(D, B), by simp [edgeList_cons_cons], hx⟩
  -- the labels of the strands of the finger, and of the other strands
  have hXi : L₂ X = i := hcomp₂B (hL₂ X θA) (hsegAC (hXmem θA ⟨le_rfl, by linarith⟩))
  have hYi : L₂ Y = i := by
    rcases hYtooth φ ⟨le_rfl, by linarith⟩ with hy | hy
    · exact hcomp₂B (hL₂ Y φ) (hsegCD hy)
    · exact hcomp₂B (hL₂ Y φ) (hsegDB hy)
  have hki : L k = i := hcomp (hL k θA) (hsegAB (hkmem θA ⟨le_rfl, hAB.le⟩))
  have hXY : L₂ X = L₂ Y := hXi.trans hYi.symm
  have hLe : L₂ ∘ e = L := by
    funext j
    by_cases hj : j = k
    · subst hj
      rw [Function.comp_apply, hek, hXi, hki]
    · have hx := hL j φ
      have hx₂ := hL₂ (e j) φ
      rw [← (hoth j hj φ ⟨le_rfl, by linarith⟩).1, ← (hoth j hj φ ⟨le_rfl, by linarith⟩).2] at hx₂
      by_cases hc : L₂ (e j) = i
      · by_contra hne
        have hji : L j ≠ i := fun hji => hne (by rw [Function.comp_apply, hc, hji])
        rw [← componentCarrier_update_of_ne P hji (A :: C :: D :: B :: l)] at hx
        exact hne (hcomp₂B hx₂ hx)
      · rw [componentCarrier_update_of_ne P hc] at hx₂
        exact hcomp hx₂ hx
  -- the labels do not change when a strand returns after a full turn
  have hret₂ : ∀ a b, r₂ a (2 * π) = r₂ b 0 → z₂ a (2 * π) = z₂ b 0 → L₂ a = L₂ b := by
    intro a b h1 h2
    have ha := hL₂ a (0 + 2 * π)
    rw [cyl_add_two_pi, zero_add, h1, h2] at ha
    exact hcomp₂B ha (hL₂ b 0)
  have hret : ∀ a b, r a (2 * π) = r b 0 → z a (2 * π) = z b 0 → L a = L b := by
    intro a b h1 h2
    have ha := hL a (0 + 2 * π)
    rw [cyl_add_two_pi, zero_add, h1, h2] at ha
    exact hcomp ha (hL b 0)
  have hc₂ := hS₂.lConjEquiv_of_shift hg₂ hγ₂ L₂ hret₂
  have hc₁ := hS.lConjEquiv_of_shift hg hγ₁ L hret
  suffices hmain : LStabEquiv
      (lbraid (fun a θ => r₂ a (θ + φ)) (fun a θ => z₂ a (θ + φ)) 0 γ₂ L₂)
      (lbraid (fun j θ => r j (θ + φ)) (fun j θ => z j (θ + φ)) 0 γ₁ (L₂ ∘ e)) by
    rw [hLe] at hmain
    exact (hc₂.trans_lStabEquiv hmain).trans_lConjEquiv hc₁.symm
  -- the edge after `B`
  obtain ⟨B', hBB'⟩ : ∃ B', (B, B') ∈ P.edges := by
    cases l with
    | nil =>
      have : (P i).IsRotated (B :: A :: []) := by
        simpa using h.isRotated.trans (List.isRotated_concat A [B]).symm
      exact ⟨A, mem_edges_of_isRotated this⟩
    | cons B' l' =>
      have : (P i).IsRotated (B :: B' :: (l' ++ [A])) := by
        simpa using h.isRotated.trans (List.isRotated_concat A (B :: B' :: l')).symm
      exact ⟨B', mem_edges_of_isRotated this⟩
  have hBposB' : 0 < cross2 B B' := h.positive (B, B') hBB'
  have hBA : B ≠ A :=
    (h.embedded.fst_ne_snd (e := (A, B)) (mem_edges_of_isRotated h.isRotated)).symm
  have hBB'₂ : (B, B') ∈ edges (Function.update P i (A :: C :: D :: B :: l)) :=
    (mem_edges_stab_right h.embedded h.isRotated h.ne_line h.free).2
      (Or.inr (Or.inr (Or.inr ⟨hBB', fun hh => hBA (Prod.mk.inj hh).1⟩)))
  have hsegBB' : segment ℝ B B' ⊆ carrier (Function.update P i (A :: C :: D :: B :: l)) :=
    segment_subset_carrier (e := (B, B')) hBB'₂
  have hκ := cross2_sub_sub_ne_zero h.neg_CB h.pos_CD h.pos_DB
  by_cases hpl : ∃ a b : ℝ, A - C = a • (B - C) + b • (D - C)
  · -- the move triangle lies in the plane of the tooth
    obtain ⟨a, b, hab⟩ := hpl
    have hb := coeff_neg_of_tooth_right h.embedded h.isRotated h.ne_line h.pos_AC h.neg_CB
      h.pos_CD h.pos_DB h.free' hab
    refine hF.lStabEquiv_of_collinear one_pos (fun θ h1 _ h3 => ?_) hγ₂ hγ₁ L₂ hXY
    have hψ : θ + φ ∈ Icc θB θC := ⟨by linarith, by linarith⟩
    exact slice_collinear hκ hQ hγ hab hb.le (hbpos _ hψ).le (hS₂.radius_pos X _)
      (hXmem _ ⟨by linarith [hψ.1], hψ.2⟩) (hbmem _ hψ)
  · push Not at hpl
    have hYpl : ∀ ψ ∈ Icc φ θB, ∃ a b : ℝ,
        ClosedBraid.cyl (r₂ Y ψ, z₂ Y ψ) ψ - C = a • (B - C) + b • (D - C) := by
      intro ψ hψ
      rcases hYtooth ψ hψ with hy | hy
      · obtain ⟨s, -, -, hs⟩ := mem_segment_iff.1 hy
        exact ⟨0, s, by rw [hs]; module⟩
      · obtain ⟨s, -, -, hs⟩ := mem_segment_iff.1 hy
        exact ⟨s, 1 - s, by rw [hs]; module⟩
    by_cases hin : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ B + t • (B' - B) ∈ tetrahedron (axisPt q) A C B
    · -- the edge after `B` starts inside the tetrahedron
      obtain ⟨t, ht0, ht1, ht⟩ := hin
      have hpos'' : 0 < cross2 B (B + t • (B' - B)) := by
        rw [cross2_line_right]
        exact mul_pos ht0 hBposB'
      have hseg'' : segment ℝ B (B + t • (B' - B)) ⊆
          carrier (Function.update P i (A :: C :: D :: B :: l)) := by
        intro x hx
        obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hx
        apply hsegBB'
        exact mem_segment_iff.2 ⟨s * t, by positivity, by nlinarith, by module⟩
      obtain ⟨δ₁, hδ₁, -, hY⟩ :=
        hS₂.exists_forall_mem_segment_after hpos'' hseg'' hρB hB hYB.1 hYB.2
      obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ < θC - θB :=
        ⟨min δ₁ ((θC - θB) / 2), lt_min hδ₁ (by linarith), min_le_left _ _,
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      refine hF.lStabEquiv_of_inside hδ (fun θ h1 h2 h3 => ?_) (fun θ h1 h2 h3 => ?_) hγ₂ hγ₁ L₂
        hXY
      · have hψ : θ + φ ∈ Icc θB θC := ⟨by linarith, by linarith⟩
        exact slice_det_ne_zero hQ hpl (tC1 _ (by linarith [hψ.1]) (by linarith))
          (hbpos _ hψ).ne' (hXmem _ ⟨by linarith [hψ.1], hψ.2⟩) (hbmem _ hψ)
      · have hψ : θ + φ ∈ Icc θB θC := ⟨by linarith, by linarith⟩
        have hy : ClosedBraid.cyl (r₂ Y (θ + φ), z₂ Y (θ + φ)) (θ + φ) ∈
            tetrahedron (axisPt q) A C B := by
          obtain ⟨s, hs0, hs1, hs⟩ := mem_segment_iff.1 (hY (θ + φ) ⟨hψ.1, by linarith⟩)
          rw [hs]
          exact add_smul_sub_mem_tetrahedron ht hs0 hs1
        exact slice_inside (tC1 _ (by linarith [hψ.1]) (by linarith))
          (hXmem _ ⟨by linarith [hψ.1], hψ.2⟩) (hbmem _ hψ) hy
    · -- the edge after `B` leaves the tetrahedron at once
      push Not at hin
      obtain ⟨δ₁, hδ₁, hδ₁π, hY⟩ :=
        hS₂.exists_forall_mem_segment_after hBposB' hsegBB' hρB hB hYB.1 hYB.2
      refine hF.lStabEquiv_of_before hδ₁ (fun θ _ h2 h3 c hc0 hc1 s hs h1' h2' => ?_)
        (fun θ h1 h2 h3 u v hu hv huv h1' h2' => ?_) hγ₂ hγ₁ L₂ hXY
      · have hψ : θ + φ ∈ Icc θA θB := ⟨by linarith, by linarith⟩
        exact slice_ray hQ hpl (tC1 _ (by linarith [hψ.1]) (by linarith [hψ.2]))
          (hXmem _ ⟨hψ.1, by linarith [hψ.2]⟩) (hkmem _ hψ)
          (hYpl _ ⟨by linarith [hψ.1], hψ.2⟩) hc0 hc1 hs h1' h2'
      · have hψ : θ + φ ∈ Icc θB θC := ⟨by linarith, by linarith⟩
        have hy := slice_outside (q := q) (hXmem _ ⟨by linarith [hψ.1], hψ.2⟩) (hbmem _ hψ) hu hv
          huv h1' h2'
        obtain ⟨s, hs0, hs1, hs⟩ := mem_segment_iff.1 (hY (θ + φ) ⟨hψ.1, by linarith⟩)
        rcases hs0.eq_or_lt with hs0' | hs0'
        · rw [← hs0', zero_smul, add_zero] at hs
          have := eq_of_cyl_eq_cyl (hS₂.radius_pos Y _) hρB (hs.trans hB) (by linarith)
            (by linarith)
          linarith
        · rw [hs] at hy
          exact hin s hs0' hs1 hy

/-- A stabilisation of polygonal links, with the tooth on the second edge `C B` of the triangle
move, stabilises the labelled braid of a positive embedded polygonal link once, up to
conjugation. -/
theorem LBraidsStabEquiv.of_isRightStab
    (h : IsRightStab P (Function.update P i (A :: C :: D :: B :: l)) i A B C D l) :
    LBraidsStabEquiv P (Function.update P i (A :: C :: D :: B :: l)) := by
  refine ⟨h.embedded, h.positive, h.embedded₂, h.positive₂, ?_⟩
  rintro x y ⟨m, r, z, g, L, hS, hg, hL, rfl⟩ ⟨m₂, r₂, z₂, g₂, L₂, hS₂, hg₂, hL₂, rfl⟩
  obtain rfl : m₂ = m + 1 := card_strands_of_tooth h.embedded h.isRotated h.embedded₂ h.pos_AB
    h.pos_AC h.neg_CB h.pos_CD h.pos_DB hS hS₂
  exact lStabEquiv_of_isRightStab h hS hg hS₂ hg₂ hL hL₂

/-- **A stabilisation of polygonal links stabilises the braid once.**  If a positive embedded
polygonal link `P` is changed by a triangle move into `P₁`, and `P₁` by a tooth into a positive
link `P₂`, then the labelled braid of `P₂` is, up to conjugation, one stabilisation of that of
`P`. -/
theorem LBraidsStabEquiv.of_stab {P P₁ P₂ : PolyLink n} (hP : P.Embedded) (hpos : P.Positive)
    (h₁ : P.TriMove P₁) (h₂ : P₁.Tooth P₂) (hpos₂ : P₂.Positive) : LBraidsStabEquiv P P₂ :=
  LBraidsStabEquiv.stab_of_right_update (fun h => LBraidsStabEquiv.of_isRightStab h) hP hpos
    h₁ h₂ hpos₂

/-- **The relation of the labelled Markov theorem contains the stabilisations.** -/
theorem LBraidsMarkovEquiv.of_stab {P P₁ P₂ : PolyLink n} (hP : P.Embedded) (hpos : P.Positive)
    (h₁ : P.TriMove P₁) (h₂ : P₁.Tooth P₂) (hpos₂ : P₂.Positive) : LBraidsMarkovEquiv P P₂ :=
  (LBraidsStabEquiv.of_stab hP hpos h₁ h₂ hpos₂).lBraidsMarkovEquiv

end Assembly

end Braid
