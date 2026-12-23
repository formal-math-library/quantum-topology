import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Meridian
import Mathlib.Analysis.Real.Sqrt

/-!
# Reshaping a facet of a 4-simplex along rays

In the coordinates `a₁ ≥ a₂ ≥ a₃ ≥ a₄ ≥ 0` of a point of a facet the node gauge `1 - 4 a₄` is the
scale of the tetrahedron about the centre of the facet through the point, and the point of its
boundary on the same ray has the coordinates `(aᵢ - a₄) / (1 - 4 a₄)`. A reshape moves along these
rays and, within a triangle of that boundary, along the rays from its centre.

## Main definitions

* `Canon.CraneYetter.nodeGauge`, `facePoint`, `faceSpread`, `faceThird`;
* `Canon.CraneYetter.reshape`: the move.

## Main results

* `Canon.CraneYetter.FaceRanking.reshape`, `FaceRanking.reshape_reshape`;
* `Canon.CraneYetter.FaceRanking.reshape_eq_zero`, `FaceRanking.triangleVector_reshape`;
* `Canon.CraneYetter.ranked_comp_perm`.
-/

open Finset

noncomputable section

namespace Canon.CraneYetter

/-- The scale about the centre of its facet of a boundary point. -/
def nodeGauge (y : Fin 5 → ℝ) : ℝ := 1 - 4 * ranked 3 y

/-- The point of the boundary of the facet on the ray from its centre. -/
def facePoint (y : Fin 5 → ℝ) (i : Fin 5) : ℝ := max (y i - ranked 3 y) 0 / nodeGauge y

/-- The squared length of the three largest coordinates as a vector in the plane of a triangle. -/
def faceSpread (y : Fin 5 → ℝ) : ℝ :=
  (ranked 0 y - ranked 2 y) ^ 2 + (ranked 1 y - ranked 2 y) ^ 2 -
    (ranked 0 y - ranked 2 y) * (ranked 1 y - ranked 2 y)

/-- The length on the ray through a point at which the rim of its triangle is reached. -/
def rimLength (y : Fin 5 → ℝ) : ℝ := √(faceSpread y) / height y

/-- The third coordinate of the point on the boundary of the facet. -/
def faceThird (y : Fin 5 → ℝ) : ℝ := drop y / nodeGauge y

/-- Move a point of a triangle towards or from its centre, keeping the rim. -/
def flare (κ : ℝ) (q : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  q i + κ * (min (q i) (ranked 2 q) / 3 - ranked 2 q * q i)

/-- Scale the fourth coordinate by `β` and flare the point on the boundary of the facet. -/
def reshape (β κ : ℝ) (y : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  β * min (y i) (ranked 3 y) + (1 - 4 * (β * ranked 3 y)) * flare κ (facePoint y) i

/-- A decreasing listing of a boundary point. -/
structure FaceRanking (y : Fin 5 → ℝ) (p : Equiv.Perm (Fin 5)) : Prop where
  le₀₁ : y (p 1) ≤ y (p 0)
  le₁₂ : y (p 2) ≤ y (p 1)
  le₂₃ : y (p 3) ≤ y (p 2)
  nonneg : 0 ≤ y (p 3)
  zero : y (p 4) = 0
  sum : y (p 0) + y (p 1) + y (p 2) + y (p 3) = 1

variable {y : Fin 5 → ℝ} {p : Equiv.Perm (Fin 5)}

theorem FaceRanking.antitone (h : FaceRanking y p) : Antitone (y ∘ p) := by
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  fin_cases i
  exacts [h.le₀₁, h.le₁₂, h.le₂₃, h.zero.trans_le h.nonneg]

theorem FaceRanking.anti (h : FaceRanking y p) {i j : Fin 5} (hij : i ≤ j) : y (p j) ≤ y (p i) :=
  h.antitone hij

/-- The ranks are read off a listing. -/
theorem FaceRanking.ranked (h : FaceRanking y p) (j : Fin 5) :
    CraneYetter.ranked j y = y (p j) :=
  ranked_eq_of_ranking p.injective h.antitone (fun u hu => absurd (p.surjective u) hu) j

theorem FaceRanking.mem (h : FaceRanking y p) :
    y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0 := by
  refine ⟨⟨fun u => ?_, ?_⟩, p 4, h.zero⟩
  · obtain ⟨j, rfl⟩ := p.surjective u
    exact h.zero ▸ h.anti (Fin.le_last j)
  · rw [← Equiv.sum_comp p, Fin.sum_univ_five, h.zero, add_zero]
    exact h.sum

/-- A boundary point has a listing. -/
theorem exists_faceRanking (hy : y ∈ stdSimplex ℝ (Fin 5)) (h0 : ∃ i, y i = 0) :
    ∃ p, FaceRanking y p := by
  obtain ⟨q, hq, hanti, -, -⟩ := exists_ranking y (n := 5) (by simp)
  let p := Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card q).2 ⟨hq, rfl⟩)
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, rfl⟩ := p.surjective i
  have h4 : y (p 4) = 0 := le_antisymm ((hanti (Fin.le_last j)).trans hi.le) (hy.1 _)
  refine ⟨p, hanti (by decide), hanti (by decide), hanti (by decide), hy.1 _, h4, ?_⟩
  have := hy.2
  rwa [← Equiv.sum_comp p, Fin.sum_univ_five, h4, add_zero] at this

variable (h : FaceRanking y p)
include h

theorem FaceRanking.nodeGauge_eq : nodeGauge y = 1 - 4 * y (p 3) := by
  rw [nodeGauge, show CraneYetter.ranked 3 y = y (p 3) from h.ranked 3]

theorem FaceRanking.height_eq : height y = y (p 0) + y (p 1) - 2 * y (p 2) := by
  rw [height, show CraneYetter.ranked 0 y = y (p 0) from h.ranked 0,
    show CraneYetter.ranked 1 y = y (p 1) from h.ranked 1,
    show CraneYetter.ranked 2 y = y (p 2) from h.ranked 2]

theorem FaceRanking.drop_eq : drop y = y (p 2) - y (p 3) := by
  rw [CraneYetter.drop, show CraneYetter.ranked 2 y = y (p 2) from h.ranked 2,
    show CraneYetter.ranked 3 y = y (p 3) from h.ranked 3]

theorem FaceRanking.height_add_drop : height y + 3 * drop y = nodeGauge y := by
  rw [h.height_eq, h.drop_eq, h.nodeGauge_eq]
  linarith [h.sum]

theorem FaceRanking.faceSpread_eq :
    faceSpread y = (y (p 0) - y (p 2)) ^ 2 + (y (p 1) - y (p 2)) ^ 2 -
      (y (p 0) - y (p 2)) * (y (p 1) - y (p 2)) := by
  rw [faceSpread, show CraneYetter.ranked 0 y = y (p 0) from h.ranked 0,
    show CraneYetter.ranked 1 y = y (p 1) from h.ranked 1,
    show CraneYetter.ranked 2 y = y (p 2) from h.ranked 2]

theorem FaceRanking.faceSpread_bounds :
    (height y / 2) ^ 2 ≤ faceSpread y ∧ faceSpread y ≤ height y ^ 2 := by
  rw [h.height_eq, h.faceSpread_eq]
  have h0 := h.le₀₁
  have h1 := h.le₁₂
  constructor <;>
    nlinarith [sq_nonneg (y (p 0) - y (p 1)),
      mul_nonneg (show 0 ≤ y (p 0) - y (p 2) by linarith) (sub_nonneg.2 h1)]

theorem FaceRanking.half_le_rimLength (hh : 0 < height y) : 1 / 2 ≤ rimLength y := by
  rw [rimLength, le_div_iff₀ hh]
  have := Real.le_sqrt_of_sq_le h.faceSpread_bounds.1
  linarith

/-- The values of the point on the boundary of the facet. -/
theorem FaceRanking.facePoint_eq (hT : 0 < nodeGauge y) :
    FaceRanking (facePoint y) p ∧ facePoint y (p 3) = 0 ∧
      ∀ j : Fin 5, j ≤ 3 → facePoint y (p j) = (y (p j) - y (p 3)) / nodeGauge y := by
  have e : ∀ j : Fin 5, j ≤ 3 → facePoint y (p j) = (y (p j) - y (p 3)) / nodeGauge y := by
    intro j hj
    rw [facePoint, show CraneYetter.ranked 3 y = y (p 3) from h.ranked 3,
      max_eq_left (sub_nonneg.2 (h.anti hj))]
  have h4 : facePoint y (p 4) = 0 := by
    rw [facePoint, show CraneYetter.ranked 3 y = y (p 3) from h.ranked 3, h.zero,
      max_eq_right (by linarith [h.nonneg]), zero_div]
  have h3 : facePoint y (p 3) = 0 := by rw [e 3 le_rfl, sub_self, zero_div]
  refine ⟨⟨?_, ?_, ?_, h3.ge, h4, ?_⟩, h3, e⟩
  · rw [e 1 (by decide), e 0 (by decide)]
    gcongr
    exact h.le₀₁
  · rw [e 2 (by decide), e 1 (by decide)]
    gcongr
    exact h.le₁₂
  · rw [h3, e 2 (by decide)]
    exact div_nonneg (sub_nonneg.2 h.le₂₃) hT.le
  · rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), h3, add_zero, ← add_div, ← add_div,
      div_eq_one_iff_eq hT.ne', h.nodeGauge_eq]
    linarith [h.sum]

theorem FaceRanking.facePoint_two (hT : 0 < nodeGauge y) : facePoint y (p 2) = faceThird y := by
  rw [(h.facePoint_eq hT).2.2 2 (by decide), faceThird, h.drop_eq]

/-- What a reshape does to a listing, to the scale and to the vector in the triangle. -/
theorem FaceRanking.reshape {β κ : ℝ} (hT : 0 < nodeGauge y) (hβ : 0 ≤ β)
    (hβ' : 4 * (β * y (p 3)) < 1) (hκ : 0 ≤ 1 - κ * facePoint y (p 2))
    (hκ' : 0 ≤ 1 + κ * (1 / 3 - facePoint y (p 2))) :
    FaceRanking (CraneYetter.reshape β κ y) p ∧
      CraneYetter.reshape β κ y (p 3) = β * y (p 3) ∧
      facePoint (CraneYetter.reshape β κ y) = flare κ (facePoint y) ∧
      height (CraneYetter.reshape β κ y) = (1 - 4 * (β * y (p 3))) *
        ((1 - κ * facePoint y (p 2)) * (height y / nodeGauge y)) ∧
      faceSpread (CraneYetter.reshape β κ y) = ((1 - 4 * (β * y (p 3))) *
        ((1 - κ * facePoint y (p 2)) / nodeGauge y)) ^ 2 * faceSpread y := by
  obtain ⟨hq, hq3, he⟩ := h.facePoint_eq hT
  set T' := 1 - 4 * (β * y (p 3)) with hT'
  have hT0 : 0 < T' := by linarith
  have r3 : CraneYetter.ranked 3 y = y (p 3) := h.ranked 3
  have r2 : CraneYetter.ranked 2 (facePoint y) = facePoint y (p 2) := hq.ranked 2
  set m := facePoint y (p 2) with hm
  have hm0 : 0 ≤ m := hq3 ▸ hq.le₂₃
  -- the values of the flared point
  have f : ∀ j : Fin 5, j ≤ 2 →
      flare κ (facePoint y) (p j) = (1 - κ * m) * facePoint y (p j) + κ * m / 3 := by
    intro j hj
    rw [flare, r2, min_eq_right (hq.anti hj)]
    ring
  have f3 : flare κ (facePoint y) (p 3) = 0 := by
    rw [flare, r2, hq3, min_eq_left hm0]; ring
  have f4 : flare κ (facePoint y) (p 4) = 0 := by
    rw [flare, r2, hq.zero, min_eq_left hm0]; ring
  have g : ∀ j : Fin 5, j ≤ 3 → CraneYetter.reshape β κ y (p j) =
      β * y (p 3) + T' * flare κ (facePoint y) (p j) := fun j hj => by
    rw [CraneYetter.reshape, r3, min_eq_right (h.anti hj)]
  have g3 : CraneYetter.reshape β κ y (p 3) = β * y (p 3) := by
    rw [g 3 le_rfl, f3, mul_zero, add_zero]
  have g4 : CraneYetter.reshape β κ y (p 4) = 0 := by
    rw [CraneYetter.reshape, r3, h.zero, min_eq_left h.nonneg, f4]; ring
  have hz : FaceRanking (CraneYetter.reshape β κ y) p := by
    refine ⟨?_, ?_, ?_, g3 ▸ mul_nonneg hβ h.nonneg, g4, ?_⟩
    · rw [g 1 (by decide), g 0 (by decide), f 1 (by decide), f 0 (by decide)]
      gcongr
      exact hq.le₀₁
    · rw [g 2 (by decide), g 1 (by decide), f 2 le_rfl, f 1 (by decide)]
      gcongr
      exact hq.le₁₂
    · rw [g3, g 2 (by decide), f 2 le_rfl]
      nlinarith [mul_nonneg hT0.le (mul_nonneg hm0 hκ')]
    · rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g3, f 0 (by decide),
        f 1 (by decide), f 2 le_rfl]
      have := hq.sum
      rw [hq3, add_zero] at this
      linear_combination T' * (1 - κ * m) * this + hT'
  refine ⟨hz, g3, ?_, ?_, ?_⟩
  · obtain ⟨hw, hw3, hwe⟩ := hz.facePoint_eq (by rw [hz.nodeGauge_eq, g3]; exact hT0)
    funext u
    obtain ⟨j, rfl⟩ := p.surjective u
    by_cases hj : j ≤ 3
    · rw [hwe j hj, hz.nodeGauge_eq, g3, g j hj, add_sub_cancel_left,
        mul_div_cancel_left₀ _ hT0.ne']
    · obtain rfl : j = 4 := by omega
      rw [hw.zero, f4]
  · rw [hz.height_eq, g 0 (by decide), g 1 (by decide), g 2 (by decide), f 0 (by decide),
      f 1 (by decide), f 2 le_rfl, h.height_eq, hm, he 0 (by decide), he 1 (by decide),
      he 2 (by decide)]
    field_simp
    ring
  · rw [hz.faceSpread_eq, g 0 (by decide), g 1 (by decide), g 2 (by decide), f 0 (by decide),
      f 1 (by decide), f 2 le_rfl, h.faceSpread_eq, hm, he 0 (by decide), he 1 (by decide),
      he 2 (by decide)]
    field_simp
    ring

/-- Reshapes with reciprocal factors undo each other. -/
theorem FaceRanking.reshape_reshape {β β' κ κ' : ℝ} (hT : 0 < nodeGauge y) (hβ : 0 ≤ β)
    (hβ' : 4 * (β * y (p 3)) < 1) (hκ : 0 ≤ 1 - κ * facePoint y (p 2))
    (hκ' : 0 ≤ 1 + κ * (1 / 3 - facePoint y (p 2))) (hb : β' * β = 1)
    (hk : (1 - κ' * flare κ (facePoint y) (p 2)) * (1 - κ * facePoint y (p 2)) = 1) :
    CraneYetter.reshape β' κ' (CraneYetter.reshape β κ y) = y := by
  obtain ⟨hq, hq3, he⟩ := h.facePoint_eq hT
  obtain ⟨hz, g3, hfp, -, -⟩ := h.reshape hT hβ hβ' hκ hκ'
  have hT' : 0 < nodeGauge (CraneYetter.reshape β κ y) := by rw [hz.nodeGauge_eq, g3]; linarith
  obtain ⟨hw, -, -⟩ := hz.facePoint_eq hT'
  rw [hfp] at hw
  set w := flare κ (facePoint y) with hwdef
  have r2 : CraneYetter.ranked 2 (facePoint y) = facePoint y (p 2) := hq.ranked 2
  have hm0 : 0 ≤ facePoint y (p 2) := hq3 ▸ hq.le₂₃
  have hb3 : β' * (β * y (p 3)) = y (p 3) := by rw [← mul_assoc, hb, one_mul]
  funext u
  obtain ⟨j, rfl⟩ := p.surjective u
  rw [CraneYetter.reshape, hfp, show CraneYetter.ranked 3 (CraneYetter.reshape β κ y) = _ from
    hz.ranked 3, g3, hb3, ← h.nodeGauge_eq, flare, show CraneYetter.ranked 2 w = _ from hw.ranked 2]
  by_cases hj : j ≤ 2
  · rw [min_eq_right (g3.symm.trans_le (hz.anti (hj.trans (by decide)))),
      min_eq_right (hw.anti hj), hb3]
    have e : w (p j) = (1 - κ * facePoint y (p 2)) * facePoint y (p j) +
        κ * facePoint y (p 2) / 3 := by
      rw [hwdef, flare, r2, min_eq_right (hq.anti hj)]
      ring
    have key : w (p j) + κ' * (w (p 2) / 3 - w (p 2) * w (p j)) = facePoint y (p j) := by
      rw [e]
      linear_combination (facePoint y (p j) - 1 / 3) * hk
    rw [key, he j (hj.trans (by decide)), mul_div_cancel₀ _ hT.ne']
    ring
  · have h3 : w (p 3) = 0 := by rw [hwdef, flare, r2, hq3, min_eq_left hm0]; ring
    rcases (show j = 3 ∨ j = 4 by omega) with rfl | rfl
    · rw [g3, min_self, hb3, h3, min_eq_left (h3 ▸ hw.le₂₃)]
      ring
    · rw [hz.zero, min_eq_left (mul_nonneg hβ h.nonneg), hw.zero,
        min_eq_left (h3 ▸ hw.le₂₃), h.zero]
      ring

theorem FaceRanking.height_eq_mul (hT : 0 < nodeGauge y) :
    height y = nodeGauge y * (1 - 3 * faceThird y) := by
  rw [faceThird, mul_sub, mul_one, mul_left_comm, mul_div_cancel₀ _ hT.ne']
  linarith [h.height_add_drop]

/-- A reshape keeps zeros. -/
theorem FaceRanking.reshape_eq_zero (hT : 0 < nodeGauge y) (β κ : ℝ) {i : Fin 5} (hi : y i = 0) :
    CraneYetter.reshape β κ y i = 0 := by
  have h3 : CraneYetter.ranked 3 y = y (p 3) := h.ranked 3
  obtain ⟨hq, hq3, -⟩ := h.facePoint_eq hT
  have h2 : 0 ≤ CraneYetter.ranked 2 (facePoint y) :=
    (hq3 ▸ hq.le₂₃).trans_eq (hq.ranked 2).symm
  have hf : facePoint y i = 0 := by
    rw [facePoint, hi, h3, max_eq_right (by linarith [h.nonneg]), zero_div]
  rw [CraneYetter.reshape, flare, hi, hf, h3, min_eq_left h.nonneg, min_eq_left h2]
  ring

/-- A reshape scales the vector of three leading coordinates. -/
theorem FaceRanking.triangleVector_reshape (hT : 0 < nodeGauge y) (β κ : ℝ) {q : Fin 3 → Fin 5}
    (hq : ∀ i, y (p 2) ≤ y (q i)) :
    triangleVector q (CraneYetter.reshape β κ y) =
      ((1 - 4 * (β * y (p 3))) * (1 - κ * faceThird y) / nodeGauge y) • triangleVector q y := by
  have h3 : CraneYetter.ranked 3 y = y (p 3) := h.ranked 3
  obtain ⟨hw, -, he⟩ := h.facePoint_eq hT
  have key : ∀ i, CraneYetter.reshape β κ y (q i) =
      (1 - 4 * (β * y (p 3))) * (1 - κ * faceThird y) / nodeGauge y * y (q i) +
      (β * y (p 3) + (1 - 4 * (β * y (p 3))) * κ * faceThird y / 3 -
        (1 - 4 * (β * y (p 3))) * (1 - κ * faceThird y) / nodeGauge y * y (p 3)) := fun i => by
    have e3 : y (p 3) ≤ y (q i) := h.le₂₃.trans (hq i)
    have e : facePoint y (q i) = (y (q i) - y (p 3)) / nodeGauge y := by
      rw [facePoint, h3, max_eq_left (sub_nonneg.2 e3)]
    have e2 : faceThird y ≤ facePoint y (q i) := by
      rw [← h.facePoint_two hT, e, he 2 (by decide)]
      gcongr
      exact hq i
    rw [CraneYetter.reshape, flare, h3, show CraneYetter.ranked 2 (facePoint y) = faceThird y from
      (hw.ranked 2).trans (h.facePoint_two hT), min_eq_right e3, min_eq_right e2, e]
    ring
  rw [← triangleVector_smul_add _ (β * y (p 3) + (1 - 4 * (β * y (p 3))) * κ * faceThird y / 3 -
    (1 - 4 * (β * y (p 3))) * (1 - κ * faceThird y) / nodeGauge y * y (p 3))]
  simp only [triangleVector, key]

omit h in
/-- A rank does not see the numbering. -/
theorem ranked_comp_perm {k : ℕ} (hk : k + 1 ≤ 5) (x : Fin 5 → ℝ) (σ : Equiv.Perm (Fin 5)) :
    ranked k (x ∘ σ) = ranked k x := by
  obtain ⟨q, hq, hanti, htop, hr⟩ := exists_ranking x (n := 5) (by simp)
  have e := ranked_eq_of_ranking (x := x ∘ σ) (p := σ.symm ∘ q) (σ.symm.injective.comp hq)
    (by simpa [Function.comp_def] using hanti)
    (fun u hu => absurd ((Finite.injective_iff_bijective.1
      (σ.symm.injective.comp hq)).2 u) hu) ⟨k, by omega⟩
  simpa [hr ⟨k, by omega⟩] using e

end Canon.CraneYetter
