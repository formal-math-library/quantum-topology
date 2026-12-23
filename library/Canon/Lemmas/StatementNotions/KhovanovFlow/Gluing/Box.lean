/-
The cells of a framed flow category are cubes.
-/
import Canon.StatementNotions.FlowRealization
import Canon.Lemmas.Topology.CofibredCube

/-!
# The cells of a framed flow category as cubes

The cell of an object of level `m` in the realisation of a framed flow category is a box.  This file
has its parametrisation by the unit cube, which depends continuously on the sizes `ε` and `R`.

## Main definitions

* `StatementNotions.KhovanovFlow.boxPoint R ε m s`: the parametrisation.

## Main results

* `StatementNotions.KhovanovFlow.exists_boxPoint_eq`,
  `StatementNotions.KhovanovFlow.boxPoint_injective`:
  it is a bijection onto the cell.
* `StatementNotions.KhovanovFlow.boxPoint_mem_interior_iff`: the boundary of the cell is the boundary
  of the cube.
-/

open Set Topology
open scoped unitInterval

namespace StatementNotions.KhovanovFlow

variable {N : ℕ} {d : Fin N → ℕ}

/-- The coordinates of the cell of an object of level `m`. -/
abbrev BoxCoordinate (d : Fin N → ℕ) (m : ℕ) : Type :=
  {i : Fin N // (i : ℕ) < m} ⊕ Σ i : Fin N, Fin (d i)

/-- The point of the cell of an object of level `m` with given coordinates in the unit interval. -/
noncomputable def boxPoint (R ε : ℝ) (m : ℕ) (s : BoxCoordinate d m → I) : FlowSpace d :=
  WithLp.toLp 2 (Sum.elim (fun i => if h : (i : ℕ) < m then R * s (.inl ⟨i, h⟩) else 0)
    fun k => (if (k.1 : ℕ) < m then R else ε) * (2 * s (.inr k) - 1))

/-- The coordinates `rᵢ` of the parametrisation. -/
theorem boxPoint_inl (R ε : ℝ) (m : ℕ) (s : BoxCoordinate d m → I) (i : Fin N) :
    boxPoint R ε m s (.inl i) = if h : (i : ℕ) < m then R * s (.inl ⟨i, h⟩) else 0 :=
  rfl

/-- The other coordinates of the parametrisation. -/
theorem boxPoint_inr (R ε : ℝ) (m : ℕ) (s : BoxCoordinate d m → I) (k : Σ i : Fin N, Fin (d i)) :
    boxPoint R ε m s (.inr k) = (if (k.1 : ℕ) < m then R else ε) * (2 * s (.inr k) - 1) :=
  rfl

/-- The parametrisation is continuous in the sizes and in the point. -/
theorem continuous_boxPoint (m : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (BoxCoordinate d m → I) => boxPoint p.1.1 p.1.2 m p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun κ => ?_)
  rcases κ with i | k
  · change Continuous fun p : (ℝ × ℝ) × (BoxCoordinate d m → I) =>
      if h : (i : ℕ) < m then p.1.1 * (p.2 (.inl ⟨i, h⟩) : ℝ) else 0
    split_ifs
    · fun_prop
    · exact continuous_const
  · change Continuous fun p : (ℝ × ℝ) × (BoxCoordinate d m → I) =>
      (if (k.1 : ℕ) < m then p.1.1 else p.1.2) * (2 * (p.2 (.inr k) : ℝ) - 1)
    split_ifs <;> fun_prop

/-- The parametrisation is injective. -/
theorem boxPoint_injective {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (m : ℕ) :
    Function.Injective (boxPoint (d := d) R ε m) := by
  intro s s' h
  funext κ
  rcases κ with ⟨i, hi⟩ | k
  · have h1 : boxPoint R ε m s (.inl i) = boxPoint R ε m s' (.inl i) := by rw [h]
    rw [boxPoint_inl, boxPoint_inl, dif_pos hi, dif_pos hi] at h1
    exact Subtype.ext (mul_left_cancel₀ hR.ne' h1)
  · have h1 : boxPoint R ε m s (.inr k) = boxPoint R ε m s' (.inr k) := by rw [h]
    rw [boxPoint_inr, boxPoint_inr] at h1
    have h2 : (if (k.1 : ℕ) < m then R else ε) ≠ 0 := by
      split_ifs
      exacts [hR.ne', hε.ne']
    have h3 := mul_left_cancel₀ h2 h1
    exact Subtype.ext (by linarith)

variable {R ε : ℝ}

/-- The size of the cell in the direction of a coordinate is positive. -/
theorem size_pos (hR : 0 < R) (hε : 0 < ε) (m : ℕ) (i : Fin N) :
    0 < if (i : ℕ) < m then R else ε := by
  split_ifs
  exacts [hR, hε]

/-- The values of the parametrisation lie in the cell. -/
theorem boxPoint_mem_cell (hR : 0 < R) (hε : 0 < ε) (m : ℕ) (s : BoxCoordinate d m → I) :
    boxPoint R ε m s ∈ FlowSpace.cell d ε R m := by
  refine fun i => ⟨?_, fun k => ?_⟩
  · rw [boxPoint_inl]
    by_cases hi : (i : ℕ) < m
    · rw [if_pos hi, dif_pos hi]
      exact ⟨mul_nonneg hR.le (s _).2.1, mul_le_of_le_one_right hR.le (s _).2.2⟩
    · rw [if_neg hi, dif_neg hi]
  · have hp := size_pos hR hε m i
    rw [boxPoint_inr, abs_mul, abs_of_pos hp]
    refine mul_le_of_le_one_right hp.le (abs_le.2 ⟨?_, ?_⟩)
    · linarith [(s (.inr ⟨i, k⟩)).2.1]
    · linarith [(s (.inr ⟨i, k⟩)).2.2]

/-- Every point of the cell is a value of the parametrisation. -/
theorem exists_boxPoint_eq (hR : 0 < R) (hε : 0 < ε) {m : ℕ} {b : FlowSpace d}
    (hb : b ∈ FlowSpace.cell d ε R m) : ∃ s, boxPoint R ε m s = b := by
  have h1 : ∀ i : {i : Fin N // (i : ℕ) < m}, b (.inl i.1) / R ∈ I := by
    rintro ⟨i, hi⟩
    have h := (hb i).1
    rw [if_pos hi] at h
    exact ⟨div_nonneg h.1 hR.le, div_le_one_of_le₀ h.2 hR.le⟩
  have h2 : ∀ k : Σ i : Fin N, Fin (d i),
      (b (.inr k) / (if (k.1 : ℕ) < m then R else ε) + 1) / 2 ∈ I := by
    rintro ⟨i, k⟩
    have hp := size_pos hR hε m i
    have h := abs_le.1 ((hb i).2 k)
    have h3 := (div_le_one hp).2 h.2
    have h4 := (le_div_iff₀ hp).2 (by linarith [h.1] : (-1 : ℝ) * _ ≤ b (.inr ⟨i, k⟩))
    exact ⟨by linarith, by linarith⟩
  refine ⟨Sum.elim (fun i => ⟨_, h1 i⟩) fun k => ⟨_, h2 k⟩, ?_⟩
  ext κ
  rcases κ with i | k
  · rw [boxPoint_inl]
    by_cases hi : (i : ℕ) < m
    · rw [dif_pos hi]
      exact mul_div_cancel₀ _ hR.ne'
    · have h := (hb i).1
      rw [if_neg hi] at h
      rw [dif_neg hi, h]
  · rw [boxPoint_inr]
    have hp := (size_pos hR hε m k.1).ne'
    change _ * (2 * ((b (.inr k) / _ + 1) / 2) - 1) = _
    field_simp
    ring

/-- The interior of the cell corresponds to the interior of the cube. -/
theorem boxPoint_mem_interior_iff (hR : 0 < R) (hε : 0 < ε) (m : ℕ) (s : BoxCoordinate d m → I) :
    boxPoint R ε m s ∈ FlowSpace.interior d ε R m ↔ ∀ κ, s κ ≠ 0 ∧ s κ ≠ 1 := by
  have hI : ∀ t : I, t ≠ 0 ∧ t ≠ 1 ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
    intro t
    rw [unitInterval.coe_pos, unitInterval.coe_lt_one, unitInterval.pos_iff_ne_zero,
      unitInterval.lt_one_iff_ne_one]
  constructor
  · rintro h (⟨i, hi⟩ | k)
    · have h1 := (h i).1
      rw [if_pos hi, boxPoint_inl, dif_pos hi] at h1
      exact (hI _).2 ⟨(mul_pos_iff_of_pos_left hR).1 h1.1, (mul_lt_iff_lt_one_right hR).1 h1.2⟩
    · have hp := size_pos hR hε m k.1
      have h1 := (h k.1).2 k.2
      rw [boxPoint_inr, abs_mul, abs_of_pos hp, mul_lt_iff_lt_one_right hp, abs_lt] at h1
      exact (hI _).2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · refine fun h i => ⟨?_, fun k => ?_⟩
    · rw [boxPoint_inl]
      by_cases hi : (i : ℕ) < m
      · have h1 := (hI _).1 (h (.inl ⟨i, hi⟩))
        rw [if_pos hi, dif_pos hi]
        exact ⟨mul_pos hR h1.1, (mul_lt_iff_lt_one_right hR).2 h1.2⟩
      · rw [if_neg hi, dif_neg hi]
    · have hp := size_pos hR hε m i
      have h1 := (hI _).1 (h (.inr ⟨i, k⟩))
      rw [boxPoint_inr, abs_mul, abs_of_pos hp, mul_lt_iff_lt_one_right hp, abs_lt]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- The boundary of a cube with any finite index set is cofibred. -/
theorem cofibred_cubeBoundary_of_finite (A : Type*) [Finite A] :
    Cofibred {s : A → I | ∃ κ, s κ = 0 ∨ s κ = 1} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  let f : (A → I) ≃ₜ (Fin n → I) :=
    { toEquiv := e.arrowCongr (Equiv.refl I)
      continuous_toFun := Pi.continuous_precomp' e.symm
      continuous_invFun := Pi.continuous_precomp' e }
  convert (cofibred_cubeBoundary n).preimage_homeomorph f using 1
  ext s
  constructor
  · rintro ⟨κ, hκ⟩
    refine ⟨e κ, ?_⟩
    change s (e.symm (e κ)) = 0 ∨ s (e.symm (e κ)) = 1
    rwa [e.symm_apply_apply]
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, hi⟩

end StatementNotions.KhovanovFlow
