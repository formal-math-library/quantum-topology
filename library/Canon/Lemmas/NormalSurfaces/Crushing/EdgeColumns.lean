/-
The columns round the edges of a gluing with signs.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Cells
import Canon.Lemmas.NormalSurfaces.Crushing.SignedEdges
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Edge columns

Near the edge from `e 1` to `e 3` of a tetrahedron the points with `y (e 2) + y (e 0) ≤ 1/16`
and both long coordinates at most `3/4` form a prism, read by `(r, w, l)`: the sum of the short
coordinates is `r / 16`, divided in the ratio `1 - w : w`, and `l` runs from `-1` to `1` along the
edge.  The prisms round an edge class of a gluing with signs form a column, and two parameters
give one point exactly when they give one point of the cylinder, in which the prisms are the
sectors of the circle.

## Main definitions

* `NormalSurfaces.wedgePoint`: the point with given parameters.
* `NormalSurfaces.rimSetoid`, `NormalSurfaces.EdgeColumn`: sides and edges as pairs of circles of
  labels.
* `NormalSurfaces.EdgeColumn.point`, `NormalSurfaces.sectorPoint`: a column and its cylinder.

## Main results

* `NormalSurfaces.EdgeColumn.point_eq_point_iff`: the column is the cylinder.
* `NormalSurfaces.exists_columnPoint`: the points near edges are in columns.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Function Set TetrahedralGluing
open scoped unitInterval Real

namespace NormalSurfaces

/-- The parameters of a prism: the distance from the edge, the direction and the height. -/
abbrev Wedge : Type := I × I × Icc (-1 : ℝ) 1

/-- The coordinates of a point of the prism at the edge from `e 1` to `e 3`. -/
noncomputable def wedgePoint (e : Perm (Fin 4)) (p : Wedge) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => ![(p.1 : ℝ) * p.2.1 / 16,
      (1 - (p.1 : ℝ) / 16) / 2 - p.2.2 * (1 / 4 + (p.1 : ℝ) / 32),
      (p.1 : ℝ) * (1 - p.2.1) / 16,
      (1 - (p.1 : ℝ) / 16) / 2 + p.2.2 * (1 / 4 + (p.1 : ℝ) / 32)] (e.symm i), by
    obtain ⟨⟨r, hr0, hr1⟩, ⟨w, hw0, hw1⟩, ⟨l, hl0, hl1⟩⟩ := p
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only
      generalize e.symm i = j
      fin_cases j <;> simp <;> nlinarith
    · rw [Equiv.sum_comp e.symm
        (![r * w / 16, (1 - r / 16) / 2 - l * (1 / 4 + r / 32), r * (1 - w) / 16,
          (1 - r / 16) / 2 + l * (1 / 4 + r / 32)] : Fin 4 → ℝ), Fin.sum_univ_four]
      simp
      ring⟩

variable {e : Perm (Fin 4)} {p : Wedge}

/-- The coordinates at the corners of the prism's edge and off it. -/
theorem wedgePoint_apply (j : Fin 4) : (wedgePoint e p : Fin 4 → ℝ) (e j) =
    ![(p.1 : ℝ) * p.2.1 / 16, (1 - (p.1 : ℝ) / 16) / 2 - p.2.2 * (1 / 4 + (p.1 : ℝ) / 32),
      (p.1 : ℝ) * (1 - p.2.1) / 16,
      (1 - (p.1 : ℝ) / 16) / 2 + p.2.2 * (1 / 4 + (p.1 : ℝ) / 32)] j := by
  conv_rhs => rw [← e.symm_apply_apply j]
  rfl

/-- The coordinate of a wedge point at the corner `e 0`. -/
@[simp] theorem wedgePoint_apply_zero :
    (wedgePoint e p : Fin 4 → ℝ) (e 0) = (p.1 : ℝ) * p.2.1 / 16 := wedgePoint_apply 0

/-- The coordinate of a wedge point at the corner `e 1`, an end of the edge. -/
@[simp] theorem wedgePoint_apply_one : (wedgePoint e p : Fin 4 → ℝ) (e 1) =
    (1 - (p.1 : ℝ) / 16) / 2 - p.2.2 * (1 / 4 + (p.1 : ℝ) / 32) := wedgePoint_apply 1

/-- The coordinate of a wedge point at the corner `e 2`. -/
@[simp] theorem wedgePoint_apply_two :
    (wedgePoint e p : Fin 4 → ℝ) (e 2) = (p.1 : ℝ) * (1 - p.2.1) / 16 := wedgePoint_apply 2

/-- The coordinate of a wedge point at the corner `e 3`, an end of the edge. -/
@[simp] theorem wedgePoint_apply_three : (wedgePoint e p : Fin 4 → ℝ) (e 3) =
    (1 - (p.1 : ℝ) / 16) / 2 + p.2.2 * (1 / 4 + (p.1 : ℝ) / 32) := wedgePoint_apply 3

/-- The bounds of the coordinates of a point of a prism. -/
theorem wedgePoint_bounds (e : Perm (Fin 4)) (p : Wedge) :
    (wedgePoint e p : Fin 4 → ℝ) (e 0) ≤ 1 / 16 ∧ (wedgePoint e p : Fin 4 → ℝ) (e 2) ≤ 1 / 16 ∧
      (wedgePoint e p : Fin 4 → ℝ) (e 1) ∈ Icc (3 / 16) (3 / 4) ∧
      (wedgePoint e p : Fin 4 → ℝ) (e 3) ∈ Icc (3 / 16) (3 / 4) ∧
      (wedgePoint e p : Fin 4 → ℝ) (e 0) + (wedgePoint e p : Fin 4 → ℝ) (e 2) =
        (p.1 : ℝ) / 16 := by
  obtain ⟨⟨r, hr0, hr1⟩, ⟨w, hw0, hw1⟩, ⟨l, hl0, hl1⟩⟩ := p
  simp only [wedgePoint_apply_zero, wedgePoint_apply_one, wedgePoint_apply_two,
    wedgePoint_apply_three, mem_Icc]
  refine ⟨by nlinarith, by nlinarith, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by ring⟩ <;> nlinarith

/-- The prism depends continuously on the parameters. -/
theorem continuous_wedgePoint (e : Perm (Fin 4)) : Continuous (wedgePoint e) := by
  refine (continuous_pi fun i => ?_).subtype_mk _
  show Continuous fun p : Wedge => ![(p.1 : ℝ) * p.2.1 / 16,
      (1 - (p.1 : ℝ) / 16) / 2 - p.2.2 * (1 / 4 + (p.1 : ℝ) / 32),
      (p.1 : ℝ) * (1 - p.2.1) / 16,
      (1 - (p.1 : ℝ) / 16) / 2 + p.2.2 * (1 / 4 + (p.1 : ℝ) / 32)] (e.symm i)
  generalize e.symm i = j
  fin_cases j <;> simp <;> fun_prop

/-- A point near an edge has parameters. -/
theorem exists_wedgePoint (e : Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4))
    (hs : (y : Fin 4 → ℝ) (e 0) + (y : Fin 4 → ℝ) (e 2) ≤ 1 / 16)
    (h1 : (y : Fin 4 → ℝ) (e 1) ≤ 3 / 4) (h3 : (y : Fin 4 → ℝ) (e 3) ≤ 3 / 4) :
    ∃ p, wedgePoint e p = y := by
  set u := (y : Fin 4 → ℝ) (e 2)
  set v := (y : Fin 4 → ℝ) (e 0)
  have hu : 0 ≤ u := y.2.1 _
  have hv : 0 ≤ v := y.2.1 _
  have hsum : v + (y : Fin 4 → ℝ) (e 1) + u + (y : Fin 4 → ℝ) (e 3) = 1 := by
    rw [← Fin.sum_univ_four fun i => (y : Fin 4 → ℝ) (e i), Equiv.sum_comp e (y : Fin 4 → ℝ)]
    exact y.2.2
  set d := 1 / 4 + (u + v) / 2 with hd
  have hd0 : 0 < d := by positivity
  have hw : v / (u + v) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hl : ((y : Fin 4 → ℝ) (e 3) - (1 - (u + v)) / 2) / d ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hd0, div_le_one hd0]
    constructor <;> linarith
  refine ⟨(⟨16 * (u + v), by constructor <;> linarith⟩, ⟨v / (u + v), hw⟩, ⟨_, hl⟩),
    Subtype.ext (funext fun i => ?_)⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  have hv' : (u + v) * (v / (u + v)) = v := by
    rcases eq_or_ne (u + v) 0 with h | h
    · rw [h, zero_mul]; linarith
    · field_simp
  have hlv : ((y : Fin 4 → ℝ) (e 3) - (1 - (u + v)) / 2) / d * d =
      (y : Fin 4 → ℝ) (e 3) - (1 - (u + v)) / 2 := by field_simp
  refine (wedgePoint_apply (p := (_, _, _)) j).trans ?_
  show _ = (y : Fin 4 → ℝ) (e j)
  fin_cases j <;> simp
  · linear_combination hv'
  · linear_combination -hsum - hlv
  · linear_combination -hv'
  · linear_combination hlv

/-- The parameters of a point are unique up to the direction on the edge itself. -/
theorem eq_of_wedgePoint_eq {p q : Wedge} (h : wedgePoint e p = wedgePoint e q) :
    p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ ((p.1 : ℝ) = 0 ∨ p.2.1 = q.2.1) := by
  have h' : ∀ i, (wedgePoint e p : Fin 4 → ℝ) (e i) = (wedgePoint e q : Fin 4 → ℝ) (e i) :=
    fun i => by rw [h]
  have h0 := h' 0
  have h2 := h' 2
  have h3 := h' 3
  simp only [wedgePoint_apply_zero, wedgePoint_apply_two, wedgePoint_apply_three] at h0 h2 h3
  have hr : (p.1 : ℝ) = q.1 := by linarith
  refine ⟨Subtype.ext hr, Subtype.ext ?_, ?_⟩
  · rw [← hr] at h3
    exact mul_right_cancel₀ (b := 1 / 4 + (p.1 : ℝ) / 32) (by linarith [p.1.2.1]) (by linarith)
  · rcases eq_or_ne (p.1 : ℝ) 0 with h | h
    · exact .inl h
    · refine .inr (Subtype.ext (mul_left_cancel₀ h ?_))
      rw [← hr] at h0
      linarith

variable {τ : Type} (g : TetrahedralGluing τ) {μ : τ → ZMod 2}

/-- The mate of a point of the face `a`. -/
def acrossFace (a : Fin 4) (y : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
  ⟨(g.partner (y.1, a)).1, relabelPoint (g.vertexMap (y.1, a))⁻¹ y.2⟩

/-- Glued points are mates at a face on which the first lies. -/
theorem exists_eq_acrossFace {y z : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued y z) :
    ∃ a, (y.2 : Fin 4 → ℝ) a = 0 ∧ z = acrossFace g a y := by
  obtain ⟨a, ha, hz, hc⟩ := h
  obtain ⟨t, z⟩ := z
  obtain rfl : (g.partner (y.1, a)).1 = t := hz
  refine ⟨a, ha, Sigma.ext rfl (heq_of_eq ?_)⟩
  ext c
  have := hc ((g.vertexMap (y.1, a)).symm c)
  rwa [Equiv.apply_symm_apply] at this

/-- A point of a face is glued to its mate. -/
theorem glued_acrossFace {a : Fin 4} {y : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : (y.2 : Fin 4 → ℝ) a = 0) : g.Glued y (acrossFace g a y) :=
  ⟨a, h, rfl, fun c => by simp [acrossFace]⟩

/-- The point of the prism of a label. -/
noncomputable def labelPoint (L : RimLabel τ) (p : Wedge) : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
  ⟨L.1, wedgePoint L.2 p⟩

variable {g}

/-- The prism of the next label starts on the last face of the one before. -/
theorem acrossFace_labelPoint (hμ : IsSigning g μ) (L : PositiveLabel μ) (r w : I)
    (l : Icc (-1 : ℝ) 1) (h : (r : ℝ) * (1 - (w : ℝ)) = 0) :
    acrossFace g (L.1.2 2) (labelPoint L.1 (r, w, l)) =
      labelPoint (edgeWalk hμ L).1 (r, 0, l) := by
  rw [coe_edgeWalk]
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext c
  obtain ⟨j, rfl⟩ := (g.vertexMap (L.1.1, L.1.2 2) * (L.1.2 * swap 0 2)).surjective c
  show (wedgePoint L.1.2 (r, w, l) : Fin 4 → ℝ) ((g.vertexMap (L.1.1, L.1.2 2)).symm
      (((g.vertexMap (L.1.1, L.1.2 2) * (L.1.2 * swap 0 2) : Perm (Fin 4))) j)) =
    (wedgePoint (g.vertexMap (L.1.1, L.1.2 2) * (L.1.2 * swap 0 2)) (r, 0, l) : Fin 4 → ℝ) _
  rw [Perm.mul_apply, Equiv.symm_apply_apply, Perm.mul_apply, wedgePoint_apply, ← Perm.mul_apply,
    ← Perm.mul_apply, mul_assoc, wedgePoint_apply]
  fin_cases j <;> simp [swap_apply_of_ne_of_ne] <;> first | linarith | simpa using h

/-- Back across the first face of a prism. -/
theorem acrossFace_labelPoint_symm (hμ : IsSigning g μ) (L : PositiveLabel μ) (r w : I)
    (l : Icc (-1 : ℝ) 1) (h : (r : ℝ) * (w : ℝ) = 0) :
    acrossFace g ((edgeWalk hμ L).1.2 0) (labelPoint (edgeWalk hμ L).1 (r, w, l)) =
      labelPoint L.1 (r, 1, l) := by
  have hf : ((edgeWalk hμ L).1.1, (edgeWalk hμ L).1.2 0) = g.partner (L.1.1, L.1.2 2) := by
    rw [coe_edgeWalk]
    exact Prod.ext rfl (by simp [← g.vertexMap_self (L.1.1, L.1.2 2)])
  refine Sigma.ext (by simp [acrossFace, labelPoint, hf, g.partner_partner]) (heq_of_eq ?_)
  ext c
  obtain ⟨j, rfl⟩ := L.1.2.surjective c
  show (wedgePoint (edgeWalk hμ L).1.2 (r, w, l) : Fin 4 → ℝ)
      ((g.vertexMap ((edgeWalk hμ L).1.1, (edgeWalk hμ L).1.2 0)).symm (L.1.2 j)) = _
  rw [hf, g.vertexMap_partner, Perm.inv_def, Equiv.symm_symm]
  have hj : g.vertexMap (L.1.1, L.1.2 2) (L.1.2 j) = (edgeWalk hμ L).1.2 (swap 0 2 j) := by
    rw [coe_edgeWalk]
    simp only [Perm.mul_apply, swap_apply_self]
  rw [hj, wedgePoint_apply]
  show _ = (wedgePoint L.1.2 (r, 1, l) : Fin 4 → ℝ) (L.1.2 j)
  rw [wedgePoint_apply]
  fin_cases j <;> simp [swap_apply_of_ne_of_ne] <;> first | linarith | simpa using h

/-- Two steps of the flip give the label back. -/
theorem rimFlip_rimFlip {q : τ → Option (Fin 3)} (L : PositiveLabel μ) :
    rimFlip q (rimFlip q L) = L :=
  (rimFlip q).left_inv L

/-- The flip carries circles to circles. -/
theorem sameCycle_rimFlip {q : τ → Option (Fin 3)} (hμ : IsSigning g μ) {L M : PositiveLabel μ}
    (h : (rimWalk g q hμ).SameCycle L M) :
    (rimWalk g q hμ).SameCycle (rimFlip q L) (rimFlip q M) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, (rimFlip_zpow hμ k L).symm⟩

/-- Labels are of one side, or with no tetrahedron deleted of one edge, when their circles are
equal or opposite. -/
def rimSetoid (q : τ → Option (Fin 3)) (hμ : IsSigning g μ) : Setoid (PositiveLabel μ) where
  r L M := (rimWalk g q hμ).SameCycle L M ∨ (rimWalk g q hμ).SameCycle (rimFlip q L) M
  iseqv := by
    refine ⟨fun L => .inl (.refl _ _), fun {L M} h => ?_, fun {L M N} h h' => ?_⟩
    · refine h.imp (fun h => h.symm) fun h => ?_
      simpa [rimFlip_rimFlip] using (sameCycle_rimFlip hμ h).symm
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact .inl (h.trans h')
      · exact .inr ((sameCycle_rimFlip hμ h).trans h')
      · exact .inr (h.trans h')
      · exact .inl (by simpa [rimFlip_rimFlip] using (sameCycle_rimFlip hμ h).trans h')

/-- The edges of a gluing with signs. -/
abbrev EdgeColumn (hμ : IsSigning g μ) : Type := Quotient (rimSetoid (fun _ => none) hμ)

/-- The point of the cylinder of a parameter in the sector `j` of `k`. -/
noncomputable def sectorPoint (k : ℕ) (j : ℕ) (p : Wedge) : ℂ × ℝ :=
  ((p.1 : ℝ) • (Circle.exp (2 * π * ((j : ℝ) + p.2.1) / k) : ℂ), p.2.2)

/-- The sectors depend continuously on the parameters. -/
theorem continuous_sectorPoint (k j : ℕ) : Continuous (sectorPoint k j) := by
  unfold sectorPoint; fun_prop

/-- Two parameters in the sectors with one point of the cylinder. -/
theorem eq_of_sectorPoint_eq {k i j : ℕ} (hk : 0 < k) (hi : i < k) (hj : j < k) {p q : Wedge}
    (h : sectorPoint k i p = sectorPoint k j q) :
    p.2.2 = q.2.2 ∧ p.1 = q.1 ∧ ((p.1 : ℝ) = 0 ∨
      ((i : ℝ) + p.2.1 = j + q.2.1 ∨ (i : ℝ) + p.2.1 = j + q.2.1 + k ∨
        (j : ℝ) + q.2.1 = i + p.2.1 + k)) := by
  simp only [sectorPoint, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hn := congrArg norm h1
  simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg p.1.2.1,
    Real.norm_of_nonneg q.1.2.1] at hn
  refine ⟨Subtype.ext h2, Subtype.ext hn, or_iff_not_imp_left.2 fun hr => ?_⟩
  rw [← hn] at h1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext (smul_right_injective ℂ hr h1) :
    Circle.exp (2 * π * ((i : ℝ) + p.2.1) / k) = Circle.exp (2 * π * ((j : ℝ) + q.2.1) / k))
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hm' : (i : ℝ) + p.2.1 = j + q.2.1 + m * k := by
    field_simp at hm
    linear_combination hm
  have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have hb1 : -1 ≤ (m : ℝ) := by
    by_contra hlt
    nlinarith [p.2.1.2.1, q.2.1.2.2, (show (0 : ℝ) ≤ i from i.cast_nonneg), not_le.1 hlt]
  have hb2 : (m : ℝ) ≤ 1 := by
    by_contra hlt
    nlinarith [p.2.1.2.2, q.2.1.2.1, (show (0 : ℝ) ≤ j from j.cast_nonneg), not_le.1 hlt]
  have hm1 : -1 ≤ m := by exact_mod_cast hb1
  have hm2 : m ≤ 1 := by exact_mod_cast hb2
  rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1) with rfl | rfl | rfl <;> push_cast at hm'
  · right; right; linarith
  · left; linarith
  · right; left; linarith

/-- The sectors fill the cylinder. -/
theorem exists_sectorPoint_eq {k : ℕ} (hk : 0 < k) {z : ℂ × ℝ} (hz : ‖z.1‖ ≤ 1)
    (hl : z.2 ∈ Icc (-1 : ℝ) 1) : ∃ j < k, ∃ p, sectorPoint k j p = z := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, ‖z.1‖ • (ζ : ℂ) = z.1 := by
    rcases eq_or_ne z.1 0 with h | h
    · exact ⟨1, by simp [h]⟩
    · refine ⟨⟨‖z.1‖⁻¹ • z.1, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · simp [h]
      · simp [h]
  obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ : ∃ a ∈ Ico (0 : ℝ) (2 * π), Circle.exp a = ζ := by
    refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg ζ), ?_, ?_⟩
    · simpa using toIcoMod_mem_Ico' Real.two_pi_pos (Complex.arg (ζ : ℂ))
    · rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
  set b := a * k / (2 * π) with hb
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b < k := by
    rw [hb, div_lt_iff₀ Real.two_pi_pos]
    nlinarith
  refine ⟨⌊b⌋₊, (Nat.floor_lt hb0).2 hb1, (⟨‖z.1‖, norm_nonneg _, hz⟩,
    ⟨b - ⌊b⌋₊, by constructor <;> linarith [Nat.floor_le hb0, Nat.lt_floor_add_one b]⟩,
    ⟨z.2, hl⟩), Prod.ext ?_ rfl⟩
  have harg : 2 * π * ((⌊b⌋₊ : ℝ) + (b - ⌊b⌋₊)) / k = a := by
    rw [add_sub_cancel, hb]
    field_simp
  simp only [sectorPoint, harg, ha, hζ]

variable {hμ : IsSigning g μ}

/-- The label from which a column is read. -/
noncomputable def EdgeColumn.start (i : EdgeColumn hμ) : PositiveLabel μ := i.out

/-- The number of prisms of a column. -/
noncomputable def EdgeColumn.length (i : EdgeColumn hμ) : ℕ :=
  minimalPeriod (edgeWalk hμ) i.start

/-- The label of a prism of a column. -/
noncomputable def EdgeColumn.label (i : EdgeColumn hμ) (j : ℕ) : PositiveLabel μ :=
  (edgeWalk hμ)^[j] i.start

/-- The point of the glued space of a parameter of a column. -/
noncomputable def EdgeColumn.point (i : EdgeColumn hμ) (j : ℕ) (p : Wedge) : g.space :=
  Quot.mk g.Glued (labelPoint (i.label j).1 p)

/-- The labels of a column follow the walk about the edge. -/
theorem EdgeColumn.label_succ (i : EdgeColumn hμ) (j : ℕ) :
    i.label (j + 1) = edgeWalk hμ (i.label j) := iterate_succ_apply' _ _ _

/-- The labels of a column repeat after its length. -/
theorem EdgeColumn.label_add_length (i : EdgeColumn hμ) (j : ℕ) :
    i.label (j + i.length) = i.label j := by
  rw [label, label, iterate_add_apply, length, iterate_minimalPeriod]

/-- A prism meets the next one. -/
theorem EdgeColumn.point_succ (i : EdgeColumn hμ) (j : ℕ) (r w : I) (l : Icc (-1 : ℝ) 1)
    (h : (r : ℝ) * (1 - (w : ℝ)) = 0) : i.point j (r, w, l) = i.point (j + 1) (r, 0, l) := by
  rw [point, point, label_succ, ← acrossFace_labelPoint hμ (i.label j) r w l h]
  refine Quot.sound (glued_acrossFace g ?_)
  simp only [labelPoint, wedgePoint_apply_two]
  linarith

/-- On the edge all parameters give the points of the first prism. -/
theorem EdgeColumn.point_of_zero (i : EdgeColumn hμ) (l : Icc (-1 : ℝ) 1) :
    ∀ (j : ℕ) (w : I), i.point j (0, w, l) = i.point 0 (0, 0, l) := by
  have h0 : ∀ j, i.point j (0, 0, l) = i.point 0 (0, 0, l) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [← point_succ i j 0 0 l (by simp), ih]
  intro j w
  rw [point_succ i j 0 w l (by simp), h0]

/-- **Parameters with one point of the cylinder give one point.** -/
theorem EdgeColumn.point_eq_of_sectorPoint_eq (i : EdgeColumn hμ) {j j' : ℕ} (hj : j < i.length)
    (hj' : j' < i.length) {p q : Wedge}
    (h : sectorPoint i.length j p = sectorPoint i.length j' q) : i.point j p = i.point j' q := by
  obtain ⟨hl, hr, h⟩ := eq_of_sectorPoint_eq ((Nat.zero_le j).trans_lt hj) hj hj' h
  obtain ⟨r, w, l⟩ := p
  obtain ⟨r', w', l'⟩ := q
  obtain rfl : r = r' := hr
  obtain rfl : l = l' := hl
  rcases h with h | h
  · obtain rfl : r = 0 := Subtype.ext h
    rw [i.point_of_zero, i.point_of_zero l j']
  · -- read both ends of a prism at whole numbers
    have hw : ∀ (j : ℕ) (w : I), (w : ℝ) = 1 → i.point j (r, w, l) = i.point (j + 1) (r, 0, l) :=
      fun j w hw => i.point_succ j r w l (by simp [hw])
    have hper : ∀ j, i.point (j + i.length) (r, 0, l) = i.point j (r, 0, l) := fun j => by
      rw [point, point, label_add_length]
    have hval : ∀ (j : ℕ) (w : I) (m : ℕ), (j : ℝ) + w = m →
        i.point j (r, w, l) = i.point m (r, 0, l) := fun j w m hm => by
      have h1 : (j : ℝ) ≤ m := by linarith [w.2.1]
      have h2 : (m : ℝ) ≤ (j + 1 : ℕ) := by push_cast; linarith [w.2.2]
      rcases (by have := Nat.cast_le.1 h1; have := Nat.cast_le.1 h2; omega :
          m = j ∨ m = j + 1) with rfl | rfl
      · obtain rfl : w = 0 := Subtype.ext (show (w : ℝ) = 0 by linarith)
        rfl
      · exact hw j w (by push_cast at hm; linarith)
    rcases h with h | h | h
    · by_cases hjj : j = j'
      · subst hjj
        obtain rfl : w = w' := Subtype.ext (show (w : ℝ) = w' by linarith)
        rfl
      · rcases Nat.lt_or_gt_of_ne hjj with hlt | hlt
        · have h1 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hlt
          rw [hval j w j' (by linarith [w.2.2, w'.2.1]),
            hval j' w' j' (by linarith [w.2.2, w'.2.1])]
        · have h1 : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hlt
          rw [hval j w j (by linarith [w'.2.2, w.2.1]),
            hval j' w' j (by linarith [w'.2.2, w.2.1])]
    · have h1 : (j : ℝ) + 1 ≤ i.length := by exact_mod_cast hj
      rw [hval j w i.length (by linarith [w.2.2, w'.2.1, (j'.cast_nonneg : (0 : ℝ) ≤ j')]),
        hval j' w' 0 (by push_cast; linarith [w.2.2, w'.2.1, (j'.cast_nonneg : (0 : ℝ) ≤ j')])]
      simpa using hper 0
    · have h1 : (j' : ℝ) + 1 ≤ i.length := by exact_mod_cast hj'
      rw [hval j' w' i.length (by linarith [w'.2.2, w.2.1, (j.cast_nonneg : (0 : ℝ) ≤ j)]),
        hval j w 0 (by push_cast; linarith [w'.2.2, w.2.1, (j.cast_nonneg : (0 : ℝ) ≤ j)])]
      simpa using (hper 0).symm

variable [Finite τ]

/-- A column has prisms. -/
theorem EdgeColumn.length_pos (i : EdgeColumn hμ) : 0 < i.length :=
  minimalPeriod_pos_of_mem_periodicPts ((edgeWalk hμ).injective.mem_periodicPts _)

/-- The points of the prisms with the image of a given one have its point of the cylinder. -/
theorem EdgeColumn.exists_labelPoint_of_mk_eq (i : EdgeColumn hμ) {j : ℕ} (hj : j < i.length)
    (p : Wedge) {z : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : i.point j p = Quot.mk g.Glued z) : ∃ j' < i.length, ∃ q,
      sectorPoint i.length j' q = sectorPoint i.length j p ∧ labelPoint (i.label j').1 q = z := by
  have hk := i.length_pos
  refine mem_of_mk_eq (S := {z | ∃ j' < i.length, ∃ q,
      sectorPoint i.length j' q = sectorPoint i.length j p ∧ labelPoint (i.label j').1 q = z})
    (fun y hy z hyz => ?_) ⟨j, hj, p, rfl, rfl⟩ h
  obtain ⟨j', hj', ⟨r, w, l⟩, hq, rfl⟩ := hy
  obtain ⟨a, ha, rfl⟩ := exists_eq_acrossFace g hyz
  set L := i.label j' with hL
  have hb := wedgePoint_bounds L.1.2 (r, w, l)
  have hkR : (0 : ℝ) < i.length := Nat.cast_pos.2 hk
  have hsector : ∀ (m : ℕ) (w' : I), (r : ℝ) = 0 ∨
      (m : ℝ) + w' = j' + w ∨ (m : ℝ) + w' = j' + w + i.length ∨
        (m : ℝ) + w' + i.length = j' + w →
      sectorPoint i.length m (r, w', l) = sectorPoint i.length j p := fun m w' hm => by
    rw [← hq]
    refine Prod.ext ?_ rfl
    simp only [sectorPoint]
    rcases hm with h0 | hm
    · simp [h0]
    · refine congrArg (fun c : Circle => (r : ℝ) • (c : ℂ)) ?_
      rcases hm with hm | hm | hm
      · rw [hm]
      · rw [hm, Circle.exp_eq_exp]; exact ⟨1, by field_simp; push_cast; ring⟩
      · rw [← hm, Circle.exp_eq_exp]; exact ⟨-1, by field_simp; push_cast; ring⟩
  obtain ⟨c, hc⟩ : ∃ c, L.1.2 c = a := L.1.2.surjective a
  subst hc
  simp only [labelPoint] at ha
  have hc' : c = 0 ∨ c = 2 := by
    rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) c with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · linarith [hb.2.2.1.1, ha]
    · exact .inr rfl
    · linarith [hb.2.2.2.1.1, ha]
  rcases hc' with rfl | rfl
  · -- back
    rw [wedgePoint_apply_zero] at ha
    have hrw : (r : ℝ) * w = 0 := by linarith
    obtain ⟨m, hm, hmL, hsec⟩ : ∃ m < i.length, edgeWalk hμ (i.label m) = L ∧
        ((m : ℝ) + 1 = j' ∨ (m : ℝ) + 1 = j' + i.length) := by
      rcases Nat.eq_zero_or_pos j' with rfl | hpos
      · refine ⟨i.length - 1, by omega, ?_, .inr ?_⟩
        · rw [← EdgeColumn.label_succ, Nat.sub_add_cancel hk, hL]
          simpa using i.label_add_length 0
        · rw [Nat.cast_sub hk]; push_cast; ring
      · refine ⟨j' - 1, by omega, ?_, .inl ?_⟩
        · rw [← EdgeColumn.label_succ, Nat.sub_add_cancel hpos]
        · rw [Nat.cast_sub hpos]; push_cast; ring
    refine ⟨m, hm, (r, 1, l), hsector m 1 ?_, ?_⟩
    · rcases mul_eq_zero.1 hrw with h0 | h0
      · exact .inl h0
      · refine .inr ?_
        rw [h0, add_zero, Icc.coe_one]
        exact hsec.imp_right .inl
    · rw [← hmL]
      exact (acrossFace_labelPoint_symm hμ (i.label m) r w l hrw).symm
  · -- on
    rw [wedgePoint_apply_two] at ha
    have hrw : (r : ℝ) * (1 - w) = 0 := by linarith
    obtain ⟨m, hm, hmL, hsec⟩ : ∃ m < i.length, i.label m = edgeWalk hμ L ∧
        ((m : ℝ) = j' + 1 ∨ (m : ℝ) + i.length = j' + 1) := by
      rcases Nat.lt_or_ge (j' + 1) i.length with hlt | hge
      · exact ⟨j' + 1, hlt, i.label_succ j', .inl (by push_cast; ring)⟩
      · refine ⟨0, hk, ?_, .inr ?_⟩
        · rw [hL, ← EdgeColumn.label_succ, show j' + 1 = 0 + i.length by omega, i.label_add_length]
        · rw [show i.length = j' + 1 by omega]; push_cast; ring
    refine ⟨m, hm, (r, 0, l), hsector m 0 ?_, ?_⟩
    · rcases mul_eq_zero.1 hrw with h0 | h0
      · exact .inl h0
      · refine .inr ?_
        rw [show (w : ℝ) = 1 by linarith, Icc.coe_zero, add_zero]
        exact hsec.imp_right .inr
    · rw [hmL]
      exact (acrossFace_labelPoint hμ L r w l hrw).symm

/-- **The column is the cylinder, and two columns are disjoint.** -/
theorem EdgeColumn.point_eq_point_iff (i i' : EdgeColumn hμ) {j j' : ℕ} (hj : j < i.length)
    (hj' : j' < i'.length) {p q : Wedge} :
    i.point j p = i'.point j' q ↔
      i = i' ∧ sectorPoint i.length j p = sectorPoint i'.length j' q := by
  constructor
  · intro h
    obtain ⟨m, hm, s, hs, heq⟩ := i.exists_labelPoint_of_mk_eq hj p h
    simp only [labelPoint, Sigma.mk.injEq] at heq
    obtain ⟨ht, hy⟩ := heq
    replace hy := eq_of_heq hy
    set L := i.label m
    set M := i'.label j'
    -- the long coordinates agree
    have hends : edgeEnds L.1 = edgeEnds M.1 ∨
        edgeEnds (rimFlip (fun _ => none) L).1 = edgeEnds M.1 := by
      have hb := wedgePoint_bounds L.1.2 s
      have hb' := wedgePoint_bounds M.1.2 q
      have hlong : ∀ c, (c = 1 ∨ c = 3) → M.1.2 c = L.1.2 1 ∨ M.1.2 c = L.1.2 3 := fun c hc => by
        obtain ⟨d, hd⟩ := L.1.2.surjective (M.1.2 c)
        have h1 : (3 / 16 : ℝ) ≤ (wedgePoint L.1.2 s : Fin 4 → ℝ) (L.1.2 d) := by
          rw [hy, hd]
          rcases hc with rfl | rfl
          · exact hb'.2.2.1.1
          · exact hb'.2.2.2.1.1
        rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) d with
          rfl | rfl | rfl | rfl
        · linarith [hb.1]
        · exact .inl hd.symm
        · linarith [hb.2.1]
        · exact .inr hd.symm
      have hne : M.1.2 1 ≠ M.1.2 3 := M.1.2.injective.ne (by decide)
      rw [edgeEnds_rimFlip]
      simp only [edgeEnds, ht, Prod.mk.injEq, true_and]
      rcases hlong 1 (.inl rfl) with h1 | h1 <;> rcases hlong 3 (.inr rfl) with h3 | h3
      · exact absurd (h1.trans h3.symm) hne
      · exact .inl ⟨h1.symm, h3.symm⟩
      · exact .inr ⟨h1.symm, h3.symm⟩
      · exact absurd (h1.trans h3.symm) hne
    have hcyc : (edgeWalk hμ).SameCycle i.start L := ⟨m, by rw [zpow_natCast, Perm.coe_pow]; rfl⟩
    have hcyc' : (edgeWalk hμ).SameCycle i'.start M :=
      ⟨j', by rw [zpow_natCast, Perm.coe_pow]; rfl⟩
    have hii : i = i' := by
      rw [← Quotient.out_eq i, ← Quotient.out_eq i']
      refine Quotient.sound ?_
      rcases hends with h1 | h1
      · exact .inl (hcyc.trans (eq_of_edgeEnds_eq h1 ▸ hcyc'.symm))
      · exact .inr ((sameCycle_rimFlip hμ hcyc).trans (eq_of_edgeEnds_eq h1 ▸ hcyc'.symm))
    subst hii
    refine ⟨rfl, ?_⟩
    have hLM : L = M := by
      rcases hends with h1 | h1
      · exact eq_of_edgeEnds_eq h1
      · refine absurd ?_ (not_sameCycle_rimFlip (q := fun _ => none) hμ L)
        rw [eq_of_edgeEnds_eq h1]
        exact hcyc.symm.trans hcyc'
    obtain rfl : m = j' := iterate_injOn_Iio_minimalPeriod hm hj' hLM
    obtain ⟨h1, h2, h3⟩ := eq_of_wedgePoint_eq hy
    rw [← hs]
    refine Prod.ext ?_ (congrArg Subtype.val h2)
    simp only [sectorPoint, h1]
    rcases h3 with h3 | h3
    · rw [h1] at h3; simp [h3]
    · rw [h3]
  · rintro ⟨rfl, h⟩
    exact i.point_eq_of_sectorPoint_eq hj hj' h

/-- **Every point near an edge lies in a column.** -/
theorem exists_columnPoint (hμ : IsSigning g μ) (t : τ) (y : stdSimplex ℝ (Fin 4)) {a b : Fin 4}
    (hab : a ≠ b) (ha : (y : Fin 4 → ℝ) a ≤ 3 / 4) (hb : (y : Fin 4 → ℝ) b ≤ 3 / 4)
    (hs : 1 - (y : Fin 4 → ℝ) a - (y : Fin 4 → ℝ) b ≤ 1 / 16) :
    ∃ i : EdgeColumn hμ, ∃ j < i.length, ∃ p, labelPoint (i.label j).1 p = ⟨t, y⟩ := by
  obtain ⟨L₀, hL₀⟩ := exists_positiveLabel (μ := μ) t hab
  simp only [edgeEnds, Prod.mk.injEq] at hL₀
  obtain ⟨i, hi⟩ : ∃ i : EdgeColumn hμ, i = Quotient.mk _ L₀ := ⟨_, rfl⟩
  obtain ⟨L, hcyc, hLt, hLe⟩ : ∃ L, (edgeWalk hμ).SameCycle i.start L ∧ L.1.1 = t ∧
      (L.1.2 1 = a ∧ L.1.2 3 = b ∨ L.1.2 1 = b ∧ L.1.2 3 = a) := by
    rcases Quotient.exact (s := rimSetoid (fun _ => none) hμ)
        ((Quotient.out_eq i).trans hi) with h | h
    · exact ⟨L₀, h, hL₀.1, .inl hL₀.2⟩
    · refine ⟨rimFlip (fun _ => none) L₀, ?_, hL₀.1, .inr ?_⟩
      · simpa [rimFlip_rimFlip, EdgeColumn.start] using sameCycle_rimFlip hμ h
      · simp [coe_rimFlip_none, swap_apply_of_ne_of_ne, hL₀.2.1, hL₀.2.2]
  obtain ⟨j, hj, rfl⟩ : ∃ j < i.length, i.label j = L := by
    obtain ⟨m, hm⟩ := hcyc.exists_nat_pow_eq
    refine ⟨m % i.length, Nat.mod_lt _ i.length_pos, ?_⟩
    rw [EdgeColumn.label, EdgeColumn.length, iterate_mod_minimalPeriod_eq, ← hm, Perm.coe_pow]
  obtain ⟨p, hp⟩ := exists_wedgePoint (i.label j).1.2 y
    (by
      have hsum : ∑ c, (y : Fin 4 → ℝ) ((i.label j).1.2 c) = 1 := by
        rw [Equiv.sum_comp (i.label j).1.2 (y : Fin 4 → ℝ)]; exact y.2.2
      rw [Fin.sum_univ_four] at hsum
      rcases hLe with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rw [h1, h3] at hsum <;> linarith)
    (by rcases hLe with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> assumption)
    (by rcases hLe with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rw [h3] <;> assumption)
  exact ⟨i, j, hj, p, by simp only [labelPoint, hp, hLt]⟩

end NormalSurfaces
