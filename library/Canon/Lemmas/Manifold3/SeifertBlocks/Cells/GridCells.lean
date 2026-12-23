/-
The open cells of the grids of Seifert blocks in the boundaries of the discs and balls.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Lifts
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.Tori

/-!
# Open cells of the grids and the boundaries of the discs and balls

An open cell of a grid lies in a band or outside it, and where the chain of a meridian or a band
has a non-zero coefficient, the open cell lies in the boundary of the disc or the ball.

* `Manifold3.SeifertBlocks.openGridCell`: the open cells of a grid.
* `Manifold3.SeifertBlocks.exists_openGridCell_subset_band`: the band consists of open cells.
* `Manifold3.SeifertBlocks.openGridCell_subset_discCell`,
  `Manifold3.SeifertBlocks.openGridCell_subset_ballCell`: the supports of the chains.
-/

open Set
open scoped Manifold ContDiff
open Gauge.SeifertTorsion (side nodeRep meridians bands capIndex)

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) {n : ℕ}

/-- The open cell of the grid `i` with the sides `f`, `g` at a lattice point. -/
def openGridCell (N : ℕ) (i : Fin 3) (f g : Bool) (x : ℤ × ℤ) : Set M :=
  B.gridPoint N i '' (side f x.1 ×ˢ side g x.2)

/-- The grids are periodic. -/
theorem gridPoint_add {N : ℕ} (hN : N ≠ 0) (i : Fin 3) (x : ℝ × ℝ) (p q : ℤ) :
    B.gridPoint N i (x.1 + p * N, x.2 + q * N) = B.gridPoint N i x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hring : ∀ k χ, ring k 0 (χ + p * (2 * Real.pi)) = ring k 0 χ := by
    intro k χ
    have e1 := Complex.exp_int_mul_two_pi_mul_I p
    fin_cases k <;>
      simp [ring, neg_add_rev, add_mul, Complex.exp_add, show (p : ℂ) * (2 * (Real.pi : ℂ)) *
        Complex.I = (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, e1, Complex.exp_neg]
  rw [gridPoint, gridPoint, gridCircle, gridCircle,
    show 2 * Real.pi * (x.1 + p * N) / N + endShift i =
      2 * Real.pi * x.1 / N + endShift i + p * (2 * Real.pi) by field_simp; ring, hring,
    show 2 * Real.pi * (x.2 + q * N) / N = 2 * Real.pi * x.2 / N + q * (2 * Real.pi) by
      field_simp]
  exact B.pants_add_int _ (ring_mem_domain _ _ _) q

/-- The open cells are periodic. -/
theorem openGridCell_add {N : ℕ} (hN : N ≠ 0) (i : Fin 3) (f g : Bool) (x : ℤ × ℤ) (p q : ℤ) :
    B.openGridCell N i f g (x.1 + p * N, x.2 + q * N) = B.openGridCell N i f g x := by
  have hside : ∀ (f : Bool) (z d : ℤ) (t : ℝ), t + d ∈ side f (z + d) ↔ t ∈ side f z := by
    intro f z d t
    cases f <;> simp [side, add_right_comm _ (d : ℝ) 1]
  have hcast : ∀ (d : ℤ) (t : ℝ), t + ((d * N : ℤ) : ℝ) = t + d * N := fun d t => by push_cast; rfl
  ext y
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨(u - p * N, v - q * N), ⟨?_, ?_⟩, ?_⟩
    · refine (hside f x.1 (p * N) _).1 ?_
      rw [hcast, sub_add_cancel]
      exact hu
    · refine (hside g x.2 (q * N) _).1 ?_
      rw [hcast, sub_add_cancel]
      exact hv
    · exact (B.gridPoint_add hN i (u - p * N, v - q * N) p q).symm.trans (by simp)
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨(u + p * N, v + q * N), ⟨?_, ?_⟩, B.gridPoint_add hN i (u, v) p q⟩
    · show u + (p : ℝ) * N ∈ _
      rw [← hcast]; exact (hside f x.1 (p * N) u).2 hu
    · show v + (q : ℝ) * N ∈ _
      rw [← hcast]; exact (hside g x.2 (q * N) v).2 hv

/-- A lattice point as a node of the product after a translation. -/
theorem exists_nodeRep_eq (x : ℤ × ℤ) :
    ∃ (j y : Fin (n + 1)) (p q : ℤ),
      x = (nodeRep j + p * (n + 1 : ℕ), ((y : ℕ) : ℤ) + q * (n + 1 : ℕ)) := by
  set N : ℤ := ((n + 1 : ℕ) : ℤ) with hN
  have hN0 : 0 < N := by omega
  have key : ∀ z : ℤ, ∃ (j : Fin (n + 1)) (p : ℤ), z = ((j : ℕ) : ℤ) + p * N := by
    intro z
    have h1 := Int.emod_nonneg z hN0.ne'
    have h2 := Int.emod_lt_of_pos z hN0
    refine ⟨⟨(z % N).toNat, by omega⟩, z / N, ?_⟩
    rw [Int.toNat_of_nonneg h1, mul_comm (z / N) N]
    exact (Int.emod_add_mul_ediv z N).symm
  obtain ⟨j, p, hp⟩ := key x.1
  obtain ⟨y, q, hq⟩ := key x.2
  by_cases hj : j = 0
  · refine ⟨j, y, p - 1, q, Prod.ext ?_ hq⟩
    subst hj
    rw [hp, nodeRep, if_pos rfl, Fin.val_zero, hN]
    push_cast
    ring
  · exact ⟨j, y, p, q, Prod.ext (by rw [hp, nodeRep, if_neg hj]) hq⟩

variable {mid : Fin (n + 1)}

/-- A point of a band is in an open cell of the grid inside the band, not a square for a band
without width. -/
theorem exists_openGridCell_subset_band (i : Fin 3) (k l : ℤ) {y : M}
    (hy : y ∈ B.gridPoint (n + 1) i '' {x | 0 ≤ (B.endSlope hβ i).height (mid : ℕ) k x ∧
      (B.endSlope hβ i).height (mid : ℕ) l x ≤ 0}) :
    ∃ (f g : Bool) (j z : Fin (n + 1)),
      y ∈ B.openGridCell (n + 1) i f g (nodeRep j, ((z : ℕ) : ℤ)) ∧
        B.openGridCell (n + 1) i f g (nodeRep j, ((z : ℕ) : ℤ)) ⊆ B.gridPoint (n + 1) i ''
          {x | 0 ≤ (B.endSlope hβ i).height (mid : ℕ) k x ∧
            (B.endSlope hβ i).height (mid : ℕ) l x ≤ 0} ∧
        (k = l → f.toNat + g.toNat < 2) := by
  obtain ⟨⟨u, v⟩, ⟨h1, h2⟩, rfl⟩ := hy
  obtain ⟨f, hf⟩ := Gauge.SeifertTorsion.exists_mem_side u
  obtain ⟨g, hg⟩ := Gauge.SeifertTorsion.exists_mem_side v
  obtain ⟨j, z, p, q, hx⟩ := exists_nodeRep_eq (n := n) (⌊u⌋, ⌊v⌋)
  rw [Prod.mk.injEq] at hx
  refine ⟨f, g, j, z, ?_, ?_, ?_⟩
  on_goal 3 =>
    rintro rfl
    cases f <;> cases g <;> try decide
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := And.intro hf hg
    obtain ⟨s1, s2⟩ := (B.endSlope hβ i).height_square_sign (mid : ℕ) k ⌊u⌋ ⌊v⌋
      (u := u - ⌊u⌋) (v := v - ⌊v⌋) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [add_sub_cancel, add_sub_cancel] at s1 s2
    rcases le_or_gt (k * ((mid : ℕ) : ℤ)) ((B.endSlope hβ i).low (⌊u⌋, ⌊v⌋)) with e | e
    · exact absurd (s1 e) (not_lt.2 h2)
    · exact absurd (s2 e) (not_lt.2 h1)
  all_goals rw [← B.openGridCell_add n.succ_ne_zero i f g (nodeRep j, ((z : ℕ) : ℤ)) p q]
  · exact ⟨(u, v), ⟨hx.1 ▸ hf, hx.2 ▸ hg⟩, rfl⟩
  · rintro _ ⟨x', hx', rfl⟩
    rw [← hx.1, ← hx.2] at hx'
    exact ⟨x', ⟨((B.endSlope hβ i).height_const _ k (x := (u, v)) ⟨hf, hg⟩ hx').1 h1,
      ((B.endSlope hβ i).height_const _ l (x := (u, v)) ⟨hf, hg⟩ hx').2 h2⟩, rfl⟩

variable (hmid : 2 * (mid : ℕ) = n + 1) (hw : ∀ i, (B.endSlope hβ i).width ≤ ((mid : ℕ) : ℤ))
include hmid hw

/-- The open cells in the chain of a meridian lie in the boundary of its disc. -/
theorem openGridCell_subset_discCell (i : Fin 3) (j y : Fin (n + 1)) (c : Fin 3 × Bool) :
    (meridians (B.endSlope hβ) (1 : Fin 3 → ℤ) mid (Sum.inl (Sum.inl (i, j), y)) c ≠ 0 →
      B.openGridCell (n + 1) i true false (nodeRep j, ((y : ℕ) : ℤ)) ⊆
        B.discCell hβ (mid : ℕ) c '' Metric.sphere 0 1) ∧
    (meridians (B.endSlope hβ) (1 : Fin 3 → ℤ) mid (Sum.inr ((i, j), y)) c ≠ 0 →
      B.openGridCell (n + 1) i false true (nodeRep j, ((y : ℕ) : ℤ)) ⊆
        B.discCell hβ (mid : ℕ) c '' Metric.sphere 0 1) := by
  have hh : (0 : ℤ) < ((mid : ℕ) : ℤ) := by omega
  have hN : ((n + 1 : ℕ) : ℤ) = 2 * ((mid : ℕ) : ℤ) := by omega
  rw [B.image_discCell_sphere hβ hw, hmid]
  have htrans : ∀ (f g : Bool) (e : ℤ), B.openGridCell (n + 1) c.1 f g
      (nodeRep j + 2 * ((mid : ℕ) : ℤ) * (B.endSlope hβ c.1).b * e,
        ((y : ℕ) : ℤ) + 2 * ((mid : ℕ) : ℤ) * (B.endSlope hβ c.1).a * e) =
      B.openGridCell (n + 1) c.1 f g (nodeRep j, ((y : ℕ) : ℤ)) := fun f g e => by
    rw [← B.openGridCell_add n.succ_ne_zero c.1 f g (nodeRep j, ((y : ℕ) : ℤ))
      ((B.endSlope hβ c.1).b * e) ((B.endSlope hβ c.1).a * e)]
    congr 1
    simp only [Nat.succ_eq_add_one, hN]
    exact Prod.ext (by ring) (by ring)
  constructor <;> intro hne <;>
    simp only [meridians, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall,
      Pi.one_apply] at hne <;>
    obtain ⟨rfl, hne⟩ := hne
  · obtain ⟨e, he⟩ := Gauge.SeifertTorsion.Slope.exists_height_eq_zero_of_arc hh hne
    rw [← htrans true false e]
    exact image_mono fun x hx => he x hx
  · obtain ⟨e, he⟩ := Gauge.SeifertTorsion.Slope.exists_height_eq_zero_of_fibre hh hne
    rw [← htrans false true e]
    exact image_mono fun x hx => he x hx

/-- The open squares in the chain of a band lie in the boundary of its ball. -/
theorem openGridCell_subset_ballCell (i : Fin 3) (j y : Fin (n + 1)) (c : Fin 3 × Bool)
    (hne : bands (B.endSlope hβ) (1 : Fin 3 → ℤ) mid (Sum.inr (Sum.inl (i, j), y)) c ≠ 0) :
    B.openGridCell (n + 1) i true true (nodeRep j, ((y : ℕ) : ℤ)) ⊆
      B.ballCell hβ (mid : ℕ) c '' Metric.sphere 0 1 := by
  have hh : (0 : ℤ) < ((mid : ℕ) : ℤ) := by omega
  have hN : ((n + 1 : ℕ) : ℤ) = 2 * ((mid : ℕ) : ℤ) := by omega
  simp only [bands, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall, Pi.one_apply] at hne
  obtain ⟨rfl, hne⟩ := hne
  obtain ⟨e, he⟩ := Gauge.SeifertTorsion.Slope.exists_height_band hh hne
  rw [B.image_ballCell_sphere hβ hw, hmid, ← B.openGridCell_add n.succ_ne_zero c.1 true true
    (nodeRep j, ((y : ℕ) : ℤ)) ((B.endSlope hβ c.1).b * e) ((B.endSlope hβ c.1).a * e)]
  refine (image_mono fun x hx => he x ?_).trans subset_union_right
  simp only [Nat.succ_eq_add_one, hN] at hx
  convert hx using 3 <;> ring

end Manifold3.SeifertBlocks
