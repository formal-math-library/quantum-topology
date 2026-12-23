import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.TurnProgress
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.DirectedMotion
import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Motion

/-!
# From halfway quarters to linear ones

On a drawing with chosen places at which the time starts, spokes against the level fields have an
angle that follows the count of quarter turns, either linear or halfway inside each step, or a
mixture of both, the halfway ones lengthened by the root of two. For short spokes and fine meshes
the mixtures give straight strips, so a piecewise affine homeomorphism that fixes the polygons
carries the halfway strips onto the linear ones.

## Main definitions

* `Canon.LinkDiagram.PathDrawing.turnMix`, `Canon.LinkDiagram.PathDrawing.shiftedCurve`,
  `Canon.LinkDiagram.PathDrawing.shiftedField`, `Canon.LinkDiagram.PathDrawing.shiftedSum`,
  `Canon.LinkDiagram.PathDrawing.mixLength`, `Canon.LinkDiagram.PathDrawing.mixSpokes`.

## Main results

* `Canon.LinkDiagram.PathDrawing.exists_eventually_mixCarries`
-/

noncomputable section

open Set Filter Function Real
open scoped Topology

namespace Canon.LinkDiagram.PathDrawing

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : LinkDiagram} (P : D.PathDrawing)

/-- A mixture of the halfway and the linear count, linear at `u = 1`. -/
def turnMix (i : Fin P.numPolygons) (a : ℕ) (u t : ℝ) : ℝ :=
  (1 - u) * P.turnMean i a t + u * P.turnProgress i a t

/-- The polygon of a component, its time starting at a place. -/
def shiftedCurve (a : Fin P.numPolygons → ℕ) (i : Fin P.numPolygons) (t : ℝ) : Space :=
  Polygon.curve (P.size i) (P.polygon i) (Polygon.uniformTime (P.size i)) (max · 0)
    (t + (a i : ℝ) / P.size i)

/-- The level field of a component, its time starting at a place. -/
def shiftedField (a : Fin P.numPolygons → ℕ) (i : Fin P.numPolygons) (t : ℝ) : Space :=
  Polygon.levelField (P.size i) (P.polygon i) (t + (a i : ℝ) / P.size i)

/-- The level field before it is made unit, its time starting at a place. -/
def shiftedSum (a : Fin P.numPolygons → ℕ) (i : Fin P.numPolygons) (t : ℝ) : Space :=
  Polygon.curve (P.size i) (Polygon.levelSum (P.size i) (P.polygon i))
    (Polygon.uniformTime (P.size i)) (max · 0) (t + (a i : ℝ) / P.size i)

/-- The lengths of the spokes of a mixture. -/
def mixLength (a : Fin P.numPolygons → ℕ) (u : ℝ) (i : Fin P.numPolygons) (t : ℝ) : ℝ :=
  ((1 - u) * √(1 + sin (π * P.turnMean i (a i) t) ^ 2) + u) *
    ((P.size i : ℝ) / 2 * ‖P.shiftedSum a i t‖)

/-- The spokes of a mixture at the nodes of mesh `1 / N`, starting from the quarters `q`. -/
def mixSpokes (N : ℕ) (lam : ℝ) (a : Fin P.numPolygons → ℕ) (q : Fin P.numPolygons → ℤ) (u : ℝ) :
    Bool → Fin P.numPolygons → ℤ → Space :=
  nodeSpokes N lam (fun i s => levelNormal (P.shiftedField a i s)) (P.shiftedField a)
    (fun i n => π / 2 * (q i + P.turnMix i (a i) u (n / N)))
    (fun i n => π * P.turnMix i (a i) u (n / N) - π) (fun i n => P.mixLength a u i (n / N))

/-- A curve through periodic points, its time shifted by whole steps, on one step. -/
private theorem curve_shift {m : ℕ} {p : ℕ → Space} (hm : 0 < m) (hp : ∀ l, p (l + m) = p l)
    (a : ℕ) (j : ℤ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Polygon.curve m p (Polygon.uniformTime m) (max · 0) ((j + τ) / m + (a : ℝ) / m) =
      (1 - τ) • p (a + (j % (m : ℤ)).toNat) + τ • p (a + (j % (m : ℤ)).toNat + 1) := by
  have hmul : ∀ l c, p (l + c * m) = p l := fun l c => by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  have hmod : ∀ l, p (l % m) = p l ∧ p (l % m + 1) = p (l + 1) := fun l => by
    have e := Nat.mod_add_div l m
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [← e, Nat.mul_comm, hmul]
    · conv_rhs => rw [← e, Nat.mul_comm, Nat.add_right_comm, hmul]
  rw [← add_div, show (j : ℝ) + τ + a = ((j + a : ℤ) : ℝ) + τ by push_cast; ring,
    Polygon.curve_max_uniformTime
      (Polygon.isTimed_uniformTime hm (by simpa using hp 0)) (j + a) hτ]
  have e : ((j + a) % (m : ℤ)).toNat = (a + (j % (m : ℤ)).toNat) % m := by
    have h0 := Int.toNat_of_nonneg (Int.emod_nonneg j (show (m : ℤ) ≠ 0 by omega))
    rw [← Int.toNat_natCast ((a + (j % (m : ℤ)).toNat) % m)]
    congr 1
    push_cast
    rw [h0, Int.add_emod_emod, add_comm]
  rw [e, (hmod _).1, (hmod _).2]

variable {P} {a : Fin P.numPolygons → ℕ}

/-- The shifted polygon and the shifted sum on one step. -/
theorem shifted_eq (i : Fin P.numPolygons) (j : ℤ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let K := a i + (j % (P.size i : ℤ)).toNat
    P.shiftedCurve a i ((j + τ) / P.size i) =
        (1 - τ) • P.polygon i K + τ • P.polygon i (K + 1) ∧
      P.shiftedSum a i ((j + τ) / P.size i) =
        (1 - τ) • Polygon.levelSum (P.size i) (P.polygon i) K +
          τ • Polygon.levelSum (P.size i) (P.polygon i) (K + 1) :=
  ⟨curve_shift (P.size_pos i) (fun l => by simp only [polygon, P.place_add_size]) _ _ hτ,
    curve_shift (P.size_pos i) (Polygon.levelSum_add _ _) _ _ hτ⟩

/-- The shifted field is the sum made unit. -/
theorem shiftedField_eq (i : Fin P.numPolygons) (t : ℝ) :
    P.shiftedField a i t = ‖P.shiftedSum a i t‖⁻¹ • P.shiftedSum a i t := rfl

/-- The sum is level, not zero and at most two long. -/
theorem shiftedSum_spec (i : Fin P.numPolygons) (t : ℝ) :
    P.shiftedSum a i t 2 = 0 ∧ 0 < ‖P.shiftedSum a i t‖ ∧ ‖P.shiftedSum a i t‖ ≤ 2 := by
  have hm : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
  have hedge : ∀ l, Polygon.levelEdge (P.size i) (P.polygon i) l 2 = 0 ∧
      ‖Polygon.levelEdge (P.size i) (P.polygon i) l‖ ≤ 1 := fun l => by
    simp only [Polygon.levelEdge]
    refine ⟨by simp, ?_⟩
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hsum : ∀ l, Polygon.levelSum (P.size i) (P.polygon i) l 2 = 0 ∧
      ‖Polygon.levelSum (P.size i) (P.polygon i) l‖ ≤ 2 := fun l =>
    ⟨by simp [Polygon.levelSum, (hedge _).1], (norm_add_le _ _).trans
      (by linarith [(hedge l).2, (hedge (l + (P.size i - 1))).2])⟩
  have hpos : 0 < ‖P.shiftedSum a i t‖ := norm_pos_iff.2 fun h => by
    have := (P.isLevelDirection_levelField i).norm_eq (t + (a i : ℝ) / P.size i)
    rw [show Polygon.levelField (P.size i) (P.polygon i) (t + (a i : ℝ) / P.size i) =
      P.shiftedField a i t from rfl, shiftedField_eq, h] at this
    simp at this
  set τ := Int.fract ((P.size i : ℝ) * t)
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have e := (shifted_eq (a := a) i ⌊(P.size i : ℝ) * t⌋ hτ).2
  rw [Int.floor_add_fract, mul_div_cancel_left₀ _ hm.ne'] at e
  refine ⟨by simp [e, (hsum _).1], hpos, ?_⟩
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2), Real.norm_of_nonneg hτ.1]
  nlinarith [mul_le_mul_of_nonneg_left (hsum (a i + (⌊(P.size i : ℝ) * t⌋ %
    (P.size i : ℤ)).toNat)).2 (sub_nonneg.2 hτ.2), mul_le_mul_of_nonneg_left
      (hsum (a i + (⌊(P.size i : ℝ) * t⌋ % (P.size i : ℤ)).toNat + 1)).2 hτ.1]

variable (P a) in
/-- The shifted polygons with their shifted level fields are a directed motion at rest. -/
theorem isDirectedMotion_shifted :
    IsDirectedMotion (fun _ => P.shiftedCurve a) fun _ => P.shiftedField a :=
  (Polygon.isDirectedMotion_polygons P.isEmbedded_polygon (fun _ _ h => P.disjoint_pointSet h)
    P.isLevelDirection_levelField).changeParameter
      (σ := fun _ i t => t + (a i : ℝ) / P.size i) (fun _ => by fun_prop)
      (fun _ _ _ => by ring) one_pos (fun _ _ s t _ => by linarith) (K := 1)
      fun _ _ s t _ => by linarith

/-- The cosines of half the quarters at two times of one step have one sign. -/
private theorem cos_mul_cos_nonneg (s : ℤ) {g g' : ℝ} (hg : g ∈ Icc (0 : ℝ) 1)
    (hg' : g' ∈ Icc (0 : ℝ) 1) : 0 ≤ cos (π / 2 * (s + g)) * cos (π / 2 * (s + g')) := by
  have hb : ∀ {g : ℝ}, g ∈ Icc (0 : ℝ) 1 → 0 ≤ cos (π / 2 * g) ∧ 0 ≤ sin (π / 2 * g) :=
    fun {g} hg =>
      ⟨cos_nonneg_of_mem_Icc ⟨by nlinarith [hg.1, pi_pos], by nlinarith [hg.2, pi_pos]⟩,
        sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hg.1, pi_pos])
          (by nlinarith [hg.2, pi_pos])⟩
  have hsq : ∀ z : ℤ, ((-1 : ℝ) ^ z) * (-1) ^ z = 1 := fun z => by
    rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  rcases Int.even_or_odd' s with ⟨z, rfl | rfl⟩
  · have e : ∀ g : ℝ, π / 2 * (((2 * z : ℤ) : ℝ) + g) = π / 2 * g + z * π := fun g => by
      push_cast; ring
    rw [e, e, cos_add_int_mul_pi, cos_add_int_mul_pi, mul_mul_mul_comm, hsq, one_mul]
    exact mul_nonneg (hb hg).1 (hb hg').1
  · have e : ∀ g : ℝ, π / 2 * (((2 * z + 1 : ℤ) : ℝ) + g) = π / 2 * g + π / 2 + z * π := by
      intro g; push_cast; ring
    rw [e, e, cos_add_int_mul_pi, cos_add_int_mul_pi, mul_mul_mul_comm, hsq, one_mul,
      cos_add_pi_div_two, cos_add_pi_div_two, neg_mul_neg]
    exact mul_nonneg (hb hg).2 (hb hg').2

section Nodes

variable {i : Fin P.numPolygons} {n N : ℕ}

/-- An integer by its step and its number inside the step. -/
theorem exists_step_decomp (hn : 0 < n) (m : ℤ) :
    ∃ (j : ℤ) (l : ℕ), l < n ∧ m = j * n + l := by
  refine ⟨m / n, (m % n).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos m (show (0 : ℤ) < n by omega)
    have := Int.emod_nonneg m (show (n : ℤ) ≠ 0 by omega)
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg m (by omega)), mul_comm]
    exact (Int.mul_ediv_add_emod m _).symm

variable (hn : 2 ≤ n) (hN : N = n * P.size i)
include hn hN

/-- The parameter of a node. -/
theorem node_div (j : ℤ) (l : ℕ) :
    ((j * n + l : ℤ) : ℝ) / N = (j + (l : ℝ) / n) / P.size i := by
  have h2 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have := (Nat.cast_pos (α := ℝ)).2 (P.size_pos i)
  rw [hN]
  push_cast
  field_simp

/-- A mixture at the nodes of one step. -/
theorem exists_turnMix_step (ha : ((P.place i (a i)).2 : ℕ) ≠ 0) (j : ℤ) :
    ∃ (s d : ℤ), (d = 0 ∨ d = 1) ∧ (Odd s → d = 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ≤ n,
      let g := (1 - u) * (if l = 0 then 0 else if l = n then 1 else 1 / 2) + u * ((l : ℝ) / n)
      P.turnMix i (a i) u (((j * n + l : ℤ) : ℝ) / N) = s + g * d ∧ g ∈ Icc (0 : ℝ) 1 ∧
        (l = 0 → g = 0) ∧ (0 < l → l < n → g ∈ Ioo (0 : ℝ) 1) := by
  obtain ⟨s, hs1, -, hs2⟩ := exists_progress_step (P := P) ha j
  refine ⟨s, P.turnStep (P.place i (a i + (j % (P.size i : ℤ)).toNat)), P.turnStep_mem _,
    fun hs => turnStep_of_visit (hs1.1 hs), fun u hu l hl => ?_⟩
  intro g
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set τ := (l : ℝ) / n with hτdef
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hl)⟩
  have hτ0 : τ = 0 ↔ l = 0 := by
    rw [hτdef, div_eq_zero_iff]; simp [show n ≠ 0 by omega]
  have hτ1 : τ = 1 ↔ l = n := by rw [hτdef, div_eq_one_iff_eq hn0.ne', Nat.cast_inj]
  obtain ⟨e1, e2⟩ := hs2 _ hτ
  set h : ℝ := if l = 0 then 0 else if l = n then 1 else 1 / 2 with hh
  have hh01 : h ∈ Icc (0 : ℝ) 1 := by rw [hh]; split_ifs <;> constructor <;> norm_num
  refine ⟨?_, ⟨by nlinarith [hu.1, hu.2, hτ.1, hh01.1], by nlinarith [hu.1, hu.2, hτ.2, hh01.2]⟩,
    fun h0 => ?_, fun h0 h1 => ?_⟩
  · rw [turnMix, node_div hn hN, ← hτdef, e1, e2]
    simp only [hτ0, hτ1, ← hh, g]
    ring
  · simp [g, h0]
  · have a0 : 0 < τ := hτ.1.lt_of_ne fun e => h0.ne' (hτ0.1 e.symm)
    have a1 : τ < 1 := hτ.2.lt_of_ne fun e => h1.ne (hτ1.1 e)
    simp only [g, if_neg h0.ne', if_neg h1.ne]
    constructor <;> nlinarith [hu.1, hu.2]

/-- A mixture moves by half a quarter at most from a node to the next, and keeps its side. -/
theorem turnMix_next (ha : ((P.place i (a i)).2 : ℕ) ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (m : ℤ) :
    |P.turnMix i (a i) u (((m + 1 : ℤ) : ℝ) / N) - P.turnMix i (a i) u ((m : ℝ) / N)| ≤ 1 / 2 ∧
      0 ≤ cos (π / 2 * P.turnMix i (a i) u ((m : ℝ) / N)) *
        cos (π / 2 * P.turnMix i (a i) u (((m + 1 : ℤ) : ℝ) / N)) := by
  obtain ⟨j, l, hl, rfl⟩ := exists_step_decomp (show 0 < n by omega) m
  obtain ⟨s, d, hd, -, hg⟩ := exists_turnMix_step hn hN ha j
  obtain ⟨hv, h01, -, -⟩ := hg u hu l hl.le
  obtain ⟨hv', h01', -, -⟩ := hg u hu (l + 1) hl
  rw [show (j * n + l : ℤ) + 1 = j * n + (l + 1 : ℕ) by push_cast; ring, hv, hv']
  refine ⟨?_, ?_⟩
  · rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
    have hd1 : |(d : ℝ)| ≤ 1 := by rcases hd with rfl | rfl <;> norm_num
    refine (mul_le_of_le_one_right (abs_nonneg _) hd1).trans ?_
    have hn1 : (1 : ℝ) / n ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) ≤ 1 / n := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_div, abs_le]
    split_ifs <;> (try omega) <;> constructor <;> nlinarith [hu.1, hu.2]
  · rcases hd with rfl | rfl
    · simp only [Int.cast_zero, mul_zero]
      exact cos_mul_cos_nonneg s (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    · simp only [Int.cast_one, mul_one]
      exact cos_mul_cos_nonneg s h01 h01'

/-- A mixture is odd at the nodes at which the linear count is. -/
theorem cos_turnMix_eq_zero_iff (ha : ((P.place i (a i)).2 : ℕ) ≠ 0) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (m : ℤ) :
    cos (π / 2 * P.turnMix i (a i) u ((m : ℝ) / N)) = 0 ↔
      cos (π / 2 * P.turnMix i (a i) 1 ((m : ℝ) / N)) = 0 := by
  obtain ⟨j, l, hl, rfl⟩ := exists_step_decomp (show 0 < n by omega) m
  obtain ⟨s, d, hd, hodd, hg⟩ := exists_turnMix_step hn hN ha j
  obtain ⟨hv, -, h0, h1⟩ := hg u hu l hl.le
  obtain ⟨hv', -, h0', h1'⟩ := hg 1 (right_mem_Icc.2 zero_le_one) l hl.le
  rw [hv, hv']
  rcases l.eq_zero_or_pos with hl0 | hl0
  · rw [h0 hl0, h0' hl0]
  have none : ∀ g ∈ Ioo (0 : ℝ) 1, cos (π / 2 * (s + g * d)) ≠ 0 := fun g hmem e => by
    obtain ⟨z, hz⟩ := cos_eq_zero_iff.1 e
    have hz' : (s : ℝ) + g * d = 2 * z + 1 := by
      field_simp at hz
      linarith
    rcases hd with rfl | rfl
    · have : (s : ℝ) = ((2 * z + 1 : ℤ) : ℝ) := by push_cast at hz' ⊢; linarith
      exact absurd (hodd ⟨z, Int.cast_inj.1 this⟩) zero_ne_one
    · push_cast at hz'
      have e1 : g = ((2 * z + 1 - s : ℤ) : ℝ) := by push_cast; linarith
      rw [e1, mem_Ioo] at hmem
      obtain ⟨a1, a2⟩ := hmem
      norm_cast at a1 a2
      omega
  exact iff_of_false (none _ (h1 hl0 hl)) (none _ (h1' hl0 hl))

end Nodes

/-- A point of the polygons lies between two neighbouring nodes. -/
private theorem exists_node_combination {N : ℕ} [NeZero N]
    (hdvd : ∀ i, 2 * P.size i ∣ N) {x : Space}
    (hx : x ∈ ⋃ i, Polygon.pointSet (P.size i) (P.polygon i)) :
    ∃ i m, ∃ f ∈ Icc (0 : ℝ) 1, (1 - f) • sampled N (P.shiftedCurve a) i m +
      f • sampled N (P.shiftedCurve a) i (m + 1) = x := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [← Polygon.range_curve_max_uniformTime (Polygon.isTimed_uniformTime (P.size_pos i)
    (P.isEmbedded_polygon i).closed)] at hi
  obtain ⟨t, rfl⟩ := hi
  obtain ⟨c, hc⟩ := hdvd i
  have hn : 2 ≤ 2 * c := by
    rcases c.eq_zero_or_pos with h | h
    · exact absurd (by rw [hc, h, mul_zero]) (NeZero.ne N)
    · omega
  have hN : N = 2 * c * P.size i := by rw [hc]; ring
  set t' := t - (a i : ℝ) / P.size i with ht'
  set m := ⌊t' * N⌋
  set f := Int.fract (t' * N)
  have hf : f ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨i, m, f, hf, ?_⟩
  obtain ⟨j, l, hl, hjl⟩ := exists_step_decomp (show 0 < 2 * c by omega) m
  have hq0 : (0 : ℝ) < (2 * c : ℕ) := by exact_mod_cast (show 0 < 2 * c by omega)
  have hs : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
  have ht : t' = (j + ((l : ℝ) + f) / (2 * c : ℕ)) / P.size i := by
    have e1 : t' * N = m + f := (Int.floor_add_fract _).symm
    rw [hjl, show (N : ℝ) = ((2 * c : ℕ) : ℝ) * P.size i by exact_mod_cast hN] at e1
    rw [eq_div_iff hs.ne', ← sub_eq_iff_eq_add', eq_div_iff hq0.ne']
    push_cast at e1 ⊢
    linear_combination e1
  have hfrac : ∀ y : ℝ, y ∈ Icc (0 : ℝ) (2 * c : ℕ) → y / (2 * c : ℕ) ∈ Icc (0 : ℝ) 1 :=
    fun y hy => ⟨div_nonneg hy.1 hq0.le, (div_le_one hq0).2 hy.2⟩
  have hl1 : (l : ℝ) + 1 ≤ (2 * c : ℕ) := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have e : ∀ y : ℝ, y ∈ Icc (0 : ℝ) (2 * c : ℕ) → _ := fun y hy =>
    (shifted_eq (a := a) i j (hfrac y hy)).1
  have hfin : P.shiftedCurve a i t' = (1 - f) • sampled N (P.shiftedCurve a) i m +
      f • sampled N (P.shiftedCurve a) i (m + 1) := by
    rw [ht, e ((l : ℝ) + f) ⟨by linarith [hf.1], by linarith [hf.2]⟩, hjl,
      show j * (2 * c : ℕ) + (l : ℤ) + 1 = j * (2 * c : ℕ) + ((l + 1 : ℕ) : ℤ) by
        push_cast; ring, sampled, sampled, node_div hn hN, node_div hn hN,
      e l ⟨hl0, by linarith⟩, Nat.cast_add, Nat.cast_one, e ((l : ℝ) + 1) ⟨by linarith, hl1⟩]
    match_scalars <;> field_simp <;> ring
  rw [← hfin, shiftedCurve, ht', sub_add_cancel]

/-- A map affine on the triangles from strips to strips on the same polygons fixes the points
between neighbouring nodes. -/
private theorem apply_node_combination {N : ℕ} [NeZero N] (hEven : Even N)
    {Z : Finset (Fin P.numPolygons × Fin N)} {C : Fin P.numPolygons → ℤ → Space}
    {S S' : Bool → Fin P.numPolygons → ℤ → Space} (hC : ∀ i, Periodic (C i) (N : ℤ))
    {g : Space → Space}
    (haff : ∀ σ ∈ stripTriangles Z, ∀ w : StripVertex Z → ℝ, (∀ v ∈ σ, 0 ≤ w v) →
      ∑ v ∈ σ, w v = 1 → g (∑ v ∈ σ, w v • stripVertices Z C S v) =
        ∑ v ∈ σ, w v • stripVertices Z C S' v)
    (i : Fin P.numPolygons) (m : ℤ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    g ((1 - f) • C i m + f • C i (m + 1)) = (1 - f) • C i m + f • C i (m + 1) := by
  classical
  set No : StripVertex Z := .inl (i, nodeOfInt N (oddNode m))
  set Ne : StripVertex Z := .inl (i, nodeOfInt N (evenNode m))
  set T := stripTip Z false (i, nodeOfInt N (oddNode m))
  have hpar : ¬Even (oddNode m) ∧ Even (evenNode m) := by
    simp only [oddNode, evenNode]
    split_ifs with h <;> simp_all [Int.not_even_iff_odd]
  have hne : No ≠ Ne := fun h => hpar.1 <| by
    have h' := congrArg (fun v : Fin P.numPolygons × Fin N => Even (v.2 : ℕ)) (Sum.inl.inj h)
    simp only [even_nodeOfInt hEven] at h'
    exact h'.symm ▸ hpar.2
  have hT : T ≠ No ∧ T ≠ Ne := by simp [T, No, Ne, stripTip]
  have hσ : stripTriangle Z false false (i, nodeOfInt N m) = {No, Ne, T} := by
    obtain ⟨ho, he⟩ := stripEnd_nodeOfInt hEven i m
    simp only [stripTriangle, cond_false, ho, he]
    rfl
  obtain ⟨A, B, hA0, hB0, hAB, heq⟩ : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A + B = 1 ∧
      (1 - f) • C i m + f • C i (m + 1) = A • C i (oddNode m) + B • C i (evenNode m) := by
    rcases oddNode_evenNode m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨f, 1 - f, hf.1, sub_nonneg.2 hf.2, by ring, add_comm _ _⟩
    · exact ⟨1 - f, f, sub_nonneg.2 hf.2, hf.1, by ring, rfl⟩
  rw [heq]
  have hsum : ∀ {X : Type} [AddCommMonoid X] (F : StripVertex Z → X),
      ∑ y ∈ stripTriangle Z false false (i, nodeOfInt N m), F y = F No + (F Ne + F T) := fun F => by
    rw [hσ, Finset.sum_insert (by simp [hne, hT.1.symm]),
      Finset.sum_insert (by simp [hT.2.symm]), Finset.sum_singleton]
  have h3 := haff _
    (Finset.mem_image.2 ⟨(false, false, (i, nodeOfInt N m)), Finset.mem_univ _, rfl⟩)
    (fun y => if y = No then A else if y = Ne then B else 0)
    (fun y _ => by split_ifs <;> linarith) (by rw [hsum]; simp [hne.symm, hT.1, hT.2, hAB])
  rw [hsum, hsum] at h3
  simpa [hne.symm, hT.1, hT.2, No, Ne, stripVertices, apply_nodeOfInt (hC i)] using h3

/-- For short spokes and fine meshes the halfway strips have a layout and a piecewise affine
homeomorphism that fixes the polygons carries them onto the linear ones. -/
theorem exists_eventually_mixCarries (ha : ∀ i, ((P.place i (a i)).2 : ℕ) ≠ 0)
    (q : Fin P.numPolygons → ℤ) {K : Fin P.numPolygons → ℕ}
    (hK : ∀ i, P.visitCount i = 2 * K i) :
    ∃ lam₀ > (0 : ℝ), ∀ lam ∈ Ioo 0 lam₀, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      (∀ i, 2 * P.size i ∣ N) →
      let Z := sharedNodes N fun i t => π * P.turnProgress i (a i) t - π
      (∃ R δ, IsStripLayout Z (sampled N (P.shiftedCurve a)) (P.mixSpokes N lam a q 0)
        (sampled N (P.shiftedField a)) R δ) ∧
      ∃ g : Space ≃ₜ Space, IsPiecewiseAffineOn g univ ∧ IsPiecewiseAffineOn g.symm univ ∧
        (∃ R : ℝ, ∀ p, R < ‖p‖ → g p = p) ∧
        (∀ p ∈ ⋃ i, Polygon.pointSet (P.size i) (P.polygon i), g p = p) ∧
        ∀ c t x, convexHull ℝ (stripVertices Z (sampled N (P.shiftedCurve a))
            (P.mixSpokes N lam a q 1) '' stripTriangle Z c t x) ⊆
          g '' convexHull ℝ (stripVertices Z (sampled N (P.shiftedCurve a))
            (P.mixSpokes N lam a q 0) '' stripTriangle Z c t x) := by
  classical
  have hdm := isDirectedMotion_shifted P a
  set M : ℝ := 2 * ∑ i, (P.size i : ℝ) + 1
  have hM : 0 < M := by positivity
  have hw : ∀ i t, 0 < P.shiftedField a i t 0 ^ 2 + P.shiftedField a i t 1 ^ 2 := fun i t =>
    (P.isLevelDirection_levelField i).shadow_pos _
  obtain ⟨lam₁, hlam₁, hlay⟩ := hdm.exists_eventually_isStripLayout
    (n := fun _ i s => levelNormal (P.shiftedField a i s))
    (fun i => (continuous_levelNormal ((P.isLevelDirection_levelField i).continuous.comp
      (continuous_id.add continuous_const)) (hw i)).comp continuous_snd)
    (fun _ i t => by simp only [hdm.periodic_dir 0 i t])
    (fun _ _ i t => ⟨norm_levelNormal (hw i t), inner_levelNormal _⟩)
    (θ := π / 4) ⟨by positivity, by linarith [pi_pos]⟩ hM
  refine ⟨lam₁, hlam₁, fun lam hlam => ?_⟩
  filter_upwards [hlay lam hlam] with N hN hN0 hEven hdvd
  have hdvdn := hdvd
  choose c hc using hdvd
  intro Z
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hn : ∀ i, 2 ≤ 2 * c i ∧ N = 2 * c i * P.size i := fun i => by
    refine ⟨?_, by rw [hc i]; ring⟩
    rcases (c i).eq_zero_or_pos with h | h
    · exact absurd (by rw [hc i, h, mul_zero]) (NeZero.ne N)
    · omega
  -- the mixtures are node angles
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, IsNodeAngles N (π / 4) M
      (fun i m => π / 2 * (q i + P.turnMix i (a i) u (m / N)))
      (fun i m => π * P.turnMix i (a i) u (m / N) - π) (fun i m => P.mixLength a u i (m / N)) := by
    intro u hu
    have hshift : ∀ m : ℤ, ((m + N : ℤ) : ℝ) / N = m / N + 1 := fun m => by
      push_cast; rw [add_div, div_self hNpos.ne']
    refine ⟨fun i m => ⟨K i, P.visitCount i, ?_, ?_, ?_⟩, fun i m => ?_, fun i m => ?_,
      fun i m => ?_⟩
    · simp only [turnMix, hshift, turnMean_add_one, turnProgress_add_one, hK i]
      push_cast; ring
    · simp only [turnMix, hshift, turnMean_add_one, turnProgress_add_one]
      push_cast; ring
    · have hp : P.shiftedSum a i (m / N + 1) = P.shiftedSum a i (m / N) := by
        simp only [shiftedSum, add_right_comm _ (1 : ℝ)]
        exact Polygon.curve_periodic _ _
      simp only [mixLength, hshift, turnMean_add_one, hp]
      rw [mul_add, show π * (2 * (P.visitCount i : ℝ)) =
        ((P.visitCount i : ℤ) : ℝ) * (2 * π) by push_cast; ring, sin_add_int_mul_two_pi]
    · obtain ⟨h, -⟩ := turnMix_next (hn i).1 (hn i).2 (ha i) hu m
      refine ⟨?_, ?_⟩
      · rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
        nlinarith [pi_pos]
      · rw [show ∀ x y : ℝ, (π / 2 * (q i + x) - (π * x - π)) -
            (π / 2 * (q i + y) - (π * y - π)) = -(π / 2 * (x - y)) from fun x y => by ring,
          abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
        nlinarith [pi_pos]
    · obtain ⟨-, h⟩ := turnMix_next (hn i).1 (hn i).2 (ha i) hu m
      rwa [show ∀ x : ℝ, (π * x - π) / 2 = π / 2 * x - π / 2 from fun x => by ring,
        show ∀ x : ℝ, (π * x - π) / 2 = π / 2 * x - π / 2 from fun x => by ring,
        sin_sub_pi_div_two, sin_sub_pi_div_two, neg_mul_neg]
    · obtain ⟨-, h0, h2⟩ := shiftedSum_spec (a := a) i ((m : ℝ) / N)
      have hs := sin_sq_le_one (π * P.turnMean i (a i) (m / N))
      have hf1 : 1 ≤ √(1 + sin (π * P.turnMean i (a i) (m / N)) ^ 2) :=
        one_le_sqrt.2 (by nlinarith [sq_nonneg (sin (π * P.turnMean i (a i) (m / N)))])
      have hf2 : √(1 + sin (π * P.turnMean i (a i) (m / N)) ^ 2) ≤ 2 := by
        rw [sqrt_le_iff]; constructor <;> linarith
      have hS : (P.size i : ℝ) ≤ ∑ j, (P.size j : ℝ) :=
        Finset.single_le_sum (f := fun j => (P.size j : ℝ)) (fun j _ => Nat.cast_nonneg _)
          (Finset.mem_univ i)
      have hm : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
      simp only [mixLength]
      generalize √(1 + sin (π * P.turnMean i (a i) (m / N)) ^ 2) = f at hf1 hf2 ⊢
      have h1 : 1 ≤ (1 - u) * f + u ∧ (1 - u) * f + u ≤ 2 := by
        constructor <;> nlinarith [hu.1, hu.2]
      refine ⟨mul_pos (by linarith) (mul_pos (by positivity) h0), ?_⟩
      have h3 : (P.size i : ℝ) / 2 * ‖P.shiftedSum a i (m / N)‖ ≤ P.size i := by nlinarith
      simp only [M]
      nlinarith
  have hZ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : Fin P.numPolygons × Fin N, x ∈ Z ↔
      sin ((π * P.turnMix x.1 (a x.1) u (((x.2 : ℕ) : ℤ) / N) - π) / 2) = 0 := fun u hu x => by
    have h := cos_turnMix_eq_zero_iff (hn x.1).1 (hn x.1).2 (ha x.1) hu (x.2 : ℕ)
    simp only [show ∀ y : ℝ, (π * y - π) / 2 = π / 2 * y - π / 2 from fun y => by ring,
      sin_sub_pi_div_two, neg_eq_zero]
    rw [h]
    simp [Z, sharedNodes, turnMix, show ∀ y : ℝ, (π * y - π) / 2 = π / 2 * y - π / 2 from
      fun y => by ring, sin_sub_pi_div_two]
  have hlayout : ∀ u ∈ Icc (0 : ℝ) 1, ∃ R δ, IsStripLayout Z (sampled N (P.shiftedCurve a))
      (P.mixSpokes N lam a q u) (sampled N (P.shiftedField a)) R δ := fun u hu =>
    hN hN0 hEven u hu _ _ _ (hA u hu) _ (hZ u hu)
  refine ⟨hlayout 0 (left_mem_Icc.2 zero_le_one), ?_⟩
  -- the homeomorphism between the ends
  set p : ℝ → StripVertex Z → Space := fun u =>
    stripVertices Z (sampled N (P.shiftedCurve a)) (P.mixSpokes N lam a q u)
  have hp : Continuous fun u : unitInterval => p u := by
    have c2 : ∀ b i (m : ℤ), Continuous fun u : unitInterval => P.mixSpokes N lam a q u b i m := by
      intro b i m
      cases b <;> simp only [mixSpokes, nodeSpokes, turnMix, mixLength, cond_true, cond_false] <;>
        exact Continuous.smul (f := fun u : unitInterval => (_ : ℝ)) (by fun_prop)
          (continuous_angleField continuous_const continuous_const (by fun_prop))
    refine continuous_pi fun x => ?_
    rcases x with x | x | x
    · exact continuous_const
    · exact continuous_const.add (c2 _ _ _)
    · exact continuous_const.add (c2 _ _ _)
  obtain ⟨g, hg, hg', hR, haff⟩ := complexCarries_of_motion (P := fun u : unitInterval => p u) hp
    (fun u => by obtain ⟨R, δ, H⟩ := hlayout u u.2; exact H.isStraightComplex) 0 1
  obtain ⟨R, δ, H⟩ := hlayout 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨g, hg, hg', hR, fun x hx => ?_, fun b t x z hz => ?_⟩
  · -- the polygons stay fixed
    obtain ⟨i, m, f, hf, rfl⟩ := exists_node_combination (a := a) hdvdn hx
    exact apply_node_combination hEven (fun j => periodic_sampled (NeZero.ne N)
      (fun l => hdm.periodic 0 l) j) haff i m hf
  · rw [← Finset.coe_image, Finset.mem_convexHull'] at hz
    obtain ⟨W, hW, hW1, rfl⟩ := hz
    rw [Finset.sum_image H.injective.injOn] at hW1 ⊢
    exact ⟨∑ v ∈ stripTriangle Z b t x, W (p 1 v) • p 0 v,
      (convex_convexHull ℝ _).sum_mem (fun v hv => hW _ (Finset.mem_image_of_mem _ hv)) hW1
        fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩,
      haff _ (Finset.mem_image.2 ⟨(b, t, x), Finset.mem_univ _, rfl⟩) (fun v => W (p 1 v))
        (fun v hv => hW _ (Finset.mem_image_of_mem _ hv)) hW1⟩

end Canon.LinkDiagram.PathDrawing
