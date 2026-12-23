/-
A connected set disjoint from a disc and the order of the points on an edge.
-/
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates

/-!
# Separation by a disc

A connected set off a disc lies on one side of it.  Hence on an edge the point of the disc is not
between two points of the set, and the disc is no square of a type other than that of a square
whose trace lies in the set.

## Main results

* `NormalSurfaces.not_between_of_disjoint`: no point of the disc between two points of the set.
* `NormalSurfaces.false_of_disjoint_squares`: squares of two types.
-/

open Set NormalSurface

namespace NormalSurfaces

/-- The point of a disc on an edge is not between two points of a connected set off the disc. -/
theorem not_between_of_disjoint {D A : Set (stdSimplex ℝ (Fin 4))} (hD : IsNormalDisc D)
    (hA : IsPreconnected A) (hd : Disjoint A D) {a b : Fin 4} (hab : a ≠ b)
    {p q e : stdSimplex ℝ (Fin 4)} (hp : p ∈ A ∩ edgeOf a b) (hq : q ∈ A ∩ edgeOf a b)
    (he : e ∈ D ∩ edgeOf a b) :
    ¬((p : Fin 4 → ℝ) a < (e : Fin 4 → ℝ) a ∧ (e : Fin 4 → ℝ) a < (q : Fin 4 → ℝ) a) := by
  have hsub := hD.inter_edgeOf_subsingleton hab
  obtain ⟨φ, v, hφ, hv, -, -, rfl⟩ := hD
  rintro ⟨hpe, heq⟩
  set f : stdSimplex ℝ (Fin 4) → ℝ := fun y => affineValue v (φ.symm y) with hf
  have hfc : Continuous f := (continuous_affineValue v).comp φ.symm.continuous
  have hf0 : ∀ y, f y = 0 → y ∈ φ '' {x | affineValue v x = 0} := fun y hy =>
    ⟨φ.symm y, hy, φ.apply_symm_apply y⟩
  have hfcorner : ∀ i, f (cornerPoint i) = v i := fun i => by
    rw [hf]
    dsimp only
    rw [show φ.symm (cornerPoint i) = cornerPoint i by
      rw [Homeomorph.symm_apply_eq, hφ.apply_cornerPoint], affineValue_cornerPoint]
  -- on a segment of the edge that avoids the point of the disc the sign is constant
  let γ : ℝ → stdSimplex ℝ (Fin 4) := fun s =>
    edgePoint a b (max 0 (min s 1)) (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))
  have hγc : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fun_prop
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, ((γ s : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) a = s := fun s hs => by
    simp only [γ, edgePoint_apply_left hab, min_eq_left hs.2, max_eq_right hs.1]
  have hγp : ∀ y ∈ edgeOf a b, γ ((y : Fin 4 → ℝ) a) = y := fun y hy => by
    conv_rhs => rw [eq_edgePoint_of_mem hab hy]
    simp only [γ, min_eq_left (coord_le_one y a), max_eq_right (coord_nonneg y a)]
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ (e : Fin 4 → ℝ) a → f (γ s) ≠ 0 := fun s hs hse h0 =>
    hse (hγ s hs ▸ congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) a)
      (hsub ⟨hf0 _ h0, edgePoint_mem _ _ _ _ _⟩ he))
  have hconst : ∀ l u : ℝ, 0 ≤ l → u ≤ 1 → l ≤ u → ¬(l ≤ (e : Fin 4 → ℝ) a ∧
      (e : Fin 4 → ℝ) a ≤ u) → 0 < f (γ l) * f (γ u) := fun l u hl hu hlu hout => by
    by_contra hle
    obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc l u, f (γ s) = 0 := by
      rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact intermediate_value_Icc' hlu (hfc.comp hγc).continuousOn ⟨h2, h1⟩
      · exact intermediate_value_Icc hlu (hfc.comp hγc).continuousOn ⟨h1, h2⟩
    exact hne s ⟨hl.trans hs.1, hs.2.trans hu⟩ (fun h => hout (h ▸ hs)) hs0
  have h0 := hconst 0 _ le_rfl (coord_le_one p a) (coord_nonneg p a) fun h => by linarith [h.2]
  have h1 := hconst _ 1 (coord_nonneg q a) le_rfl (coord_le_one q a) fun h => by linarith [h.1]
  have hγb : γ 0 = cornerPoint b := by
    simpa [cornerPoint_apply, hab] using hγp (cornerPoint b) fun i _ hib => by
      simp [cornerPoint_apply, hib]
  have hγa : γ 1 = cornerPoint a := by
    simpa [cornerPoint_apply] using hγp (cornerPoint a) fun i hia _ => by
      simp [cornerPoint_apply, hia]
  rw [hγp p hp.2, hγb, hfcorner] at h0
  rw [hγp q hq.2, hγa, hfcorner] at h1
  -- the two ends are on different sides
  have hends : v a * v b < 0 := by
    by_contra hle
    have hsame : 0 < v a * v b := (not_lt.1 hle).lt_of_ne' (mul_ne_zero (hv a) (hv b))
    obtain ⟨y, hy, hye⟩ := he.1
    have hmem : y ∈ edgeOf a b := (hφ.mem_edgeOf_iff a b y).1 (hye ▸ he.2)
    rw [mem_ofPred_eq, eq_edgePoint_of_mem hab hmem, affineValue_edgePoint] at hy
    have h2 := congrArg (· * v a) hy
    rcases (coord_nonneg y a).lt_or_eq with hpos | hzero
    · nlinarith [mul_pos hpos (mul_self_pos.2 (hv a)),
        mul_nonneg (sub_nonneg.2 (coord_le_one y a)) hsame.le]
    · rw [← hzero] at h2
      nlinarith
  -- the set keeps one sign
  have hA' : 0 < f p * f q := by
    by_contra hle
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ A, f y = 0 := by
      rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hA.intermediate_value hq.1 hp.1 hfc.continuousOn ⟨h2, h1⟩
      · exact hA.intermediate_value hp.1 hq.1 hfc.continuousOn ⟨h1, h2⟩
    exact Set.disjoint_left.1 hd hy (hf0 y hy0)
  nlinarith [mul_pos (mul_pos h0 h1) hA', sq_nonneg (f p * f q)]

/-- A connected set off a square contains no trace of a square of another type. -/
theorem false_of_disjoint_squares {s r : Fin 7} (hs : 4 ≤ s.val) (hr : 4 ≤ r.val) (hne : r ≠ s)
    {D E A : Set (stdSimplex ℝ (Fin 4))} (hD : IsPieceOfType (s.castLE (by norm_num)) D)
    (hE : IsPieceOfType (r.castLE (by norm_num)) E) (hA : IsPreconnected A) (hd : Disjoint A D)
    (hEA : ∀ a b, E ∩ edgeOf a b ⊆ A) : False := by
  rw [isPieceOfType_disc] at hD hE
  obtain ⟨a, b, c, d, hab, hcd, ha, hb, hc, hd', hab', hcd'⟩ := (by decide :
    ∀ s r : Fin 7, 4 ≤ s.val → 4 ≤ r.val → r ≠ s → ∃ a b c d : Fin 4, a ≠ b ∧ c ≠ d ∧
      a ∈ separatedCorners s ∧ b ∈ separatedCorners s ∧ c ∉ separatedCorners s ∧
      d ∉ separatedCorners s ∧ (a ∈ separatedCorners r ↔ b ∉ separatedCorners r) ∧
      (c ∈ separatedCorners r ↔ d ∉ separatedCorners r)) s r hs hr hne
  obtain ⟨y, hy⟩ := (hE.inter_edgeOf_nonempty_iff hab).2 hab'
  obtain ⟨z, hz⟩ := (hE.inter_edgeOf_nonempty_iff hcd).2 hcd'
  exact hD.not_meets_both hA hd hab hcd ha hb hc hd'
    ⟨⟨y, hEA a b hy, hy.2⟩, ⟨z, hEA c d hz, hz.2⟩⟩

end NormalSurfaces
