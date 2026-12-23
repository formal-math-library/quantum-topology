/-
The normal surface of flat discs with equally spaced corners is a flat normal surface.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatSurface
import Canon.Published3.NormalSurface.FlatSurface
import Canon.Topology.PiecewiseLinear.PartialGluing

/-!
# Flat discs and flat surfaces

A proof about crushing triangulations puts a normal surface into flat position: the points on every
edge are equally spaced, and the discs lie in planes.  These discs are official flat normal discs of
their types, and they form an official flat normal surface with the same coordinates.

## Main results

* `Published3.Links.FlatSurface.isFlatNormalDisc_flatPiece`: the discs.
* `Published3.Links.FlatSurface.isFlatNormalSurface_flatSurface`: the surface.
-/

open NormalSurface NormalSurfaces Set

namespace Published3.Links.FlatSurface

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}

/-- The level of a type of disc is a linear function of the coordinates.  It is not positive at the
corners on the marked side of the disc, and above the number of these discs at the other ones. -/
theorem exists_discLevel_eq (hx : IsFlatCoordinates g x) (t : τ) (k : Fin 7) :
    ∃ w : Fin 4 → ℝ, (∀ y, discLevel x t k y = ∑ b, y b * w b) ∧ (∀ b ∈ discSide k, w b ≤ 0) ∧
      ∀ b ∉ discSide k, (x (t, k.castLE (by norm_num)) : ℝ) + 1 ≤ w b := by
  induction k using Fin.addCases (m := 4) (n := 3) with
  | left a =>
    have hside : ∀ a b : Fin 4, b ∈ discSide (Fin.castAdd 3 a) ↔ a = b := by decide
    refine ⟨fun b => edgeGaps x t a b, fun y => dif_pos a.isLt, fun b hb => ?_, fun b hb => ?_⟩
    · obtain rfl := (hside a b).1 hb
      exact (congrArg Nat.cast (edgeGaps_self a)).le.trans_eq Nat.cast_zero
    · have h := hx.edgeGaps_eq (t := t) fun e => hb ((hside a b).2 e)
      have : triangles x t a + 1 ≤ edgeGaps x t a b := by omega
      exact (Nat.cast_succ _).symm.trans_le (Nat.cast_le.2 this)
  | right l =>
    have hside : ∀ (l : Fin 3) (b : Fin 4), b ∈ discSide (Fin.natAdd 4 l) ↔ IsNearSide l b := by
      decide
    refine ⟨fun b => if IsNearSide l b then -(triangles x t b : ℝ)
      else triangles x t b + x (t, (Fin.natAdd 4 l).castLE (by norm_num)) + 1, fun y => ?_,
        fun b hb => ?_, fun b hb => ?_⟩
    · have h4 : ¬ (Fin.natAdd 4 l).val < 4 := not_lt.2 (Nat.le_add_right 4 l)
      have e : (⟨(Fin.natAdd 4 l).val - 4, by omega⟩ : Fin 3) = l :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [discLevel, dif_neg h4, e, squareLevel]
      simp only [Nat.add_comm l.val 4]
      rfl
    · refine (if_pos ((hside l b).1 hb)).trans_le ?_
      exact neg_nonpos.2 (Nat.cast_nonneg _)
    · refine LE.le.trans_eq ?_ (if_neg fun e => hb ((hside l b).2 e)).symm
      linarith [(Nat.cast_nonneg (triangles x t b) : (0 : ℝ) ≤ _)]

/-- **The flat discs** with equally spaced corners are official flat normal discs. -/
theorem isFlatNormalDisc_flatPiece (hx : IsFlatCoordinates g x) {t : τ} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) :
    IsFlatNormalDisc (discSide k) (flatPiece x t k j) := by
  obtain ⟨w, hw, hneg, hpos⟩ := exists_discLevel_eq hx t k
  have hj' : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  refine ⟨fun b => w b - (j + 1), fun b hb => ?_, fun b hb => ?_, ?_⟩
  · have := hneg b hb
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  · have := hpos b hb
    linarith
  · ext y
    have hy : ∑ b, (y : Fin 4 → ℝ) b = 1 := y.2.2
    rw [mem_flatPiece_iff, hw, mem_ofPred_eq, affineValue]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy, mul_one, sub_eq_zero,
      mul_comm (w _)]

/-- A gluing of all faces and its partial gluing glue the same points. -/
theorem glued_toPartialGluing {n : ℕ} (g : TetrahedralGluing (Fin n)) :
    g.toPartialGluing.Glued = g.Glued := by
  funext y z
  refine propext ⟨?_, fun ⟨a, h⟩ => ⟨a, _, _, rfl, h⟩⟩
  rintro ⟨a, f, σ, e, h⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨a, h⟩

/-- **The surface of the flat discs** with equally spaced corners is an official flat normal
surface, with the same coordinates. -/
theorem isFlatNormalSurface_flatSurface {n : ℕ} {g : TetrahedralGluing (Fin n)}
    {x : Fin n × Fin 10 → ℕ} (hx : IsFlatCoordinates g x) :
    IsFlatNormalSurface g.toPartialGluing
      (Quot.map id (fun y z h => glued_toPartialGluing g ▸ h) ⁻¹' flatSurface x g)
      fun p => x (p.1, p.2.castLE (by norm_num)) := by
  refine fun t => ⟨fun p => flatPiece x t p.1 p.2, fun p => isFlatNormalDisc_flatPiece hx p.2.isLt,
    fun p q hpq => ?_, ?_⟩
  · obtain ⟨k, i⟩ := p
    obtain ⟨l, j⟩ := q
    refine hx.disjoint_flatPiece i.isLt j.isLt ?_
    rintro ⟨rfl, e⟩
    exact hpq (congrArg _ (Fin.ext e))
  · refine (hx.tetrahedronPart_flatSurface t).trans ?_
    rw [flatBand_singleton, iUnion_sigma]
    refine iUnion_congr fun k => ?_
    ext y
    simp only [mem_iUnion, Fin.exists_iff]

end Published3.Links.FlatSurface
