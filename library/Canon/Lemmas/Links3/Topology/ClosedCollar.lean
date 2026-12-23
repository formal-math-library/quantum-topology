/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published2.HalfCollar.Topological
import Canon.Published3.Topology.Collar
import Mathlib.Topology.Order.Compact

/-!
# Closed and half-open collars

A collar parametrised by a closed interval becomes one parametrised by a half-open interval when the
last level is left out, and a half-open collar becomes a closed one when it is shortened.

## Main results

* `Published3.exists_collar_of_isCollar`: the half-open collar of a closed one.
* `Published3.Collar.isCollar`: the closed collar of a half-open one.
* `Published3.exists_isCollar_iff`: a set has a closed collar exactly if it has a half-open one.
-/

open Published2.HalfCollar Set Topology unitInterval

namespace Published3

variable {M : Type*} [TopologicalSpace M] {B : Set M}

/-- A closed collar without its last level is a half-open collar of width one. -/
theorem exists_collar_of_isCollar {c : B × I → M} (hc : IsCollar B c) :
    ∃ Φ : Collar B 1, ∀ x (t : Ico (0 : ℝ) 1), Φ.toFun (x, t) = c (x, ⟨t, t.2.1, t.2.2.le⟩) := by
  let j : Ico (0 : ℝ) 1 → I := fun t => ⟨t, t.2.1, t.2.2.le⟩
  have hj : IsEmbedding j := .of_comp (by fun_prop) continuous_subtype_val .subtypeVal
  have hr : range (Prod.map id j : B × Ico (0 : ℝ) 1 → B × I) = {p | p.2 < 1} := by
    ext p
    refine ⟨?_, fun h => ⟨(p.1, ⟨p.2, p.2.2.1, h⟩), rfl⟩⟩
    rintro ⟨q, rfl⟩
    exact q.2.2.2
  refine ⟨⟨c ∘ Prod.map id j, one_pos, ⟨hc.isEmbedding.comp (.prodMap .id hj), ?_⟩,
    fun x => hc.apply_zero x⟩, fun x t => rfl⟩
  rw [range_comp, hr]
  exact hc.isOpen_image

/-- A half-open collar restricts to a closed collar of any smaller width. -/
theorem Collar.isCollar {r : ℝ} (Φ : Collar B r) {s : ℝ} (hs : 0 < s) (hsr : s < r) :
    IsCollar B fun p : B × I => Φ.toFun (p.1, ⟨s * p.2, mul_nonneg hs.le p.2.2.1,
      (mul_le_of_le_one_right hs.le p.2.2.2).trans_lt hsr⟩) := by
  let j : I → Ico 0 r := fun t =>
    ⟨s * t, mul_nonneg hs.le t.2.1, (mul_le_of_le_one_right hs.le t.2.2).trans_lt hsr⟩
  have hj : IsEmbedding j := (Continuous.isClosedEmbedding (by fun_prop) fun t u h =>
    Subtype.ext (mul_left_cancel₀ hs.ne' (congrArg Subtype.val h))).isEmbedding
  refine ⟨Φ.isOpenEmbedding.isEmbedding.comp (.prodMap .id hj), fun x => ?_, ?_⟩
  · rw [← Φ.apply_zero x]
    exact congrArg (fun t => Φ.toFun (x, t)) (Subtype.ext (mul_zero s))
  · have h : (fun p : B × I => Φ.toFun (p.1, j p.2)) '' {p | p.2 < 1} =
        Φ.toFun '' {p | (p.2 : ℝ) < s} := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, j p.2), mul_lt_of_lt_one_right hs hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have h1 : s * (p.2 / s) = p.2 := mul_div_cancel₀ _ hs.ne'
        exact ⟨(p.1, ⟨p.2 / s, div_nonneg p.2.2.1 hs.le, (div_le_one hs).2 (le_of_lt hp)⟩),
          (div_lt_one hs).2 hp, congrArg (fun t => Φ.toFun (p.1, t)) (Subtype.ext h1)⟩
    exact h ▸ Φ.isOpenEmbedding.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

/-- **Closed and half-open collars**: a set has a collar parametrised by a closed interval exactly
if it has one parametrised by a half-open interval. -/
theorem exists_isCollar_iff : (∃ c, IsCollar B c) ↔ ∃ r, Nonempty (Collar B r) := by
  refine ⟨fun ⟨c, hc⟩ => ⟨1, ⟨(exists_collar_of_isCollar hc).choose⟩⟩, fun ⟨r, ⟨Φ⟩⟩ => ?_⟩
  exact ⟨_, Φ.isCollar (half_pos Φ.pos) (half_lt_self Φ.pos)⟩

end Published3
