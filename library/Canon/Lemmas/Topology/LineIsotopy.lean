import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isotopies of the real line

A family of homeomorphisms of the real line, given over all real times as a homeomorphism of
`ℝ × ℝ` which keeps the time, and which is the identity at time `0`, is increasing at every time:
an isotopy of the line cannot turn the line over.
-/

open Set

/-- A homeomorphism of `ℝ × ℝ` which keeps the first coordinate, the time, and is the identity at
time `0`, is increasing in the second coordinate at every time. -/
theorem Homeomorph.strictMono_snd_of_fst_eq (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (h1 : ∀ p, (Φ p).1 = p.1)
    (h0 : ∀ x, Φ (0, x) = (0, x)) (t : ℝ) : StrictMono fun x => (Φ (t, x)).2 := by
  have hinj : ∀ s, Function.Injective fun x => (Φ (s, x)).2 := fun s x y hxy =>
    (Prod.mk.inj (Φ.injective (Prod.ext ((h1 (s, x)).trans (h1 (s, y)).symm) hxy))).2
  have hg : Continuous fun s : ℝ => (Φ (s, 1)).2 - (Φ (s, 0)).2 := by fun_prop
  have hpos : 0 < (Φ (t, 1)).2 - (Φ (t, 0)).2 := by
    by_contra hs
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t) hg.continuousOn
      (show (0 : ℝ) ∈ uIcc ((Φ (0, 1)).2 - (Φ (0, 0)).2) ((Φ (t, 1)).2 - (Φ (t, 0)).2) by
        rw [h0, h0]
        exact mem_uIcc_of_ge (not_lt.1 hs) (by norm_num))
    exact one_ne_zero (hinj u (sub_eq_zero.1 hu))
  rcases (show Continuous fun x => (Φ (t, x)).2 by fun_prop).strictMono_of_inj (hinj t) with h | h
  · exact h
  · exact absurd (h zero_lt_one) (not_lt.2 (sub_pos.1 hpos).le)
