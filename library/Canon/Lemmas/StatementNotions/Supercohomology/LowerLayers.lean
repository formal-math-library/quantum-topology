/-
The lower layers of a supercohomology cocycle on a simplex.
-/
import Canon.Lemmas.StatementNotions.Supercohomology.Closed

/-!
# The lower layers of a supercohomology cocycle

The equation for the phases of a supercohomology cocycle can be solved on a simplex: its right-hand
side is a cocycle with values in the fourth roots of unity.  So the twist, the Majorana layer and
the fermion layer are subject to their own equations only.

## Main results

* `StatementNotions.Supercocycle.exists_layers_iff`: the layers below the phases.
-/

namespace StatementNotions.Supercocycle

variable {ι : Type} {A : Subgroup ℂˣ} {t m : ι → ι → ι → ZMod 2} {n : ι → ι → ι → ι → ZMod 2}

/-- The prescribed coboundary of the phases consists of fourth roots of unity. -/
theorem phaseCoboundary_mem (hA : imaginaryUnit ∈ A) (q : ι → ι → ι → ι → ι → ZMod 2)
    (a b c d e f : ι) : phaseCoboundary t n q a b c d e f ∈ A := by
  have h1 : (-1 : ℂˣ) ∈ A := Supersimplex.imaginaryUnit_sq ▸ A.pow_mem hA 2
  have hI : -imaginaryUnit ∈ A := neg_one_mul imaginaryUnit ▸ A.mul_mem h1 hA
  exact A.mul_mem (A.mul_mem (A.mul_mem (A.pow_mem h1 _) (A.pow_mem h1 _)) (A.pow_mem hA _))
    (A.pow_mem hI _)

/-- **The lower layers of a supercohomology cocycle**: if the group of phases contains the imaginary
unit, cochains `t`, `m` and `n` on a simplex are the twist, the Majorana layer and the fermion layer
of a cocycle exactly if `t` and `m` are cocycles and `n` has the prescribed coboundary. -/
theorem exists_layers_iff [Nonempty ι] (hA : imaginaryUnit ∈ A) :
    (∃ x : Supercocycle A ι, x.twistCocycle = t ∧ x.majorana = m ∧ x.fermion = n) ↔
      (∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0) ∧
      (∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0) ∧
      ∀ a b c d e, n b c d e + n a c d e + n a b d e + n a b c e + n a b c d =
        fermionCoboundary t m a b c d e := by
  constructor
  · rintro ⟨x, rfl, rfl, rfl⟩
    exact ⟨x.twist_coboundary, x.majorana_coboundary, x.fermion_coboundary⟩
  · rintro ⟨ht, hm, hn⟩
    obtain ⟨v⟩ := ‹Nonempty ι›
    refine ⟨⟨t, m, n, phaseCoboundary t n (fermionCoboundary t m) v,
      fun a b c d e => phaseCoboundary_mem hA _ v a b c d e, ht, hm, hn, fun a b c d e f => ?_⟩,
      rfl, rfl, rfl⟩
    have h := Supersimplex.phaseCoboundary_closed ht hm hn v a b c d e f
    refine eq_of_div_eq_one (Eq.trans ?_ (inv_eq_one.2 h))
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ac_rfl

end StatementNotions.Supercocycle
