import Canon.Soergel.Homotopy

/-!
# The shifts of the ring are not homotopy equivalent
-/

namespace Soergel

variable {k : Type} [CommRing k] [Nontrivial k] {n : ℕ}

/-- The polynomial ring, as a bimodule in one homological degree, is not homotopy equivalent to its
shift to another homological degree. -/
theorem not_homotopyEquivalent_shift_regular {b : ℤ} (hb : b ≠ 0) :
    ¬ ((regular k n).shift 0 b).HomotopyEquivalent (regular k n) := by
  rintro ⟨f, g, h, h', hf, -, -, -, -, -, hgf, -⟩
  have hd : ((regular k n).shift 0 b).d = 0 :=
    smul_zero (A := (regular k n).carrier →ₗ[k] (regular k n).carrier) ((b.negOnePow : ℤ) : k)
  have hp : (regular k n).piece 0 (b + 0) = ⊥ := if_neg (by rwa [add_zero])
  have key (e) (he : e ∈ ((regular k n).shift 0 b).piece 0 b) : e = 0 := by
    have h2 := hf.2.2 0 b _ he
    rw [hp, Submodule.mem_bot] at h2
    have h3 := LinearMap.congr_fun hgf e
    rwa [hd, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, LinearMap.sub_apply,
      LinearMap.comp_apply, h2, map_zero, zero_sub, LinearMap.zero_apply, neg_eq_zero] at h3
  refine one_ne_zero (α := MvPolynomial (Fin n) k) (key _ ?_)
  change (1 : MvPolynomial (Fin n) k) ∈ (if b - b = 0 then polyPiece k n (0 - 0) else ⊥)
  rw [if_pos (sub_self b), sub_self]
  exact one_mem_polyPiece k n

end Soergel
