import Canon.Lemmas.Soergel.MinimalEquiv
import Canon.Lemmas.Soergel.TwoStrandTower
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.Crossing
import Canon.Braid.Positive

/-!
# The triply graded homology of the full twist on two strands

The full twist on two strands is `Δ_2² = σ_1²`; its closure is the Hopf link. For any braid word
`w` that represents it, the Rouquier complex of `w` in the normalisation of Elias and Hogancamp is
homotopy equivalent, up to the shift by the two crossings, to the minimal complex `B → B → R`, whose
triply graded homology is known. Hence, over any commutative ring `k`, the homology of `w` in the
tridegree `Q^i A^j T^b` is

* that of one positive crossing in the tridegree `Q^(i+2) A^j T^0`, for `b = 2`;
* that of the polynomial ring in two variables plus that of one negative crossing, in the
  tridegrees `Q^(i-2) A^j T^0` and `Q^(i-2) A^j T^1`, for `b = 0`;
* zero for all other `b`.

In the variables `q = Q²`, `a = Q⁻²A`, `t = T²Q⁻²` this is the series
`t (1 + a) / (1 - q) + q (1 + a)² / (1 - q)² + a (1 + a) / (1 - q)`.
-/

namespace Soergel

namespace FullTwistTwo

variable (k : Type) [CommRing k]

/-- The triply graded homology of any word of the full twist on two strands, in the normalisation
of Elias and Hogancamp, is that of the minimal complex `B → B → R` in the tridegree shifted by the
two crossings. -/
theorem HHH_rouquierEH_nonempty_linearEquiv (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) = Braid.garside 2 ^ 2) (i j b : ℤ) :
    Nonempty (HHH (rouquierEH k 2 w) i j b ≃ₗ[k]
      HHH (BimoduleComplex.minimalTower (lo 2 0) (hi 2 0) (regular k 2) 1).total
        (i + 2) j (b - 2)) := by
  have hw' : Braid.BraidGroup.mk 2 (FreeGroup.mk w) =
      Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)]) := hw
  obtain ⟨e₁⟩ :=
    (homotopyEquivalent_rouquierEH_of_mk_eq k 2 w _ hw').nonempty_linearEquiv_HHH i j b
  obtain ⟨e₂⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv k 2
    [((0 : Fin (2 - 1)), true), (0, true)] i j b
  obtain ⟨e₃⟩ := (rouquierHM_replicate_htpyEquiv k 2 0
    1).homotopyEquivalent.nonempty_linearEquiv_HHH (i + 2) j (b - 2)
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- The triply graded homology of a word of the full twist on two strands is finitely generated
in every tridegree. -/
theorem finite_HHH_rouquierEH (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) = Braid.garside 2 ^ 2) (i j b : ℤ) :
    Module.Finite k (HHH (rouquierEH k 2 w) i j b) := by
  obtain ⟨e⟩ := HHH_rouquierEH_nonempty_linearEquiv k w hw i j b
  have := TwoStrand.finite_HHH_minimalTower k 1 (i + 2) j (b - 2)
  exact Module.Finite.equiv e.symm

/-- **The triply graded homology of the full twist on two strands**, in the normalisation of
Elias and Hogancamp, for any braid word of `σ_1²`: in homological degree two it is the homology of
one positive crossing, in homological degree zero that of the polynomial ring in two variables
plus that of one negative crossing, and it vanishes in all other homological degrees. -/
theorem finrank_HHH_rouquierEH [Nontrivial k] (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) = Braid.garside 2 ^ 2) (i j b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 2 w) i j b) =
      if b = 2 then Module.finrank k (HHH (positiveHM k 2 0) (i + 2) j 0)
      else if b = 0 then
        Module.finrank k (HHH (regular k 2) (i - 2) j 0) +
          Module.finrank k (HHH (negativeHM k 2 0) (i - 2) j 1)
      else 0 := by
  obtain ⟨e⟩ := HHH_rouquierEH_nonempty_linearEquiv k w hw i j b
  rw [e.finrank_eq, TwoStrand.finrank_HHH_minimalTower]
  by_cases h2 : b = 2
  · subst h2
    rw [if_pos (by norm_num), if_pos rfl]
  · by_cases h0 : b = 0
    · subst h0
      rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num), if_neg (by norm_num),
        if_pos rfl, show i + 2 + 2 * (0 - 2) = i - 2 by ring]
    · rw [if_neg (by omega), if_neg, if_neg, if_neg h2, if_neg h0]
      · rintro ⟨-, h⟩
        push_cast at h
        omega
      · rintro ⟨⟨c, hc⟩, h, h'⟩
        push_cast at h
        omega

end FullTwistTwo

end Soergel
