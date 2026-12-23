/-
Surgery equivalence filters the monoid of homology cobordisms.
-/
import Canon.Lemmas.Supplements.HomologyCobordism.Monoid
import Canon.Lemmas.FurtherNotions.Proofs.HomologyCylinderFiltration

/-!
# The filtration of homology cobordisms

The congruences that surgeries along connected graph claspers generate on the monoid of homology
cobordisms of `F_g` have groups as quotients, and classes congruent to the product in degrees `i`
and `j` commute in degree `i + j`.

## Main results

* `Supplements.HomologyCobordism.isUnit_surgeryCon`: the quotients are groups.
* `Supplements.HomologyCobordism.surgeryCon_mul_comm`: degrees add under commutators.
* `Supplements.HomologyCobordism.surgeryCon_one_iff`: the classes congruent to the product.
* `Supplements.HomologyCobordism.existsUnique_congruenceFiltration`: they are the relations of one
  congruence filtration.
-/

open FiniteTypeFoundations.CylinderLie FurtherNotions.HomologyCylinderFiltration

namespace Supplements.HomologyCobordism

variable {g : ℕ}

/-- **The quotients are groups.** -/
theorem isUnit_surgeryCon (k : ℕ+) (x : (surgeryCon g k).Quotient) : IsUnit x := by
  obtain ⟨x, rfl⟩ := (surgeryCon g k).mk'_surjective x
  obtain ⟨y, a, b, ha, hb⟩ := exists_mul_eq_ofCylinder x
  obtain ⟨u, hu, -⟩ := exists_yEquivalent_mul_one k a
  obtain ⟨v, -, hv⟩ := exists_yEquivalent_mul_one k b
  have hr : (surgeryCon g k).mk' x * (surgeryCon g k).mk' (y * ofCylinder u) = 1 := by
    rw [← map_mul, ← mul_assoc, ha, ← map_mul, ← map_one (surgeryCon g k).mk']
    exact (Con.eq _).2 hu
  have hl : (surgeryCon g k).mk' (ofCylinder v * y) * (surgeryCon g k).mk' x = 1 := by
    rw [← map_mul, mul_assoc, hb, ← map_mul, ← map_one (surgeryCon g k).mk']
    exact (Con.eq _).2 hv
  exact isUnit_iff_exists.2 ⟨_, hr, left_inv_eq_right_inv hl hr ▸ hl⟩

/-- **The classes congruent to the product in degree one are the homology cylinders.** -/
theorem surgeryCon_one_iff {x : homologyCobordisms g} :
    surgeryCon g 1 x 1 ↔ ∃ c : Cylinder g, ofCylinder c = x :=
  ⟨exists_ofCylinder, fun ⟨c, hc⟩ => hc ▸ mem_yTerm_one c⟩

/-- **Degrees add under commutators.** -/
theorem surgeryCon_mul_comm {i j : ℕ+} {x y : homologyCobordisms g} (hx : surgeryCon g i x 1)
    (hy : surgeryCon g j y 1) : surgeryCon g (i + j) (x * y) (y * x) := by
  obtain ⟨a, rfl⟩ := exists_ofCylinder hx
  obtain ⟨b, rfl⟩ := exists_ofCylinder hy
  exact yEquivalent_mul_comm hx hy

/-- **Surgery equivalence filters the homology cobordisms**: exactly one congruence filtration of
their monoid has the surgery equivalences as its congruences. -/
theorem existsUnique_congruenceFiltration (g : ℕ) :
    ∃! T : CongruenceFiltration (homologyCobordisms g), ∀ k : ℕ+, T.rel k = surgeryCon g k := by
  let R : ℕ → Con (homologyCobordisms g)
    | 0 => ⊤
    | k + 1 => surgeryCon g k.succPNat
  have hR : ∀ k : ℕ+, R k = surgeryCon g k := fun k => by
    obtain ⟨k, rfl⟩ : ∃ n : ℕ, n.succPNat = k := ⟨k.natPred, k.succPNat_natPred⟩
    rfl
  obtain ⟨T, hT⟩ : ∃ T : CongruenceFiltration (homologyCobordisms g), T.rel = R := by
    refine ⟨⟨R, rfl, antitone_nat_of_succ_le fun k => ?_, fun k => isUnit_surgeryCon k.succPNat,
      fun i j x y hx hy => ?_⟩, rfl⟩
    · cases k with
      | zero => exact le_top
      | succ k => exact surgeryCon_antitone (Nat.succPNat_le_succPNat.2 k.le_succ)
    · have h := surgeryCon_mul_comm (i := i.succPNat) (j := j.succPNat) hx hy
      rw [← hR, PNat.add_coe, Nat.succPNat_coe, Nat.succPNat_coe] at h
      exact (show i.succ + j.succ = i + j + 2 by omega) ▸ h
  refine ⟨T, fun k => hT ▸ hR k, fun T' hT' => ?_⟩
  have e : T'.rel = T.rel := funext fun k => by
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [T'.rel_zero, T.rel_zero]
    · exact (hT' ⟨k, hk⟩).trans (hT ▸ hR ⟨k, hk⟩).symm
  cases T
  cases T'
  cases e
  rfl

end Supplements.HomologyCobordism
