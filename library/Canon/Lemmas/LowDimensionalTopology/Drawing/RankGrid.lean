/-
A knot's grid diagram from periodic coordinates of its corners.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.RoundedDiagram
import Mathlib.Data.Finset.Sort

/-!
# A grid diagram in the order of given coordinates

Periodic sequences of abscissas and ordinates that take different values in a period are, up to
increasing changes of the two coordinates, the columns and rows of a grid diagram of a knot.

## Main results

* `LowDimensionalTopology.exists_grid_of_corners`: the grid diagram.
-/

open Grid.RoundStair

namespace LowDimensionalTopology

variable {n : ℕ}

/-- The position of the residue of an integer. -/
private def residue (hn : 0 < n) (q : ℤ) : Fin n :=
  ⟨(q % n).toNat, by
    have h1 := Int.emod_lt_of_pos q (Int.natCast_pos.2 hn)
    have h2 := Int.emod_nonneg q (Int.natCast_pos.2 hn).ne'
    omega⟩

/-- The values in a period are numbered in their order. -/
private theorem exists_rank (hn : 0 < n) {a : ℤ → ℝ} (hp : ∀ q, a (q + n) = a q)
    (hinj : ∀ q q', a q = a q' → (n : ℤ) ∣ q - q') :
    ∃ r : Fin n ≃ Fin n, ∀ q q', r (residue hn q) < r (residue hn q') ↔ a q < a q' := by
  have hval : ∀ q, a (residue hn q).val = a q := fun q => by
    have e : ((residue hn q).val : ℤ) = q % n := by
      simp [residue, Int.toNat_of_nonneg (Int.emod_nonneg q (Int.natCast_pos.2 hn).ne')]
    rw [e]
    conv_rhs => rw [← Int.emod_add_mul_ediv q n, add_mul_eq hp]
  have hi : Function.Injective fun j : Fin n => a j.val := fun j j' h => by
    obtain ⟨l, hl⟩ := hinj _ _ h
    have h1 := j.isLt
    have h2 := j'.isLt
    rcases lt_trichotomy l 0 with hl0 | rfl | hl0
    · nlinarith
    · exact Fin.ext (by omega)
    · nlinarith
  set s := Finset.univ.image fun j : Fin n => a j.val
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  set e := s.orderIsoOfFin hs
  let f : Fin n → Fin n := fun j => e.symm ⟨a j.val, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hf : ∀ j j', f j < f j' ↔ a j.val < a j'.val := fun j j' => e.symm.lt_iff_lt
  have hfi : Function.Injective f := fun j j' h =>
    hi (Subtype.ext_iff.1 (e.symm.injective h))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), fun q q' => ?_⟩
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, hf, hval, hval]

/-- **The grid diagram of corner coordinates.** -/
theorem exists_grid_of_corners (hn : 2 ≤ n) {a b : ℤ → ℝ} (hpa : ∀ q, a (q + n) = a q)
    (hpb : ∀ q, b (q + n) = b q) (ha : ∀ q q', a q = a q' → (n : ℤ) ∣ q - q')
    (hb : ∀ q q', b q = b q' → (n : ℤ) ∣ q - q') :
    ∃ (G : Grid.Diagram n) (i : Fin n), Function.minimalPeriod G.next i = n ∧
      ∀ q q', (gridColumns G i q < gridColumns G i q' ↔ a q < a q') ∧
        (gridRows G i q < gridRows G i q' ↔ b q < b q') := by
  have hn0 : 0 < n := by omega
  obtain ⟨ra, hra⟩ := exists_rank hn0 hpa ha
  obtain ⟨rb, hrb⟩ := exists_rank hn0 hpb hb
  have : NeZero n := ⟨hn0.ne'⟩
  let sh : Fin n ≃ Fin n := Equiv.addRight 1
  have hne : ∀ j : Fin n, sh j ≠ j := fun j h => by
    have h' : (1 : Fin n) = 0 := by simpa [sh] using h
    have := congrArg Fin.val h'
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  let G : Grid.Diagram n :=
    { O := ra.symm.trans (sh.trans rb)
      X := ra.symm.trans rb
      O_ne_X := fun j h => hne (ra.symm j) (rb.injective h) }
  have hres : ∀ q : ℤ, residue hn0 (q + 1) = sh (residue hn0 q) := fun q => by
    apply Fin.ext
    simp only [residue, sh, Equiv.coe_addRight, Fin.val_add, Fin.val_one']
    have h1 := Int.emod_nonneg q (Int.natCast_pos.2 hn0).ne'
    have h3 := Int.emod_nonneg (q + 1) (Int.natCast_pos.2 hn0).ne'
    zify
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3, Int.emod_add_emod, Int.add_emod_emod]
  have hnext : ∀ q, G.next (ra (residue hn0 q)) = ra (residue hn0 (q + 1)) := fun q => by
    simp [Grid.Diagram.next, G, hres]
  have hiter : ∀ q : ℤ, (G.next ^ q) (ra (residue hn0 0)) = ra (residue hn0 q) := by
    intro q
    induction q using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hnext, add_comm]
    | pred k ih =>
      apply G.next.injective
      rw [hnext, sub_add_cancel, ← ih, ← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 2
      omega
  refine ⟨G, ra (residue hn0 0), ?_, fun q q' => ⟨?_, ?_⟩⟩
  · refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_) ?_
    · have h := hiter n
      rw [zpow_natCast, Equiv.Perm.coe_pow] at h
      refine h.trans (congrArg ra ?_)
      simp [residue]
    · set p := Function.minimalPeriod G.next (ra (residue hn0 0))
      have h := hiter p
      rw [zpow_natCast, Equiv.Perm.coe_pow, Function.iterate_minimalPeriod] at h
      have h' := congrArg Fin.val (ra.injective h)
      simp only [residue, Int.zero_emod, Int.toNat_zero] at h'
      have h1 := Int.emod_nonneg (p : ℤ) (Int.natCast_pos.2 hn0).ne'
      exact_mod_cast Int.dvd_of_emod_eq_zero (show ((p : ℕ) : ℤ) % n = 0 by omega)
  · simp only [gridColumns, Grid.Diagram.cornerX, hiter, add_lt_add_iff_left, Nat.cast_lt,
      Fin.val_fin_lt]
    exact hra q q'
  · simp only [gridRows, Grid.Diagram.cornerY, hiter, add_lt_add_iff_left, Nat.cast_lt,
      Fin.val_fin_lt]
    simpa [G] using hrb q q'

end LowDimensionalTopology
