/-
Listing the cycles of a permutation by a label that tells them apart.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Listing cycles of equal length

If a label is constant along a permutation of a finite type, tells its cycles apart and is taken
by `M` points each, then the points are numbered by their label and a residue modulo `M`, the
permutation adding one.

## Main results

* `LowDimensionalTopology.exists_cycle_listing`: the numbering.
-/

open Function

namespace LowDimensionalTopology

/-- **The listing.**  Cycles of one length `M`, labelled by `key`, are listed over `κ × ZMod M`. -/
theorem exists_cycle_listing {W κ : Type*} [Fintype W] [DecidableEq κ] (σ : Equiv.Perm W)
    (key : W → κ) (hkey : ∀ w, key (σ w) = key w)
    (hsame : ∀ w w', key w = key w' → σ.SameCycle w w') {M : ℕ} [NeZero M]
    (hM : ∀ j, Fintype.card {w // key w = j} = M) :
    ∃ φ : κ × ZMod M ≃ W, (∀ x, key (φ x) = x.1) ∧ ∀ j i, φ (j, i + 1) = σ (φ (j, i)) := by
  have hiter : ∀ (w : W) (q : ℕ), key (σ^[q] w) = key w := fun w q => by
    induction q with
    | zero => rfl
    | succ q ih => rw [iterate_succ_apply', hkey, ih]
  -- every period is `M`
  have hper : ∀ w, minimalPeriod σ w = M := fun w => by
    let f : Fin (minimalPeriod σ w) → {w' // key w' = key w} :=
      fun q => ⟨σ^[q] w, hiter w q⟩
    have hf : Bijective f := by
      refine ⟨fun q q' h => Fin.ext (iterate_injOn_Iio_minimalPeriod q.2 q'.2
        (congrArg Subtype.val h)), fun ⟨w', hw'⟩ => ?_⟩
      obtain ⟨q, hq⟩ := (hsame w w' hw'.symm).exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hq
      have hpos : 0 < minimalPeriod σ w := by
        obtain ⟨l, hl, h1⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
        refine IsPeriodicPt.minimalPeriod_pos hl ?_
        simp [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, h1]
      exact ⟨⟨q % minimalPeriod σ w, Nat.mod_lt _ hpos⟩,
        Subtype.ext ((iterate_mod_minimalPeriod_eq (f := σ) (x := w)).trans hq)⟩
    rw [← hM (key w), ← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_fin]
  choose base hbase using fun j => show ∃ w, key w = j by
    obtain ⟨⟨w, hw⟩⟩ := Fintype.card_pos_iff.1 ((hM j).symm ▸ NeZero.pos M)
    exact ⟨w, hw⟩
  let g : κ × ZMod M → W := fun x => σ^[x.2.val] (base x.1)
  have hkg : ∀ x, key (g x) = x.1 := fun x => (hiter _ _).trans (hbase _)
  have hg : Bijective g := by
    refine ⟨fun ⟨j, i⟩ ⟨j', i'⟩ h => ?_, fun w => ?_⟩
    · obtain rfl : j = j' := (hkg (j, i)).symm.trans ((congrArg key h).trans (hkg (j', i')))
      rw [ZMod.val_injective M (iterate_injOn_Iio_minimalPeriod
        (show i.val ∈ Set.Iio (minimalPeriod σ (base j)) by simp [hper, ZMod.val_lt])
        (show i'.val ∈ Set.Iio (minimalPeriod σ (base j)) by simp [hper, ZMod.val_lt]) h)]
    · obtain ⟨q, hq⟩ := (hsame (base (key w)) w (hbase _)).exists_nat_pow_eq
      refine ⟨(key w, (q : ZMod M)), ?_⟩
      show σ^[((q : ZMod M)).val] _ = w
      rw [ZMod.val_natCast]
      conv_lhs => rw [← hper (base (key w))]
      rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hq]
  refine ⟨Equiv.ofBijective g hg, hkg, fun j i => ?_⟩
  show σ^[(i + 1).val] (base j) = σ (σ^[i.val] (base j))
  rw [← iterate_succ_apply' (f := σ), ← iterate_mod_minimalPeriod_eq (n := i.val + 1), hper,
    ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

end LowDimensionalTopology
