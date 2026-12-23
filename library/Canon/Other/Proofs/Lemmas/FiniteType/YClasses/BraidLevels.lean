import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeDoubling
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Group
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Bands

/-!
# Deep pure braids, deletion and doubling of the last strand

In the quotient of two consecutive terms of the lower central series of the pure braids,
conjugation by a braid depends only on its permutation. Deleting the last strand and doubling it
are homomorphisms of the pure braids that keep the depth; deletion undoes the inclusion.

## Main definitions

* `Canon.BraidGroup.deleteLast`: deletion of the last strand of a pure braid.
* `Canon.BraidGroup.pureDoubleLast`: doubling of the last strand of a pure braid.

## Main results

* `Canon.BraidGroup.conj_congr_lowerCentralSeries`
* `Canon.BraidGroup.doubleLast_mem_lowerCentralSeries`
-/

noncomputable section

open scoped commutatorElement

namespace Canon.BraidGroup

variable {m n : ℕ} {k : ℕ}

/-- The conjugate of a deep pure braid by a pure braid agrees with it one step deeper. -/
theorem conj_mul_inv_mem_lowerCentralSeries {g c : BraidGroup n} (hg : g ∈ pureBraidGroup n)
    (hc : c ∈ (pureBraidGroup n).lowerCentralSeries k) :
    g * c * g⁻¹ * c⁻¹ ∈ (pureBraidGroup n).lowerCentralSeries (k + 1) := by
  simpa [commutatorElement_def] using
    commutator_mem_lowerCentralSeries_pure (i := 0) (by simpa using hg) hc

/-- Conjugation of a deep pure braid depends, one step deeper, only on the permutation. -/
theorem conj_congr_lowerCentralSeries {a b c : BraidGroup n} (hab : toPerm a = toPerm b)
    (hc : c ∈ (pureBraidGroup n).lowerCentralSeries k) :
    a * c * a⁻¹ * (b * c * b⁻¹)⁻¹ ∈ (pureBraidGroup n).lowerCentralSeries (k + 1) := by
  have hg : b⁻¹ * a ∈ pureBraidGroup n := MonoidHom.mem_ker.2 (by simp [hab])
  convert conj_mem_lowerCentralSeries (conj_mul_inv_mem_lowerCentralSeries hg hc) b using 1
  group

/-- A homomorphism of pure braid groups keeps the depth. -/
theorem pure_map_mem_lowerCentralSeries (f : pureBraidGroup m →* pureBraidGroup n)
    {c : pureBraidGroup m} (hc : (c : BraidGroup m) ∈ (pureBraidGroup m).lowerCentralSeries k) :
    (f c : BraidGroup n) ∈ (pureBraidGroup n).lowerCentralSeries k := by
  rw [← Subgroup.top_subtype_lowerCentralSeries] at hc ⊢
  obtain ⟨x, hx, hxc⟩ := hc
  obtain rfl : x = c := Subtype.ext hxc
  refine ⟨f x, Subgroup.lowerCentralSeries_mono k (le_top : (⊤ : Subgroup _).map f ≤ ⊤) ?_, rfl⟩
  show f x ∈ ((⊤ : Subgroup _).map f).lowerCentralSeries k
  rw [← Subgroup.map_lowerCentralSeries]
  exact Subgroup.mem_map_of_mem f hx

/-- Deletion of the last strand of a pure braid. -/
def deleteLast (n : ℕ) : pureBraidGroup (n + 1) →* pureBraidGroup n :=
  SemidirectProduct.rightHom.comp (combingEquiv n).symm.toMonoidHom

@[simp]
theorem deleteLast_pureInclusion (b : pureBraidGroup n) : deleteLast n (pureInclusion n b) = b := by
  simp [deleteLast, pureInclusion]

@[simp]
theorem deleteLast_pureLoop (x : FreeGroup (Fin n)) : deleteLast n (pureLoop n x) = 1 := by
  simp [deleteLast, pureLoop]

/-- A pure braid is a loop of its last strand times what deletion leaves. -/
theorem exists_pureLoop_mul_deleteLast (g : pureBraidGroup (n + 1)) :
    ∃ x, g = pureLoop n x * pureInclusion n (deleteLast n g) := by
  obtain ⟨x, b, rfl⟩ := exists_combed g
  exact ⟨x, by simp⟩

/-- Doubling of the last strand keeps pure braids pure. -/
theorem toPerm_doubleLast {x : BraidGroup (m + 1)} (hx : toPerm x = 1) :
    toPerm (doubleLast m x) = 1 := by
  obtain ⟨f, hf⟩ := doublingExcess_mem_range (fixes_last_of_toPerm_eq_one hx)
  rw [doublingExcess, eq_mul_inv_iff_mul_eq] at hf
  rw [← hf, map_mul, toPerm_lastLoops, one_mul]
  exact toPerm_inclusion _ _ hx

/-- Doubling of the last strand of a pure braid. -/
def pureDoubleLast (m : ℕ) : pureBraidGroup (m + 1) →* pureBraidGroup (m + 2) where
  toFun x := ⟨doubleLast m x, MonoidHom.mem_ker.2 (toPerm_doubleLast (MonoidHom.mem_ker.1 x.2))⟩
  map_one' := Subtype.ext doubleLast_one
  map_mul' _ y := Subtype.ext
    (doubleLast_mul _ (fixes_last_of_toPerm_eq_one (MonoidHom.mem_ker.1 y.2)))

theorem deleteLast_mem_lowerCentralSeries {c : pureBraidGroup (n + 1)}
    (hc : (c : BraidGroup (n + 1)) ∈ (pureBraidGroup (n + 1)).lowerCentralSeries k) :
    (deleteLast n c : BraidGroup n) ∈ (pureBraidGroup n).lowerCentralSeries k :=
  pure_map_mem_lowerCentralSeries _ hc

theorem doubleLast_mem_lowerCentralSeries {c : BraidGroup (m + 1)}
    (hc : c ∈ (pureBraidGroup (m + 1)).lowerCentralSeries k) :
    doubleLast m c ∈ (pureBraidGroup (m + 2)).lowerCentralSeries k :=
  pure_map_mem_lowerCentralSeries (pureDoubleLast m) (c :=
      ⟨c, lowerCentralSeries_le_pure k _ hc⟩) hc

end Canon.BraidGroup

end
