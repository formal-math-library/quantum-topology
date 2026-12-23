/-
The irreducible representations of a closed surface group with a given central holonomy.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergExistence
import Canon.Lemmas.QuantumRep.SUnCoprime

/-!
# The irreducible locus of the moduli space

## Main results

* `FurtherTheory.Faithful.isOpen_irreducibleModuli`: the irreducible locus is open.
* `Supplements.nonempty_irreducibleRep`: in genus at least two it is not empty.
-/

open Filter FurtherTheory.Faithful FlatConnection Matrix QuantumRep.SUn
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

/-- The central values of `SU(n)` are additive. -/
theorem specialUnitaryCentre_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    specialUnitaryCentre n (a + b) = specialUnitaryCentre n a * specialUnitaryCentre n b := by
  have h : ∀ j : ZMod n, (specialUnitaryCentre n j).1.1 =
      (ZMod.toCircle j : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := fun j => by
    rw [ZMod.toCircle_apply]
    show Complex.exp _ • _ = _
    push_cast
    congr 2
    ring
  refine Subtype.ext (Subtype.ext ?_)
  show _ = (specialUnitaryCentre n a).1.1 * (specialUnitaryCentre n b).1.1
  rw [h, h, h, AddChar.map_add_eq_mul, Circle.coe_mul, smul_mul_smul_comm, one_mul]

/-- The irreducible locus is open. -/
theorem isOpen_irreducibleModuli {g n : ℕ} {d : ZMod n} : IsOpen (irreducibleModuli g n d) := by
  rw [← isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage, isOpen_iff_mem_nhds]
  intro ρ hρ
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (eventually_isIrreducible (isIrreducible_of_mk_mem hρ))] with ρ' hρ'
  exact ⟨ρ', hρ', rfl⟩

end FurtherTheory.Faithful

namespace Supplements

variable {g n : ℕ}

/-- The value at the relator of a tuple that is trivial on all handles but the first two. -/
theorem lift_surfaceWord {a : Tuple (g + 2) n} (ha : ∀ i k, a (Fin.succ (Fin.succ i), k) = 1) :
    FreeGroup.lift a (FreeGroup.mk (surfaceWord (g + 2))) =
      ⁅a (0, 0), a (0, 1)⁆ * ⁅a (1, 0), a (1, 1)⁆ := by
  rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn, List.ofFn_succ,
    List.ofFn_succ, List.prod_cons, List.prod_cons, List.prod_eq_one, mul_one]
  · simp
  · simp [ha]

/-- **There are irreducible representations** in genus at least two: take the clock matrix and the
shift matrix on one handle, and on another one two matrices that make up for their commutator. -/
theorem nonempty_irreducibleRep [NeZero n] (hg : 2 ≤ g) (d : ZMod n) :
    Nonempty (IrreducibleRep g n d) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have hc : Nat.Coprime (1 : ZMod n).val n := by
    rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)).eq_or_lt with rfl | hn
    · exact Nat.coprime_one_right _
    · rw [ZMod.val_one'' hn.ne']
      exact Nat.coprime_one_left n
  obtain ⟨a, b, -, -, hab⟩ := exists_clock_shift (1 : ZMod n)
  obtain ⟨a', b', -, -, hab'⟩ := exists_clock_shift (d - 1)
  let t (p q : specialUnitaryGroup (Fin n) ℂ) : Tuple (g + 2) n := fun x =>
    if x.1 = 0 then ![a, b] x.2 else if x.1 = 1 then ![p, q] x.2 else 1
  have ht : ∀ p q, FreeGroup.lift (t p q) (FreeGroup.mk (surfaceWord (g + 2))) =
      ⁅a, b⁆ * ⁅p, q⁆ := fun p q => lift_surfaceWord fun i k => by
    have h1 : Fin.succ (Fin.succ i) ≠ 1 := fun h => by simpa using congrArg Fin.val h
    simp [t, h1]
  obtain ⟨ρ, hρ⟩ := exists_tuple_eq_of_univ (irreducibleModuli_eq_univ hc) (a := t 1 1)
    (by rw [ht, hab]; simp)
  obtain ⟨σ, -⟩ := exists_tuple_eq (d := d) (a := t a' b')
    ((isIrreducible_iff (NeZero.pos n) _).2 fun X hX =>
      (isIrreducible_iff (NeZero.pos n) _).1 (isIrreducible_tuple ρ) X fun x => by
        rw [hρ]
        by_cases hx : x.1 = 0
        · simpa [t, hx] using hX x
        · have h1 : t 1 1 x = 1 := by
            obtain ⟨i, k⟩ := x
            fin_cases k <;> simp_all [t]
          rw [h1, map_one, Module.End.one_apply])
    (by rw [ht, hab, hab', ← Subgroup.coe_mul, ← specialUnitaryCentre_add, add_sub_cancel])
  exact ⟨σ⟩

end Supplements
