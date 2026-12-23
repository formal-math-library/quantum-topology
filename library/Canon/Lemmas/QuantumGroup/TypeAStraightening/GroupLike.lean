/-
Triangular presentations with finitely many commuting group-like units.
-/
import Canon.Lemmas.QuantumGroup.TypeAStraightening.Injectivity
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Group-like elements from commuting units

A finite family of commuting units gives group-like elements indexed by the integer vectors on
the family, the ordered products of their powers.  If the units q-commute with the generators,
so do these products, and the presentation is triangular.
-/

namespace QuantumGroup.TypeAStraightening

variable {A : Type*} [Monoid A] {N : ℕ} (U : Fin N → Aˣ)

/-- The ordered product of powers of a family of units. -/
def unitMonomial (a : Fin N → ℤ) : Aˣ :=
  (List.ofFn fun i => U i ^ a i).prod

/-- The product with all exponents zero is `1`. -/
theorem unitMonomial_zero : unitMonomial U 0 = 1 :=
  List.prod_eq_one (by simp)

/-- The products of powers multiply as their exponents add when the units commute. -/
theorem unitMonomial_add {U : Fin N → Aˣ} (hU : ∀ i j, Commute (U i) (U j)) (a b : Fin N → ℤ) :
    unitMonomial U (a + b) = unitMonomial U a * unitMonomial U b := by
  induction N with
  | zero => simp [unitMonomial]
  | succ N ih =>
    have h := ih (U := fun i => U i.succ) (fun i j => hU _ _) (fun i => a i.succ) fun i => b i.succ
    simp only [unitMonomial, Pi.add_apply] at h
    simp only [unitMonomial, List.ofFn_succ, List.prod_cons, Pi.add_apply]
    rw [h, zpow_add]
    have hc : Commute (U 0 ^ b 0) (List.ofFn fun i : Fin N => U i.succ ^ a i.succ).prod :=
      Commute.list_prod_right _ _ (by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact (hU 0 i.succ).zpow_zpow _ _)
    rw [mul_assoc, mul_assoc, ← mul_assoc (U 0 ^ b 0), hc.eq, mul_assoc]

/-- A single unit is the product of powers with an indicator exponent. -/
theorem unitMonomial_single (i : Fin N) (m : ℤ) : unitMonomial U (Pi.single i m) = U i ^ m := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    simp only [unitMonomial, List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      rw [Pi.single_eq_same]
      refine mul_eq_left.2 (List.prod_eq_one fun x hx => ?_)
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), zpow_zero]
    | succ i =>
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, zpow_zero, one_mul]
      refine Eq.trans ?_ (ih (fun j => U j.succ) i)
      simp only [unitMonomial, Pi.single_apply, Fin.succ_inj]

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- Units that q-commute with an element multiply to units that q-commute with it. -/
theorem exists_qcomm_unitMonomial {U : Fin N → Aˣ} {x : A}
    (h : ∀ i, ∃ c : kˣ, (U i : A) * x = (c : k) • (x * U i)) (a : Fin N → ℤ) :
    ∃ c : kˣ, (unitMonomial U a : A) * x = (c : k) • (x * unitMonomial U a) := by
  let S : Subgroup Aˣ :=
    { carrier := {u | ∃ c : kˣ, (u : A) * x = (c : k) • (x * u)}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro u v ⟨c, hc⟩ ⟨d, hd⟩
        refine ⟨d * c, ?_⟩
        rw [Units.val_mul, mul_assoc, hd, mul_smul_comm, ← mul_assoc, hc, smul_mul_assoc,
          smul_smul, mul_assoc, Units.val_mul]
      inv_mem' := by
        rintro u ⟨c, hc⟩
        refine ⟨c⁻¹, ?_⟩
        have h := congrArg (fun y : A => ((u⁻¹ : Aˣ) : A) * y * ((u⁻¹ : Aˣ) : A)) hc
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one,
          Units.inv_mul_cancel_left] at h
        rw [h, smul_smul, Units.inv_mul, one_smul] }
  exact S.list_prod_mem (by
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact S.zpow_mem (h i) _)

/-- Commuting units that q-commute with two chains of generators and, together with them,
generate, give a triangular presentation. -/
theorem isTriangular_of_units {q q' : k} {E F : ℕ → A} {n : ℕ} (hq : q ≠ 0)
    (hq2 : q + q⁻¹ ≠ 0) (hq' : q' ≠ 0) (hq2' : q' + q'⁻¹ ≠ 0)
    (hE : IsChainSerre q E) (hF : IsChainSerre q' F)
    (hE0 : ∀ l, n ≤ l → E l = 0) (hF0 : ∀ l, n ≤ l → F l = 0) {U : Fin N → Aˣ}
    (hU : ∀ i j, Commute (U i) (U j))
    (hUE : ∀ l i, ∃ c : kˣ, (U i : A) * E l = (c : k) • (E l * U i))
    (hUF : ∀ l i, ∃ c : kˣ, (U i : A) * F l = (c : k) • (F l * U i))
    (hFE : ∀ i j, F i * E j - E j * F i ∈ Submodule.span k (Set.range fun i => (U i : A)))
    (hgen : Algebra.adjoin k (Set.range E ∪ Set.range F ∪ (Set.range (fun i => (U i : A)) ∪
      Set.range fun i => ((U i)⁻¹ : Aˣ))) = ⊤) :
    IsTriangular q q' E F (fun a => (unitMonomial U a : A)) n where
  q_ne := hq
  q_two := hq2
  q'_ne := hq'
  q'_two := hq2'
  serreE := hE
  serreF := hF
  E_eq_zero := hE0
  F_eq_zero := hF0
  K_zero := by rw [unitMonomial_zero, Units.val_one]
  K_add a b := by rw [unitMonomial_add hU, Units.val_mul]
  K_E l a := ⟨_, (exists_qcomm_unitMonomial (hUE l) a).choose_spec⟩
  K_F l a := by
    obtain ⟨c, hc⟩ := exists_qcomm_unitMonomial (hUF l) a
    exact ⟨((c⁻¹ : kˣ) : k), by rw [hc, smul_smul, Units.inv_mul, one_smul]⟩
  comm_EF i j := by
    refine Submodule.span_mono ?_ (hFE i j)
    rintro - ⟨l, rfl⟩
    exact ⟨Pi.single l 1, by simp [unitMonomial_single]⟩
  generate := by
    rw [eq_top_iff, ← hgen]
    refine Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.union_subset ?_ ?_))
    · rintro - ⟨l, rfl⟩
      exact ⟨Pi.single l 1, by simp [unitMonomial_single]⟩
    · rintro - ⟨l, rfl⟩
      exact ⟨Pi.single l (-1), by simp [unitMonomial_single]⟩

end QuantumGroup.TypeAStraightening
