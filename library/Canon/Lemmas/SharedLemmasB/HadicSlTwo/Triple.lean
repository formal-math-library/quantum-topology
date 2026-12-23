/-
The Cartan element of a quantum sl(2)-triple is diagonalisable.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.Semisimple
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The eigenvalues of a quantum `sl₂`-triple

For a quantum `sl₂`-triple `E`, `F`, `K`, `K'` with parameter `p` on a vector space of finite
dimension over an algebraically closed field, `p` not a root of unity, the operator `K²` is
annihilated by a product of distinct factors `T - p^(2m)` with `m` integral.

## Main results

* `SharedLemmasB.HadicSlTwo.exists_aeval_sq_eq_zero`: the polynomial.
-/

open Polynomial QuantumGroup

noncomputable section

namespace SharedLemmasB.HadicSlTwo

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The lattice datum of `sl₂` with `K_1 = K`. -/
def latticeDatum : LatticeDatum (CartanDatum.rankOne 1 Nat.one_pos) ℤ :=
  LatticeDatum.mk (fun _ => 1) (fun _ => AddMonoidHom.mulLeft 2) fun _ _ => rfl

variable {p : kˣ} {E F K K' : Module.End k V}

/-- Powers of a unit that commutes with an element up to a scalar commute with it up to the powers
of the scalar. -/
theorem zpow_mul_eq_smul {A : Type*} [Ring A] [Algebra k A] (u : Aˣ) {c : kˣ} {x : A}
    (h : (u : A) * x = (c : k) • (x * u)) (μ : ℤ) :
    ((u ^ μ : Aˣ) : A) * x = ((c ^ μ : kˣ) : k) • (x * ((u ^ μ : Aˣ) : A)) := by
  have h' : ((u⁻¹ : Aˣ) : A) * x = ((c⁻¹ : kˣ) : k) • (x * ((u⁻¹ : Aˣ) : A)) := by
    have e := congrArg (fun y => ((u⁻¹ : Aˣ) : A) * y * ((u⁻¹ : Aˣ) : A)) h
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_smul_comm, smul_mul_assoc] at e
    rw [mul_assoc _ (u : A), Units.mul_inv, mul_one] at e
    rw [e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  induction μ using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Units.val_mul, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, Units.val_mul, mul_comm (c : k)]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, mul_assoc, h', mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, Units.val_mul, mul_comm ((c⁻¹ : kˣ) : k)]

/-- The unit `K` of a quantum `sl₂`-triple. -/
def unitK (h : IsQuantumSl2Triple p E F K K') : (Module.End k V)ˣ :=
  ⟨K, K', h.K_mul_K', h.K'_mul_K⟩

/-- The quantised enveloping algebra of `sl₂` acts through a quantum `sl₂`-triple. -/
def action (h : IsQuantumSl2Triple p E F K K') : Uq k p latticeDatum →ₐ[k] Module.End k V :=
  Uq.lift (fun _ => E) (fun _ => F) (fun μ => ((unitK h ^ μ : (Module.End k V)ˣ) : Module.End k V))
    (by simp) (fun μ ν => by rw [← Units.val_mul, zpow_add])
    (fun μ _ => by
      rw [zpow_mul_eq_smul (unitK h) h.K_mul_E μ, ← zpow_natCast, ← zpow_mul]
      rfl)
    (fun μ _ => by
      rw [zpow_mul_eq_smul (unitK h) h.K_mul_F μ, inv_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
      rfl)
    (fun _ => by
      change _ = ((((p ^ 1 : kˣ) : k) - (((p ^ 1)⁻¹ : kˣ) : k))⁻¹) •
        (((unitK h ^ (1 : ℤ) : (Module.End k V)ˣ) : Module.End k V) -
          ((unitK h ^ (-1 : ℤ) : (Module.End k V)ˣ) : Module.End k V))
      rw [pow_one, zpow_one, zpow_neg_one]
      exact h.E_mul_F)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

/-- The element `K` of the algebra acts by the operator `K`. -/
theorem action_K (h : IsQuantumSl2Triple p E F K K') (i : Unit) :
    action h (Uq.K k p latticeDatum (latticeDatum.root i)) = K := by
  rw [action, Uq.lift_K]
  exact congrArg Units.val (zpow_one (unitK h))

/-- The square of `K` is annihilated by a product of distinct factors `T - p^(2m)`. -/
theorem exists_aeval_sq_eq_zero [IsAlgClosed k] [FiniteDimensional k V] (h2 : (2 : k) ≠ 0)
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) (h : IsQuantumSl2Triple p E F K K') :
    ∃ S : Finset ℤ, aeval (K * K) (∏ m ∈ S, (X - C ((p ^ (2 * m) : kˣ) : k))) = 0 := by
  classical
  let _ : Module (Uq k p latticeDatum) V := Module.compHom V (action h).toRingHom
  have hact : ∀ (u : Uq k p latticeDatum) (v : V), u • v = action h u v := fun _ _ => rfl
  have : IsScalarTower k (Uq k p latticeDatum) V := ⟨fun a u v => by
    rw [hact, hact, map_smul, LinearMap.smul_apply]⟩
  have hR : AddSubgroup.closure (Set.range latticeDatum.root) = ⊤ := by
    have e : Set.range latticeDatum.root = {(1 : ℤ)} := Set.range_const
    rw [e]
    exact Int.zmultiples_one ▸ (AddSubgroup.zmultiples_eq_closure (1 : ℤ)).symm
  have hC : (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType :=
    (CartanDatum.isLongestWord_singleton _ default).isFiniteType
  have hinj : Function.Injective fun m : ℤ => ((p ^ (2 * m) : kˣ) : k) := fun a b hab => by
    have e : p ^ (2 * (a - b)) = 1 := by
      rw [mul_sub, zpow_sub, Units.ext hab, mul_inv_cancel]
    by_contra hne
    refine hp (2 * (a - b)).natAbs (by omega) ?_
    rcases Int.natAbs_eq (2 * (a - b)) with h' | h' <;> rw [h'] at e
    · exact_mod_cast e
    · rw [zpow_neg, inv_eq_one] at e
      exact_mod_cast e
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, ∀ m : ℤ,
      (K * K).HasEigenvalue ((p ^ (2 * m) : kˣ) : k) → m ∈ S :=
    ⟨((K * K).finite_hasEigenvalue.preimage hinj.injOn).toFinset, fun m hm => by simpa using hm⟩
  refine ⟨S, LinearMap.ext fun v => ?_⟩
  have hv : v ∈ Submodule.span k
      (Set.range (Uq.PrimitiveWord.toVec : Uq.PrimitiveWord p latticeDatum V → V)) :=
    Uq.PrimitiveWord.mem_span_range_toVec hR
      ((Uq.span_isPrimitive_eq_top (V := V) h2 hC hp hR).symm ▸ Submodule.mem_top)
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have e : K a.toVec = a.weight () • a.toVec := by
      have e := a.K_smul_toVec ()
      rw [hact] at e
      rw [← e]
      congr 1
      exact (action_K h ()).symm
    obtain ⟨m, e2⟩ : ∃ m : ℤ, (K * K) a.toVec = ((p ^ (2 * m) : kˣ) : k) • a.toVec := by
      refine ⟨-Words.pair (CartanDatum.rankOne 1 Nat.one_pos) () a.word + a.exp (), ?_⟩
      rw [Module.End.mul_apply, e, map_smul, e, smul_smul, ← sq, Uq.PrimitiveWord.weight, mul_pow,
        a.isPrimitive.sq, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
        ← zpow_mul, ← zpow_add,
        show (CartanDatum.rankOne 1 Nat.one_pos).d () = 1 from rfl, Nat.cast_one, one_mul,
        Nat.cast_two, mul_comm _ (2 : ℤ), ← mul_add]
    rcases eq_or_ne a.toVec 0 with h0 | h0
    · rw [h0, map_zero, map_zero]
    have hm := hS _ (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 e2, h0⟩)
    rw [← Finset.prod_erase_mul _ _ hm, map_mul, Module.End.mul_apply, LinearMap.zero_apply]
    have e3 : aeval (K * K) (X - C ((p ^ (2 * m) : kˣ) : k)) a.toVec = 0 := by
      rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, e2, Module.algebraMap_end_apply, sub_self]
    rw [e3, map_zero]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

end SharedLemmasB.HadicSlTwo

end
