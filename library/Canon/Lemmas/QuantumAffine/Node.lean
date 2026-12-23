import Canon.Lemmas.QuantumAffine.Lowering
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order

/-!
# Restriction to one node

The exponent vectors restricted to a node `i`, the lattice of the root exponents at `i`, on which
restriction is injective, and the rank-one action of the currents at `i`.
-/

open Module

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The exponents at node `i`, as exponents of a rank-one system. -/
noncomputable def nodeExponent (i : I) : (I × Kˣ →₀ ℤ) →+ (Unit × Kˣ →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (f := fun x : Unit × Kˣ => (i, x.2))
    fun _ _ h => Prod.ext rfl (congrArg Prod.snd h : _)

/-- The value of `nodeExponent`. -/
@[simp]
theorem nodeExponent_apply (i : I) (m : I × Kˣ →₀ ℤ) (a : Kˣ) :
    nodeExponent i m ((), a) = m (i, a) := rfl

/-- Restriction of one variable. -/
theorem nodeExponent_single [DecidableEq I] (i : I) (x : I × Kˣ) (n : ℤ) :
    nodeExponent i (Finsupp.single x n) = if x.1 = i then Finsupp.single ((), x.2) n else 0 := by
  classical
  ext ⟨u, a⟩
  rw [nodeExponent_apply]
  split_ifs with h
  · obtain ⟨j, b⟩ := x
    obtain rfl : j = i := h
    simp [Finsupp.single_apply]
  · rw [Finsupp.single_eq_of_ne fun he => h (congrArg Prod.fst he).symm]
    rfl

/-- A sum of root exponents at node `i`. -/
noncomputable def nodeRoots [Fintype I] [DecidableEq I] (C : I → I → ℤ) (d : I → ℕ) (q : Kˣ)
    (i : I) : (Kˣ →₀ ℤ) →+ (I × Kˣ →₀ ℤ) :=
  Finsupp.liftAddHom fun c => (zmultiplesHom _) (rootExponent C d q i c)

/-- The value of `nodeRoots` on one point. -/
theorem nodeRoots_single [Fintype I] [DecidableEq I] (C : I → I → ℤ) (d : I → ℕ) (q : Kˣ)
    (i : I) (c : Kˣ) (n : ℤ) :
    nodeRoots C d q i (Finsupp.single c n) = n • rootExponent C d q i c := by
  rw [nodeRoots, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]

/-- Root exponents restrict to rank-one root exponents. -/
theorem nodeExponent_rootExponent [Fintype I] [DecidableEq I] (C : I → I → ℤ) (d : I → ℕ)
    (q : Kˣ) (i : I) (c : Kˣ) :
    nodeExponent i (rootExponent C d q i c) =
      rootExponent (fun _ _ : Unit => 2) (fun _ => 1) (q ^ d i) () c := by
  rw [rootExponent, rootExponent, map_sub, map_add, map_sum, nodeExponent_single,
    nodeExponent_single, Finset.sum_eq_zero fun j hj => ?_,
    show (Finset.univ : Finset Unit).erase () = ∅ from rfl, Finset.sum_empty]
  · simp
  · rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => by
      rw [nodeExponent_single, if_neg (Finset.ne_of_mem_erase hj)]

/-- A sum of root exponents at `i` restricts to the rank-one sum with the same coefficients. -/
theorem nodeExponent_nodeRoots [Fintype I] [DecidableEq I] (C : I → I → ℤ) (d : I → ℕ) (q : Kˣ)
    (i : I) (n : Kˣ →₀ ℤ) :
    nodeExponent i (nodeRoots C d q i n) =
      nodeRoots (fun _ _ : Unit => 2) (fun _ => 1) (q ^ d i) () n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single c k => rw [nodeRoots_single, nodeRoots_single, map_zsmul, nodeExponent_rootExponent]

/-- Sums of rank-one root exponents determine their coefficients. -/
theorem nodeRoots_injective_rankOne {r : Kˣ} (hr : ¬ IsOfFinOrder r) :
    Function.Injective (nodeRoots (fun _ _ : Unit => 2) (fun _ => 1) r ()) := by
  have hpt : ∀ (n : Kˣ →₀ ℤ) (a : Kˣ),
      nodeRoots (fun _ _ : Unit => 2) (fun _ => 1) r () n ((), a) =
      n (a * r) + n (a * r⁻¹) := by
    intro n a
    induction n using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add, Finsupp.add_apply, hf, hg]
      ring
    | single c k =>
      rw [nodeRoots_single, rootExponent, show (Finset.univ : Finset Unit).erase () = ∅ from rfl,
        Finset.sum_empty, sub_zero, pow_one, Finsupp.smul_apply, Finsupp.add_apply]
      classical
      simp only [Finsupp.single_apply, Prod.mk.injEq, true_and, mul_inv_eq_iff_eq_mul,
        eq_mul_inv_iff_mul_eq, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero]
  refine (injective_iff_map_eq_zero _).mpr fun n hn => ?_
  have hneg : ∀ a, n (a * (r * r)) = -n a := fun a => by
    have h := hpt n (a * r)
    rw [hn, Finsupp.coe_zero, Pi.zero_apply, mul_inv_cancel_right, mul_assoc] at h
    omega
  refine finsupp_eq_zero_of_periodic (c := r * r * (r * r)) (fun hf => hr ?_) fun a => ?_
  · rw [← pow_two, ← pow_two, ← pow_mul] at hf
    exact hf.of_pow (by norm_num)
  · rw [← mul_assoc, hneg, hneg, neg_neg]

/-- On a translate of the lattice of root exponents at `i`, restriction to the node is injective. -/
theorem nodeRoots_eq_of_nodeExponent_eq [Fintype I] [DecidableEq I] {C : I → I → ℤ} {d : I → ℕ}
    {q : Kˣ} {i : I} (hd : 0 < d i) (hq : ¬ IsOfFinOrder q) {m : I × Kˣ →₀ ℤ}
    {n n' : Kˣ →₀ ℤ}
    (h : nodeExponent i (m + nodeRoots C d q i n) = nodeExponent i (m + nodeRoots C d q i n')) :
    n = n' := by
  rw [map_add, map_add, nodeExponent_nodeRoots, nodeExponent_nodeRoots] at h
  exact nodeRoots_injective_rankOne (fun hf => hq (hf.of_pow hd.ne')) (add_left_cancel h)

/-- The rank-one series of the restricted exponent is the series at the node. -/
theorem monomialSeries_nodeExponent [DecidableEq I] (r : I → Kˣ) (i : I) (m : I × Kˣ →₀ ℤ) :
    monomialSeries (fun _ : Unit => r i) () (nodeExponent i m) = monomialSeries r i m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x n =>
    rw [nodeExponent_single, monomialSeries_single]
    split_ifs with h
    · rw [monomialSeries_single, if_pos rfl, h]
    · simp

/-- The map of Cartan indices of the rank-one system at node `i` into those of the whole system. -/
def nodeIndex (i : I) : CartanIndex Unit → CartanIndex I :=
  Sum.map (fun x => (i, x.2)) (fun x => (i, x.2))

/-- The rank-one eigenvalues of a restricted exponent are those at the node. -/
theorem monomialEigen_nodeExponent [DecidableEq I] (d : I → ℕ) (q : Kˣ) (i : I)
    (m : I × Kˣ →₀ ℤ) :
    monomialEigen (fun _ : Unit => 1) (q ^ d i) (nodeExponent i m) =
      monomialEigen d q m ∘ nodeIndex i := by
  have hinv : invertPoints (nodeExponent i m) = nodeExponent i (invertPoints m) := by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single x n =>
      rw [nodeExponent_single]
      split_ifs with h <;>
        simp [invertPoints, Finsupp.mapDomain.addMonoidHom_apply, nodeExponent_single, h]
  funext x
  rcases x with ⟨u, n⟩ | ⟨u, n⟩
  · show PowerSeries.coeff n _ = PowerSeries.coeff n _
    rw [show (fun _ : Unit => (q ^ d i) ^ 1) = fun _ : Unit => (fun j => q ^ d j) i from
      funext fun _ => pow_one _, monomialSeries_nodeExponent (fun j => q ^ d j)]
  · show PowerSeries.coeff n _ = PowerSeries.coeff n _
    rw [monomialSeriesInfty, monomialSeriesInfty, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      hinv, show (fun _ : Unit => ((q ^ d i) ^ 1)⁻¹) = fun _ : Unit => (fun j => (q ^ d j)⁻¹) i from
        funext fun _ => by rw [pow_one], monomialSeries_nodeExponent (fun j => (q ^ d j)⁻¹)]

/-- `qᵢ - qᵢ⁻¹` is nonzero when `q` is not a root of unity. -/
theorem sub_inv_pow_ne_zero {q : Kˣ} (hq : ¬ IsOfFinOrder q) {e : ℕ} (he : 0 < e) :
    (q : K) ^ e - ((q : K) ^ e)⁻¹ ≠ 0 := by
  intro h
  have h2 : q ^ (e + e) = q ^ 0 := by
    rw [pow_zero, pow_add]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
    nth_rw 2 [sub_eq_zero.mp h]
    exact mul_inv_cancel₀ (pow_ne_zero _ q.ne_zero)
  have := injective_pow_iff_not_isOfFinOrder.mpr hq h2
  omega

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}

/-- Only the currents at node `i` act. -/
def OnlyNode (A : LoopAction C d q V) (i : I) : Prop :=
  ∀ j, j ≠ i → ∀ n, A.xPlus j n = 0 ∧ A.xMinus j n = 0

/-- The commutator of the loop algebra holds at node `i`. -/
def FullAt (A : LoopAction C d q V) (i : I) : Prop :=
  ∀ n m, ((q : K) ^ d i - ((q : K) ^ d i)⁻¹) •
    (A.xPlus i n * A.xMinus i m - A.xMinus i m * A.xPlus i n) =
      cartanDifference A.cartan i (n + m)

/-- The rank-one action of the currents at node `i`. -/
def rankOne (A : LoopAction C d q V) (i : I) (hdiag : C i i = 2) (hA : A.FullAt i) :
    LoopAction (fun _ _ : Unit => 2) (fun _ => 1) (q ^ d i) V where
  xPlus _ n := A.xPlus i n
  xMinus _ n := A.xMinus i n
  cartan x := A.cartan (nodeIndex i x)
  cartan_comm _ _ := A.cartan_comm _ _
  cartan_zero_mul _ := A.cartan_zero_mul i
  lowering_exchange _ := by
    have ht : ((q ^ d i) ^ (-(((1 : ℕ) : ℤ) * 2)) : Kˣ) = q ^ (-((d i : ℤ) * C i i)) := by
      rw [hdiag, ← zpow_natCast, ← zpow_mul]; congr 1
    rw [ht]
    exact ⟨fun _ n => (A.lowering_exchange i).zero i n,
      fun _ m n => (A.lowering_exchange i).plus i m n,
      fun _ m n => (A.lowering_exchange i).minus i m n⟩
  raising_exchange _ := by
    have ht : ((q ^ d i) ^ (((1 : ℕ) : ℤ) * 2) : Kˣ) = q ^ ((d i : ℤ) * C i i) := by
      rw [hdiag, ← zpow_natCast, ← zpow_mul]; congr 1
    rw [ht]
    exact ⟨fun _ n => (A.raising_exchange i).zero i n,
      fun _ m n => (A.raising_exchange i).plus i m n,
      fun _ m n => (A.raising_exchange i).minus i m n⟩
  commutator_ne _ _ _ _ h := absurd rfl h
  commutator _ := Or.inr fun n m => by simpa using! hA n m

/-- The rank-one action has the commutator of the loop algebra. -/
theorem isFull_rankOne (A : LoopAction C d q V) (i : I) (hdiag : C i i = 2) (hA : A.FullAt i) :
    (A.rankOne i hdiag hA).IsFull := by
  intro u n m
  simpa [rankOne] using! hA n m

end LoopAction

end QuantumAffine
