/-
The quantum group is presented by its usual generators and relations.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RootLatticePresentation

/-!
# The generators and relations of `U_q(𝔤)`

Etingof, Gelaki, Nikshych and Ostrik define the quantum group `U_q(𝔤)` by generators `E_i`, `F_i`
and invertible generators `K_i`, with quantum factorials in the denominators of the Serre relations
(Definition 5.7.1).  The quantum group `QuantumGroup.Uq` at the root lattice is this algebra.

## Main results

* `QuantumGroup.Uq.existsUnique_algHom_iff_relations`: the generators and relations.
-/

namespace QuantumGroup.Uq

/-- The quantum Serre relation may be divided by a quantum factorial that does not vanish. -/
private theorem sum_eq_zero_iff_qSerre {k : Type*} [Field k] {v : kˣ} {n : ℕ}
    (h : qFactorial v n ≠ 0) {A : Type*} [Ring A] [Algebra k A] {x y : A} :
    ∑ l ∈ Finset.range (n + 1), ((-1) ^ l / (qFactorial v l * qFactorial v (n - l)) : k) •
      (x ^ (n - l) * y * x ^ l) = 0 ↔ qSerre k v n x y = 0 := by
  have e : qSerre k v n x y = qFactorial v n • ∑ l ∈ Finset.range (n + 1),
      ((-1) ^ l / (qFactorial v l * qFactorial v (n - l)) : k) • (x ^ (n - l) * y * x ^ l) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h1 := qBinomial_mul_qFactorial v (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
    rw [smul_smul, ← h1, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _
      (right_ne_zero_of_mul (h1.trans_ne h)), mul_comm]
  rw [e, smul_eq_zero_iff_right h]

/-- **The generators and relations of `U_q(𝔤)`**, taken at the root lattice: elements `e i`, `f i`
and units `κ i` of an algebra are the images of the generators `E_i`, `F_i` and `K_i` under exactly
one algebra map if and only if they satisfy the relations of Etingof, Gelaki, Nikshych and Ostrik.
The Serre relations, for `x = e` and for `x = f`, have quantum factorials in their denominators, and
those of `1 - a_ij` must not vanish. -/
theorem existsUnique_algHom_iff_relations {k : Type*} [Field k] {q : kˣ} {I : Type*} [DecidableEq I]
    {C : CartanDatum I}
    (hq : ∀ i j, i ≠ j → qFactorial (q ^ C.d i) (1 - C.cartan i j).toNat ≠ 0)
    {A : Type*} [Ring A] [Algebra k A] {e f : I → A} {κ : I → Aˣ} :
    (∃! φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] A, ∀ i, φ (E k q _ i) = e i ∧
        φ (F k q _ i) = f i ∧ φ (K k q _ (Finsupp.single i 1)) = κ i) ↔
      (∀ i j, κ i * κ j = κ j * κ i) ∧
      (∀ i j, κ i * e j * (κ i)⁻¹.1 = ((q ^ C.d i) ^ C.cartan i j).1 • e j) ∧
      (∀ i j, κ i * f j * (κ i)⁻¹.1 = ((q ^ C.d i) ^ (-C.cartan i j)).1 • f j) ∧
      (∀ i j, e i * f j - f j * e i = if i = j then
        ((q ^ C.d i).1 - (q ^ C.d i)⁻¹.1)⁻¹ • (κ i - (κ i)⁻¹.1) else 0) ∧
      ∀ i j, i ≠ j → ∀ x, x = e ∨ x = f →
        ∑ l ∈ Finset.range ((1 - C.cartan i j).toNat + 1), ((-1) ^ l / (qFactorial (q ^ C.d i) l *
          qFactorial (q ^ C.d i) ((1 - C.cartan i j).toNat - l)) : k) •
            (x i ^ ((1 - C.cartan i j).toNat - l) * x j * x i ^ l) = 0 := by
  have hp : ∀ i j, (RootDatum.rootLattice C).pairing j (Finsupp.single i 1) =
      C.d i * C.cartan i j := fun i j => (RootDatum.rootLattice C).pairing_root i j
  refine ⟨fun ⟨φ, hφ, _⟩ => ?_, fun ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  · have hE := fun i => (hφ i).1
    have hF := fun i => (hφ i).2.1
    have hK := fun i => (hφ i).2.2
    have hK' : ∀ i, (κ i)⁻¹.1 = φ (K k q _ (-Finsupp.single i 1)) := fun i =>
      Units.inv_eq_of_mul_eq_one_right (by rw [← hK, ← map_mul, K_mul_K_neg, map_one])
    refine ⟨fun i j => Units.ext ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_,
      fun i j hij x hx => (sum_eq_zero_iff_qSerre (hq i j hij)).2 ?_⟩
    · simp only [Units.val_mul, ← hK, ← map_mul, K_mul_K, add_comm]
    · rw [← hK, ← hE, hK', ← map_mul, ← map_mul, K_mul_E, hp, smul_mul_assoc, mul_assoc,
        K_mul_K_neg, mul_one, map_smul, zpow_mul, zpow_natCast]
    · rw [← hK, ← hF, hK', ← map_mul, ← map_mul, K_mul_F, hp, smul_mul_assoc, mul_assoc,
        K_mul_K_neg, mul_one, map_smul, ← mul_neg, zpow_mul, zpow_natCast]
    · split_ifs with hij
      · subst hij
        rw [← hK, hK', ← hE, ← hF, ← map_mul, ← map_mul, ← map_sub, ← map_sub, E_mul_F_sub,
          map_smul]
        rfl
      · rw [← hE, ← hF, ← map_mul, ← map_mul, E_mul_F_comm hij, sub_self]
    · rcases hx with rfl | rfl
      · rw [← hE, ← hE, ← map_qSerre]
        exact (congrArg φ (qSerre_E hij)).trans (map_zero φ)
      · rw [← hF, ← hF, ← map_qSerre]
        exact (congrArg φ (qSerre_F hij)).trans (map_zero φ)
  · have hef : ∀ i, e i * f i - f i * e i = (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        ((κ i : A) - ((κ i)⁻¹ : Aˣ)) := fun i => (h4 i i).trans (if_pos rfl)
    have hef' : ∀ i j, i ≠ j → e i * f j = f j * e i := fun i j hij =>
      sub_eq_zero.1 ((h4 i j).trans (if_neg hij))
    have hs : ∀ x, x = e ∨ x = f → ∀ i j, i ≠ j →
        qSerre k (q ^ C.d i) (C.serreExp i j) (x i) (x j) = 0 := fun x hx i j hij =>
      (sum_eq_zero_iff_qSerre (hq i j hij)).1 (h5 i j hij x hx)
    refine ⟨liftRootLattice e f κ h1 h2 h3 hef hef' (hs e (.inl rfl)) (hs f (.inr rfl)),
      fun i => ⟨?_, ?_, ?_⟩, fun ψ hψ => hom_ext_rootLattice (fun i => ?_) (fun i => ?_)
        fun i => ?_⟩
    · exact liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i
    · exact liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i
    · exact liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i
    · rw [(hψ i).1, liftRootLattice_E]
    · rw [(hψ i).2.1, liftRootLattice_F]
    · rw [(hψ i).2.2, liftRootLattice_K_single]

end QuantumGroup.Uq
