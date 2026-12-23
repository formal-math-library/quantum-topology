import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt

/-!
# The two presentations of `U_q(𝔤)` agree

`QuantumGroup.UqAt` presents the quantum group by the letters `E_i, F_i, K_i, K_i⁻¹` with the
commutator relation cleared of its denominator, and `QuantumGroup.Uq` at the root lattice by
`E_i, F_i, K_μ` with the quotient. For a Cartan datum and `q_i ≠ q_i⁻¹` they are isomorphic.

## Main results

* `QuantumGroup.Uq.balancedBinomial_natCast`: the two balanced Gaussian binomials agree.
* `QuantumGroup.Uq.exists_algEquiv_uqAt`: the isomorphism, on the generators.
-/

namespace QuantumGroup.Uq

/-- For natural entries the balanced binomial coefficient is `QuantumGroup.qBinomial`. -/
theorem balancedBinomial_natCast {R : Type*} [CommRing R] (v : Rˣ) (m n : ℕ) :
    balancedBinomial v (m : ℤ) n = QuantumGroup.qBinomial v m n := by
  have bal : ∀ a b : ℕ, balancedBinomial v (a : ℤ) b =
      ((v ^ (-((b : ℤ) * ((a : ℤ) - b))) : Rˣ) : R) * qBinomialNat (v ^ 2) a b := fun a b => rfl
  induction m generalizing n with
  | zero => cases n <;> rw [bal] <;> simp [qBinomialNat, QuantumGroup.qBinomial]
  | succ m ih =>
    cases n with
    | zero => rw [bal]; simp [qBinomialNat, QuantumGroup.qBinomial]
    | succ n =>
      rw [bal, qBinomialNat, qBinomial_succ_succ', ← ih, ← ih, bal, bal, mul_add, ← mul_assoc,
        ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
        ← zpow_natCast v 2, ← zpow_natCast (v ^ ((2 : ℕ) : ℤ)), ← zpow_mul, ← zpow_add,
        ← zpow_add, ← zpow_add, add_comm]
      congr 4 <;> push_cast <;> ring

variable {k : Type*} [Field k] {I : Type} (C : CartanDatum I) (q : kˣ)

/-- The Serre sum of `UqAt` at a Cartan entry is the quantum Serre element. -/
theorem serreSum_eq_qSerre {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (i j : I) (x y : A) :
    serreSum v (C.cartan i j) x y = qSerre k v (C.serreExp i j) x y := by
  simp only [serreSum, qSerre, CartanDatum.serreExp, balancedBinomial_natCast]

variable (hq : ∀ i, ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
include hq

/-- The map from the letters of `UqAt` to the generators of `Uq` at the root lattice. -/
theorem exists_algHom_of_uqAt :
    ∃ f : UqAt C.cartan C.d q →ₐ[k] Uq k q (RootDatum.rootLattice C), ∀ i,
      f (UqAt.gen C.cartan C.d q (.E i)) = E k q _ i ∧
      f (UqAt.gen C.cartan C.d q (.F i)) = F k q _ i ∧
      f (UqAt.gen C.cartan C.d q (.K i)) = K k q _ (Finsupp.single i 1) ∧
      f (UqAt.gen C.cartan C.d q (.Kinv i)) = K k q _ (-Finsupp.single i 1) := by
  have scalar : ∀ i j, (q ^ (RootDatum.rootLattice C).pairing j (Finsupp.single i 1) : kˣ) =
      (q ^ C.d i) ^ C.cartan i j := fun i j => by
    rw [show Finsupp.single i (1 : ℤ) = (RootDatum.rootLattice C).root i from rfl,
      LatticeDatum.pairing_root, zpow_mul, zpow_natCast]
  let x : Gen I → Uq k q (RootDatum.rootLattice C) := fun g => match g with
    | .E i => E k q _ i
    | .F i => F k q _ i
    | .K i => K k q _ (Finsupp.single i 1)
    | .Kinv i => K k q _ (-Finsupp.single i 1)
  have hx : ∀ ⦃a b : FreeAlgebra k (Gen I)⦄, UqAt.Rel C.cartan C.d q a b →
      FreeAlgebra.lift k x a = FreeAlgebra.lift k x b := by
    intro a b r
    cases r with
    | K_Kinv i => simp [x, K_mul_K_neg]
    | Kinv_K i => simp [x, K_neg_mul_K]
    | K_K i j => simpa [x] using K_comm (Finsupp.single i (1 : ℤ)) (Finsupp.single j 1)
    | K_E i j =>
      have h := K_mul_E (k := k) (q := q) (R := RootDatum.rootLattice C) (Finsupp.single i 1) j
      simpa [x, scalar] using h
    | K_F i j =>
      have h := K_mul_F (k := k) (q := q) (R := RootDatum.rootLattice C) (Finsupp.single i 1) j
      rw [zpow_neg, scalar, ← zpow_neg] at h
      simpa [x] using h
    | E_F i =>
      simp only [map_smul, map_sub, map_mul, FreeAlgebra.lift_ι_apply, x]
      rw [E_mul_F_sub, show (RootDatum.rootLattice C).root i = Finsupp.single i (1 : ℤ) from rfl,
        smul_smul, mul_inv_cancel₀ (hq i), one_smul]
    | E_F_ne i j h => simpa [x] using E_mul_F_comm h
    | serre_E i j h =>
      rw [serreSum_eq_qSerre, map_qSerre, map_zero, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply]
      exact qSerre_E h
    | serre_F i j h =>
      rw [serreSum_eq_qSerre, map_qSerre, map_zero, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply]
      exact qSerre_F h
  exact ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k x, hx⟩, fun i => by
    simp [UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply, x]⟩

/-- The map from `Uq` at the root lattice to the presentation by letters. -/
theorem exists_algHom_to_uqAt :
    ∃ g : Uq k q (RootDatum.rootLattice C) →ₐ[k] UqAt C.cartan C.d q, ∀ i,
      g (E k q _ i) = UqAt.gen C.cartan C.d q (.E i) ∧
      g (F k q _ i) = UqAt.gen C.cartan C.d q (.F i) ∧
      g (K k q _ (Finsupp.single i 1)) = UqAt.gen C.cartan C.d q (.K i) ∧
      g (K k q _ (-Finsupp.single i 1)) = UqAt.gen C.cartan C.d q (.Kinv i) := by
  set m := RingQuot.mkAlgHom k (UqAt.Rel C.cartan C.d q) with hm
  have rel : ∀ {a b}, UqAt.Rel C.cartan C.d q a b → m a = m b := fun r =>
    RingQuot.mkAlgHom_rel k r
  have key : ∀ i, UqAt.gen C.cartan C.d q (.K i) * UqAt.gen C.cartan C.d q (.Kinv i) = 1 ∧
      UqAt.gen C.cartan C.d q (.Kinv i) * UqAt.gen C.cartan C.d q (.K i) = 1 := fun i => by
    exact ⟨by simpa [UqAt.gen, hm] using rel (UqAt.Rel.K_Kinv i),
      by simpa [UqAt.gen, hm] using rel (UqAt.Rel.Kinv_K i)⟩
  let κ : I → (UqAt C.cartan C.d q)ˣ := fun i => ⟨_, _, (key i).1, (key i).2⟩
  refine ⟨liftRootLattice (fun i => UqAt.gen C.cartan C.d q (.E i))
      (fun i => UqAt.gen C.cartan C.d q (.F i)) κ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun i j => Units.ext (by simpa [κ, UqAt.gen, hm] using rel (UqAt.Rel.K_K i j))
  · intro i j
    have h := rel (UqAt.Rel.K_E (A := C.cartan) (d := C.d) (q := q) i j)
    simp only [hm, map_mul, map_smul] at h
    simp only [κ, Units.inv_mk, UqAt.gen]
    rw [h, smul_mul_assoc, mul_assoc]
    exact congrArg _ ((congrArg _ (key i).1).trans (mul_one _))
  · intro i j
    have h := rel (UqAt.Rel.K_F (A := C.cartan) (d := C.d) (q := q) i j)
    simp only [hm, map_mul, map_smul] at h
    simp only [κ, Units.inv_mk, UqAt.gen]
    rw [h, smul_mul_assoc, mul_assoc]
    exact congrArg _ ((congrArg _ (key i).1).trans (mul_one _))
  · intro i
    have h := rel (UqAt.Rel.E_F (A := C.cartan) (d := C.d) (q := q) i)
    simp only [hm, map_mul, map_smul, map_sub] at h
    rw [eq_inv_smul_iff₀ (hq i)]
    exact h
  · intro i j hij
    simpa [UqAt.gen, hm] using
      rel (UqAt.Rel.E_F_ne (A := C.cartan) (d := C.d) (q := q) i j hij)
  · intro i j hij
    have h := rel (UqAt.Rel.serre_E (A := C.cartan) (d := C.d) (q := q) i j hij)
    rw [serreSum_eq_qSerre, map_qSerre, map_zero] at h
    exact h
  · intro i j hij
    have h := rel (UqAt.Rel.serre_F (A := C.cartan) (d := C.d) (q := q) i j hij)
    rw [serreSum_eq_qSerre, map_qSerre, map_zero] at h
    exact h
  · exact liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i
  · exact liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i
  · exact liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i
  · refine (liftRootLattice_K _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [ofAdd_neg, map_inv, torusHom_single]
    rfl

/-- **Two presentations of one algebra.** Where no `q_i` equals its inverse, `UqAt` of the
matrix and symmetrizers of a Cartan datum is `Uq` at the root lattice: an isomorphism sends
`E_i`, `F_i` to themselves, `K_i` to `K (α_i)` and `K_i⁻¹` to `K (-α_i)`. -/
theorem exists_algEquiv_uqAt :
    ∃ e : UqAt C.cartan C.d q ≃ₐ[k] Uq k q (RootDatum.rootLattice C), ∀ i,
      e (UqAt.gen C.cartan C.d q (.E i)) = E k q _ i ∧
      e (UqAt.gen C.cartan C.d q (.F i)) = F k q _ i ∧
      e (UqAt.gen C.cartan C.d q (.K i)) = K k q _ (Finsupp.single i 1) ∧
      e (UqAt.gen C.cartan C.d q (.Kinv i)) = K k q _ (-Finsupp.single i 1) := by
  obtain ⟨f, hf⟩ := exists_algHom_of_uqAt C q hq
  obtain ⟨g, hg⟩ := exists_algHom_to_uqAt C q hq
  have h1 : f.comp g = AlgHom.id k (Uq k q (RootDatum.rootLattice C)) :=
    hom_ext_rootLattice (fun i => by simp [hg, hf]) (fun i => by simp [hg, hf])
      fun i => by simp [hg, hf]
  have h2 : g.comp f = AlgHom.id k (UqAt C.cartan C.d q) := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))
    show g (f (UqAt.gen C.cartan C.d q a)) = UqAt.gen C.cartan C.d q a
    cases a <;> simp [hf, hg]
  exact ⟨AlgEquiv.ofAlgHom f g h1 h2, hf⟩

end QuantumGroup.Uq
