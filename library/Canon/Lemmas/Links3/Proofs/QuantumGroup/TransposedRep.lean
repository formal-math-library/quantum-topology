import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.Contravariant
import Canon.Published3.QuantumGroup.TransposedRep

/-!
# The transposed representation of a quantum group

`Canon.QuantumGroup.transposedRep` transposes a representation after the antiautomorphism with
`E_i ↦ q_i⁻¹ F_i K_i`, `F_i ↦ q_i K_i⁻¹ E_i` and `K_γ ↦ K_γ`; the official notion uses the
antiautomorphism that exchanges `E_i` and `F_i` and fixes `K_γ`.  The two differ by the automorphism
`E_i ↦ q_i⁻¹ K_i E_i`, `F_i ↦ q_i F_i K_i⁻¹`, `K_γ ↦ K_γ` of the quantum group.  On a representation
by matrices that is the sum of its weight spaces, an invertible diagonal matrix intertwines them.

## Main definitions

* `official`: the official transposed representation, for the quantum group of the proofs.
* `twist`: the automorphism.

## Main results

* `transposedRep_eq`: the two transposed representations of any representation by matrices.
* `exists_diagonal_mul_transposedRep`: the diagonal matrix.
-/

noncomputable section

namespace Published3.Links.TransposedRep

open Finsupp (single)
open Function (LeftInverse)
open Matrix (diagonal)
open RootDatum (quantumGroupEquiv)
open scoped Matrix

variable {I : Type*} {D : Canon.CartanDatum I}

/-- The form on the root lattice is even. -/
theorem two_dvd_form (x : I →₀ ℤ) : 2 ∣ D.form x x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply]
    rw [D.form_comm y x]
    omega
  | single i m =>
    rw [D.form_single, D.dot_self]
    exact ⟨m * (m * D.d i), by ring⟩

/-- There is a function on the weights that grows along `α_i` by the pairing of `α_i` with the sum
of the weight and the Weyl vector. -/
theorem exists_potential (hD : D.IsFiniteType) : ∃ g : (I → ℤ) → ℤ, ∀ μ i,
    g (μ + D.weightLattice.root i) = g μ + D.d i * (μ i + 1) := by
  let R : AddSubgroup (I → ℤ) := D.weightLattice.rootHom.toAddMonoidHom.range
  let r : (I → ℤ) → I → ℤ := fun μ => (QuotientAddGroup.mk (s := R) μ).out
  have h0 (μ : I → ℤ) : ∃ β, D.weightLattice.rootHom β = μ - r μ :=
    (QuotientAddGroup.eq.1 (Quotient.out_eq (QuotientAddGroup.mk (s := R) μ))).imp
      fun β hβ => hβ.trans (neg_add_eq_sub _ _)
  choose β hβ using h0
  refine ⟨fun μ => D.form (β μ) (β μ) / 2 + D.weightPairing (r μ) (β μ), fun μ i => ?_⟩
  have hr : r (μ + D.weightLattice.root i) = r μ :=
    congrArg Quotient.out (QuotientAddGroup.eq.2 ⟨-single i 1, by simp⟩)
  have hb : β (μ + D.weightLattice.root i) = β μ + single i 1 := hD.rootHom_injective (by
    rw [hβ, hr, map_add, hβ, D.weightLattice.rootHom_single, one_smul]
    abel)
  have h1 : D.rootLattice.coroot i (β μ) = μ i - r μ i :=
    (D.weightLattice_rootHom_apply (β μ) i).symm.trans (congrFun (hβ μ) i)
  have h2 := two_dvd_form (D := D) (β μ)
  simp only [hb, hr, map_add, LinearMap.add_apply, D.form_comm (β μ) (single i 1),
    D.form_single_one_left, h1, D.weightPairing_single, D.rootLattice_coroot_single, D.a_self]
  grind

variable {K : Type*} [Field K] {q : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (π : Canon.QuantumGroup D.rootLattice q →ₐ[K] Matrix ι ι K)

/-- The official transposed representation, for the quantum group of the proofs. -/
def official : Canon.QuantumGroup D.rootLattice q →ₐ[K] Matrix ι ι K :=
  (QuantumGroup.transposedRep (π.comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom)).comp
    (quantumGroupEquiv D.rootLattice q).toAlgHom

/-- The official transposed representation at `E i`. -/
theorem official_E (i : I) :
    official π (Canon.QuantumGroup.E i) = (π (Canon.QuantumGroup.F i))ᵀ := by
  have h := (quantumGroupEquiv D.rootLattice q).symm_apply_apply (Canon.QuantumGroup.F i)
  simp_all [official, QuantumGroup.transposedRep, QuantumGroup.sigma, chevalleyInvolution,
    QuantumGroup.Uq.chevalley]

/-- The official transposed representation at `F i`. -/
theorem official_F (i : I) :
    official π (Canon.QuantumGroup.F i) = (π (Canon.QuantumGroup.E i))ᵀ := by
  have h := (quantumGroupEquiv D.rootLattice q).symm_apply_apply (Canon.QuantumGroup.E i)
  simp_all [official, QuantumGroup.transposedRep, QuantumGroup.sigma, chevalleyInvolution,
    QuantumGroup.Uq.chevalley]

/-- The official transposed representation at `K γ`. -/
theorem official_K (γ : I →₀ ℤ) :
    official π (Canon.QuantumGroup.K γ) = (π (Canon.QuantumGroup.K γ))ᵀ := by
  have h := (quantumGroupEquiv D.rootLattice q).symm_apply_apply (Canon.QuantumGroup.K γ)
  simp_all [official, QuantumGroup.transposedRep, QuantumGroup.sigma, chevalleyInvolution,
    QuantumGroup.Uq.chevalley]

/-! ### The automorphism between the two -/

section Twist

open Canon.QuantumGroup (E F flipHom revHom revMap contravariant_rel)

/-- The endomorphism `E_i ↦ q_i⁻¹ K_i E_i`, `F_i ↦ q_i F_i K_i⁻¹`, `K_γ ↦ K_γ`. -/
private def twistHom (D : Canon.CartanDatum I) (q : Kˣ) :
    Canon.QuantumGroup D.rootLattice q →ₐ[K] Canon.QuantumGroup D.rootLattice q :=
  (flipHom _ q).comp ((AlgEquiv.opOp K _).symm.toAlgHom.comp
    ((AlgHom.op (Canon.QuantumGroup.lift _ _ _ contravariant_rel)).comp (revHom _ q)))

private theorem twistHom_apply (x : Canon.QuantumGroup D.rootLattice q) : twistHom D q x =
    flipHom _ q (MulOpposite.unop (Canon.QuantumGroup.lift _ _ _ contravariant_rel
      (revMap _ q x))) := rfl

private theorem twistHom_E (i : I) : twistHom D q (E i) =
    (((q ^ D.d i)⁻¹ : Kˣ) : K) • (Canon.QuantumGroup.K (single i 1) * E i) := by
  rw [twistHom_apply, Canon.QuantumGroup.revMap_E, Canon.QuantumGroup.lift_E, MulOpposite.unop_op,
    map_smul, map_mul, Canon.QuantumGroup.flipHom_K, Canon.QuantumGroup.flipHom_F, neg_neg]
  rfl

private theorem twistHom_F (i : I) : twistHom D q (F i) =
    ((q ^ D.d i : Kˣ) : K) • (F i * Canon.QuantumGroup.K (-single i 1)) := by
  rw [twistHom_apply, Canon.QuantumGroup.revMap_F, Canon.QuantumGroup.lift_F, MulOpposite.unop_op,
    map_smul, map_mul, Canon.QuantumGroup.Ki_eq, Canon.QuantumGroup.flipHom_K,
    Canon.QuantumGroup.flipHom_E, Canon.QuantumGroup.K_neg_root_mul_F, D.a_self, smul_smul,
    ← Units.val_mul, zpow_two, inv_mul_cancel_left]
  rfl

private theorem twistHom_K (γ : I →₀ ℤ) :
    twistHom D q (Canon.QuantumGroup.K γ) = Canon.QuantumGroup.K γ := by
  rw [twistHom_apply, Canon.QuantumGroup.revMap_K, Canon.QuantumGroup.lift_K, MulOpposite.unop_op,
    Canon.QuantumGroup.flipHom_K, neg_neg]

private theorem twistHom_revMap (x : Canon.QuantumGroup D.rootLattice q) :
    twistHom D q (revMap _ q (twistHom D q (revMap _ q x))) = x := by
  induction (Canon.QuantumGroup.adjoin_generators (R := D.rootLattice) (q := q)).ge
    (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩
    · simp only [Canon.QuantumGroup.revMap_E, twistHom_E, map_smul, Canon.QuantumGroup.revMap_mul,
        Canon.QuantumGroup.revMap_K, map_mul, twistHom_K]
      rw [smul_mul_assoc, Canon.QuantumGroup.K_mul_E, smul_mul_assoc, mul_assoc,
        Canon.QuantumGroup.K_mul_K, add_neg_cancel, Canon.QuantumGroup.K_zero, mul_one, smul_smul,
        smul_smul, ← Units.val_mul, ← Units.val_mul, D.rootLattice_coroot_single, D.a_self]
      refine (congrArg (fun u : Kˣ => (u : K) • E i) (?_ : _ = (1 : Kˣ))).trans (by simp)
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
      exact (congrArg (q ^ ·) (by ring)).trans (zpow_zero q)
    · simp only [Canon.QuantumGroup.revMap_F, twistHom_F, map_smul, Canon.QuantumGroup.revMap_mul,
        Canon.QuantumGroup.revMap_K, map_mul, twistHom_K, neg_neg]
      rw [mul_smul_comm, ← mul_assoc, Canon.QuantumGroup.K_mul_F, smul_mul_assoc, mul_assoc,
        Canon.QuantumGroup.K_mul_K, add_neg_cancel, Canon.QuantumGroup.K_zero, mul_one, smul_smul,
        smul_smul, ← Units.val_mul, ← Units.val_mul, D.rootLattice_coroot_single, D.a_self]
      refine (congrArg (fun u : Kˣ => (u : K) • F i) (?_ : _ = (1 : Kˣ))).trans (by simp)
      rw [← zpow_natCast, ← zpow_add, ← zpow_add]
      exact (congrArg (q ^ ·) (by ring)).trans (zpow_zero q)
    · simp [twistHom_K]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => simp [ha, hb]
  | mul a b _ _ ha hb => simp [ha, hb]

/-- **The twist.**  The automorphism `E_i ↦ q_i⁻¹ K_i E_i`, `F_i ↦ q_i F_i K_i⁻¹`, `K_γ ↦ K_γ`. -/
def twist (D : Canon.CartanDatum I) (q : Kˣ) :
    Canon.QuantumGroup D.rootLattice q ≃ₐ[K] Canon.QuantumGroup D.rootLattice q :=
  AlgEquiv.ofBijective (twistHom D q) ⟨LeftInverse.injective
    (g := fun x => revMap _ q (twistHom D q (revMap _ q x))) fun x => by
      have h := congrArg (revMap D.rootLattice q) (twistHom_revMap (revMap _ q x))
      rwa [Canon.QuantumGroup.revMap_revMap] at h,
    fun x => ⟨_, twistHom_revMap x⟩⟩

/-- The twist at `E i`. -/
theorem twist_E (i : I) : twist D q (E i) =
    (((q ^ D.d i)⁻¹ : Kˣ) : K) • (Canon.QuantumGroup.K (single i 1) * E i) := twistHom_E i

/-- The twist at `F i`. -/
theorem twist_F (i : I) : twist D q (F i) =
    ((q ^ D.d i : Kˣ) : K) • (F i * Canon.QuantumGroup.K (-single i 1)) := twistHom_F i

/-- The twist fixes `K γ`. -/
theorem twist_K (γ : I →₀ ℤ) :
    twist D q (Canon.QuantumGroup.K γ) = Canon.QuantumGroup.K γ := twistHom_K γ

/-- **The transposed representation.**  For every representation by matrices and every parameter
the transposed representation of the proofs is the official one after the twist. -/
theorem transposedRep_eq :
    Canon.QuantumGroup.transposedRep π = (official π).comp (twist D q).toAlgHom := by
  refine Canon.QuantumGroup.algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_
  · refine Eq.trans ?_ (congrArg (official π) (twist_E i)).symm
    rw [Canon.QuantumGroup.transposedRep_E, map_smul, map_mul, official_K, official_E,
      Matrix.transpose_mul]
  · refine Eq.trans ?_ (congrArg (official π) (twist_F i)).symm
    rw [Canon.QuantumGroup.transposedRep_F, map_smul, map_mul, official_K, official_F,
      Matrix.transpose_mul]
  · refine Eq.trans ?_ (congrArg (official π) (twist_K γ)).symm
    rw [Canon.QuantumGroup.transposedRep_K, official_K]

end Twist

/-- The matrix of an element of weight `s α_i` shifts weights by `s α_i`. -/
theorem weight_eq_of_ne_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {wt : ι → I → ℤ}
    (hK : ∀ γ, π (Canon.QuantumGroup.K γ) =
      diagonal fun a => ((q ^ D.weightPairing (wt a) γ : Kˣ) : K)) {i : I} {s : ℤ}
    {x : Canon.QuantumGroup D.rootLattice q} (hx : ∀ γ, Canon.QuantumGroup.K γ * x =
      ((q ^ (s * (D.d i * D.rootLattice.coroot i γ)) : Kˣ) : K) • (x * Canon.QuantumGroup.K γ))
    {a b : ι} (h : π x a b ≠ 0) : wt a = wt b + s • D.weightLattice.root i := by
  funext j
  have e := congrFun (congrFun (congrArg π (hx (single j 1))) a) b
  rw [map_mul, map_smul, map_mul, hK, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, mul_comm (π x a b), ← mul_assoc, ← Units.val_mul, ← zpow_add] at e
  have h1 := injective_zpow_iff_not_isOfFinOrder.2 (fun hf => by
    obtain ⟨m, hm, em⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    exact hq m hm em) (Units.ext (mul_right_cancel₀ h e))
  rw [D.weightPairing_single, D.weightPairing_single, D.rootLattice_coroot_single, one_mul, one_mul,
    one_mul, D.symmetrizable] at h1
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (D.d_pos j).ne') (h1.trans ?_)
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ = (D.d j : ℤ) * (wt b j + s * D.a j i)
  ring

/-- **The transposed representation.**  For finite type and a parameter `q` that is no root of
unity, let the `K γ` act by the diagonal matrices of the weights of the basis vectors.  Then an
invertible diagonal matrix intertwines the official transposed representation with that of the
proofs. -/
theorem exists_diagonal_mul_transposedRep (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    {wt : ι → I → ℤ} (hK : ∀ γ, π (Canon.QuantumGroup.K γ) =
      diagonal fun a => ((q ^ D.weightPairing (wt a) γ : Kˣ) : K)) :
    ∃ c : ι → Kˣ, ∀ x, diagonal (fun a => (c a : K)) * QuantumGroup.transposedRep
        (π.comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom)
          (quantumGroupEquiv D.rootLattice q x) =
      Canon.QuantumGroup.transposedRep π x * diagonal (fun a => (c a : K)) := by
  obtain ⟨g, hg⟩ := exists_potential hD
  let u : (Matrix ι ι K)ˣ := Units.map (Matrix.diagonalRingHom ι K).toMonoidHom
    (MulEquiv.piUnits.symm fun a => q ^ g (wt a))
  have hu : (u : Matrix ι ι K) = diagonal fun a => ((q ^ g (wt a) : Kˣ) : K) := rfl
  let φ := (MulSemiringAction.toAlgHom K (Matrix ι ι K) (ConjAct.toConjAct u)).comp (official π)
  have hφ (x : Canon.QuantumGroup D.rootLattice q) :
      φ x = Canon.QuantumGroup.transposedRep π x ↔ u * official π x =
        Canon.QuantumGroup.transposedRep π x * u := Units.mul_inv_eq_iff_eq_mul (b := u)
  have h1 : φ = Canon.QuantumGroup.transposedRep π := by
    refine Canon.QuantumGroup.algHom_ext (fun i => (hφ _).2 ?_) (fun i => (hφ _).2 ?_)
      fun γ => (hφ _).2 ?_
    · rw [official_E, Canon.QuantumGroup.transposedRep_E, hu, hK]
      ext a b
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.transpose_apply, Matrix.mul_diagonal, smul_eq_mul]
      rcases eq_or_ne (π (Canon.QuantumGroup.F i) b a) 0 with h | h
      · rw [h, mul_zero, zero_mul, mul_zero, zero_mul]
      · have h2 := weight_eq_of_ne_zero π hq hK (s := -1) (i := i) (fun γ => by
          rw [Canon.QuantumGroup.K_mul_F, neg_one_mul]) h
        have h3 : wt b + D.weightLattice.root i = wt a := by
          rw [h2, neg_one_smul, neg_add_cancel_right]
        have h4 : g (wt a) =
            -(D.d i : ℤ) + D.weightPairing (wt a) (single i 1) + g (wt b) := by
          rw [D.weightPairing_single, ← h3, hg, Pi.add_apply]
          change _ = _ + 1 * (_ * (_ + D.a i i)) + _
          rw [D.a_self]
          ring
        rw [h4, zpow_add, zpow_add, zpow_neg, zpow_natCast, Units.val_mul, Units.val_mul]
        ring
    · rw [official_F, Canon.QuantumGroup.transposedRep_F, hu, hK]
      ext a b
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.transpose_apply, Matrix.diagonal_mul, smul_eq_mul]
      rcases eq_or_ne (π (Canon.QuantumGroup.E i) b a) 0 with h | h
      · rw [h, mul_zero, mul_zero, mul_zero, zero_mul]
      · have h2 := weight_eq_of_ne_zero π hq hK (s := 1) (i := i) (fun γ => by
          rw [Canon.QuantumGroup.K_mul_E, one_mul]) h
        have h3 : wt a + D.weightLattice.root i = wt b := by rw [h2, one_smul]
        have h4 : g (wt a) =
            (D.d i : ℤ) + D.weightPairing (wt b) (-single i 1) + g (wt b) := by
          rw [map_neg, D.weightPairing_single, ← h3, hg, Pi.add_apply]
          change _ = _ + -(1 * (_ * (_ + D.a i i))) + _
          rw [D.a_self]
          ring
        rw [h4, zpow_add, zpow_add, zpow_natCast, Units.val_mul, Units.val_mul]
        ring
    · rw [official_K, Canon.QuantumGroup.transposedRep_K, hu, hK]
      simp [mul_comm]
  exact ⟨fun a => q ^ g (wt a), fun x => (hφ x).1 (DFunLike.congr_fun h1 x)⟩

end Published3.Links.TransposedRep
