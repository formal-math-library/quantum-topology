import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.CanonicalSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Theta

/-!
# The quasi-R-matrix of a longest word inverts the pairing

Read in the first leg by the pairing with an element of degree `β`, reversed, the part of degree
`β` of the product of the q-exponentials along a word of the longest element gives back that
element times the scalar of the degree: both sides have the same commutators with every `E i`.

## Main results

* `Canon.QuantumGroup.quasiRPart_pairing`
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- A linear form on the first leg, as a map of the tensor square to the second. -/
def contractFirst (φ : Module.Dual k (QuantumGroup D.rootLattice q)) :
    QuantumGroup D.rootLattice q ⊗[k] QuantumGroup D.rootLattice q →ₗ[k]
      QuantumGroup D.rootLattice q :=
  (TensorProduct.lid k (QuantumGroup D.rootLattice q)).toLinearMap ∘ₗ
    TensorProduct.map φ LinearMap.id

/-- The contraction on a pure tensor. -/
lemma contractFirst_tmul (φ : Module.Dual k (QuantumGroup D.rootLattice q))
    (a b : QuantumGroup D.rootLattice q) : contractFirst φ (a ⊗ₜ b) = φ a • b := by
  simp [contractFirst]

/-- A pure factor on the right of a contraction. -/
lemma contractFirst_mul_tmul (φ : Module.Dual k (QuantumGroup D.rootLattice q))
    (z : QuantumGroup D.rootLattice q ⊗[k] QuantumGroup D.rootLattice q)
    (a b : QuantumGroup D.rootLattice q) :
    contractFirst φ (z * (a ⊗ₜ b)) = contractFirst (φ ∘ₗ LinearMap.mulRight k a) z * b := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [contractFirst_tmul]
  | add x y hx hy => simp [add_mul, hx, hy]

/-- A pure factor on the left of a contraction. -/
lemma contractFirst_tmul_mul (φ : Module.Dual k (QuantumGroup D.rootLattice q))
    (z : QuantumGroup D.rootLattice q ⊗[k] QuantumGroup D.rootLattice q)
    (a b : QuantumGroup D.rootLattice q) :
    contractFirst φ ((a ⊗ₜ b) * z) = b * contractFirst (φ ∘ₗ LinearMap.mulLeft k a) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [contractFirst_tmul]
  | add x y hx hy => simp [mul_add, hx, hy]

/-- Two elements of the half whose images in the `F`s carry `K i` and its inverse in a vanishing
difference vanish. -/
lemma eq_zero_of_K_mul_negHom_sub {i : I} {A B : Pos D q}
    (h : (K (single i 1) : QuantumGroup D.rootLattice q) * negHom D q A -
      negHom D q B * K (-single i 1) = 0) : A = 0 ∧ B = 0 := by
  have e := congrArg (flipHom D.rootLattice q) h
  have hflip : ∀ y : Pos D q, flipHom D.rootLattice q (negHom D q y) = posHom D q y := fun y => by
    rw [← flipHom_posHom, flipHom_flipHom]
  have hB : posHom D q B * (K (single i 1) : QuantumGroup D.rootLattice q) =
      K (single i 1) * posHom D q (Pos.twist D q (-single i 1) B) := by
    rw [K_mul_posHom, Pos.twist_twist, add_neg_cancel, Pos.twist_zero]
  rw [map_sub, map_mul, map_mul, map_zero, hflip, hflip, flipHom_K, flipHom_K, neg_neg, hB,
    sub_eq_add_neg, ← mul_neg, ← map_neg] at e
  have hne : -single i (1 : ℤ) ≠ single i 1 := fun h => by
    have := DFunLike.congr_fun h i
    simp at this
  obtain ⟨hA, hB'⟩ := eq_zero_of_K_mul_posHom_add hne e
  refine ⟨hA, ?_⟩
  have := congrArg (Pos.twist D q (single i 1)) hB'
  rwa [map_neg, Pos.twist_twist, add_neg_cancel, Pos.twist_zero, map_zero, neg_eq_zero] at this

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)

include hq hD

/-- The part of degree `β` of the quasi-R-matrix of a longest word gives back every element of
degree `β` under the pairing, times the scalar of the degree. -/
theorem quasiRPart_pairing {w : List I} (hw : D.IsLongestWord w) (β : I →₀ ℤ) {u : Pos D q}
    (hu : u ∈ Pos.degreePart D q β) (φ : Module.Dual k (QuantumGroup D.rootLattice q))
    (hφ : ∀ y, φ (posHom D q y) = Pos.pairing D q u (Pos.rev D q y)) :
    contractFirst φ (quasiRPart D q w β) = D.degreeScalar q β • negHom D q u := by
  classical
  induction hn : (β.sum fun _ n => n).toNat using Nat.strong_induction_on generalizing β u φ with
  | _ N ih =>
  by_cases hβ : 0 ≤ β
  swap
  · rw [Pos.degreePart_eq_bot hβ, Submodule.mem_bot] at hu
    obtain ⟨i, hi⟩ : ∃ i, β i < 0 := by
      by_contra! h
      exact hβ fun i => h i
    rw [quasiRPart_eq_zero hD hw.1 hi, hu]
    simp
  rcases eq_or_ne β 0 with rfl | h0
  · rw [quasiRPart_zero hD hw.1, CartanDatum.degreeScalar_zero, one_smul,
      Algebra.TensorProduct.one_def, contractFirst_tmul]
    have h1 := hφ 1
    rw [map_one, Pos.rev_one, Pos.pairing_one_right] at h1
    rw [Pos.degreePart_zero, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    simp [h1]
  -- the second leg is the image of an element of degree `β`
  obtain ⟨P, Q, hPQ⟩ := exists_halfRootVectors hq hD hw.1
  obtain ⟨Z, hZ, hZe⟩ : ∃ Z ∈ Pos.degreePart D q β,
      contractFirst φ (quasiRPart D q w β) = negHom D q Z := by
    refine ⟨∑ m ∈ (finite_setOf_sum_wordRoot hD hw.1 β).toFinset,
      ((∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (m r)) *
        φ (List.ofFn fun r => rootVectorE D.rootLattice q w r ^ m r).prod) •
          (List.ofFn fun r => Q r ^ m r).prod, sum_mem fun m hm => Submodule.smul_mem _ _
            ((Set.Finite.mem_toFinset _).1 hm ▸ prod_pow_mem_degreePart Q _
              (fun r => (hPQ r).2.1) m), ?_⟩
    rw [quasiRPart_eq_sum hD hw.1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [quasiRMonomial, map_smul, contractFirst_tmul, map_smul, smul_smul,
      map_list_prod (negHom D q), List.map_ofFn]
    simp [Function.comp_def, fun r => (hPQ r).2.2.2]
  rw [hZe, ← map_smul]
  refine congrArg _ (sub_eq_zero.1 (isNondegenerateAt hq β _
    (sub_mem hZ (Submodule.smul_mem _ _ hu)) fun y hy => ?_))
  -- every left derivation kills the difference
  have hder : ∀ i, Pos.leftDeriv D q i (Z - D.degreeScalar q β • u) = 0 := by
    intro i
    obtain ⟨η, rfl⟩ : ∃ η, β = η + single i 1 := ⟨β - single i 1, by simp⟩
    set ε := ((q ^ D.form (single i 1) η : kˣ) : k) with hε
    set t := (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ)) with ht
    have hLu := Pos.leftDeriv_mem hu i
    have hRu := Pos.rightDeriv_mem hu i
    rw [add_sub_cancel_right] at hLu hRu
    have hih : ∀ {v : Pos D q}, v ∈ Pos.degreePart D q η →
        ∀ ψ : Module.Dual k (QuantumGroup D.rootLattice q),
        (∀ y, ψ (posHom D q y) = Pos.pairing D q v (Pos.rev D q y)) →
        contractFirst ψ (quasiRPart D q w η) = D.degreeScalar q η • negHom D q v := by
      intro v hv ψ hψ
      by_cases hη : 0 ≤ η
      · refine ih _ ?_ η hv ψ hψ rfl
        rw [← hn, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
        have : 0 ≤ η.sum fun _ n => n := Finset.sum_nonneg fun j _ => hη j
        omega
      · rw [Pos.degreePart_eq_bot hη, Submodule.mem_bot] at hv
        obtain ⟨j, hj⟩ : ∃ j, η j < 0 := by
          by_contra! h
          exact hη fun j => h j
        rw [quasiRPart_eq_zero hD hw.1 hj, hv]
        simp
    have key := congrArg (contractFirst φ) (quasiRPart_intertwiner_E hq hD hw i (η + single i 1))
    simp only [add_sub_cancel_right, map_add, contractFirst_mul_tmul, contractFirst_tmul_mul,
      LinearMap.mulRight_one, LinearMap.mulLeft_one, LinearMap.comp_id] at key
    rw [hZe, hih hLu (φ ∘ₗ LinearMap.mulRight k (E i)) fun y => ?_,
      hih hRu (φ ∘ₗ LinearMap.mulLeft k (E i)) fun y => ?_] at key
    rotate_left
    · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← posHom_theta, ← map_mul, hφ,
        Pos.rev_mul, Pos.rev_theta, Pos.pairing_mul_theta_right]
    · rw [LinearMap.comp_apply, LinearMap.mulRight_apply, ← posHom_theta, ← map_mul, hφ,
        Pos.rev_mul, Pos.rev_theta, Pos.pairing_theta_mul_right]
    have hK₁ : negHom D q (Pos.leftDeriv D q i u) * Ki i =
        ε • ((K (single i 1) : QuantumGroup D.rootLattice q) *
          negHom D q (Pos.leftDeriv D q i u)) := by
      rw [Ki_eq, K_mul_negHom, Pos.twist_of_mem hLu, map_smul, smul_mul_assoc, smul_smul,
        show D.rootLattice.root i = single i 1 from rfl, map_neg, LinearMap.neg_apply, hε,
        ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    have hK₂ : (K (-single i 1) : QuantumGroup D.rootLattice q) *
        negHom D q (Pos.rightDeriv D q i u) =
        ε • (negHom D q (Pos.rightDeriv D q i u) * K (-single i 1)) := by
      rw [K_mul_negHom, Pos.twist_of_mem hRu, map_smul, smul_mul_assoc, neg_neg]
    rw [smul_mul_assoc, hK₁, mul_smul_comm, hK₂, E_mul_negHom, ← ht] at key
    have ht0 : t ≠ 0 := qi_sub_inv_ne_zero D hq i
    refine (eq_zero_of_K_mul_negHom_sub (i := i)
      (B := Pos.rightDeriv D q i (Z - D.degreeScalar q (η + single i 1) • u)) ?_).1
    rw [CartanDatum.degreeScalar_add_single hq, ← ht, ← hε, map_sub, map_sub, map_smul, map_smul,
      map_sub, map_sub, map_smul, map_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    have key' := congrArg (t • ·) key
    simp only [smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul] at key'
    linear_combination (norm := module) -key'
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    rcases x with _ | ⟨j, x⟩
    · exact absurd hx.symm h0
    · rw [List.map_cons, List.prod_cons, Pos.pairing_theta_mul, hder j, map_zero]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

end Canon.QuantumGroup

end
