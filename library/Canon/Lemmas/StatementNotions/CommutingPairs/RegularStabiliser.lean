/-
Elements of the Weyl group of a reductive group that fix a regular point of the torus.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.RootSystem.AffineWeylNormalForm
import Canon.Lemmas.RootSystem.RegularStabiliser
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The stabiliser of a regular point of the torus of a reductive group

In a reductive group that is not simply connected the stabiliser in the Weyl group of a regular
point of the torus need not be trivial. If `N` times every weight of the Cartan datum is the family
of values of the simple coroots on a weight of the group, each of its elements `w` satisfies
`w ^ N = 1` (`StatementNotions.CommutingPairs.pow_eq_one_of_regular`).

The values of the point on the root lattice extend to a point of the simply connected torus, and `w`
multiplies this point by a character that is trivial on the weights of the group, hence of order
dividing `N`.
-/

open QuantumGroup QuantumGroup.CartanDatum FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.CommutingPairs

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

omit [DecidableEq I] in
/-- The simple coroots on a combination of the simple roots. -/
theorem coroot_sum_smul_root (β : I → ℤ) (i : I) :
    G.coroot i (∑ j, β j • G.root j) = G.cartan.toWeight β i := by
  rw [map_sum, toWeight_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, G.coroot_root, smul_eq_mul]

omit [DecidableEq I] in
/-- The simple coroots on the image of a weight under a map that changes it by a combination of the
simple roots, which its values on the simple coroots determine. -/
theorem coroot_apply_eq {w : Λ → Λ} {v δ : (I → ℤ) → I → ℤ}
    (hv : ∀ μ, v μ = μ + G.cartan.toWeight (δ μ))
    (hw : ∀ x, w x = x + ∑ i, δ (fun j => G.coroot j x) i • G.root i) (x : Λ) :
    (fun j => G.coroot j (w x)) = v fun j => G.coroot j x := by
  rw [hv, hw]
  funext j
  rw [map_add, coroot_sum_smul_root, Pi.add_apply]

/-- An element of the Weyl group of a root datum changes a weight of the group by a combination of
the simple roots, and the same combination gives the action of an element of the Weyl group of the
Cartan datum on the values of the simple coroots. -/
theorem exists_weylGroup_forall_apply_eq {w : Λ ≃ₗ[ℤ] Λ}
    (hw : w ∈ Subgroup.closure (Set.range (rootDatum G).reflection)) :
    ∃ v ∈ G.cartan.weylGroup, ∃ δ : (I → ℤ) →+ (I → ℤ),
      (∀ μ, v μ = μ + G.cartan.toWeight (δ μ)) ∧
      ∀ x, w x = x + ∑ i, δ (fun j => G.coroot j x) i • G.root i := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨β, rfl⟩ := hw
    obtain ⟨v, hv, h⟩ := G.cartan.exists_mem_weylGroup_apply_eq_sub β.2
    refine ⟨v, hv, AddMonoidHom.mk' (fun μ => -(G.cartan.corootPairing β μ • (β : I → ℤ)))
      fun μ ν => ?_, fun μ => ?_, fun x => ?_⟩
    · rw [G.cartan.corootPairing_add_of_mem_roots β.2, add_smul, neg_add]
    · rw [h, AddMonoidHom.mk'_apply, toWeight_neg, toWeight_smul, sub_eq_add_neg]
    · rw [RootPairing.reflection_apply, sub_eq_add_neg]
      congr 1
      have h1 : (rootDatum G).coroot' β x = G.cartan.corootPairing β fun j => G.coroot j x := by
        rw [G.cartan.corootPairing_eq_sum_of_mem_roots β.2]
        change (∑ i, G.cartan.corootPairing β (Pi.single i 1) •
          (G.coroot i).toIntLinearMap : Module.Dual ℤ Λ) x = _
        rw [LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h1]
      change -(_ • ∑ i, (β : I → ℤ) i • G.root i) = _
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [AddMonoidHom.mk'_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_smul, mul_smul]
  | one => exact ⟨1, one_mem _, 0, fun μ => by simp [toWeight_zero], fun x => by simp⟩
  | mul w₁ w₂ _ _ h₁ h₂ =>
    obtain ⟨v₁, hv₁, δ₁, h₁, h₁'⟩ := h₁
    obtain ⟨v₂, hv₂, δ₂, h₂, h₂'⟩ := h₂
    refine ⟨v₁ * v₂, mul_mem hv₁ hv₂, δ₂ + δ₁.comp v₂.toAddEquiv.toAddMonoidHom, fun μ => ?_,
      fun x => ?_⟩
    · rw [LinearEquiv.mul_apply, h₁, AddMonoidHom.add_apply, toWeight_add, ← add_assoc, ← h₂]
      rfl
    · rw [LinearEquiv.mul_apply, h₁', coroot_apply_eq h₂ h₂', AddMonoidHom.add_apply]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← add_assoc, ← h₂']
      rfl
  | inv w _ h =>
    obtain ⟨v, hv, δ, h, h'⟩ := h
    refine ⟨v⁻¹, inv_mem hv, -δ.comp v⁻¹.toAddEquiv.toAddMonoidHom, fun μ => ?_, fun x => ?_⟩
    · obtain ⟨ν, rfl⟩ := v.surjective μ
      have h1 : v⁻¹ (v ν) = ν := v.symm_apply_apply ν
      change v⁻¹ (v ν) = v ν + G.cartan.toWeight (-δ (v⁻¹ (v ν)))
      rw [h1, toWeight_neg, h, add_neg_cancel_right]
    · obtain ⟨z, rfl⟩ := w.surjective x
      have h1 : v⁻¹ (v fun j => G.coroot j z) = fun j => G.coroot j z := v.symm_apply_apply _
      change w⁻¹ (w z) = w z + ∑ i, (-δ (v⁻¹ fun j => G.coroot j (w z))) i • G.root i
      rw [coroot_apply_eq h h', h1, show w⁻¹ (w z) = z from w.symm_apply_apply z]
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [h', add_neg_cancel_right]

/-- An element of the Weyl group that fixes a regular point of the torus has an order that divides
`N`. -/
theorem pow_eq_one_of_regular {N : ℕ} (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = N * μ i)
    {w : Λ ≃ₗ[ℤ] Λ} (hw : w ∈ Subgroup.closure (Set.range (rootDatum G).reflection))
    {y : Multiplicative Λ →* ℂˣ} (hy : ∀ x, y (.ofAdd (w x)) = y (.ofAdd x))
    (hreg : ∀ i, y (.ofAdd ((rootDatum G).root i)) ≠ 1) : w ^ N = 1 := by
  obtain ⟨v, hv, δ, hvδ, hwδ⟩ := exists_weylGroup_forall_apply_eq hw
  -- the values on the root lattice extend to a point of the simply connected torus
  let _ : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn z => by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have hc0 : c ≠ 0 := fun h => z.toMul.ne_zero (by rw [← hc, h, zero_pow hn])
    exact ⟨.ofMul (Units.mk0 c hc0), congrArg Additive.ofMul (Units.ext hc)⟩
  let _ : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let a : Λ →+ Additive ℂˣ := MonoidHom.toAdditiveRight y
  let r : (I → ℤ) →+ Λ := (Fintype.linearCombination ℤ G.root).toAddMonoidHom
  obtain ⟨e, he⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (AddMonoidHom.mk' G.cartan.toWeight G.cartan.toWeight_add)
    G.isFiniteType.toWeight_injective (a.comp r)
  have he : ∀ β, e (G.cartan.toWeight β) = a (r β) := fun β => DFunLike.congr_fun he β
  -- the character by which the element multiplies this point
  have hz : ∀ x, a (r (δ fun j => G.coroot j x)) = 0 := fun x => by
    have h : a (w x) = a x := congrArg Additive.ofMul (hy x)
    rwa [hwδ, map_add, add_eq_left] at h
  have hz' : ∀ μ, N • a (r (δ μ)) = 0 := fun μ => by
    obtain ⟨x, hx⟩ := hG μ
    rw [← hz x, ← map_nsmul, ← map_nsmul, ← map_nsmul]
    congr 3
    funext i
    rw [hx, Pi.smul_apply, nsmul_eq_mul]
  have hpow : ∀ (k : ℕ) μ, e ((v ^ k) μ) = e μ + k • a (r (δ μ)) := by
    intro k
    induction k with
    | zero => intro μ; simp
    | succ k ih =>
      intro μ
      have h : a (r (δ (G.cartan.toWeight (δ μ)))) = 0 := by
        rw [← hz (r (δ μ))]
        congr 3
        exact funext fun i => (coroot_sum_smul_root _ i).symm
      rw [pow_succ, LinearEquiv.mul_apply, ih, hvδ, map_add, he, map_add, map_add, map_add, h,
        add_zero, succ_nsmul', add_assoc]
  have hvN : v ^ N = 1 := by
    refine G.isFiniteType.eq_one_of_regular (pow_mem hv N)
      (y := AddMonoidHom.toMultiplicativeLeft e) (fun μ => congrArg Additive.toMul ?_)
      fun β hβ h => hreg ⟨β, hβ⟩ ?_
    · exact (hpow N μ).trans (by rw [hz', add_zero]; rfl)
    · exact congrArg Additive.toMul ((he β).symm.trans (congrArg Additive.ofMul h))
  have hwN : ∀ (k : ℕ) x, (fun j => G.coroot j ((w ^ k) x)) = (v ^ k) fun j => G.coroot j x := by
    intro k
    induction k with
    | zero => exact fun x => rfl
    | succ k ih =>
      intro x
      rw [pow_succ, LinearEquiv.mul_apply, ih, coroot_apply_eq hvδ hwδ, pow_succ,
        LinearEquiv.mul_apply]
  obtain ⟨-, -, δ', -, h⟩ := exists_weylGroup_forall_apply_eq (pow_mem hw N)
  refine LinearEquiv.ext fun x => ?_
  have h0 : δ' (fun j => G.coroot j x) = 0 := G.isFiniteType.toWeight_injective <| by
    have h1 := hwN N x
    rw [hvN, h] at h1
    rw [toWeight_zero]
    funext i
    have h2 := congrFun h1 i
    rw [map_add, coroot_sum_smul_root] at h2
    exact add_eq_left.1 h2
  rw [h, h0]
  simp

end StatementNotions.CommutingPairs
