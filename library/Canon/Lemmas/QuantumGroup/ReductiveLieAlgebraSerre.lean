/-
The Lie algebra of a simply connected root datum is Mathlib's Serre construction.
-/
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebra
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Mathlib.Algebra.Lie.SerreConstruction

/-!
# Comparison with the Serre construction of Mathlib

For the root datum of the simply connected group of a Cartan datum `C` of finite type, the Lie
algebra `QuantumGroup.ReductiveDatum.lieAlgebra` is isomorphic to the Lie algebra
`Matrix.ToLieAlgebra k C.cartan` that Mathlib attaches to the Cartan matrix by the Serre
construction: `lieAlgebra.serreEquiv`, which matches the Chevalley generators `e_i`, `f_i` and
sends the Cartan element of the simple coroot `α_i^∨` to the generator `H_i`.
-/

noncomputable section

namespace QuantumGroup

namespace ReductiveDatum

namespace lieAlgebra

open CartanMatrix

section Serre

variable (k : Type*) [Field k] {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)

/-- The quotient map from the free Lie algebra onto the Serre construction of Mathlib. -/
def serreMk : FreeLieAlgebra k (Generators I) →ₗ⁅k⁆ Matrix.ToLieAlgebra k A where
  toFun := LieSubmodule.Quotient.mk
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  map_lie' := fun {x y} => LieSubmodule.Quotient.mk_bracket (Relations.toIdeal k A) x y

/-- The generator `H_i` of the Serre construction. -/
def serreH (i : I) : Matrix.ToLieAlgebra k A :=
  serreMk k A (FreeLieAlgebra.of k (Generators.H i))

/-- The generator `E_i` of the Serre construction. -/
def serreE (i : I) : Matrix.ToLieAlgebra k A :=
  serreMk k A (FreeLieAlgebra.of k (Generators.E i))

/-- The generator `F_i` of the Serre construction. -/
def serreF (i : I) : Matrix.ToLieAlgebra k A :=
  serreMk k A (FreeLieAlgebra.of k (Generators.F i))

theorem serreMk_surjective : Function.Surjective (serreMk k A) :=
  Quot.mk_surjective

theorem serreMk_eq_zero {x : FreeLieAlgebra k (Generators I)} (hx : x ∈ Relations.toSet k A) :
    serreMk k A x = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero' (N := Relations.toIdeal k A)).2
    (LieSubmodule.subset_lieSpan hx)

theorem serre_lie_H_H (i j : I) : ⁅serreH k A i, serreH k A j⁆ = 0 := by
  have h := serreMk_eq_zero k A (x := Relations.HH k (i, j))
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩)))))
  exact ((serreMk k A).map_lie _ _).symm.trans h

theorem serre_lie_E_F_self (i : I) : ⁅serreE k A i, serreF k A i⁆ = serreH k A i := by
  have h := serreMk_eq_zero k A (x := Relations.EF k (i, i))
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, i), rfl⟩)))))
  have h' : Relations.EF k (i, i) = ⁅FreeLieAlgebra.of k (Generators.E i),
      FreeLieAlgebra.of k (Generators.F i)⁆ - FreeLieAlgebra.of k (Generators.H i) :=
    if_pos rfl
  rw [h', map_sub, LieHom.map_lie, sub_eq_zero] at h
  exact h

theorem serre_lie_E_F_of_ne {i j : I} (hij : i ≠ j) : ⁅serreE k A i, serreF k A j⁆ = 0 := by
  have h := serreMk_eq_zero k A (x := Relations.EF k (i, j))
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)))))
  have h' : Relations.EF k (i, j) = ⁅FreeLieAlgebra.of k (Generators.E i),
      FreeLieAlgebra.of k (Generators.F j)⁆ :=
    if_neg hij
  rw [h', LieHom.map_lie] at h
  exact h

theorem serre_lie_H_E (i j : I) : ⁅serreH k A i, serreE k A j⁆ = (A i j : k) • serreE k A j := by
  have h := serreMk_eq_zero k A (x := Relations.HE k A (i, j))
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩))))
  have h' : Relations.HE k A (i, j) = ⁅FreeLieAlgebra.of k (Generators.H i),
      FreeLieAlgebra.of k (Generators.E j)⁆ - A i j • FreeLieAlgebra.of k (Generators.E j) :=
    rfl
  rw [h', map_sub, LieHom.map_lie, map_zsmul, sub_eq_zero] at h
  rw [Int.cast_smul_eq_zsmul]
  exact h

theorem serre_lie_H_F (i j : I) :
    ⁅serreH k A i, serreF k A j⁆ = -((A i j : k) • serreF k A j) := by
  have h := serreMk_eq_zero k A (x := Relations.HF k A (i, j))
    (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)))
  have h' : Relations.HF k A (i, j) = ⁅FreeLieAlgebra.of k (Generators.H i),
      FreeLieAlgebra.of k (Generators.F j)⁆ + A i j • FreeLieAlgebra.of k (Generators.F j) :=
    rfl
  rw [h', map_add, LieHom.map_lie, map_zsmul] at h
  rw [Int.cast_smul_eq_zsmul]
  exact eq_neg_of_add_eq_zero_left h

theorem serre_ad_E (i j : I) :
    (LieAlgebra.ad k (Matrix.ToLieAlgebra k A) (serreE k A i) ^ ((-A i j).toNat + 1))
      (serreE k A j) = 0 := by
  have h := serreMk_eq_zero k A (x := Relations.adE k A (i, j)) (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have h' : Relations.adE k A (i, j) =
      (LieAlgebra.ad k (FreeLieAlgebra k (Generators I)) (FreeLieAlgebra.of k (Generators.E i)) ^
        (-A i j).toNat) ⁅FreeLieAlgebra.of k (Generators.E i),
          FreeLieAlgebra.of k (Generators.E j)⁆ :=
    rfl
  rw [h', map_ad_pow, LieHom.map_lie] at h
  rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply]
  exact h

theorem serre_ad_F (i j : I) :
    (LieAlgebra.ad k (Matrix.ToLieAlgebra k A) (serreF k A i) ^ ((-A i j).toNat + 1))
      (serreF k A j) = 0 := by
  have h := serreMk_eq_zero k A (x := Relations.adF k A (i, j)) (Or.inr ⟨(i, j), rfl⟩)
  have h' : Relations.adF k A (i, j) =
      (LieAlgebra.ad k (FreeLieAlgebra k (Generators I)) (FreeLieAlgebra.of k (Generators.F i)) ^
        (-A i j).toNat) ⁅FreeLieAlgebra.of k (Generators.F i),
          FreeLieAlgebra.of k (Generators.F j)⁆ :=
    rfl
  rw [h', map_ad_pow, LieHom.map_lie] at h
  rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply]
  exact h

/-- Two homomorphisms out of the Serre construction that agree on the generators are equal. -/
theorem serre_hom_ext {L : Type*} [LieRing L] [LieAlgebra k L]
    {φ ψ : Matrix.ToLieAlgebra k A →ₗ⁅k⁆ L} (hH : ∀ i, φ (serreH k A i) = ψ (serreH k A i))
    (hE : ∀ i, φ (serreE k A i) = ψ (serreE k A i))
    (hF : ∀ i, φ (serreF k A i) = ψ (serreF k A i)) : φ = ψ := by
  have hcomp : φ.comp (serreMk k A) = ψ.comp (serreMk k A) :=
    FreeLieAlgebra.hom_ext fun x => by
      rcases x with i | i | i
      · exact hH i
      · exact hE i
      · exact hF i
  ext x
  obtain ⟨x, rfl⟩ := serreMk_surjective k A x
  exact congrArg (fun g : FreeLieAlgebra k (Generators I) →ₗ⁅k⁆ L => g x) hcomp

end Serre

section Equiv

variable (k : Type*) [Field k] [CharZero k] {I : Type*} [Fintype I] [DecidableEq I]
  (C : CartanDatum I) (hC : C.IsFiniteType) (hN : C.IsNormalized)

/-- An additive map on `I → ℤ` is determined by its values on the coordinate vectors. -/
theorem apply_eq_sum_single (μ : (I → ℤ) →+ ℤ) (x : I → ℤ) :
    μ x = ∑ i, x i * μ (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : (Pi.single i (x i) : I → ℤ) = x i • (Pi.single i 1 : I → ℤ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hx, map_zsmul, smul_eq_mul]

/-- The images in the Lie algebra of the simply connected datum of the letters of the Serre
construction: `H_i ↦ h_(α_i^∨)`, `E_i ↦ e_i`, `F_i ↦ f_i`. -/
def serreGen (x : Generators I) : (simplyConnected C hC hN).lieAlgebra k :=
  Generators.casesOn x (fun i => h _ k ((simplyConnected C hC hN).coroot i)) (fun i => e _ k i)
    fun i => f _ k i

/-- The homomorphism from the free Lie algebra of the Serre construction to the Lie algebra of
the simply connected datum. -/
def serreFree : FreeLieAlgebra k (Generators I) →ₗ⁅k⁆ (simplyConnected C hC hN).lieAlgebra k :=
  FreeLieAlgebra.lift k (serreGen k C hC hN)

omit [DecidableEq I] in
theorem serreFree_H (i : I) :
    serreFree k C hC hN (FreeLieAlgebra.of k (Generators.H i)) =
      h _ k ((simplyConnected C hC hN).coroot i) :=
  FreeLieAlgebra.lift_of_apply _ _

omit [DecidableEq I] in
theorem serreFree_E (i : I) :
    serreFree k C hC hN (FreeLieAlgebra.of k (Generators.E i)) = e _ k i :=
  FreeLieAlgebra.lift_of_apply _ _

omit [DecidableEq I] in
theorem serreFree_F (i : I) :
    serreFree k C hC hN (FreeLieAlgebra.of k (Generators.F i)) = f _ k i :=
  FreeLieAlgebra.lift_of_apply _ _

omit [Fintype I] [DecidableEq I] in
/-- The Serre exponent `1 - a_ij` is `-a_ij + 1` for `i ≠ j`. -/
theorem serreExp_eq {i j : I} (hij : i ≠ j) :
    C.serreExp i j = (-C.cartan i j).toNat + 1 := by
  have h := C.cartan_nonpos i j hij
  rw [CartanDatum.serreExp]
  omega

/-- The homomorphism from the Serre construction of Mathlib to the Lie algebra of the simply
connected datum: `H_i ↦ h_(α_i^∨)`, `E_i ↦ e_i`, `F_i ↦ f_i`. -/
def ofSerre : Matrix.ToLieAlgebra k C.cartan →ₗ⁅k⁆ (simplyConnected C hC hN).lieAlgebra k :=
  lieQuotLift (serreFree k C hC hN) (Relations.toIdeal k C.cartan)
    (LieSubmodule.lieSpan_le.2 (by
      rintro x (((((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
        ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
      · change serreFree k C hC hN ⁅FreeLieAlgebra.of k (Generators.H i),
          FreeLieAlgebra.of k (Generators.H j)⁆ = 0
        rw [LieHom.map_lie, serreFree_H, serreFree_H, lie_h_h]
      · by_cases hij : i = j
        · subst hij
          change serreFree k C hC hN (Relations.EF k (i, i)) = 0
          have h' : Relations.EF k (i, i) = ⁅FreeLieAlgebra.of k (Generators.E i),
              FreeLieAlgebra.of k (Generators.F i)⁆ - FreeLieAlgebra.of k (Generators.H i) :=
            if_pos rfl
          rw [h', map_sub, LieHom.map_lie, serreFree_E, serreFree_F, serreFree_H, lie_e_f,
            sub_self]
        · change serreFree k C hC hN (Relations.EF k (i, j)) = 0
          have h' : Relations.EF k (i, j) = ⁅FreeLieAlgebra.of k (Generators.E i),
              FreeLieAlgebra.of k (Generators.F j)⁆ :=
            if_neg hij
          rw [h', LieHom.map_lie, serreFree_E, serreFree_F, lie_e_f_of_ne _ _ hij]
      · change serreFree k C hC hN (⁅FreeLieAlgebra.of k (Generators.H i),
          FreeLieAlgebra.of k (Generators.E j)⁆ -
            C.cartan i j • FreeLieAlgebra.of k (Generators.E j)) = 0
        rw [map_sub, LieHom.map_lie, map_zsmul, serreFree_H, serreFree_E, lie_h_e,
          (simplyConnected C hC hN).coroot_root, Int.cast_smul_eq_zsmul]
        exact sub_self _
      · change serreFree k C hC hN (⁅FreeLieAlgebra.of k (Generators.H i),
          FreeLieAlgebra.of k (Generators.F j)⁆ +
            C.cartan i j • FreeLieAlgebra.of k (Generators.F j)) = 0
        rw [map_add, LieHom.map_lie, map_zsmul, serreFree_H, serreFree_F, lie_h_f,
          (simplyConnected C hC hN).coroot_root, Int.cast_smul_eq_zsmul]
        exact neg_add_cancel _
      · change serreFree k C hC hN ((LieAlgebra.ad k (FreeLieAlgebra k (Generators I))
          (FreeLieAlgebra.of k (Generators.E i)) ^ (-C.cartan i j).toNat)
            ⁅FreeLieAlgebra.of k (Generators.E i), FreeLieAlgebra.of k (Generators.E j)⁆) = 0
        by_cases hij : i = j
        · rw [hij, lie_self, map_zero, map_zero]
        · rw [map_ad_pow, LieHom.map_lie, serreFree_E, serreFree_E]
          have hs := serre_e (simplyConnected C hC hN) k hij
          change (LieAlgebra.ad k _ _ ^ C.serreExp i j) _ = 0 at hs
          rw [serreExp_eq C hij, pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply] at hs
          exact hs
      · change serreFree k C hC hN ((LieAlgebra.ad k (FreeLieAlgebra k (Generators I))
          (FreeLieAlgebra.of k (Generators.F i)) ^ (-C.cartan i j).toNat)
            ⁅FreeLieAlgebra.of k (Generators.F i), FreeLieAlgebra.of k (Generators.F j)⁆) = 0
        by_cases hij : i = j
        · rw [hij, lie_self, map_zero, map_zero]
        · rw [map_ad_pow, LieHom.map_lie, serreFree_F, serreFree_F]
          have hs := serre_f (simplyConnected C hC hN) k hij
          change (LieAlgebra.ad k _ _ ^ C.serreExp i j) _ = 0 at hs
          rw [serreExp_eq C hij, pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply] at hs
          exact hs))

theorem ofSerre_serreH (i : I) :
    ofSerre k C hC hN (serreH k C.cartan i) = h _ k ((simplyConnected C hC hN).coroot i) :=
  serreFree_H k C hC hN i

theorem ofSerre_serreE (i : I) : ofSerre k C hC hN (serreE k C.cartan i) = e _ k i :=
  serreFree_E k C hC hN i

theorem ofSerre_serreF (i : I) : ofSerre k C hC hN (serreF k C.cartan i) = f _ k i :=
  serreFree_F k C hC hN i

/-- The Cartan elements `∑ i, μ(ε_i) H_i` of the Serre construction, additive in the
coweight `μ` of the simply connected datum. -/
def serreCartan : ((I → ℤ) →+ ℤ) →+ Matrix.ToLieAlgebra k C.cartan :=
  AddMonoidHom.mk' (fun μ => ∑ i, (μ (Pi.single i 1) : k) • serreH k C.cartan i) fun μ ν => by
    simp only [AddMonoidHom.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

omit [CharZero k] in
theorem serreCartan_apply (μ : (I → ℤ) →+ ℤ) :
    serreCartan k C μ = ∑ i, (μ (Pi.single i 1) : k) • serreH k C.cartan i :=
  rfl

omit [CharZero k] in
theorem serreCartan_coroot (i : I) :
    serreCartan k C ((simplyConnected C hC hN).coroot i) = serreH k C.cartan i := by
  rw [serreCartan_apply, Finset.sum_eq_single i]
  · change ((Pi.single i (1 : ℤ) : I → ℤ) i : k) • _ = _
    rw [Pi.single_eq_same, Int.cast_one, one_smul]
  · intro j _ hji
    change ((Pi.single j (1 : ℤ) : I → ℤ) i : k) • _ = _
    rw [Pi.single_eq_of_ne (Ne.symm hji), Int.cast_zero, zero_smul]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- The homomorphism from the Lie algebra of the simply connected datum to the Serre
construction of Mathlib: `h_μ ↦ ∑ i, μ(ε_i) H_i`, `e_i ↦ E_i`, `f_i ↦ F_i`. -/
def toSerre : (simplyConnected C hC hN).lieAlgebra k →ₗ⁅k⁆ Matrix.ToLieAlgebra k C.cartan :=
  lift (simplyConnected C hC hN) (serreCartan k C) (serreE k C.cartan) (serreF k C.cartan)
    (fun μ ν => by
      simp only [serreCartan_apply, sum_lie, lie_sum, smul_lie, lie_smul, serre_lie_H_H,
        smul_zero, Finset.sum_const_zero])
    (fun μ j => by
      rw [apply_eq_sum_single μ ((simplyConnected C hC hN).root j), serreCartan_apply]
      simp only [sum_lie, smul_lie, serre_lie_H_E, smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      push_cast
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
    (fun μ j => by
      rw [apply_eq_sum_single μ ((simplyConnected C hC hN).root j), serreCartan_apply]
      simp only [sum_lie, smul_lie, serre_lie_H_F, smul_neg, smul_smul, Finset.sum_neg_distrib]
      rw [← Finset.sum_smul]
      congr 2
      push_cast
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
    (fun i => by rw [serre_lie_E_F_self, serreCartan_coroot])
    (fun i j hij => serre_lie_E_F_of_ne k C.cartan hij)
    (fun i j hij => by
      change (LieAlgebra.ad k _ _ ^ C.serreExp i j) _ = 0
      rw [serreExp_eq C hij]
      exact serre_ad_E k C.cartan i j)
    (fun i j hij => by
      change (LieAlgebra.ad k _ _ ^ C.serreExp i j) _ = 0
      rw [serreExp_eq C hij]
      exact serre_ad_F k C.cartan i j)

theorem toSerre_h (μ : (I → ℤ) →+ ℤ) :
    toSerre k C hC hN (h _ k μ) = ∑ i, (μ (Pi.single i 1) : k) • serreH k C.cartan i :=
  lift_h _ _ _ _ _ _ _ _ _ _ μ

theorem toSerre_e (i : I) : toSerre k C hC hN (e _ k i) = serreE k C.cartan i :=
  lift_e _ _ _ _ _ _ _ _ _ _ i

theorem toSerre_f (i : I) : toSerre k C hC hN (f _ k i) = serreF k C.cartan i :=
  lift_f _ _ _ _ _ _ _ _ _ _ i

theorem toSerre_comp_ofSerre :
    (toSerre k C hC hN).comp (ofSerre k C hC hN) = LieHom.id :=
  serre_hom_ext k C.cartan
    (fun i => by
      rw [LieHom.comp_apply, ofSerre_serreH]
      exact (lift_h _ _ _ _ _ _ _ _ _ _ _).trans (serreCartan_coroot k C hC hN i))
    (fun i => by
      rw [LieHom.comp_apply, ofSerre_serreE, toSerre_e]
      rfl)
    (fun i => by
      rw [LieHom.comp_apply, ofSerre_serreF, toSerre_f]
      rfl)

theorem ofSerre_comp_toSerre :
    (ofSerre k C hC hN).comp (toSerre k C hC hN) = LieHom.id :=
  hom_ext (simplyConnected C hC hN) k
    (fun μ => by
      rw [LieHom.comp_apply, toSerre_h, map_sum]
      simp only [map_smul, ofSerre_serreH, ← h_zsmul]
      change ∑ i, hHom (simplyConnected C hC hN) k _ = h _ k μ
      rw [← map_sum]
      change h _ k _ = h _ k μ
      congr 1
      refine AddMonoidHom.ext fun x => ?_
      rw [apply_eq_sum_single μ x, AddMonoidHom.finsetSum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
    (fun i => by
      rw [LieHom.comp_apply, toSerre_e, ofSerre_serreE]
      rfl)
    (fun i => by
      rw [LieHom.comp_apply, toSerre_f, ofSerre_serreF]
      rfl)

/-- For the simply connected datum of a Cartan datum of finite type, the Lie algebra of the
datum is the Lie algebra that Mathlib attaches to the Cartan matrix by the Serre construction:
the isomorphism sends `e_i`, `f_i` to the generators `E_i`, `F_i`, and the Cartan element of
the simple coroot `α_i^∨` to the generator `H_i`. -/
def serreEquiv :
    (simplyConnected C hC hN).lieAlgebra k ≃ₗ⁅k⁆ Matrix.ToLieAlgebra k C.cartan :=
  { toSerre k C hC hN with
    invFun := ofSerre k C hC hN
    left_inv := fun x =>
      congrArg (fun g : (simplyConnected C hC hN).lieAlgebra k →ₗ⁅k⁆ _ => g x)
        (ofSerre_comp_toSerre k C hC hN)
    right_inv := fun x =>
      congrArg (fun g : Matrix.ToLieAlgebra k C.cartan →ₗ⁅k⁆ _ => g x)
        (toSerre_comp_ofSerre k C hC hN) }

theorem serreEquiv_apply (x : (simplyConnected C hC hN).lieAlgebra k) :
    serreEquiv k C hC hN x = toSerre k C hC hN x :=
  rfl

end Equiv

end lieAlgebra

end ReductiveDatum

end QuantumGroup

end
