/-
Lusztig's operators on integrable modules and his automorphisms of the quantum group.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRep.FinitelyGenerated
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule
import Canon.Published3.QuantumGroup.BraidAutomorphism

/-!
# Lusztig's operators and automorphisms

Let `M` be an integrable module over the quantum group of a Cartan datum of finite type, at a
parameter that is not a root of unity.  Conjugation by the operator `T_i` of `M` is the automorphism
`T_i` of the quantum group.

## Main results

* `QuantumGroup.Uq.lusztigT_smul`: `T_i (u x) = T_i(u) T_i x`.
* `QuantumGroup.Uq.lusztigTInv_braidAut_smul`: `T_i⁻¹ (T_i(u) x) = u T_i⁻¹ x`.
-/

open Published3.QuantumGroup

namespace QuantumGroup.Uq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M]

/-- A submodule of a module that is the sum of its weight spaces is such a module. -/
private theorem iSup_weightSpace_coe (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤)
    (N : Submodule (Uq k q (RootDatum.rootLattice C)) M) :
    ⨆ wt, weightSpace q (RootDatum.rootLattice C) N wt = ⊤ := by
  simpa using iSup_weightSpace_submodule (S := Set.univ) hq (by simpa using hM) N

/-- On a submodule the operator `T_i` of an integrable module is that of the submodule. -/
theorem coe_lusztigT_apply (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ n : ℕ, E k q (RootDatum.rootLattice C) i ^ n • x = 0)
    (hF : ∀ x : M, ∃ n : ℕ, F k q (RootDatum.rootLattice C) i ^ n • x = 0)
    (N : Submodule (Uq k q (RootDatum.rootLattice C)) M) (x : N) :
    (lusztigT q (RootDatum.rootLattice C) N i x : M) =
      lusztigT q (RootDatum.rootLattice C) M i x := by
  have hN := iSup_weightSpace_coe hq hM N
  have hE' (x : N) : ∃ n : ℕ, E k q (RootDatum.rootLattice C) i ^ n • x = 0 :=
    (hE x).imp fun _ h => Subtype.ext h
  have hF' (x : N) : ∃ n : ℕ, F k q (RootDatum.rootLattice C) i ^ n • x = 0 :=
    (hF x).imp fun _ h => Subtype.ext h
  refine string_induction_of_iSup_weightSpace hq hN i hE' hF'
    (P := fun x => (lusztigT q _ N i x : M) = lusztigT q _ M i x) (by simp)
    (fun x y hx hy => by simp [hx, hy]) (fun m j η hj hEη hKη => ?_) x
  rw [lusztigT_dividedPower_smul hq hN i hE' hF' hj hEη hKη]
  exact (lusztigT_dividedPower_smul hq hM i hE hF hj (congrArg Subtype.val hEη)
    (congrArg Subtype.val hKη)).symm

variable [Fintype I]

/-- On a finite-dimensional module conjugation by the operator `T_i` is the automorphism `T_i`. -/
private theorem lusztigT_smul_of_finiteDimensional [FiniteDimensional k M] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I)
    (u : Uq k q (RootDatum.rootLattice C)) (x : M) :
    lusztigT q (RootDatum.rootLattice C) M i (u • x) =
      braidAut k q hC hq i u • lusztigT q (RootDatum.rootLattice C) M i x := by
  classical
  have hT := existsUnique_isBraidAut (k := k) hC hq i
  have h : braidAut k q hC hq i = braid k q hC hq i := hT.unique hT.choose_spec.1
    ⟨braid_K hC hq i, (braid_E hC hq i i).trans (if_pos rfl),
      (braid_F hC hq i i).trans (if_pos rfl),
      fun j hj => (braid_E hC hq i j).trans (braidE_eq_sum hq hj),
      fun j hj => (braid_F hC hq i j).trans (braidF_eq_sum hq hj)⟩
  obtain ⟨P, hP⟩ := exists_isSl2WeightModule hq hM i
  have key := braidElt_mul_map_eq_map_braid (ρ := Algebra.lsmul k k M) (P := fun _ => P) hC hq i
    hP u
  rw [← lusztigT_eq_braidElt hq hM i hP, ← h] at key
  exact LinearMap.congr_fun key x

/-- **Conjugation by Lusztig's operator `T_i`** of an integrable module is his automorphism
`T_i`. -/
theorem lusztigT_smul (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤)
    (hE : ∀ i (x : M), ∃ n : ℕ, E k q (RootDatum.rootLattice C) i ^ n • x = 0)
    (hF : ∀ i (x : M), ∃ n : ℕ, F k q (RootDatum.rootLattice C) i ^ n • x = 0) (i : I)
    (u : Uq k q (RootDatum.rootLattice C)) (x : M) :
    lusztigT q (RootDatum.rootLattice C) M i (u • x) =
      braidAut k q hC hq i u • lusztigT q (RootDatum.rootLattice C) M i x := by
  classical
  refine Submodule.iSup_induction _ (motive := fun x => lusztigT q _ M i (u • x) =
    braidAut k q hC hq i u • lusztigT q _ M i x) (hM ▸ Submodule.mem_top : x ∈ _)
    (fun wt x hx => ?_) (by simp) fun x y hx hy => by simp [hx, hy]
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  choose z hz using fun j => dvd_weight_root (zpow_ne_one_of_pow_ne_one hq) j (hE j) (hF j) hx hx0
  have hwt : wt = C.weight z := Finsupp.addHom_ext' fun j => AddMonoidHom.ext_int
    ((hz j).trans (LatticeDatum.weight_rootLattice_root ..).symm)
  obtain ⟨W, hW, hxW⟩ := exists_finiteDimensional_forall_smul_mem hC hq (hwt ▸ hx)
    (fun i => hE i x) hF
  let N := Submodule.span (Uq k q (RootDatum.rootLattice C)) {x}
  have hN : FiniteDimensional k N := Submodule.finiteDimensional_of_le
    (S₁ := N.restrictScalars k) (S₂ := W) fun y hy => by
      obtain ⟨v, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact hxW v
  have h := lusztigT_smul_of_finiteDimensional (M := N) hC hq (iSup_weightSpace_coe hq hM N) i u
    ⟨x, Submodule.mem_span_singleton_self x⟩
  have h' := congrArg Subtype.val h
  rw [coe_lusztigT_apply hq hM i (hE i) (hF i)] at h'
  refine h'.trans ?_
  rw [Submodule.coe_smul, coe_lusztigT_apply hq hM i (hE i) (hF i)]

/-- **Lusztig's operator `T_i⁻¹`** of an integrable module takes `T_i(u) x` to `u T_i⁻¹ x`. -/
theorem lusztigTInv_braidAut_smul (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤)
    (hE : ∀ i (x : M), ∃ n : ℕ, E k q (RootDatum.rootLattice C) i ^ n • x = 0)
    (hF : ∀ i (x : M), ∃ n : ℕ, F k q (RootDatum.rootLattice C) i ^ n • x = 0) (i : I)
    (u : Uq k q (RootDatum.rootLattice C)) (x : M) :
    lusztigTInv q (RootDatum.rootLattice C) M i (braidAut k q hC hq i u • x) =
      u • lusztigTInv q (RootDatum.rootLattice C) M i x := by
  have h1 := lusztigT_mul_lusztigTInv hq hM i (hE i) (hF i)
  have h2 := lusztigTInv_mul_lusztigT hq hM i (hE i) (hF i)
  have h3 := lusztigT_smul hC hq hM hE hF i u (lusztigTInv q (RootDatum.rootLattice C) M i x)
  rw [← Module.End.mul_apply (lusztigT ..), h1, Module.End.one_apply] at h3
  rw [← h3, ← Module.End.mul_apply, h2, Module.End.one_apply]

end QuantumGroup.Uq
