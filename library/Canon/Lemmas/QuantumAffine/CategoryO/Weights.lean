import Canon.Lemmas.QuantumAffine.CategoryO.BorelModes

/-!
# Weights of modules over the Borel algebra

An element of the Borel algebra of weight `μ` under conjugation by the `k_i` shifts the weights of
a module by `q^μ`.  Weight spaces are independent, and a submodule contains the components of its
vectors.

## Main definitions

* `QuantumGroup.QuantumAffine.CategoryO.rootShift`, `lowerWeight`.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.smul_mem_weightSpace`, `iSupIndep_weightSpace`,
  `mem_of_sum_mem`.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- The character `q^μ` of an element of the root lattice. -/
noncomputable def rootShift (μ : I → ℤ) : I → ℂˣ :=
  fun i => qPow C q i ^ C.toWeight μ i

variable (C q) in
/-- The weight `ω q^{-β}`. -/
noncomputable def lowerWeight (ω : I → ℂˣ) (β : I → ℕ) : I → ℂˣ :=
  ω * rootShift C q (-fun i => (β i : ℤ))

omit [DecidableEq I] in
/-- The characters multiply. -/
theorem rootShift_add (μ ν : I → ℤ) :
    rootShift C q (μ + ν) = rootShift C q μ * rootShift C q ν := by
  funext i
  simp [rootShift, C.toWeight_add, zpow_add]

omit [DecidableEq I] in
/-- Lowering by nothing. -/
@[simp]
theorem lowerWeight_zero (ω : I → ℂˣ) : lowerWeight C q ω 0 = ω := by
  funext i
  simp [lowerWeight, rootShift, C.toWeight_zero, show (fun _ : I => (0 : ℤ)) = 0 from rfl]

omit [DecidableEq I] in
/-- Lowering twice. -/
theorem lowerWeight_add (ω : I → ℂˣ) (β γ : I → ℕ) :
    lowerWeight C q ω (β + γ) =
      lowerWeight C q ω β * rootShift C q (-fun i => (γ i : ℤ)) := by
  rw [lowerWeight, lowerWeight, mul_assoc, ← rootShift_add]
  congr 2
  funext i
  simp
  ring

omit [DecidableEq I] in
/-- The weights below `ω` as products of inverse simple roots. -/
theorem lowerWeight_eq_prod (ω : I → ℂˣ) (β : I → ℕ) :
    lowerWeight C q ω β =
      ω * ∏ i, (Borel.weightCharacter C q (fun j => C.cartan j i) ^ β i)⁻¹ := by
  funext j
  simp only [lowerWeight, rootShift, Pi.mul_apply, Finset.prod_apply, Pi.inv_apply, Pi.pow_apply,
    Borel.weightCharacter]
  congr 1
  rw [C.toWeight_apply]
  simp only [Pi.neg_apply, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
  have hsum : ∀ (u : ℂˣ) (f : I → ℤ) (S : Finset I), u ^ (∑ i ∈ S, f i) = ∏ i ∈ S, u ^ f i := by
    classical
    intro u f S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
  rw [hsum]
  exact Finset.prod_congr rfl fun i _ => by rw [neg_mul, mul_comm]

omit [DecidableEq I] in
/-- The weights below `ω` are distinct. -/
theorem lowerWeight_injective (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (ω : I → ℂˣ) : Function.Injective (lowerWeight C q ω) := by
  intro β γ h
  have h1 : rootShift C q (-fun i => (β i : ℤ)) = rootShift C q (-fun i => (γ i : ℤ)) :=
    mul_left_cancel h
  have h2 := hC.toWeight_injective (funext fun i =>
    injective_zpow_iff_not_isOfFinOrder.2 (hq i) (congrFun h1 i))
  funext i
  simpa using congrFun h2 i

/-- Membership in a weight space of a module over the Borel algebra. -/
theorem mem_weightSpace {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] {ω : I → ℂˣ} {v : V} :
    v ∈ Borel.weightSpace C q V ω ↔ ∀ i, Borel.k C q 1 i • v = (ω i : ℂ) • v := by
  simp [Borel.weightSpace, Submodule.mem_iInf]

/-- An element of weight `μ` shifts the weights by `q^μ`. -/
theorem smul_mem_weightSpace {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] {b : borel C q} {μ : I → ℤ}
    (hb : (b : QuantumLoop C q) ∈ adWeight C (qPow C q) (kImage (toLoop C q)) μ) {ω : I → ℂˣ}
    {v : V} (hv : v ∈ Borel.weightSpace C q V ω) :
    b • v ∈ Borel.weightSpace C q V (ω * rootShift C q μ) := by
  rw [mem_weightSpace] at hv ⊢
  intro i
  have h : Borel.k C q 1 i * b = ((qPow C q i ^ C.toWeight μ i : ℂˣ) : ℂ) • (b * Borel.k C q 1 i) :=
    Subtype.ext (mem_adWeight.1 hb i)
  rw [← mul_smul, h, smul_assoc, mul_smul, hv i, smul_comm b, smul_smul, Pi.mul_apply,
    Units.val_mul, rootShift, mul_comm]

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- The weight spaces are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (Borel.weightSpace C q V) := by
  have hcomm : ∀ i j, Commute (Algebra.lsmul ℂ ℂ V (Borel.k C q 1 i))
      (Algebra.lsmul ℂ ℂ V (Borel.k C q 1 j)) := fun i j =>
    (show Commute (Borel.k C q 1 i) (Borel.k C q 1 j) from Subtype.ext <| by
      show toLoop C q (k C q 1 i) * toLoop C q (k C q 1 j) = _
      rw [← map_mul, k_mul_k_comm, map_mul]
      rfl).map _
  have hind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i => Algebra.lsmul ℂ ℂ V (Borel.k C q 1 i))
    fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ
  refine (hind.comp (f := fun ω : I → ℂˣ => fun i => (ω i : ℂ)) ?_).mono fun ω => ?_
  · exact fun ω ω' h => funext fun i => Units.ext (congrFun h i)
  · exact iInf_mono fun i => End.eigenspace_le_maxGenEigenspace

/-- A submodule contains the weight components of its vectors. -/
theorem mem_of_sum_mem {W : Submodule (borel C q) V} {S : Finset (I → ℂˣ)} {w : (I → ℂˣ) → V}
    (hw : ∀ ω ∈ S, w ω ∈ Borel.weightSpace C q V ω) (hsum : ∑ ω ∈ S, w ω ∈ W)
    {ω : I → ℂˣ} (hω : ω ∈ S) : w ω ∈ W := by
  induction S using Finset.strongInduction generalizing w ω with
  | _ S ih =>
  by_cases hS : ∀ χ ∈ S, χ = ω
  · rwa [Finset.eq_singleton_iff_unique_mem.2 ⟨hω, hS⟩, Finset.sum_singleton] at hsum
  push Not at hS
  obtain ⟨χ, hχ, hne⟩ := hS
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hc : (ω i : ℂ) - (χ i : ℂ) ≠ 0 := sub_ne_zero.2 fun h => hi (Units.ext h).symm
  have h1 : ∑ η ∈ S, ((η i : ℂ) - (χ i : ℂ)) • w η ∈ W := by
    have h := W.sub_mem (W.smul_mem (Borel.k C q 1 i) hsum)
      (W.smul_of_tower_mem (χ i : ℂ) hsum)
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h
    convert h using 1
    refine Finset.sum_congr rfl fun η hη => ?_
    rw [(mem_weightSpace.1 (hw η hη)) i, sub_smul]
  rw [← Finset.add_sum_erase S _ hχ, sub_self, zero_smul, zero_add] at h1
  have h2 := ih (S.erase χ) (Finset.erase_ssubset hχ)
    (fun η hη => Submodule.smul_mem _ _ (hw η (Finset.mem_of_mem_erase hη))) h1
    (Finset.mem_erase.2 ⟨fun h => hne h.symm, hω⟩)
  rw [← inv_smul_smul₀ hc (w ω)]
  exact W.smul_of_tower_mem _ h2

end

end QuantumGroup.QuantumAffine.CategoryO
