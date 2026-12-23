/-
The module of the quantum group over a field that a module of the h-adic quantum group gives.
-/
import Canon.Lemmas.QuantumGroup.QuantumWeyl.SemisimpleDescent
import Canon.Lemmas.QuantumGroup.RMatrix.Transfer
import Canon.Lemmas.QuantumGroup.UhKEigenvector
import Canon.Lemmas.QuantumInvariant.WeightModuleSemisimple

/-!
# The generic fibre of a finite free module of `U_h(𝔤)`

Let `U_h(𝔤)` act on a module `V` that is free of finite rank over `k⟦X⟧`, where `k` is a field of
characteristic zero, and let `L` be the field of fractions of `k⟦X⟧`.  On `V` over `L` the
generators satisfy the relations of the quantum group over `L` at the parameter `q = e^{t h}`.  The
module of this quantum group that results is the sum of its weight spaces.

## Main definitions

* `QuantumGroup.UhB.IsGenericFibre Φ ρ`: the module `ρ` is the generic fibre of `Φ`.

## Main results

* `QuantumGroup.UhB.existsUnique_isGenericFibre`: every finite free module has one generic fibre.
* `QuantumGroup.UhB.IsGenericFibre.iSup_weightVectors`: it is the sum of its weight spaces.
-/

open PowerSeries

open scoped Matrix

namespace QuantumGroup

section Lift

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {L : Type*} [Field L] [Algebra k⟦X⟧ L] [FaithfulSMul k⟦X⟧ L] {B : Type*} [Ring B] [Algebra L B]
  [Algebra k⟦X⟧ B] [IsScalarTower k⟦X⟧ L B]

/-- A representation of `U_h(𝔤)` in an algebra over a field `L` containing `k⟦X⟧` gives a
representation of the quantum group over `L` at the parameter `q = e^{t h}`, with the same
images of the generators. -/
theorem UhB.exists_algHom_uq (ht : constantCoeff t ≠ 0) {q : Lˣ}
    (hq : q = Units.map (algebraMap k⟦X⟧ L : k⟦X⟧ →* L) (UhB.q k t))
    (τ : UhB k C t →ₐ[k⟦X⟧] B) :
    ∃ ρ : Uq L q (RootDatum.rootLattice C) →ₐ[L] B,
      (∀ i, ρ (Uq.E L q (RootDatum.rootLattice C) i) = τ (UhB.E k C t i)) ∧
      (∀ i, ρ (Uq.F L q (RootDatum.rootLattice C) i) = τ (UhB.F k C t i)) ∧
      ∀ i, ρ (Uq.K L q (RootDatum.rootLattice C) (Finsupp.single i 1)) =
        τ (UhB.K k C t i : UhB k C t) := by
  have hu : ∀ (i : I) (n : ℤ), (((q ^ C.d i) ^ n : Lˣ) : L) =
      algebraMap k⟦X⟧ L (((UhB.q k t ^ C.d i) ^ n : k⟦X⟧ˣ) : k⟦X⟧) := fun i n => by
    rw [hq, ← map_pow, ← map_zpow]
    rfl
  refine ⟨Uq.liftRootLattice (fun i => τ (UhB.E k C t i)) (fun i => τ (UhB.F k C t i))
    (fun i => Units.map (τ : UhB k C t →* B) (UhB.K k C t i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [← map_mul, ← map_mul]
    congr 1
    exact Units.ext (UhB.K_commute_K k C t i j)
  · intro i j
    change τ (UhB.K k C t i : UhB k C t) * τ (UhB.E k C t j) *
      τ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = _
    rw [← map_mul, ← map_mul, UhB.K_mul_E, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one, hu,
      algebraMap_smul, map_smul]
  · intro i j
    change τ (UhB.K k C t i : UhB k C t) * τ (UhB.F k C t j) *
      τ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = _
    rw [← map_mul, ← map_mul, UhB.K_mul_F, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one, hu,
      algebraMap_smul, map_smul]
  · intro i
    change _ = _ • (τ (UhB.K k C t i : UhB k C t) -
      τ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
    have h1 := hu i 1
    have h2 := hu i (-1)
    rw [zpow_one, zpow_one] at h1
    rw [zpow_neg_one, zpow_neg_one] at h2
    have h3 := congrArg τ (UhB.smul_E_mul_F_sub k C t i)
    rw [map_smul, map_sub, map_sub, map_mul, map_mul, ← algebraMap_smul L] at h3
    rw [← h3, h1, h2, ← map_sub, inv_smul_smul₀]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k⟦X⟧ L)).2
      (UhB.q_pow_sub_inv_ne_zero k C t ht i)
  · intro i j hij
    rw [← map_mul, ← map_mul, UhB.E_mul_F_of_ne k C t hij]
  · intro i j hij
    rw [hq, ← map_pow]
    exact (qSerre_units_map (K := L) _ _ _ _).trans
      (by rw [← map_qSerre, UhB.qSerre_E k C t hij, map_zero])
  · intro i j hij
    rw [hq, ← map_pow]
    exact (qSerre_units_map (K := L) _ _ _ _).trans
      (by rw [← map_qSerre, UhB.qSerre_F k C t hij, map_zero])
  · intro i
    exact Uq.liftRootLattice_E ..
  · intro i
    exact Uq.liftRootLattice_F ..
  · intro i
    exact Uq.liftRootLattice_K_single ..

end Lift

section Fibre

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {L : Type*} [Field L] [Algebra k⟦X⟧ L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The module `ρ` of the quantum group over a field `L` that contains `k⟦X⟧` is the generic fibre
of the finite free module `Φ` of `U_h(𝔤)`: the generators act by the same matrices. -/
structure UhB.IsGenericFibre (Φ : UhB k C t →ₐ[k⟦X⟧] Matrix ι ι k⟦X⟧) {q : Lˣ}
    (ρ : Uq L q (RootDatum.rootLattice C) →ₐ[L] Matrix ι ι L) : Prop where
  E (i : I) : ρ (Uq.E L q (RootDatum.rootLattice C) i) =
    (Φ (UhB.E k C t i)).map (algebraMap k⟦X⟧ L)
  F (i : I) : ρ (Uq.F L q (RootDatum.rootLattice C) i) =
    (Φ (UhB.F k C t i)).map (algebraMap k⟦X⟧ L)
  K (i : I) : ρ (Uq.K L q (RootDatum.rootLattice C) (Finsupp.single i 1)) =
    (Φ (UhB.K k C t i : UhB k C t)).map (algebraMap k⟦X⟧ L)

/-- **The generic fibre.**  A finite free module of `U_h(𝔤)` has exactly one generic fibre at the
parameter `q = e^{t h}`. -/
theorem UhB.existsUnique_isGenericFibre [FaithfulSMul k⟦X⟧ L] (ht : constantCoeff t ≠ 0) {q : Lˣ}
    (hq : q = Units.map (algebraMap k⟦X⟧ L : k⟦X⟧ →* L) (UhB.q k t))
    (Φ : UhB k C t →ₐ[k⟦X⟧] Matrix ι ι k⟦X⟧) :
    ∃! ρ : Uq L q (RootDatum.rootLattice C) →ₐ[L] Matrix ι ι L, UhB.IsGenericFibre Φ ρ := by
  obtain ⟨ρ, hE, hF, hK⟩ := UhB.exists_algHom_uq (L := L) ht hq
    ((Algebra.ofId k⟦X⟧ L).mapMatrix.comp Φ)
  exact ⟨ρ, ⟨hE, hF, hK⟩, fun ρ' h => Uq.hom_ext_rootLattice (fun i => (h.E i).trans (hE i).symm)
    (fun i => (h.F i).trans (hF i).symm) fun i => (h.K i).trans (hK i).symm⟩

/-- The inverse of `K_i` acts by the same matrix as well. -/
theorem UhB.IsGenericFibre.K_neg {Φ : UhB k C t →ₐ[k⟦X⟧] Matrix ι ι k⟦X⟧} {q : Lˣ}
    {ρ : Uq L q (RootDatum.rootLattice C) →ₐ[L] Matrix ι ι L} (h : UhB.IsGenericFibre Φ ρ) (i : I) :
    ρ (Uq.K L q (RootDatum.rootLattice C) (-Finsupp.single i 1)) =
      (Φ ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)).map (algebraMap k⟦X⟧ L) := by
  refine left_inv_eq_right_inv
    (a := ρ (Uq.K L q (RootDatum.rootLattice C) (Finsupp.single i 1))) ?_ ?_
  · rw [← map_mul, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, map_one]
  · rw [h.K, ← Matrix.map_mul, ← map_mul, Units.mul_inv, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]

end Fibre

section Weights

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} {L : Type*} [Field L] [Algebra k⟦X⟧ L] [IsFractionRing k⟦X⟧ L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : UhB k C t →ₐ[k⟦X⟧] Matrix ι ι k⟦X⟧} {s : Lˣ}
  {ρ : Uq L (s ^ C.index) (RootDatum.rootLattice C) →ₐ[L] Matrix ι ι L}

variable (k) in
omit [Algebra ℚ k] in
/-- A vector over the field of fractions of `k⟦X⟧` has a nonzero multiple over `k⟦X⟧`. -/
theorem exists_smul_eq_algebraMap_comp {ι : Type*} [Finite ι] (z : ι → L) :
    ∃ (c : k⟦X⟧) (m : ι → k⟦X⟧), c ≠ 0 ∧ algebraMap k⟦X⟧ L ∘ m = algebraMap k⟦X⟧ L c • z := by
  obtain ⟨⟨c, hc⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors k⟦X⟧) z
  choose m hm using h
  refine ⟨c, m, nonZeroDivisors.ne_zero hc, funext fun a => ?_⟩
  rw [Function.comp_apply, hm a, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]

omit [Algebra ℚ k] [DecidableEq ι] in
/-- An eigenvector equation over the field of fractions is one for a multiple over `k⟦X⟧`. -/
theorem mulVec_eq_smul_iff_map {M : Matrix ι ι k⟦X⟧} {a c : k⟦X⟧} {m : ι → k⟦X⟧} {z : ι → L}
    (hc : c ≠ 0) (hm : algebraMap k⟦X⟧ L ∘ m = algebraMap k⟦X⟧ L c • z) :
    M *ᵥ m = a • m ↔ M.map (algebraMap k⟦X⟧ L) *ᵥ z = algebraMap k⟦X⟧ L a • z := by
  have hinj := IsFractionRing.injective k⟦X⟧ L
  have h1 : algebraMap k⟦X⟧ L ∘ (M *ᵥ m) =
      algebraMap k⟦X⟧ L c • M.map (algebraMap k⟦X⟧ L) *ᵥ z :=
    funext fun b => by rw [Function.comp_apply, RingHom.map_mulVec, hm, Matrix.mulVec_smul]
  have h2 : algebraMap k⟦X⟧ L ∘ (a • m) = algebraMap k⟦X⟧ L c • algebraMap k⟦X⟧ L a • z := by
    rw [smul_comm, ← hm]
    exact funext fun b => map_mul _ _ _
  rw [← (smul_right_injective (ι → L) ((map_ne_zero_iff _ hinj).2 hc)).eq_iff]
  exact hinj.comp_left.eq_iff.symm.trans (by rw [h1, h2])

omit [Fintype I] [DecidableEq I] in
/-- The parameter `e^{t h}` is not a root of unity in a field that contains `k⟦X⟧`. -/
theorem UhB.pow_ne_one_of_eq_map_q (ht : constantCoeff t ≠ 0) {q : Lˣ}
    (hq : q = Units.map (algebraMap k⟦X⟧ L : k⟦X⟧ →* L) (UhB.q k t)) (n : ℕ) (hn : n ≠ 0) :
    q ^ n ≠ 1 := fun h => by
  rw [hq, ← map_pow, ← map_one (Units.map (algebraMap k⟦X⟧ L : k⟦X⟧ →* L))] at h
  refine UhB.qFrac_pow_ne_one k t ht n hn ?_
  rw [UhB.qFrac, ← map_pow, Units.map_injective (IsFractionRing.injective k⟦X⟧ L) h, map_one]

/-- **The generic fibre is the sum of its weight spaces.** -/
theorem UhB.IsGenericFibre.iSup_weightVectors (hρ : UhB.IsGenericFibre Φ ρ) (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0)
    (hs : s ^ C.index = Units.map (algebraMap k⟦X⟧ L : k⟦X⟧ →* L) (UhB.q k t)) :
    ⨆ μ, weightVectors C s ρ μ = ⊤ := by
  have hq := UhB.pow_ne_one_of_eq_map_q ht hs
  have := algebraRat.charZero k
  have hL : CharZero L :=
    charZero_of_injective_ringHom ((algebraMap k⟦X⟧ L).comp PowerSeries.C).injective
  have hfd : FiniteDimensional L (RepModule (columnRep ρ)) :=
    inferInstanceAs (FiniteDimensional L (ι → L))
  have hss : IsSemisimpleModule (Uq L (s ^ C.index) (RootDatum.rootLattice C))
      (RepModule (columnRep ρ)) :=
    Uq.isSemisimpleModule_of_two_ne_zero two_ne_zero hC hq (addSubgroup_closure_range_single_one I)
  let W : Submodule L (ι → L) := ⨆ μ, weightVectors C s ρ μ
  have hstable : ∀ (u : Uq L (s ^ C.index) (RootDatum.rootLattice C)) (σ : (I → ℤ) → I → ℤ),
      (∀ μ, ∀ x ∈ weightVectors C s ρ μ, ρ u *ᵥ x ∈ weightVectors C s ρ (σ μ)) →
        ∀ x ∈ W, ρ u *ᵥ x ∈ W := fun u σ h => by
    have h1 : W ≤ W.comap (ρ u).mulVecLin := iSup_le fun μ x hx =>
      Submodule.mem_iSup_of_mem (σ μ) (h μ x hx)
    exact h1
  let N : Submodule (Uq L (s ^ C.index) (RootDatum.rootLattice C)) (RepModule (columnRep ρ)) :=
    { toAddSubmonoid := W.toAddSubmonoid
      smul_mem' := Uq.smul_mem_of_generators
        (W := W.comap (RepModule.of (columnRep ρ)).symm.toLinearMap)
        (fun i => hstable _ _ fun μ x hx => E_mulVec_mem_weightVectors hx i)
        (fun i => hstable _ _ fun μ x hx => F_mulVec_mem_weightVectors hx i)
        fun γ => hstable _ id fun μ x hx => by
          rw [K_mulVec_of_mem_weightVectors hx γ]
          exact Submodule.smul_mem _ _ hx }
  obtain ⟨N', hN⟩ := exists_isCompl N
  by_contra hW
  have hN' : (N'.restrictScalars L).comap (RepModule.of (columnRep ρ)).toLinearMap ≠ ⊥ := fun h =>
    hW (eq_top_iff.2 fun x _ => by
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1
        (hN.sup_eq_top ▸ Submodule.mem_top : RepModule.of (columnRep ρ) x ∈ N ⊔ N')
      have hz0 : (RepModule.of (columnRep ρ)).symm z ∈
        (N'.restrictScalars L).comap (RepModule.of (columnRep ρ)).toLinearMap := hz
      rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hz0
      rw [hz0, add_zero] at hyz
      have hyW : (RepModule.of (columnRep ρ)).symm y ∈ W := hy
      rwa [hyz, LinearEquiv.symm_apply_apply] at hyW)
  obtain ⟨v, hv, hv0, -, c, m, hc, hc2⟩ := Words.exists_primitive hC hq
    (Words.isPreRep_map (columnRep ρ) Uq.isPreRep_generators) hN'
    (fun i x hx => N'.smul_mem (Uq.E _ _ _ i) hx)
    (fun i x hx => N'.smul_mem (Uq.K _ _ _ ((RootDatum.rootLattice C).root i)) hx)
  obtain ⟨a, z, ha, hz⟩ := exists_smul_eq_algebraMap_comp k v
  have hqi : ∀ i, (((s ^ C.index) ^ ((C.d i : ℤ) * (m i : ℤ)) : Lˣ) : L) =
      algebraMap k⟦X⟧ L (((UhB.q k t ^ C.d i) ^ (m i : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) := fun i => by
    rw [hs, zpow_mul, zpow_natCast _ (C.d i), ← map_pow, ← map_zpow]
    rfl
  have hvW : v ∈ W := by
    refine Submodule.mem_iSup_of_mem (fun i => (m i : ℤ)) fun i => ?_
    have hci := hc i
    rw [columnRep_apply, LatticeDatum.rootLattice_root] at hci
    refine hci.trans (congrArg (· • v) ?_)
    have h2 := hc2 i
    rw [mul_comm, zpow_mul, zpow_ofNat, Units.val_pow_eq_pow_val, sq_eq_sq_iff_eq_or_eq_neg] at h2
    refine h2.resolve_right fun h => hv0 ?_
    rw [hρ.K, h, hqi, ← map_neg] at hci
    have hz0 := UhB.eq_zero_of_map_K_mulVec_eq_neg Φ ((mulVec_eq_smul_iff_map ha hz).2 hci)
    have hz1 : algebraMap k⟦X⟧ L a • v = 0 := by
      rw [← hz, hz0]
      exact funext fun _ => map_zero _
    exact (smul_eq_zero_iff_right
      ((map_ne_zero_iff _ (IsFractionRing.injective k⟦X⟧ L)).2 ha)).1 hz1
  exact hv0 (Submodule.disjoint_def.1 hN.disjoint (RepModule.of (columnRep ρ) v) hvW hv)

end Weights

end QuantumGroup
