/-
Lemmas on weight representations of the h-adic quantum group: weight spaces, the operators `K`,
and the relations satisfied by the operators on a tensor product.
-/
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.TensorProduct.Maps
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.QuantumGroup.HadicWeightRep

/-!
# Lemmas on weight representations of the h-adic quantum group

* `QuantumGroup.hadicPow_add`, `hadicPow_zero`, `hadicPow_neg`: the series `q ^ c`.
* `QuantumGroup.HadicWeightRep.iSupIndep_weightSpace`: weight spaces are independent.
* `QuantumGroup.HadicWeightRep.K_mul_E`, `K_mul_F`: the operators `K μ` commute with `E i` and
  `F i` up to powers of `q`.
* `QuantumGroup.HadicWeightRep.weightSpace_tensorH`: the weight spaces of a tensor product.
* the relations of the quantum group for the operators `tensorH`, `tensorE`, `tensorF`, `tensorK`
  on a tensor product.
-/

open PowerSeries TensorProduct

noncomputable section

namespace QuantumGroup

theorem hadicPow_add (a b : ℂ) : hadicPow (a + b) = hadicPow a * hadicPow b :=
  Units.ext (exp_mul_exp_eq_exp_add a b).symm

theorem hadicPow_zero : hadicPow 0 = 1 :=
  Units.ext (by
    change rescale 0 (exp ℂ) = 1
    rw [rescale_zero_apply, constantCoeff_exp, map_one])

theorem hadicPow_neg (a : ℂ) : hadicPow (-a) = (hadicPow a)⁻¹ :=
  Units.ext rfl

theorem hadicPow_nat_mul (n : ℕ) (a : ℂ) : hadicPow (n * a) = hadicPow a ^ n := by
  induction n with
  | zero => simp [hadicPow_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadicPow_add, ih, pow_succ]

theorem hadicPow_int_mul (n : ℤ) (a : ℂ) : hadicPow (n * a) = hadicPow a ^ n := by
  cases n with
  | ofNat n => simpa using hadicPow_nat_mul n a
  | negSucc n =>
    rw [zpow_negSucc, ← hadicPow_nat_mul, ← hadicPow_neg]
    congr 1
    push_cast
    ring

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]

section Pairing

variable (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (l m n : Module.Dual ℂ 𝔥)

theorem pairing_comm : pairing B l m = pairing B m l := by
  simp [pairing, add_comm]

theorem pairing_self : pairing B l l = B l l := by
  simp [pairing]

theorem pairing_add_left : pairing B (l + m) n = pairing B l n + pairing B m n := by
  simp [pairing]; ring

theorem pairing_add_right : pairing B l (m + n) = pairing B l m + pairing B l n := by
  simp [pairing]; ring

theorem pairing_neg_left : pairing B (-l) m = -pairing B l m := by
  simp [pairing]; ring

theorem pairing_neg_right : pairing B l (-m) = -pairing B l m := by
  simp [pairing]; ring

theorem pairing_zero_left : pairing B 0 m = 0 := by
  simp [pairing]

theorem pairing_zero_right : pairing B l 0 = 0 := by
  simp [pairing]

end Pairing

section WeightSpace

variable {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]

theorem mem_weightSpace {H : 𝔥 → Module.End ℂ⟦X⟧ M} {l : Module.Dual ℂ 𝔥} {v : M} :
    v ∈ weightSpace H l ↔ ∀ x, H x v = C (l x) • v := by
  simp [weightSpace, Submodule.mem_iInf, sub_eq_zero]

/-- Weight spaces for different weights are independent. -/
theorem iSupIndep_weightSpace (H : 𝔥 → Module.End ℂ⟦X⟧ M) : iSupIndep (weightSpace H) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert l₀ s hl₀ ih =>
    intro v hv hsum
    have hs : ∀ l ∈ s, v l = 0 := by
      intro l hl
      have hne : l ≠ l₀ := fun h => hl₀ (h ▸ hl)
      obtain ⟨x, hx⟩ : ∃ x, l x ≠ l₀ x := by
        by_contra hcon
        push Not at hcon
        exact hne (LinearMap.ext hcon)
      have h2 : ∀ m ∈ insert l₀ s,
          (H x - C (l₀ x) • (1 : Module.End ℂ⟦X⟧ M)) (v m) = C (m x - l₀ x) • v m := by
        intro m hm
        have := mem_weightSpace.mp (hv m hm) x
        simp [this, sub_smul]
      have h1 : (H x - C (l₀ x) • (1 : Module.End ℂ⟦X⟧ M)) (∑ m ∈ insert l₀ s, v m) = 0 := by
        rw [hsum, map_zero]
      rw [map_sum, Finset.sum_insert hl₀, h2 l₀ (Finset.mem_insert_self _ _), sub_self, map_zero,
        zero_smul, zero_add] at h1
      have key := ih (fun m => C (m x - l₀ x) • v m)
        (fun m hm => Submodule.smul_mem _ _ (hv m (Finset.mem_insert_of_mem hm)))
        (by
          rw [← h1]
          exact Finset.sum_congr rfl fun m hm => (h2 m (Finset.mem_insert_of_mem hm)).symm) l hl
      have hunit : IsUnit (C (l x - l₀ x) : ℂ⟦X⟧) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx)).map C
      exact (hunit.smul_eq_zero).mp key
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · rw [Finset.sum_insert hl₀, Finset.sum_eq_zero hs, add_zero] at hsum
      exact hsum
    · exact hs l hl

/-- Two linear maps that agree on all weight vectors are equal, when the weight spaces span. -/
theorem ext_of_iSup_weightSpace {N : Type*} [AddCommGroup N] [Module ℂ⟦X⟧ N]
    {H : 𝔥 → Module.End ℂ⟦X⟧ M} (hH : ⨆ l, weightSpace H l = ⊤) {f g : M →ₗ[ℂ⟦X⟧] N}
    (h : ∀ l, ∀ v ∈ weightSpace H l, f v = g v) : f = g := by
  have hle : (⨆ l, weightSpace H l) ≤ LinearMap.eqLocus f g := iSup_le fun l v hv => h l v hv
  rw [hH] at hle
  exact LinearMap.ext fun v => hle (Submodule.mem_top (x := v))

end WeightSpace

variable {ι : Type*} [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section Object

variable (M : HadicWeightRep Λ B α)

theorem E_mem_weightSpace (i : ι) {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    M.E i v ∈ weightSpace M.H (l + α i) := by
  rw [mem_weightSpace] at hv ⊢
  intro x
  have h := congrArg (fun f => f v) (M.lie_H_E x i)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [hv x, map_smul, sub_eq_iff_eq_add] at h
  rw [h, LinearMap.add_apply, map_add, add_smul, add_comm]

theorem F_mem_weightSpace (i : ι) {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    M.F i v ∈ weightSpace M.H (l - α i) := by
  rw [mem_weightSpace] at hv ⊢
  intro x
  have h := congrArg (fun f => f v) (M.lie_H_F x i)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.neg_apply] at h
  rw [hv x, map_smul, sub_eq_iff_eq_add] at h
  rw [h, LinearMap.sub_apply, map_sub, sub_smul]
  abel

theorem K_mul_E (μ : Module.Dual ℂ 𝔥) (i : ι) :
    M.K μ * M.E i = (hadicPow (pairing B (α i) μ) : ℂ⟦X⟧) • (M.E i * M.K μ) := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply]
  rw [M.K_apply μ _ _ (E_mem_weightSpace M i hv), M.K_apply μ l v hv, map_smul, smul_smul,
    pairing_add_left, hadicPow_add, Units.val_mul, mul_comm]

theorem K_mul_F (μ : Module.Dual ℂ 𝔥) (i : ι) :
    M.K μ * M.F i = (hadicPow (-pairing B (α i) μ) : ℂ⟦X⟧) • (M.F i * M.K μ) := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply]
  rw [M.K_apply μ _ _ (F_mem_weightSpace M i hv), M.K_apply μ l v hv, map_smul, smul_smul,
    sub_eq_add_neg, pairing_add_left, pairing_neg_left, hadicPow_add, Units.val_mul, mul_comm]

theorem K_mul_K (μ ν : Module.Dual ℂ 𝔥) : M.K μ * M.K ν = M.K ν * M.K μ := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  simp only [Module.End.mul_apply]
  rw [M.K_apply ν l v hv, M.K_apply μ l v hv, map_smul, map_smul, M.K_apply ν l v hv,
    M.K_apply μ l v hv, smul_comm]

theorem K_mul_H (μ : Module.Dual ℂ 𝔥) (x : 𝔥) : M.K μ * M.H x = M.H x * M.K μ := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  simp only [Module.End.mul_apply]
  rw [M.K_apply μ l v hv, mem_weightSpace.mp hv x, map_smul, map_smul, M.K_apply μ l v hv,
    mem_weightSpace.mp hv x, smul_comm]

theorem K_zero : M.K 0 = 1 := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  rw [M.K_apply 0 l v hv, pairing_zero_right, hadicPow_zero, Units.val_one, one_smul,
    Module.End.one_apply]

theorem K_add (μ ν : Module.Dual ℂ 𝔥) : M.K (μ + ν) = M.K μ * M.K ν := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  simp only [Module.End.mul_apply]
  rw [M.K_apply (μ + ν) l v hv, M.K_apply ν l v hv, map_smul, M.K_apply μ l v hv, smul_smul,
    pairing_add_right, hadicPow_add, Units.val_mul, mul_comm]

end Object

section Transport

variable (M : HadicWeightRep Λ B α) {V : Type} [AddCommGroup V] [Module ℂ⟦X⟧ V]
  (e : M.M ≃ₗ[ℂ⟦X⟧] V)

/-- Conjugation by a linear equivalence carries weight spaces to weight spaces. -/
theorem weightSpace_conjAlgEquiv (l : Module.Dual ℂ 𝔥) :
    weightSpace (fun x => e.conjAlgEquiv ℂ⟦X⟧ (M.H x)) l =
      (weightSpace M.H l).map e.toLinearMap := by
  ext v
  rw [mem_weightSpace, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨e.symm v, mem_weightSpace.mpr fun x => e.injective ?_, e.apply_symm_apply v⟩
    rw [map_smul, e.apply_symm_apply]
    exact h x
  · rintro ⟨w, hw, rfl⟩ x
    change e (M.H x (e.symm (e w))) = _
    rw [e.symm_apply_apply, mem_weightSpace.mp hw x, map_smul]
    rfl

/-- The weight representation on a module `V` obtained from a weight representation `M` by
transport along a linear equivalence `e` from `M` to `V`: every operator `a` of `M` is replaced
by `e ∘ a ∘ e⁻¹`. -/
def ofEquiv : HadicWeightRep Λ B α where
  M := V
  free := Module.Free.of_equiv e
  finite := Module.Finite.equiv e
  H :=
    { toFun := fun x => e.conjAlgEquiv ℂ⟦X⟧ (M.H x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by rw [map_smulₛₗ, map_smul] }
  E i := e.conjAlgEquiv ℂ⟦X⟧ (M.E i)
  F i := e.conjAlgEquiv ℂ⟦X⟧ (M.F i)
  K μ := e.conjAlgEquiv ℂ⟦X⟧ (M.K μ)
  iSup_weightSpace := by
    change ⨆ l, weightSpace (fun x => e.conjAlgEquiv ℂ⟦X⟧ (M.H x)) l = ⊤
    simp_rw [weightSpace_conjAlgEquiv]
    rw [← Submodule.map_iSup, M.iSup_weightSpace, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  mem_of_weightSpace_ne_bot l h := M.mem_of_weightSpace_ne_bot l fun h0 => h (by
    change weightSpace (fun x => e.conjAlgEquiv ℂ⟦X⟧ (M.H x)) l = ⊥
    rw [weightSpace_conjAlgEquiv, h0, Submodule.map_bot])
  K_apply μ l v hv := by
    change v ∈ weightSpace (fun x => e.conjAlgEquiv ℂ⟦X⟧ (M.H x)) l at hv
    rw [weightSpace_conjAlgEquiv] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    change e (M.K μ (e.symm (e w))) = _
    rw [e.symm_apply_apply, M.K_apply μ l w hw, map_smul]
    rfl
  lie_H_E x i := by
    change e.conjAlgEquiv ℂ⟦X⟧ (M.H x) * _ - _ * e.conjAlgEquiv ℂ⟦X⟧ (M.H x) = _
    rw [← map_mul, ← map_mul, ← map_sub, M.lie_H_E, map_smul]
  lie_H_F x i := by
    change e.conjAlgEquiv ℂ⟦X⟧ (M.H x) * _ - _ * e.conjAlgEquiv ℂ⟦X⟧ (M.H x) = _
    rw [← map_mul, ← map_mul, ← map_sub, M.lie_H_F, map_neg, map_smul]
  lie_E_F i j := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_smul, M.lie_E_F]
    split_ifs
    · rw [map_sub]
    · rw [map_zero]
  serre_E i j hij n hn := by
    have h := map_qSerre (e.conjAlgEquiv ℂ⟦X⟧ : Module.End ℂ⟦X⟧ M.M →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ V)
      (hadicPow (B (α i) (α i) / 2)) n (M.E i) (M.E j)
    rw [M.serre_E i j hij n hn, map_zero] at h
    exact h.symm
  serre_F i j hij n hn := by
    have h := map_qSerre (e.conjAlgEquiv ℂ⟦X⟧ : Module.End ℂ⟦X⟧ M.M →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ V)
      (hadicPow (B (α i) (α i) / 2)) n (M.F i) (M.F j)
    rw [M.serre_F i j hij n hn, map_zero] at h
    exact h.symm

end Transport

section Tensor

variable (M N : HadicWeightRep Λ B α)

private theorem map_sub_left' {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] (f₁ f₂ : Module.End ℂ⟦X⟧ V) (g : Module.End ℂ⟦X⟧ W) :
    TensorProduct.map (f₁ - f₂) g = TensorProduct.map f₁ g - TensorProduct.map f₂ g := by
  rw [eq_sub_iff_add_eq, ← TensorProduct.map_add_left, sub_add_cancel]

private theorem map_sub_right' {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] (f : Module.End ℂ⟦X⟧ V) (g₁ g₂ : Module.End ℂ⟦X⟧ W) :
    TensorProduct.map f (g₁ - g₂) = TensorProduct.map f g₁ - TensorProduct.map f g₂ := by
  rw [eq_sub_iff_add_eq, ← TensorProduct.map_add_right, sub_add_cancel]

private theorem map_neg_left' {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] (f : Module.End ℂ⟦X⟧ V) (g : Module.End ℂ⟦X⟧ W) :
    TensorProduct.map (-f) g = -TensorProduct.map f g := by
  rw [← zero_sub, map_sub_left', TensorProduct.map_zero_left, zero_sub]

private theorem map_neg_right' {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] (f : Module.End ℂ⟦X⟧ V) (g : Module.End ℂ⟦X⟧ W) :
    TensorProduct.map f (-g) = -TensorProduct.map f g := by
  rw [← zero_sub, map_sub_right', TensorProduct.map_zero_right, zero_sub]

theorem tmul_mem_weightSpace {l l' : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M}
    (hv : v ∈ weightSpace M.H l) (hw : w ∈ weightSpace N.H l') :
    v ⊗ₜ[ℂ⟦X⟧] w ∈ weightSpace (tensorH M N) (l + l') := by
  rw [mem_weightSpace] at hv hw ⊢
  intro x
  simp only [tensorH_apply, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply, hv x,
    hw x, TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, add_smul]

/-- The span of the pure tensors of weight vectors whose weights add up to `ν`. -/
def tensorWeightSpan (ν : Module.Dual ℂ 𝔥) : Submodule ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  Submodule.span ℂ⟦X⟧ {z | ∃ l l' v w, v ∈ weightSpace M.H l ∧ w ∈ weightSpace N.H l' ∧
    l + l' = ν ∧ v ⊗ₜ[ℂ⟦X⟧] w = z}

theorem tensorWeightSpan_le (ν : Module.Dual ℂ 𝔥) :
    tensorWeightSpan M N ν ≤ weightSpace (tensorH M N) ν := by
  refine Submodule.span_le.mpr ?_
  rintro z ⟨l, l', v, w, hv, hw, rfl, rfl⟩
  exact tmul_mem_weightSpace M N hv hw

theorem iSup_tensorWeightSpan : ⨆ ν, tensorWeightSpan M N ν = ⊤ := by
  rw [eq_top_iff]
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul v w =>
    have hv : v ∈ ⨆ l, weightSpace M.H l := by rw [M.iSup_weightSpace]; exact Submodule.mem_top
    have hw : w ∈ ⨆ l, weightSpace N.H l := by rw [N.iSup_weightSpace]; exact Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem l v hv =>
      induction hw using Submodule.iSup_induction' with
      | mem l' w hw =>
        exact Submodule.mem_iSup_of_mem (l + l')
          (Submodule.subset_span ⟨l, l', v, w, hv, hw, rfl, rfl⟩)
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add w w' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add v v' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'

/-- The weight space of weight `ν` of a tensor product is spanned by the tensors of weight
vectors whose weights add up to `ν`. -/
theorem weightSpace_tensorH (ν : Module.Dual ℂ 𝔥) :
    weightSpace (tensorH M N) ν = tensorWeightSpan M N ν := by
  have h := ((iSupIndep_weightSpace (tensorH M N)).le_iff_eq_of_iSup_eq_top
    (iSup_tensorWeightSpan M N)).mp (tensorWeightSpan_le M N)
  exact (congrFun h ν).symm

theorem iSup_weightSpace_tensorH : ⨆ ν, weightSpace (tensorH M N) ν = ⊤ := by
  simp_rw [weightSpace_tensorH]
  exact iSup_tensorWeightSpan M N

theorem mem_of_weightSpace_tensorH_ne_bot (ν : Module.Dual ℂ 𝔥)
    (h : weightSpace (tensorH M N) ν ≠ ⊥) : ν ∈ Λ := by
  rw [weightSpace_tensorH, tensorWeightSpan, Ne, Submodule.span_eq_bot] at h
  push Not at h
  obtain ⟨z, ⟨l, l', v, w, hv, hw, rfl, rfl⟩, hz⟩ := h
  have hv0 : v ≠ 0 := by rintro rfl; exact hz (TensorProduct.zero_tmul _ _)
  have hw0 : w ≠ 0 := by rintro rfl; exact hz (TensorProduct.tmul_zero _ _)
  exact add_mem
    (M.mem_of_weightSpace_ne_bot l fun h => hv0 ((Submodule.mem_bot _).mp (h ▸ hv)))
    (N.mem_of_weightSpace_ne_bot l' fun h => hw0 ((Submodule.mem_bot _).mp (h ▸ hw)))

theorem tensorK_apply (μ ν : Module.Dual ℂ 𝔥) (z : M.M ⊗[ℂ⟦X⟧] N.M)
    (hz : z ∈ weightSpace (tensorH M N) ν) :
    tensorK M N μ z = (hadicPow (pairing B ν μ) : ℂ⟦X⟧) • z := by
  rw [weightSpace_tensorH] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, l', v, w, hv, hw, rfl, rfl⟩ := hz
    rw [tensorK, TensorProduct.map_tmul, M.K_apply μ l v hv, N.K_apply μ l' w hw,
      TensorProduct.smul_tmul_smul, pairing_add_left, hadicPow_add, Units.val_mul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, ha, smul_comm]

theorem tensorH_mul_tensorE (x : 𝔥) (i : ι) :
    tensorH M N x * tensorE M N i - tensorE M N i * tensorH M N x =
      C (α i x) • tensorE M N i := by
  have e1 : TensorProduct.map (M.H x * M.E i) (N.K (α i)) -
      TensorProduct.map (M.E i * M.H x) (N.K (α i)) =
        C (α i x) • TensorProduct.map (M.E i) (N.K (α i)) := by
    rw [← map_sub_left', M.lie_H_E x i, TensorProduct.map_smul_left]
  have e2 : TensorProduct.map (1 : Module.End ℂ⟦X⟧ M.M) (N.H x * N.E i) -
      TensorProduct.map (1 : Module.End ℂ⟦X⟧ M.M) (N.E i * N.H x) =
        C (α i x) • TensorProduct.map (1 : Module.End ℂ⟦X⟧ M.M) (N.E i) := by
    rw [← map_sub_right', N.lie_H_E x i, TensorProduct.map_smul_right]
  simp only [tensorH_apply, tensorE, mul_add, add_mul, ← TensorProduct.map_mul, one_mul, mul_one]
  rw [K_mul_H N (α i) x, smul_add, ← e1, ← e2]
  abel

theorem tensorH_mul_tensorF (x : 𝔥) (i : ι) :
    tensorH M N x * tensorF M N i - tensorF M N i * tensorH M N x =
      -(C (α i x) • tensorF M N i) := by
  have e1 : TensorProduct.map (M.H x * M.F i) (1 : Module.End ℂ⟦X⟧ N.M) -
      TensorProduct.map (M.F i * M.H x) (1 : Module.End ℂ⟦X⟧ N.M) =
        -(C (α i x) • TensorProduct.map (M.F i) (1 : Module.End ℂ⟦X⟧ N.M)) := by
    rw [← map_sub_left', M.lie_H_F x i, map_neg_left', TensorProduct.map_smul_left]
  have e2 : TensorProduct.map (M.K (-α i)) (N.H x * N.F i) -
      TensorProduct.map (M.K (-α i)) (N.F i * N.H x) =
        -(C (α i x) • TensorProduct.map (M.K (-α i)) (N.F i)) := by
    rw [← map_sub_right', N.lie_H_F x i, map_neg_right', TensorProduct.map_smul_right]
  simp only [tensorH_apply, tensorF, mul_add, add_mul, ← TensorProduct.map_mul, one_mul, mul_one]
  rw [← K_mul_H M (-α i) x, smul_add, neg_add, ← e1, ← e2]
  abel

theorem tensorE_mul_tensorF (i j : ι) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        (tensorE M N i * tensorF M N j - tensorF M N j * tensorE M N i) =
      if i = j then tensorK M N (α i) - tensorK M N (-α i) else 0 := by
  have h1 : M.K (-α j) * M.E i =
      (hadicPow (-pairing B (α i) (α j)) : ℂ⟦X⟧) • (M.E i * M.K (-α j)) := by
    rw [K_mul_E, pairing_neg_right]
  have h2 : N.K (α i) * N.F j =
      (hadicPow (-pairing B (α i) (α j)) : ℂ⟦X⟧) • (N.F j * N.K (α i)) := by
    rw [K_mul_F, pairing_comm]
  have key : tensorE M N i * tensorF M N j - tensorF M N j * tensorE M N i =
      TensorProduct.map (M.E i * M.F j - M.F j * M.E i) (N.K (α i)) +
        TensorProduct.map (M.K (-α j)) (N.E i * N.F j - N.F j * N.E i) := by
    simp only [tensorE, tensorF, mul_add, add_mul, ← TensorProduct.map_mul, one_mul, mul_one,
      map_sub_left', map_sub_right']
    rw [h1, h2, TensorProduct.map_smul_left, TensorProduct.map_smul_right]
    abel
  rw [key, smul_add, ← TensorProduct.map_smul_left, ← TensorProduct.map_smul_right,
    M.lie_E_F i j, N.lie_E_F i j]
  split_ifs with hij
  · subst hij
    simp only [tensorK, map_sub_left', map_sub_right']
    abel
  · rw [TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]

theorem hadicPow_half_zpow_two (c : ℂ) :
    ((hadicPow (c / 2) ^ (2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = hadicPow c := by
  rw [← hadicPow_int_mul]
  congr 2
  push_cast
  ring

private theorem serre_exponent {b p : ℂ} {m : ℕ} (hb : b ≠ 0)
    (hn : ((m + 1 : ℕ) : ℂ) = 1 - 2 * p / b) : (m : ℂ) * (b / 2) = -p := by
  have h : (m : ℂ) = -(2 * p / b) := by
    push_cast at hn
    linear_combination hn
  rw [h]
  field_simp

theorem qSerre_zero_right {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A] (v : ℂ⟦X⟧ˣ) (n : ℕ) (x : A) :
    qSerre ℂ⟦X⟧ v n x 0 = 0 := by
  simp [qSerre]

theorem eq_zero_of_qSerre_zero {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A] (v : ℂ⟦X⟧ˣ) (x y : A)
    (h : qSerre ℂ⟦X⟧ v 0 x y = 0) : y = 0 := by
  simpa [qSerre, qBinomial] using h

theorem qSerre_tensorE (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (tensorE M N i) (tensorE M N j) = 0 := by
  have hM := M.serre_E i j hij n hn
  have hN := N.serre_E i j hij n hn
  cases n with
  | zero =>
    have hMj : M.E j = 0 := eq_zero_of_qSerre_zero _ _ _ hM
    have hNj : N.E j = 0 := eq_zero_of_qSerre_zero _ _ _ hN
    have : tensorE M N j = 0 := by
      rw [tensorE, hMj, hNj, TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]
    rw [this, qSerre_zero_right]
  | succ m =>
    have hm := serre_exponent (IsCartanForm.root_self_ne_zero (B := B) i) hn
    have hvm : ((hadicPow (B (α i) (α i) / 2) ^ (m : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
        hadicPow (-pairing B (α i) (α j)) := by
      have hcast : ((m : ℤ) : ℂ) * (B (α i) (α i) / 2) = -pairing B (α i) (α j) := by
        push_cast
        exact hm
      rw [← hadicPow_int_mul, hcast]
    have hvm' : ((hadicPow (B (α i) (α i) / 2) ^ (-(m : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
        hadicPow (pairing B (α i) (α j)) := by
      have hcast : ((-(m : ℤ) : ℤ) : ℂ) * (B (α i) (α i) / 2) = pairing B (α i) (α j) := by
        push_cast
        linear_combination -hm
      rw [← hadicPow_int_mul, hcast]
    have hxy : TensorProduct.map (M.E i) (N.K (α i)) * TensorProduct.map 1 (N.E i) =
        ((hadicPow (B (α i) (α i) / 2) ^ (2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) •
          (TensorProduct.map 1 (N.E i) * TensorProduct.map (M.E i) (N.K (α i))) := by
      rw [hadicPow_half_zpow_two, ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one,
        one_mul, K_mul_E, pairing_self, TensorProduct.map_smul_right]
    have hxw : TensorProduct.map (M.E i) (N.K (α i)) * TensorProduct.map 1 (N.E j) =
        ((hadicPow (B (α i) (α i) / 2) ^ (-(m : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) •
          (TensorProduct.map 1 (N.E j) * TensorProduct.map (M.E i) (N.K (α i))) := by
      rw [hvm', ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_E,
        pairing_comm B (α j) (α i), TensorProduct.map_smul_right]
    have hyz : TensorProduct.map 1 (N.E i) * TensorProduct.map (M.E j) (N.K (α j)) =
        ((hadicPow (B (α i) (α i) / 2) ^ (m : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) •
          (TensorProduct.map (M.E j) (N.K (α j)) * TensorProduct.map 1 (N.E i)) := by
      rw [hvm, ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_E,
        TensorProduct.map_smul_right, smul_smul, ← Units.val_mul, ← hadicPow_add,
        neg_add_cancel, hadicPow_zero, Units.val_one, one_smul]
    have t1 : qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) (m + 1)
        (TensorProduct.map (M.E i) (N.K (α i))) (TensorProduct.map (M.E j) (N.K (α j))) = 0 := by
      have e : ∀ k, TensorProduct.map (M.E k) (N.K (α k)) =
          TensorProduct.map (M.E k) 1 * TensorProduct.map 1 (N.K (α k)) := fun k => by
        rw [← TensorProduct.map_mul, mul_one, one_mul]
      rw [e i, e j]
      refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ (m + 1) ?_ ?_ ?_ ?_ ?_
      · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
          one_mul]
      · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
          one_mul]
      · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
          one_mul]
      · rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, K_mul_K]
      · have h := map_qSerre (Module.End.rTensorAlgHom ℂ⟦X⟧ M.M N.M)
          (hadicPow (B (α i) (α i) / 2)) (m + 1) (M.E i) (M.E j)
        rw [hM, map_zero] at h
        exact h.symm
    have t2 : qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) (m + 1)
        (TensorProduct.map (1 : Module.End ℂ⟦X⟧ M.M) (N.E i))
        (TensorProduct.map (1 : Module.End ℂ⟦X⟧ M.M) (N.E j)) = 0 := by
      have h := map_qSerre (Module.End.lTensorAlgHom ℂ⟦X⟧ N.M M.M)
        (hadicPow (B (α i) (α i) / 2)) (m + 1) (N.E i) (N.E j)
      rw [hN, map_zero] at h
      exact h.symm
    rw [tensorE, tensorE, qSerre_add_add _ m hxy hxw hyz, t1, t2, add_zero]

theorem qSerre_tensorF (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (tensorF M N i) (tensorF M N j) = 0 := by
  have hM := M.serre_F i j hij n hn
  have hN := N.serre_F i j hij n hn
  cases n with
  | zero =>
    have hMj : M.F j = 0 := eq_zero_of_qSerre_zero _ _ _ hM
    have hNj : N.F j = 0 := eq_zero_of_qSerre_zero _ _ _ hN
    have : tensorF M N j = 0 := by
      rw [tensorF, hMj, hNj, TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]
    rw [this, qSerre_zero_right]
  | succ m =>
    have hm := serre_exponent (IsCartanForm.root_self_ne_zero (B := B) i) hn
    have hvm : ((hadicPow (B (α i) (α i) / 2) ^ (m : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
        hadicPow (-pairing B (α i) (α j)) := by
      have hcast : ((m : ℤ) : ℂ) * (B (α i) (α i) / 2) = -pairing B (α i) (α j) := by
        push_cast
        exact hm
      rw [← hadicPow_int_mul, hcast]
    have hvm' : ((hadicPow (B (α i) (α i) / 2) ^ (-(m : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
        hadicPow (pairing B (α i) (α j)) := by
      have hcast : ((-(m : ℤ) : ℤ) : ℂ) * (B (α i) (α i) / 2) = pairing B (α i) (α j) := by
        push_cast
        linear_combination -hm
      rw [← hadicPow_int_mul, hcast]
    have hxy : TensorProduct.map (M.K (-α i)) (N.F i) * TensorProduct.map (M.F i) 1 =
        ((hadicPow (B (α i) (α i) / 2) ^ (2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) •
          (TensorProduct.map (M.F i) 1 * TensorProduct.map (M.K (-α i)) (N.F i)) := by
      rw [hadicPow_half_zpow_two, ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one,
        one_mul, K_mul_F, pairing_neg_right, neg_neg, pairing_self, TensorProduct.map_smul_left]
    have hxw : TensorProduct.map (M.K (-α i)) (N.F i) * TensorProduct.map (M.F j) 1 =
        ((hadicPow (B (α i) (α i) / 2) ^ (-(m : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) •
          (TensorProduct.map (M.F j) 1 * TensorProduct.map (M.K (-α i)) (N.F i)) := by
      rw [hvm', ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_F,
        pairing_neg_right, neg_neg, pairing_comm B (α j) (α i), TensorProduct.map_smul_left]
    have hyz : TensorProduct.map (M.F i) 1 * TensorProduct.map (M.K (-α j)) (N.F j) =
        ((hadicPow (B (α i) (α i) / 2) ^ (m : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) •
          (TensorProduct.map (M.K (-α j)) (N.F j) * TensorProduct.map (M.F i) 1) := by
      rw [hvm, ← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_F,
        pairing_neg_right, neg_neg, TensorProduct.map_smul_left, smul_smul, ← Units.val_mul,
        ← hadicPow_add, neg_add_cancel, hadicPow_zero, Units.val_one, one_smul]
    have t1 : qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) (m + 1)
        (TensorProduct.map (M.K (-α i)) (N.F i)) (TensorProduct.map (M.K (-α j)) (N.F j)) = 0 := by
      have e : ∀ k, TensorProduct.map (M.K (-α k)) (N.F k) =
          TensorProduct.map 1 (N.F k) * TensorProduct.map (M.K (-α k)) 1 := fun k => by
        rw [← TensorProduct.map_mul, mul_one, one_mul]
      rw [e i, e j]
      refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ (m + 1) ?_ ?_ ?_ ?_ ?_
      · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
          one_mul]
      · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
          one_mul]
      · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
          one_mul]
      · rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, K_mul_K]
      · have h := map_qSerre (Module.End.lTensorAlgHom ℂ⟦X⟧ N.M M.M)
          (hadicPow (B (α i) (α i) / 2)) (m + 1) (N.F i) (N.F j)
        rw [hN, map_zero] at h
        exact h.symm
    have t2 : qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) (m + 1)
        (TensorProduct.map (M.F i) (1 : Module.End ℂ⟦X⟧ N.M))
        (TensorProduct.map (M.F j) (1 : Module.End ℂ⟦X⟧ N.M)) = 0 := by
      have h := map_qSerre (Module.End.rTensorAlgHom ℂ⟦X⟧ M.M N.M)
        (hadicPow (B (α i) (α i) / 2)) (m + 1) (M.F i) (M.F j)
      rw [hM, map_zero] at h
      exact h.symm
    rw [tensorF, tensorF, add_comm (TensorProduct.map (M.F i) 1),
      add_comm (TensorProduct.map (M.F j) 1), qSerre_add_add _ m hxy hxw hyz, t1, t2, add_zero]

end Tensor

section Unit

variable {V : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V]

theorem weightSpace_zero_zero :
    weightSpace (fun _ : 𝔥 => (0 : Module.End ℂ⟦X⟧ V)) 0 = ⊤ := by
  ext v
  simp [mem_weightSpace]

theorem weightSpace_zero_of_ne {l : Module.Dual ℂ 𝔥} (hl : l ≠ 0) :
    weightSpace (fun _ : 𝔥 => (0 : Module.End ℂ⟦X⟧ V)) l = ⊥ := by
  obtain ⟨x, hx⟩ : ∃ x, l x ≠ 0 := by
    by_contra h
    push Not at h
    exact hl (LinearMap.ext h)
  rw [eq_bot_iff]
  intro v hv
  have h := mem_weightSpace.mp hv x
  simp only [LinearMap.zero_apply] at h
  have hunit : IsUnit (C (l x) : ℂ⟦X⟧) := (isUnit_iff_ne_zero.mpr hx).map C
  exact (Submodule.mem_bot _).mpr ((hunit.smul_eq_zero).mp h.symm)

theorem iSup_weightSpace_zero :
    ⨆ l, weightSpace (fun _ : 𝔥 => (0 : Module.End ℂ⟦X⟧ V)) l = ⊤ :=
  eq_top_iff.mpr (le_iSup_of_le 0 weightSpace_zero_zero.ge)

theorem eq_zero_of_weightSpace_zero_ne_bot {l : Module.Dual ℂ 𝔥}
    (h : weightSpace (fun _ : 𝔥 => (0 : Module.End ℂ⟦X⟧ V)) l ≠ ⊥) : l = 0 := by
  by_contra hl
  exact h (weightSpace_zero_of_ne hl)

theorem one_apply_of_mem_weightSpace_zero (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (μ l : Module.Dual ℂ 𝔥) (v : V)
    (hv : v ∈ weightSpace (fun _ : 𝔥 => (0 : Module.End ℂ⟦X⟧ V)) l) :
    (1 : Module.End ℂ⟦X⟧ V) v = (hadicPow (pairing B l μ) : ℂ⟦X⟧) • v := by
  by_cases hl : l = 0
  · subst hl
    rw [pairing_zero_left, hadicPow_zero, Units.val_one, one_smul, Module.End.one_apply]
  · rw [weightSpace_zero_of_ne hl, Submodule.mem_bot] at hv
    rw [hv, map_zero, smul_zero]

end Unit

section Hom

variable {M N M' N' : HadicWeightRep Λ B α}

theorem Hom.map_mem_weightSpace (f : Hom M N) {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) : f.hom v ∈ weightSpace N.H l := by
  rw [mem_weightSpace] at hv ⊢
  intro x
  have h := LinearMap.congr_fun (f.comm_H x) v
  simp only [LinearMap.comp_apply] at h
  rw [← h, hv x, map_smul]

theorem Hom.comm_K (f : Hom M N) (μ : Module.Dual ℂ 𝔥) :
    f.hom ∘ₗ M.K μ = N.K μ ∘ₗ f.hom := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  simp only [LinearMap.comp_apply]
  rw [M.K_apply μ l v hv, N.K_apply μ l _ (f.map_mem_weightSpace hv), map_smul]

theorem map_comp_tensorH (f : Hom M M') (g : Hom N N') (x : 𝔥) :
    TensorProduct.map f.hom g.hom ∘ₗ tensorH M N x =
      tensorH M' N' x ∘ₗ TensorProduct.map f.hom g.hom := by
  refine TensorProduct.ext' fun v w => ?_
  have h1 := LinearMap.congr_fun (f.comm_H x) v
  have h2 := LinearMap.congr_fun (g.comm_H x) w
  simp only [LinearMap.comp_apply] at h1 h2
  simp only [tensorH_apply, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
    Module.End.one_apply, h1, h2]

theorem map_comp_tensorE (f : Hom M M') (g : Hom N N') (i : ι) :
    TensorProduct.map f.hom g.hom ∘ₗ tensorE M N i =
      tensorE M' N' i ∘ₗ TensorProduct.map f.hom g.hom := by
  refine TensorProduct.ext' fun v w => ?_
  have h1 := LinearMap.congr_fun (f.comm_E i) v
  have h2 := LinearMap.congr_fun (g.comm_E i) w
  have h3 := LinearMap.congr_fun (g.comm_K (α i)) w
  simp only [LinearMap.comp_apply] at h1 h2 h3
  simp only [tensorE, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
    Module.End.one_apply, h1, h2, h3]

theorem map_comp_tensorF (f : Hom M M') (g : Hom N N') (i : ι) :
    TensorProduct.map f.hom g.hom ∘ₗ tensorF M N i =
      tensorF M' N' i ∘ₗ TensorProduct.map f.hom g.hom := by
  refine TensorProduct.ext' fun v w => ?_
  have h1 := LinearMap.congr_fun (f.comm_F i) v
  have h2 := LinearMap.congr_fun (g.comm_F i) w
  have h3 := LinearMap.congr_fun (f.comm_K (-α i)) v
  simp only [LinearMap.comp_apply] at h1 h2 h3
  simp only [tensorF, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
    Module.End.one_apply, h1, h2, h3]

end Hom

section Coherence

variable (M N P : HadicWeightRep Λ B α)

theorem assoc_comp_H (x : 𝔥) :
    (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap ∘ₗ
        (TensorProduct.map (tensorH M N x) 1 + TensorProduct.map 1 (P.H x)) =
      (TensorProduct.map (M.H x) 1 + TensorProduct.map 1 (tensorH N P x)) ∘ₗ
        (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap := by
  refine TensorProduct.ext_threefold fun v w u => ?_
  simp [tensorH_apply, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc]

theorem assoc_comp_E (i : ι) :
    (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap ∘ₗ
        (TensorProduct.map (tensorE M N i) (P.K (α i)) + TensorProduct.map 1 (P.E i)) =
      (TensorProduct.map (M.E i) (tensorK N P (α i)) + TensorProduct.map 1 (tensorE N P i)) ∘ₗ
        (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap := by
  refine TensorProduct.ext_threefold fun v w u => ?_
  simp [tensorE, tensorK, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc]

theorem assoc_comp_F (i : ι) :
    (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap ∘ₗ
        (TensorProduct.map (tensorF M N i) 1 + TensorProduct.map (tensorK M N (-α i)) (P.F i)) =
      (TensorProduct.map (M.F i) 1 + TensorProduct.map (M.K (-α i)) (tensorF N P i)) ∘ₗ
        (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap := by
  refine TensorProduct.ext_threefold fun v w u => ?_
  simp [tensorF, tensorK, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc]

theorem lid_comp (a : Module.End ℂ⟦X⟧ M.M) (b : Module.End ℂ⟦X⟧ M.M) :
    (TensorProduct.lid ℂ⟦X⟧ M.M).toLinearMap ∘ₗ
        (TensorProduct.map (0 : Module.End ℂ⟦X⟧ ℂ⟦X⟧) b + TensorProduct.map 1 a) =
      a ∘ₗ (TensorProduct.lid ℂ⟦X⟧ M.M).toLinearMap := by
  refine TensorProduct.ext' fun r v => ?_
  simp

theorem rid_comp (a : Module.End ℂ⟦X⟧ M.M) (b : Module.End ℂ⟦X⟧ M.M) :
    (TensorProduct.rid ℂ⟦X⟧ M.M).toLinearMap ∘ₗ
        (TensorProduct.map a 1 + TensorProduct.map b (0 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) =
      a ∘ₗ (TensorProduct.rid ℂ⟦X⟧ M.M).toLinearMap := by
  refine TensorProduct.ext' fun v r => ?_
  simp

end Coherence

end HadicWeightRep

end QuantumGroup
