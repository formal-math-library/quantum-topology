import Canon.Lemmas.QuantumAffine.Borel.OneDimensional
import Canon.Lemmas.QuantumAffine.Borel.TensorCategoryO
import Canon.Lemmas.QuantumAffine.CategoryO.CharacterRing
import Canon.Lemmas.QuantumAffine.CategoryO.Multiplicity
import Mathlib.Data.List.Forall2

/-!
# Iterated tensor products

The first factor of a tensor product of a family splits off as a tensor product of two modules,
so characters of iterated products are products of characters, and the composition
multiplicities of a product of two modules do not see their order.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.exists_isBinaryTensor`: splitting the first factor.
* `QuantumGroup.QuantumAffine.CategoryO.HasCharacter.list`: the character of an iterated product.
* `QuantumGroup.QuantumAffine.CategoryO.compositionMultiplicity_tensor_comm`: the order of two.
-/

open Module TensorProduct PiTensorProduct
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **The first factor splits off.** -/
theorem exists_isBinaryTensor {n : ℕ} {M : Fin (n + 1) → ModuleCat.{0} (borel C q)}
    {T T' : ModuleCat.{0} (borel C q)} (hT : Borel.IsTensorProduct C q M T)
    (hT' : Borel.IsTensorProduct C q (fun r : Fin n => M r.succ) T') :
    ∃ e : (M 0 : Type) ⊗[ℂ] (T' : Type) ≃ₗ[ℂ] (T : Type), IsBinaryTensor C q e := by
  classical
  obtain ⟨φ, hφ⟩ := hT
  obtain ⟨ψ, hψ⟩ := hT'
  let e : (M 0 : Type) ⊗[ℂ] (T' : Type) ≃ₗ[ℂ] (T : Type) :=
    ((TensorProduct.congr (LinearEquiv.refl ℂ (M 0 : Type)) ψ.symm).trans
      (Loop.piConsEquiv fun r => (M r : Type))).trans φ
  have he : ∀ (x : M 0) (v : (r : Fin n) → M r.succ),
      e (x ⊗ₜ ψ (tprod ℂ v)) = φ (tprod ℂ (Fin.cons x v)) := fun x v => by
    simp [e, Loop.piConsEquiv_tmul]
  have hspan : ∀ p : T' → Prop, (∀ (c : ℂ) v, p (c • ψ (tprod ℂ v))) →
      (∀ a b, p a → p b → p (a + b)) → ∀ y, p y := fun p h hadd y => by
    obtain ⟨y, rfl⟩ := ψ.surjective y
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c v => rw [map_smul]; exact h c v
    | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  have hcons : ∀ (g : (r : Fin (n + 1)) → M r) (x : M 0) (v : (r : Fin n) → M r.succ),
      g 0 = x → (∀ r, g r.succ = v r) → Fin.cons x v = g := fun g x v h0 hs => by
    rw [← Fin.cons_self_tail g, h0]
    congr
    exact (funext hs).symm
  have hterm : ∀ (k a : borel C q) (x : M 0) (v : (r : Fin n) → M r.succ),
      e ((a • x) ⊗ₜ ψ (tprod ℂ v)) + e ((k • x) ⊗ₜ ∑ r : Fin n, ψ (tprod ℂ fun t : Fin n =>
        if t < r then k • v t else if t = r then a • v t else v t)) =
      ∑ r, φ (tprod ℂ fun t => if t < r then k • (Fin.cons x v : (r : Fin (n + 1)) → M r) t
        else if t = r then a • (Fin.cons x v : (r : Fin (n + 1)) → M r) t
        else (Fin.cons x v : (r : Fin (n + 1)) → M r) t) := by
    intro k a x v
    rw [Fin.sum_univ_succ, TensorProduct.tmul_sum, map_sum, he]
    refine congrArg₂ (· + ·) (congrArg _ (congrArg _ (hcons _ _ _ (by simp) fun t => by simp)))
      (Finset.sum_congr rfl fun r _ => ?_)
    rw [he]
    exact congrArg _ (congrArg _ (hcons _ _ _ (by simp) fun t => by simp))
  refine ⟨e, ⟨fun s i x => ?_, fun i x => ?_, fun l j h x => ?_⟩⟩
  · refine hspan _ (fun c v => ?_) fun a b ha hb => ?_
    · simp only [tmul_smul, map_smul, smul_comm _ c]
      rw [he, (hφ _).1, (hψ v).1, he]
      exact congrArg (c • ·) (congrArg _ (congrArg _ (hcons _ _ _ rfl fun t => rfl).symm))
    · simp only [tmul_add, map_add, smul_add, ha, hb]
  · refine hspan _ (fun c v => ?_) fun a b ha hb => ?_
    · simp only [tmul_smul, map_smul, smul_comm _ c, ← smul_add]
      rw [(hψ v).2.1, hterm, he, (hφ _).2.1]
    · simp only [tmul_add, map_add, smul_add, ha, hb]
      abel
  · refine hspan _ (fun c v => ?_) fun a b ha hb => ?_
    · simp only [tmul_smul, map_smul, smul_comm _ c, ← smul_add]
      refine congrArg (c • ·) ?_
      rw [he, show eZeroBorel (q := q) h • ψ (tprod ℂ v) = _ from (hψ v).2.2 l j h]
      exact ((hφ _).2.2 l j h).trans (hterm (Borel.kZero C q 1) (eZeroBorel (q := q) h) x v).symm
    · simp only [tmul_add, map_add, smul_add, ha, hb]
      abel

/-- A module is the tensor product of the family it forms alone. -/
theorem isTensorProduct_one (M : Fin 1 → ModuleCat.{0} (borel C q)) :
    Borel.IsTensorProduct C q M (M 0) := by
  refine ⟨PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun r => (M r : Type)) (0 : Fin 1),
    fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩ <;>
    simp [PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- **The trivial module.** -/
theorem hasCharacter_empty {hB : BorelModes C q} (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {M : Fin 0 → ModuleCat.{0} (borel C q)}
    {T : ModuleCat.{0} (borel C q)} (hT : Borel.IsTensorProduct C q M T) :
    HasCharacter hB (T : Type) 1 := by
  classical
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  obtain ⟨φ, hφ⟩ := hT
  set E : ℂ ≃ₗ[ℂ] (T : Type) :=
    (PiTensorProduct.isEmptyEquiv (Fin 0) (R := ℂ) (s := fun r => (M r : Type))).symm.trans φ
  have hE : E 1 = φ (tprod ℂ fun r : Fin 0 => r.elim0) := by
    refine congrArg φ ((LinearEquiv.symm_apply_eq _).2 ?_)
    rw [PiTensorProduct.isEmptyEquiv_apply_tprod]
  have hfin : finrank ℂ (T : Type) = 1 := by rw [← E.finrank_eq, finrank_self]
  have hgen : ∀ x : T, ∃ c : ℂ, c • E 1 = x := fun x =>
    ⟨E.symm x, by rw [← map_smul, smul_eq_mul, mul_one, E.apply_symm_apply]⟩
  have hk : ∀ i (x : T), Borel.k C q 1 i • x = x := fun i x => by
    obtain ⟨c, rfl⟩ := hgen x
    rw [smul_comm, hE, (hφ _).1]
    exact congrArg (fun z => c • φ (tprod ℂ z)) (funext fun r => r.elim0)
  have he : ∀ i (x : T), Borel.e C q i • x = 0 := fun i x => by
    obtain ⟨c, rfl⟩ := hgen x
    rw [smul_comm, hE, (hφ _).2.1]
    simp
  have htop : lWeightPart hB (T : Type) (series (1 : I → (PowerSeries ℂ)ˣ)) = ⊤ :=
    eq_top_iff.2 fun x _ => (mem_lWeightPart hB).2 ⟨fun i => by simp [series, hk],
      fun i m => by
        refine End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 ?_)
        rw [Algebra.lsmul_coe]
        rcases m with - | m
        · simp [series, phiPos_zero, hk]
        · show phiPos hB i (m + 1) • x = _
          rw [show phiPos hB i (m + 1) • x = 0 from
            phi_smul_eq_zero hC hind hq he i m (hB.phi_mem i _) x]
          simp [series, PowerSeries.coeff_one]⟩
  intro Φ
  rw [MonoidAlgebra.one_def, charValue_single]
  by_cases hΦ : Φ = 1
  · subst hΦ
    have h1 := termValue_apply (C := C) hC hqi 1 (1 : MvPowerSeries I ℕ) 0
    rw [show (1 : I → (PowerSeries ℂ)ˣ) * rootSeries C q 0 = 1 by
      rw [one_mul]; funext i; simp [rootSeries, rootShift, C.toWeight_zero,
        show (fun _ : I => (0 : ℤ)) = 0 from rfl]] at h1
    rw [h1, lWeightDim, htop, finrank_top, hfin, MvPowerSeries.coeff_zero_one]
  · have hne : series (1 : I → (PowerSeries ℂ)ˣ) ≠ series Φ := fun h =>
      hΦ (funext fun i => Units.ext (congrFun h i).symm)
    have hbot := (iSupIndep_lWeightPart (V := (T : Type)) hB).pairwiseDisjoint hne
    simp only [Function.onFun, htop, top_disjoint] at hbot
    rw [lWeightDim, hbot, finrank_bot]
    by_cases h : ∃ β, 1 * rootSeries C q β = Φ
    · obtain ⟨β, rfl⟩ := h
      rw [termValue_apply hC hqi, MvPowerSeries.coeff_one, if_neg]
      rintro rfl
      refine hΦ ?_
      rw [one_mul]
      funext i
      simp [rootSeries, rootShift, C.toWeight_zero, show (fun _ : I => (0 : ℤ)) = 0 from rfl]
    · rw [termValue_eq_zero _ (not_exists.1 h)]

/-- **The character of an iterated tensor product.** -/
theorem HasCharacter.list {hB : BorelModes C q} (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {l : List (ModuleCat.{0} (borel C q))}
    {fs : List (MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ))}
    (h : List.Forall₂ (fun (M : ModuleCat.{0} (borel C q)) f =>
      Borel.IsCategoryO C q M ∧ HasCharacter hB (M : Type) f) l fs) :
    ∀ T : ModuleCat.{0} (borel C q), Borel.IsTensorProduct C q l.get T →
      Borel.IsCategoryO C q T ∧ HasCharacter hB (T : Type) fs.prod := by
  induction h with
  | nil =>
    exact fun T hT => ⟨Loop.isCategoryO_of_isTensorProduct hC hq (fun r => r.elim0) hT,
      by rw [List.prod_nil]; exact hasCharacter_empty hC hind hq hT⟩
  | @cons M f l fs hM hl ih =>
    intro T hT
    have htail : ∀ N ∈ l, Borel.IsCategoryO C q N := fun N hN => by
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hN
      exact ((List.forall₂_iff_get.1 hl).2 r hr (hl.length_eq ▸ hr)).1
    have hall : ∀ N ∈ M :: l, Borel.IsCategoryO C q N := List.forall_mem_cons.2 ⟨hM.1, htail⟩
    obtain ⟨T', hT', hO⟩ := Loop.exists_borelTensor_isCategoryO hC hq hind l.get
      fun r => htail _ (List.get_mem _ _)
    obtain ⟨e, he⟩ := exists_isBinaryTensor (M := (M :: l).get) hT hT'
    refine ⟨Loop.isCategoryO_of_isTensorProduct hC hq (fun r => hall _ (List.get_mem _ _)) hT, ?_⟩
    rw [List.prod_cons]
    exact HasCharacter.tensor hind hC (not_isOfFinOrder_qPow hq) he hM.1 hO hM.2 (ih T' hT').2

/-- **The multiplicities in a product of two do not see the order.** -/
theorem compositionMultiplicity_tensor_comm (hB : BorelModes C q) (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q) {M N T T' : ModuleCat.{0} (borel C q)}
    (hM : Borel.IsCategoryO C q M) (hN : Borel.IsCategoryO C q N)
    (hT : Borel.IsTensorProduct C q ![M, N] T) (hT' : Borel.IsTensorProduct C q ![N, M] T')
    (Ψ : I → PowerSeries ℂ) :
    Borel.compositionMultiplicity C q T Ψ = Borel.compositionMultiplicity C q T' Ψ := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  obtain ⟨e, he⟩ := exists_isBinaryTensor hT (isTensorProduct_one fun r : Fin 1 => ![M, N] r.succ)
  obtain ⟨e', he'⟩ :=
      exists_isBinaryTensor hT' (isTensorProduct_one fun r : Fin 1 => ![N, M] r.succ)
  have hO : Borel.IsCategoryO C q T := he.isCategoryO hC hqi hM hN
  have hO' : Borel.IsCategoryO C q T' := he'.isCategoryO hC hqi hN hM
  rw [compositionMultiplicity_eq, compositionMultiplicity_eq,
    seriesMultiplicity_eq_sum hB hC hqi (Finset.univ : Finset Unit) (fun _ => 1)
      (fun _ => (T' : Type)) hO (fun _ _ => hO') (fun Φ hΦ => ?_) Ψ]
  · simp
  · set U : I → (PowerSeries ℂ)ˣ := fun i =>
      (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (hΦ i))).unit
    rw [show Φ = series U from funext fun i => (IsUnit.unit_spec _).symm]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    show lWeightDim hB T U = lWeightDim hB T' U
    rw [he.lWeightDim_eq hB hC hind hqi hM hN, he'.lWeightDim_eq hB hC hind hqi hN hM]
    refine (finsum_comp_equiv (Equiv.divLeft U)).symm.trans (finsum_congr fun Φ₁ => ?_)
    simp only [Equiv.divLeft_apply, div_div_cancel]
    exact mul_comm _ _

end QuantumGroup.QuantumAffine.CategoryO
