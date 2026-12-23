/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeSliceHomotopy

/-!
# Cycles that restrict to zero on the section of a free slice are boundaries

The anticommutator of the total operator of a factorisation of zero with the contraction of the
slice is bijective on the weight forms that restrict to zero on the section, so the contraction
gives primitives of their cycles.

## Main results

* `MatrixFactorization.BorelSpace.FreeSlice.IsSection.exists_total_eq`.
-/

noncomputable section

open Matrix OblomkovRozansky

namespace MatrixFactorization.BorelSpace.FreeSlice

variable {n : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S : BorelSpace G R₀ n 2} {S' : BorelSpace G' R₀' n 1}
  {γ : FreeSlice S} {ψ : CopyMap S' S}

/-! ### Operators on forms with regular values -/

theorem valueForm_apply {W : Type} [AddCommGroup W] [Module ℂ W]
    (x : Finset (Root n 2) → S.regularModule W) (T : Finset (Root n 2)) (z : S.Point) :
    valueForm S W x T z = (x T).1 z :=
  rfl

/-- The total operator on forms with regular values. -/
def totalEnd {F : S.Point → ℂ} (P : MixedFactorization S F) :
    Module.End ℂ (Finset (Root n 2) → S.regularModule P.carrier) where
  toFun x T := ⟨P.total (valueForm S P.carrier x) T,
    P.total_mem_cochains (valueForm_mem_cochains x) T⟩
  map_add' x y := funext fun T => Subtype.ext (by
    show P.total (valueForm S P.carrier (x + y)) T = _
    rw [map_add, P.total_add (valueForm_mem_cochains x) (valueForm_mem_cochains y)]
    rfl)
  map_smul' c x := funext fun T => Subtype.ext (by
    show P.total (valueForm S P.carrier (c • x)) T = _
    simp only [LinearMap.map_smul, EquivariantFactorization.total, totalOp, ce,
      ceOn_smul P.rational c (valueForm_mem_cochains x), act_smul, ← smul_add]
    rfl)

theorem valueForm_totalEnd {F : S.Point → ℂ} (P : MixedFactorization S F)
    (x : Finset (Root n 2) → S.regularModule P.carrier) :
    valueForm S P.carrier (totalEnd P x) = P.total (valueForm S P.carrier x) :=
  rfl

/-- The composite of restriction and lift on forms with regular values. -/
def IsSection.liftPull (hψ : γ.IsSection ψ) {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ) (e : Fin n → ℤ) :
    Module.End ℂ (Finset (Root n 2) → S.regularModule W) where
  toFun x T := ⟨hψ.lift ρ e (ψ.pull (valueForm S W x)) T,
    hψ.lift_mem_cochains hρ e (ψ.pull_mem_cochains (valueForm_mem_cochains x)) T⟩
  map_add' x y := funext fun T => Subtype.ext (by
    show hψ.lift ρ e (ψ.pull (valueForm S W (x + y))) T = _
    rw [map_add, map_add, map_add]
    rfl)
  map_smul' c x := funext fun T => Subtype.ext (by
    show hψ.lift ρ e (ψ.pull (valueForm S W (c • x))) T = _
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    rfl)

theorem IsSection.valueForm_liftPull (hψ : γ.IsSection ψ) {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ) (e : Fin n → ℤ)
    (x : Finset (Root n 2) → S.regularModule W) :
    valueForm S W (hψ.liftPull hρ e x) = hψ.lift ρ e (ψ.pull (valueForm S W x)) :=
  rfl

/-- The contraction restricts to zero on the section. -/
theorem IsSection.pull_contract (hψ : γ.IsSection ψ) {W : Type} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n 2) → S.Point → W) : ψ.pull (γ.contract m) = 0 := by
  funext T y
  rw [Forms.reindex_apply]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [contract, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_zero fun a _ => ?_, smul_zero]
  rw [potentialMul, γ.contraction_eq_zero (c := 1) ((hψ.back_toFun y).trans (map_one borelDiag).symm),
    zero_smul]

/-- The anticommutator of the action of a field of parity one with the contraction is the action of
the contracted field. -/
theorem act_contract_add {W : Type} [AddCommGroup W] [Module ℂ W] {σ : W →ₗ[ℂ] W}
    (hσ : ∀ w, σ (σ w) = w) (f : S.Field W W)
    (hf : ∀ T z w, σ (f T z w) = (-1 : ℂ) ^ ((1 : ℤ) + T.card) • f T z (σ w))
    (m : Finset (Root n 2) → S.Point → W) :
    S.act σ σ f (γ.contract m) + γ.contract (S.act σ σ f m) = S.act σ σ (γ.contract f) m := by
  simp only [contract]
  have h1 : ∀ g : Root n 1 → Finset (Root n 2) → S.Point → W,
      S.act σ σ f (∑ a, g a) = ∑ a, S.act σ σ f (g a) := fun g =>
    map_sum (AddMonoidHom.mk' (S.act σ σ f) (act_add f)) g _
  have h2 : ∀ g : Root n 1 → S.Field W W,
      S.act σ σ (∑ a, g a) m = ∑ a, S.act σ σ (g a) m := fun g =>
    map_sum (AddMonoidHom.mk' (fun g => S.act σ σ g m) (fun g g' => add_act g g' m)) g _
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  show S.act σ σ f (S.potentialMul _ _) + _ = S.act σ σ (fun U z => _ • Forms.int _ f U z) m
  rw [act_potentialMul_right, act_smul_field, act_int_anticommutator hσ f hf]
  funext T z
  simp only [Pi.add_apply, potentialMul, Pi.sub_apply, smul_sub]
  abel

/-- Functions applied to a field raising a filtration raise it. -/
theorem contract_diff_apply_mem {F : S.Point → ℂ} (P : MixedFactorization S F)
    {Φ : ℕ → Submodule ℂ P.carrier}
    (hraise : ∀ T : Finset (Root n 2), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, P.diff T z w ∈ Φ (k + 1))
    (U : Finset (Root n 2)) (z : S.Point) (k : ℕ) :
    ∀ w ∈ Φ k, γ.contract P.diff U z w ∈ Φ (k + 1) := by
  intro w hw
  rw [contract, Finset.sum_apply, Finset.sum_apply, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [potentialMul, Forms.int, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  split_ifs
  · exact Submodule.zero_mem _
  · rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hraise _ (Finset.insert_ne_empty _ _) z k w hw)

/-! ### The projection -/

/-- A weight vector without Euler derivative is the one through its value on the section. -/
theorem apply_eq_of_eulerMap_eq_zero {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ) {σ : W →ₗ[ℂ] W}
    {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ} {e : Fin n → ℤ}
    (he : ∀ c : Fin n → ℂˣ, χ ((fun k => if k = 0 then c else 1, 1, 1), 1) = ∏ i, c i ^ e i)
    {m : Finset (Root n 2) → S.Point → W} (hm : IsWeightForm ρ σ χ m) {T : Finset (Root n 2)}
    (hT : ∀ a ∈ T, a.copy = 1) {f : S.regularModule W} (hfT : f.1 = m T)
    (hf : γ.eulerMap hρ f = 0) (z : S.Point) :
    m T z = γ.diagonalMonomial e z • ρ (γ.move z)⁻¹ (m T (γ.retract z)) := by
  set q := γ.diagonalPoint z
  set d := γ.diagonal z
  let s : StrongGroup G n 2 := ((γ.frame q)⁻¹, fun k => if k = 0 then d else 1, 1, 1)
  have hs : strongIncl G n 2 s = γ.move q := by
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    fin_cases k
    · show borelDiag d = γ.back q
      rw [γ.back_diagonalPoint]
    · show borelDiag (1 : Fin n → ℂˣ) = 1
      exact map_one borelDiag
  have hw : monomialWeight G T s = 1 := by
    rw [monomialWeight, MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one fun a ha => by simp [rootWeight, s, hT a ha]
  have h1 := congrFun (congrFun (hm.1 s) T) (γ.retract z)
  simp only [formRep, Pi.smul_apply, mapRep_apply, hw, Units.val_one, one_smul, hs] at h1
  rw [← γ.retract_diagonalPoint z,
    show (γ.move q)⁻¹ • γ.retract q = q from inv_smul_smul (γ.move q) q,
    γ.retract_diagonalPoint z] at h1
  have h2 := γ.apply_diagonalPoint_of_eulerMap_eq_zero hρ hf z
  rw [hfT] at h2
  have h3 : (χ (s.2, 1) : ℂ) = γ.diagonalMonomial e z := by
    show (χ ((fun k => if k = 0 then d else 1, 1, 1), 1) : ℂ) = _
    rw [he, Units.coe_prod, diagonalMonomial]
    simp [d, Units.val_zpow_eq_zpow_val]
  rw [show ρ (γ.move q) (m T q) = ρ (γ.move z) (m T z) from h2, h3] at h1
  rw [← map_smul, ← h1, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply]

/-- The kernel of the Euler operator contains the maps through the section. -/
theorem IsSection.eulerMap_liftPull (hψ : γ.IsSection ψ) {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ) (e : Fin n → ℤ)
    (x : Finset (Root n 2) → S.regularModule W) (T : Finset (Root n 2)) :
    γ.eulerMap hρ (hψ.liftPull hρ e x T) = 0 := by
  have key : ∀ g ∈ regularMaps S'.ring W, ∀ f : S.regularModule W,
      (∀ z, f.1 z = γ.diagonalMonomial e z • ρ (γ.move z)⁻¹ (g (hψ.sectionPoint z))) →
        γ.eulerMap hρ f = 0 := by
    intro g hg
    refine (regularMaps_induction (P := fun g : S'.Point → W => g ∈ regularMaps S'.ring W ∧
      ∀ f : S.regularModule W,
        (∀ z, f.1 z = γ.diagonalMonomial e z • ρ (γ.move z)⁻¹ (g (hψ.sectionPoint z))) →
          γ.eulerMap hρ f = 0) hg (fun a ha v => ⟨smul_vec_mem_regularMaps ha v, fun f hf => ?_⟩)
      fun g₁ g₂ h₁ h₂ => ⟨add_mem h₁.1 h₂.1, fun f hf => ?_⟩).2
    · let a' : S.ring := ⟨fun z => a (hψ.sectionPoint z), hψ.comp_sectionPoint_mem ha⟩
      let c : S.ring := ⟨γ.diagonalMonomial e, diagonalMonomial_mem e⟩
      have ha' : a' ∈ unipotentFixed := fun b _ z => by
        show a (hψ.sectionPoint _) = a (hψ.sectionPoint z)
        congr 1
        refine hψ.injective ?_
        rw [hψ.toFun_sectionPoint, hψ.toFun_sectionPoint, γ.retract_firstCopy]
      rw [show f = (c * a') • γ.transportMap hρ v from Subtype.ext (funext fun z => by
          rw [hf z, map_smul, smul_smul]
          rfl),
        γ.eulerMap_smul_transportMap, γ.euler_eq_zero_of_mem_adjoin (mul_mem
          (Algebra.subset_adjoin (diagonalMonomial_mem_unipotentFixed e))
          (Algebra.subset_adjoin ha')), zero_smul]
    · have hreg : ∀ g ∈ regularMaps S'.ring W, (fun z => γ.diagonalMonomial e z •
          ρ (γ.move z)⁻¹ (g (hψ.sectionPoint z))) ∈ regularMaps S.ring W := fun g hg =>
        smul_mem_regularMaps (diagonalMonomial_mem e) (γ.twist_mem hρ
          (comp_mem_regularMaps hψ.sectionPoint (fun _ => hψ.comp_sectionPoint_mem) hg))
      rw [show f = ⟨_, hreg g₁ h₁.1⟩ + ⟨_, hreg g₂ h₂.1⟩ from Subtype.ext (funext fun z => by
          rw [hf z, Pi.add_apply, map_add, smul_add]
          rfl), map_add, h₁.2 _ fun z => rfl, h₂.2 _ fun z => rfl, add_zero]
  by_cases hT : ∀ a ∈ T, a.copy = 1
  · exact key _ (ψ.pull_mem_cochains (valueForm_mem_cochains x) (T.image ψ.rootMap)) _
      fun z => (hψ.lift_apply e _ T z).trans (if_pos hT)
  · rw [show hψ.liftPull hρ e x T = 0 from
      Subtype.ext (funext fun z => (hψ.lift_apply e _ T z).trans (if_neg hT)), map_zero]

/-- Restriction and lift keep the filtration lowered by the generators of the second copy. -/
theorem IsSection.liftPull_mem_valuesIn (hψ : γ.IsSection ψ) {W : Type} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ)
    (e : Fin n → ℤ) {Φ : ℕ → Submodule ℂ W} (hanti : Antitone Φ)
    (hrep : ∀ k h, ∀ w ∈ Φ k, ρ h w ∈ Φ k) (j : ℕ)
    (x : Finset (Root n 2) → S.regularModule W)
    (hx : ∀ T, x T ∈ valuesIn (Φ (j - secondCount T))) (T : Finset (Root n 2)) :
    hψ.liftPull hρ e x T ∈ valuesIn (Φ (j - secondCount T)) := by
  refine mem_valuesIn.2 fun z => ?_
  show hψ.lift ρ e (ψ.pull (valueForm S W x)) T z ∈ _
  rw [hψ.lift_apply]
  split_ifs with hT
  swap
  · exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ (hrep _ _ _ ?_)
  rw [Forms.reindex_apply]
  refine Submodule.sum_mem _ fun A _ => ?_
  by_cases hA : Forms.reindexCoeff ψ.rootMap A (T.image ψ.rootMap) = 0
  · rw [hA, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ (hanti (Nat.sub_le_sub_left ?_ j) (mem_valuesIn.1 (hx A) _))
  calc secondCount A ≤ A.card := Finset.card_filter_le _ _
    _ = T.card := by
      rw [← (Forms.eq_image_of_reindexCoeff_ne_zero _ hA).2,
        Finset.card_image_of_injOn (IsSection.rootMap_injOn hT).injOn]
    _ = secondCount T := by rw [secondCount, Finset.filter_true_of_mem hT]

/-- The weight forms with values in regular maps. -/
def weightSubmodule {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n 2) W) (σ : W →ₗ[ℂ] W)
    (χ : ScaledTorus n 2 × ℤˣ →* ℂˣ) :
    Submodule ℂ (Finset (Root n 2) → S.regularModule W) where
  carrier := {x | IsWeightForm ρ σ χ (valueForm S W x)}
  add_mem' {x y} hx hy := by
    refine ⟨fun s => ?_, ?_⟩
    · rw [map_add, formRep_add, hx.1, hy.1, smul_add]
    · rw [map_add, Forms.totalSign_add, hx.2, hy.2, smul_add]
  zero_mem' := ⟨fun s => by rw [map_zero, smul_zero]; exact funext fun T => by simp [formRep],
    by rw [map_zero, smul_zero]; exact funext fun T => funext fun z => by simp [Forms.totalSign]⟩
  smul_mem' c x hx := by
    refine ⟨fun s => ?_, ?_⟩
    · rw [LinearMap.map_smul, formRep_smul, hx.1, smul_comm]
    · rw [LinearMap.map_smul, smul_comm _ c, ← hx.2]
      funext T z
      simp [Forms.totalSign, smul_comm c]

omit γ ψ in
/-- The total operator lowers weights by that of the differential. -/
theorem isWeightForm_total {F : S.Point → ℂ} (P : MixedFactorization S F)
    {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ} {m : Finset (Root n 2) → S.Point → P.carrier}
    (hmc : m ∈ S.cochains P.carrier) (hm : IsWeightForm P.rep P.sign χ m) :
    IsWeightForm P.rep P.sign (χ * (degreeCharacter n 2 (-1))⁻¹) (P.total m) := by
  refine ⟨fun s => ?_, ?_⟩
  · have e₁ := ceOn_formRep s P.rational Finset.univ hmc
    have e₂ := act_formRep s P.sign_sign P.homogeneous m
    rw [hm.1 s, ceOn_smul P.rational _ hmc] at e₁
    rw [hm.1 s, act_smul, zpow_one] at e₂
    simp only [EquivariantFactorization.total, totalOp, ce, formRep_add]
    rw [show (χ * (degreeCharacter n 2 (-1))⁻¹) (s.2, 1) = χ (s.2, 1) * s.2.2.2⁻¹ by
        simp [degreeCharacter], Units.val_mul, smul_add, mul_comm, mul_smul, mul_smul, e₁, e₂,
      smul_smul, smul_smul, Units.inv_mul, one_smul, one_smul]
  · rw [P.totalSign_total hmc, hm.2]
    simp only [EquivariantFactorization.total, totalOp, ce, ceOn_smul P.rational _ hmc, act_smul,
      ← smul_add, ← neg_smul]
    congr 1
    simp [degreeCharacter]

theorem IsSection.liftPull_eq_zero_iff (hψ : γ.IsSection ψ) {W : Type} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ)
    (e : Fin n → ℤ) (x : Finset (Root n 2) → S.regularModule W) :
    hψ.liftPull hρ e x = 0 ↔ ψ.pull (valueForm S W x) = 0 := by
  refine ⟨fun h => ?_, fun h => valueForm_injective ?_⟩
  · have h1 := congrArg (fun y => ψ.pull (valueForm S W y)) h
    simp only [map_zero] at h1
    rwa [hψ.valueForm_liftPull, hψ.pull_lift] at h1
  · rw [hψ.valueForm_liftPull, h, map_zero, map_zero]

/-- The total operator keeps the weight forms that restrict to zero. -/
theorem pull_totalEnd {F : S.Point → ℂ}
    (P : MixedFactorization S F) {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ}
    {x : Finset (Root n 2) → S.regularModule P.carrier}
    (hx : IsWeightForm P.rep P.sign χ (valueForm S P.carrier x))
    (hx0 : ψ.pull (valueForm S P.carrier x) = 0) :
    ψ.pull (valueForm S P.carrier (totalEnd P x)) = 0 := by
  rw [valueForm_totalEnd, ← ψ.totalOp_pull P (ψ.isRationalRep_pullRep P.rational)
    (fun _ _ _ => rfl) rfl (valueForm_mem_cochains x) (IsSection.isRootFixed hx), hx0, totalOp,
    ce, ceOn_zero (ψ.isRationalRep_pullRep P.rational), act_zero, add_zero]

/-- The anticommutator of the total operator with the contraction. -/
def anticommutator (γ : FreeSlice S) {F : S.Point → ℂ} (P : MixedFactorization S F) :
    Module.End ℂ (Finset (Root n 2) → S.regularModule P.carrier) :=
  totalEnd P * contractForms γ.contractionOp + contractForms γ.contractionOp * totalEnd P

/-- The Euler operator plus the weight of the generators of the first copy. -/
def eulerEnd (γ : FreeSlice S) {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ) :
    Module.End ℂ (Finset (Root n 2) → S.regularModule W) :=
  LinearMap.pi fun T => (γ.eulerMap hρ + firstWeight T • 1) ∘ₗ LinearMap.proj T

theorem eulerEnd_apply {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ)
    (x : Finset (Root n 2) → S.regularModule W) (T : Finset (Root n 2)) :
    γ.eulerEnd hρ x T = γ.eulerMap hρ (x T) + firstWeight T • x T :=
  rfl

/-- The forms with values in the steps of a filtration lowered by the number of generators of the
second copy. -/
def loweredFiltration {W : Type} [AddCommGroup W] [Module ℂ W] (Φ : ℕ → Submodule ℂ W) (j : ℕ) :
    Submodule ℂ (Finset (Root n 2) → S.regularModule W) where
  carrier := {x | ∀ T, x T ∈ valuesIn (Φ (j - secondCount T))}
  add_mem' hx hy T := add_mem (hx T) (hy T)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hx T := Submodule.smul_mem _ c (hx T)

/-- A weight form killed by the Euler operator and the weights is a lift. -/
theorem IsSection.liftPull_eq_self (hψ : γ.IsSection ψ) {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ) {σ : W →ₗ[ℂ] W}
    {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ} {e : Fin n → ℤ}
    (he : ∀ c : Fin n → ℂˣ, χ ((fun k => if k = 0 then c else 1, 1, 1), 1) = ∏ i, c i ^ e i)
    {x : Finset (Root n 2) → S.regularModule W} (hx : x ∈ weightSubmodule ρ σ χ)
    (hx0 : γ.eulerEnd hρ x = 0) : hψ.liftPull hρ e x = x := by
  have hzero : ∀ A : Finset (Root n 2), (¬∀ a ∈ A, a.copy = 1) → x A = 0 := fun A hA => by
    obtain ⟨π, J, -, hJL, -, hπ, -, -⟩ := γ.exists_eulerMap_inverse hρ (firstWeight A)
    have h1 := LinearMap.congr_fun hJL (x A)
    rw [Module.End.mul_apply, show (γ.eulerMap hρ + firstWeight A • 1) (x A) = 0 from
      congrFun hx0 A, map_zero, hπ (firstWeight_ne_zero hA), sub_zero, Module.End.one_apply] at h1
    exact h1.symm
  refine funext fun T => Subtype.ext (funext fun z => ?_)
  show hψ.lift ρ e (ψ.pull (valueForm S W x)) T z = (x T).1 z
  rw [hψ.lift_apply]
  split_ifs with hT
  swap
  · rw [hzero T hT]
    rfl
  have hf : γ.eulerMap hρ (x T) = 0 := by
    have h1 := congrFun hx0 T
    rwa [eulerEnd_apply, firstWeight_eq_zero hT, zero_smul, add_zero] at h1
  refine Eq.trans ?_ (apply_eq_of_eulerMap_eq_zero hρ he hx hT (f := x T) rfl hf z).symm
  congr 2
  rw [Forms.reindex_apply, hψ.toFun_sectionPoint, Finset.sum_eq_single T (fun A _ hA => ?_)
    fun h => absurd (Finset.mem_univ T) h, Forms.reindexCoeff_image (IsSection.rootMap_injOn hT),
    one_smul]
  by_cases hc : Forms.reindexCoeff ψ.rootMap A (T.image ψ.rootMap) = 0
  · rw [hc, zero_smul]
  by_cases hA1 : ∀ a ∈ A, a.copy = 1
  · refine absurd ?_ hA
    have hid : ∀ B : Finset (Root n 2), (∀ a ∈ B, a.copy = 1) →
        (B.image ψ.rootMap).image (fun a => a.moveTo (1 : Fin 2)) = B := fun B hB => by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := B)]
      exact Finset.image_congr fun a ha => Root.ext (hB a ha).symm rfl rfl
    rw [← hid A hA1, ← (Forms.eq_image_of_reindexCoeff_ne_zero _ hc).1, hid T hT]
  · show _ • (x A).1 _ = 0
    rw [hzero A hA1]
    exact smul_zero _

/-- The anticommutator, on a monomial. -/
theorem valueForm_anticommutator {F : S.Point → ℂ} (P : MixedFactorization S F)
    (x : Finset (Root n 2) → S.regularModule P.carrier) :
    valueForm S P.carrier (γ.anticommutator P x) =
      valueForm S P.carrier (rootDifferential (lieMap P.rational) (contractForms γ.contractionOp x)
          + contractForms γ.contractionOp (rootDifferential (lieMap P.rational) x)) +
        S.act P.sign P.sign (γ.contract P.diff) (valueForm S P.carrier x) := by
  have hadd : ∀ a b : Finset (Root n 2) → S.Point → P.carrier,
      γ.contract (a + b) = γ.contract a + γ.contract b := fun a b => by
    simp only [contract, Forms.int_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => funext fun U => funext fun w => smul_add _ _ _
  rw [← act_contract_add P.sign_sign P.diff P.homogeneous.parity]
  simp only [anticommutator, LinearMap.add_apply, Module.End.mul_apply, map_add,
    valueForm_totalEnd, γ.valueForm_contractForms, EquivariantFactorization.total, totalOp,
    valueForm_rootDifferential P.rational, hadd]
  abel

/-- The anticommutator is the Euler operator up to operators raising the lowered filtration. -/
theorem anticommutator_sub_mem {F : S.Point → ℂ} (P : MixedFactorization S F)
    {Φ : ℕ → Submodule ℂ P.carrier} (hanti : Antitone Φ)
    (hsign : ∀ k, ∀ w ∈ Φ k, P.sign w ∈ Φ k)
    (hraise : ∀ T : Finset (Root n 2), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, P.diff T z w ∈ Φ (k + 1))
    (j : ℕ) {x : Finset (Root n 2) → S.regularModule P.carrier}
    (hx : x ∈ loweredFiltration Φ j) :
    γ.anticommutator P x - γ.eulerEnd P.rational x ∈ loweredFiltration Φ (j + 1) := by
  intro T
  refine mem_valuesIn.2 fun z => ?_
  set R := ∑ b : Root n 2, if b.copy = 0 then (0 : S.regularModule P.carrier) else
    ∑ c : Root n 1, S.rootDerivation b (γ.contraction c) •
      formsExt b (formsInt (c.moveTo 0) x) T with hR
  have h1 : rootDifferential (lieMap P.rational) (contractForms γ.contractionOp x) T +
      contractForms γ.contractionOp (rootDifferential (lieMap P.rational) x) T =
      γ.eulerEnd P.rational x T + R :=
    (γ.rootDifferential_contractForms_apply P.rational x T).trans (by rw [eulerEnd_apply])
  have hdec : ((γ.anticommutator P x - γ.eulerEnd P.rational x) T).1 z =
      R.1 z + S.act P.sign P.sign (γ.contract P.diff) (valueForm S P.carrier x) T z := by
    have h2 := congrFun (congrFun (γ.valueForm_anticommutator P x) T) z
    rw [Pi.add_apply, Pi.add_apply, valueForm_apply, valueForm_apply, Pi.add_apply, h1] at h2
    rw [Pi.sub_apply, Submodule.coe_sub, Pi.sub_apply, h2, Submodule.coe_add, Pi.add_apply]
    abel
  rw [hdec]
  refine add_mem ?_ ?_
  · rw [hR]
    simp only [Submodule.coe_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun b _ => ?_
    split_ifs with hb
    · exact Submodule.zero_mem _
    simp only [Submodule.coe_sum, Finset.sum_apply, coe_smul_regularModule]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    show (if b ∈ T then Forms.shuffle {b} (T.erase b) •
      formsInt (c.moveTo 0) x (T.erase b) else (0 : S.regularModule P.carrier)).1 z ∈ _
    split_ifs with hbT
    swap
    · exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    show (if c.moveTo 0 ∈ T.erase b then (0 : S.regularModule P.carrier) else
      Forms.shuffle {c.moveTo 0} (T.erase b) • x (insert (c.moveTo 0) (T.erase b))).1 z ∈ _
    split_ifs with hcT
    · exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ (hanti ?_ (mem_valuesIn.1 (hx _) z))
    have hb1 : b.copy = 1 := Fin.ext (by omega)
    have hcard : secondCount (insert (c.moveTo 0) (T.erase b)) + 1 = secondCount T := by
      rw [secondCount, secondCount, Finset.filter_insert,
        if_neg (show ¬((0 : Fin 2) = 1) by decide), Finset.filter_erase, Finset.card_erase_add_one]
      exact Finset.mem_filter.2 ⟨hbT, hb1⟩
    omega
  · rw [act, Forms.mul]
    refine Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ ?_
    refine hanti (show j + 1 - secondCount T ≤ j - secondCount (T \ U) + 1 by
      have : secondCount (T \ U) ≤ secondCount T :=
        Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      omega) ?_
    exact conjParity_pow_apply_mem (hsign _) (hsign _)
      (contract_diff_apply_mem P hraise U z _) _ _ (mem_valuesIn.1 (hx _) z)

theorem mem_loweredFiltration_zero {W : Type} [AddCommGroup W] [Module ℂ W]
    {Φ : ℕ → Submodule ℂ W} (hΦ0 : Φ 0 = ⊤) (x : Finset (Root n 2) → S.regularModule W) :
    x ∈ loweredFiltration Φ 0 := fun T => mem_valuesIn.2 fun z => by
  rw [Nat.zero_sub, hΦ0]
  exact Submodule.mem_top

theorem loweredFiltration_eq_bot {W : Type} [AddCommGroup W] [Module ℂ W]
    {Φ : ℕ → Submodule ℂ W} (hanti : Antitone Φ) {N : ℕ} (hΦN : Φ N = ⊥) :
    loweredFiltration (S := S) Φ (N + Fintype.card (Root n 2)) = ⊥ :=
  eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℂ).2 (funext fun T => Subtype.ext (funext fun z => by
    have hle : secondCount T ≤ Fintype.card (Root n 2) := Finset.card_le_univ _
    have h1 := hanti (show N ≤ N + Fintype.card (Root n 2) - secondCount T by omega)
      (mem_valuesIn.1 (hx T) z)
    rw [hΦN] at h1
    exact (Submodule.mem_bot ℂ).1 h1))

/-- The anticommutator keeps weights. -/
theorem anticommutator_mem_weightSubmodule {F : S.Point → ℂ} (P : MixedFactorization S F)
    {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ} {x : Finset (Root n 2) → S.regularModule P.carrier}
    (hx : x ∈ weightSubmodule P.rep P.sign χ) :
    γ.anticommutator P x ∈ weightSubmodule P.rep P.sign χ := by
  have h1 := isWeightForm_total P (γ.contract_mem_cochains (valueForm_mem_cochains x))
    (γ.isWeightForm_contract hx)
  have h2 := γ.isWeightForm_contract (isWeightForm_total P (valueForm_mem_cochains x) hx)
  rw [show χ * degreeCharacter n 2 (-1) * (degreeCharacter n 2 (-1))⁻¹ = χ from
      MonoidHom.ext fun s => by simp,
    ← γ.valueForm_contractForms, ← valueForm_totalEnd] at h1
  rw [show χ * (degreeCharacter n 2 (-1))⁻¹ * degreeCharacter n 2 (-1) = χ from
      MonoidHom.ext fun s => by simp,
    ← valueForm_totalEnd, ← γ.valueForm_contractForms] at h2
  rw [anticommutator, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply]
  exact Submodule.add_mem _ h1 h2

/-- Operators commuting with the strongly acting group and the parity keep weights. -/
theorem componentwise_mem_weightSubmodule {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n 2) W} {σ : W →ₗ[ℂ] W}
    {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ}
    (A : Finset (Root n 2) → Module.End ℂ (S.regularModule W))
    (hA : ∀ T s, Commute (strongMap S ρ s) (A T)) (hA' : ∀ T, Commute (signMap S σ) (A T))
    {x : Finset (Root n 2) → S.regularModule W} (hx : x ∈ weightSubmodule ρ σ χ) :
    (fun T => A T (x T)) ∈ weightSubmodule ρ σ χ :=
  isWeightForm_componentwise hx hA hA'

/-- Restriction and lift keep weights. -/
theorem IsSection.liftPull_mem_weightSubmodule (hψ : γ.IsSection ψ) {W : Type} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ)
    {σ : W →ₗ[ℂ] W} (hσ : ∀ h w, σ (ρ h w) = ρ h (σ w)) {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ}
    {e : Fin n → ℤ}
    (he : ∀ c : Fin n → ℂˣ, χ ((fun k => if k = 0 then c else 1, 1, 1), 1) = ∏ i, c i ^ e i)
    {x : Finset (Root n 2) → S.regularModule W} (hx : x ∈ weightSubmodule ρ σ χ) :
    hψ.liftPull hρ e x ∈ weightSubmodule ρ σ χ := by
  have hm : IsWeightForm ρ σ χ (valueForm S W x) := hx
  have h := hψ.isWeightForm_lift (ρ := ρ) he hσ (IsSection.isWeightForm_pull (ψ := ψ) hm)
  rw [← hψ.valueForm_liftPull hρ] at h
  exact h

/-- Restriction and lift kill the anticommutator. -/
theorem IsSection.liftPull_anticommutator (hψ : γ.IsSection ψ) {F : S.Point → ℂ}
    (P : MixedFactorization S F) (e : Fin n → ℤ) {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ}
    {x : Finset (Root n 2) → S.regularModule P.carrier}
    (hx : x ∈ weightSubmodule P.rep P.sign χ) :
    hψ.liftPull P.rational e (γ.anticommutator P x) = 0 := by
  refine (hψ.liftPull_eq_zero_iff P.rational e _).2 ?_
  rw [anticommutator, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, map_add,
    map_add]
  have h1 := γ.isWeightForm_contract hx
  have h2 := hψ.pull_contract (γ := γ) (valueForm S P.carrier x)
  rw [← γ.valueForm_contractForms] at h1 h2
  rw [pull_totalEnd (ψ := ψ) P h1 h2, γ.valueForm_contractForms, hψ.pull_contract, add_zero]

/-- The Euler operator kills lifts. -/
theorem IsSection.eulerEnd_liftPull (hψ : γ.IsSection ψ) {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n 2) W} (hρ : IsRationalRep R₀ ρ) (e : Fin n → ℤ)
    (x : Finset (Root n 2) → S.regularModule W) :
    γ.eulerEnd hρ (hψ.liftPull hρ e x) = 0 := funext fun T => by
  rw [eulerEnd_apply, hψ.eulerMap_liftPull, zero_add]
  by_cases hT : ∀ a ∈ T, a.copy = 1
  · rw [firstWeight_eq_zero hT, zero_smul]
    rfl
  · rw [show hψ.liftPull hρ e x T = 0 from
      Subtype.ext (funext fun z => (hψ.lift_apply e _ T z).trans (if_neg hT)), smul_zero]
    rfl

/-- The anticommutator is inverted outside the image of restriction and lift, up to a filtration,
on the weight forms of a weight that is monomial on the torus of the first copy. -/
theorem IsSection.exists_inverseUpTo (hψ : γ.IsSection ψ) {F : S.Point → ℂ}
    (P : MixedFactorization S F) {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ} {e : Fin n → ℤ}
    (he : ∀ c : Fin n → ℂˣ, χ ((fun k => if k = 0 then c else 1, 1, 1), 1) = ∏ i, c i ^ e i) :
    ∃ E J Γ N, Perturbation.InverseUpTo (γ.anticommutator P) E J (hψ.liftPull P.rational e)
      (weightSubmodule P.rep P.sign χ) Γ N := by
  obtain ⟨N₀, Φ, hΦ0, hΦN, hanti, hrep, hsign, hraise⟩ := P.filtered
  choose π J hLπ hJL hLJ hπ hcomm hJval using γ.exists_eulerMap_inverse P.rational
  let J' : Module.End ℂ (Finset (Root n 2) → S.regularModule P.carrier) :=
    LinearMap.pi fun T => J (firstWeight T) ∘ₗ LinearMap.proj T
  have hπfix : ∀ x ∈ weightSubmodule P.rep P.sign χ,
      hψ.liftPull P.rational e (fun T => π (firstWeight T) (x T)) =
        fun T => π (firstWeight T) (x T) := fun x hx => by
    refine hψ.liftPull_eq_self P.rational (σ := P.sign) (χ := χ) he
      (componentwise_mem_weightSubmodule (fun T => π (firstWeight T))
        (fun T t => (hcomm _ _ (γ.commute_strongMap_eulerMap P.rational t)).1)
        (fun T => (hcomm _ _ (γ.commute_signMap_eulerMap P.rational P.sign_rep)).1) hx) ?_
    exact funext fun T => LinearMap.congr_fun (hLπ _) (x T)
  refine ⟨γ.eulerEnd P.rational, J', loweredFiltration Φ, N₀ + Fintype.card (Root n 2), ?_⟩
  exact
    { top := fun x _ => mem_loweredFiltration_zero hΦ0 x
      bot := loweredFiltration_eq_bot hanti hΦN
      map_L := fun x hx => anticommutator_mem_weightSubmodule P hx
      map_J := fun x hx => componentwise_mem_weightSubmodule (fun T => J (firstWeight T))
        (fun T t => (hcomm _ _ (γ.commute_strongMap_eulerMap P.rational t)).2)
        (fun T => (hcomm _ _ (γ.commute_signMap_eulerMap P.rational P.sign_rep)).2) hx
      map_Q := fun x hx => hψ.liftPull_mem_weightSubmodule P.rational P.sign_rep he hx
      Q_Q := fun x => valueForm_injective (by
        rw [hψ.valueForm_liftPull, hψ.valueForm_liftPull, hψ.pull_lift])
      Q_L := fun x hx => hψ.liftPull_anticommutator P e hx
      E_Q := fun x _ => hψ.eulerEnd_liftPull P.rational e x
      E_J := fun x hx => by
        have e1 : x - γ.eulerEnd P.rational (J' x) = fun T => π (firstWeight T) (x T) :=
          funext fun T => by
            show x T - (γ.eulerMap P.rational + firstWeight T • 1) (J (firstWeight T) (x T)) = _
            rw [← Module.End.mul_apply, hLJ, LinearMap.sub_apply, Module.End.one_apply,
              sub_sub_self]
        rw [e1, hπfix x hx]
      J_E := fun x hx => by
        have e1 : x - J' (γ.eulerEnd P.rational x) = fun T => π (firstWeight T) (x T) :=
          funext fun T => by
            show x T - J (firstWeight T) ((γ.eulerMap P.rational + firstWeight T • 1) (x T)) = _
            rw [← Module.End.mul_apply, hJL, LinearMap.sub_apply, Module.End.one_apply,
              sub_sub_self]
        rw [e1, hπfix x hx]
      J_filtration := fun j x hx T => hJval _ _ (hrep _) _ (hx T)
      Q_filtration := fun j x hx T =>
        hψ.liftPull_mem_valuesIn P.rational e hanti hrep j x hx T
      raise := fun j x hx => anticommutator_sub_mem P hanti hsign hraise j hx }

/-- **A cycle that restricts to zero on the section is a boundary**, in every weight that is
monomial on the torus of the first copy. -/
theorem IsSection.exists_total_eq (hψ : γ.IsSection ψ)
    (P : MixedFactorization S fun _ => 0) {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ} {e : Fin n → ℤ}
    (he : ∀ c : Fin n → ℂˣ, χ ((fun k => if k = 0 then c else 1, 1, 1), 1) = ∏ i, c i ^ e i)
    {m : Finset (Root n 2) → S.Point → P.carrier} (hmc : m ∈ S.cochains P.carrier)
    (hm : IsWeightForm P.rep P.sign χ m) (h0 : ψ.pull m = 0) (hd : P.total m = 0) :
    ∃ y ∈ S.cochains P.carrier, IsWeightForm P.rep P.sign (χ * degreeCharacter n 2 (-1)) y ∧
      ψ.pull y = 0 ∧ P.total y = m := by
  let x : Finset (Root n 2) → S.regularModule P.carrier := fun T => ⟨m T, hmc T⟩
  let T₀ := totalEnd P
  let K : Module.End ℂ (Finset (Root n 2) → S.regularModule P.carrier) :=
    contractForms γ.contractionOp
  have hTT : ∀ x, T₀ (T₀ x) = 0 := fun x => valueForm_injective
    ((P.total_total _ (valueForm_mem_cochains x)).trans
      (funext fun T => funext fun z => zero_smul ℂ _))
  have hLT : ∀ x, γ.anticommutator P (T₀ x) = T₀ (γ.anticommutator P x) := fun x => by
    simp only [anticommutator, LinearMap.add_apply, Module.End.mul_apply, map_add, T₀, hTT,
      map_zero, zero_add, add_zero]
  have hQ0 : ∀ x, hψ.liftPull P.rational e x = 0 ↔ ψ.pull (valueForm S P.carrier x) = 0 :=
    hψ.liftPull_eq_zero_iff P.rational e
  obtain ⟨E₁, J₁, Γ₁, N₁, data⟩ := hψ.exists_inverseUpTo P he
  obtain ⟨y, hyP, hyQ, hyL⟩ := data.exists_apply_eq (x := x) hm ((hQ0 x).2 h0)
  have hTx : T₀ x = 0 := valueForm_injective (hd.trans (map_zero _).symm)
  have hTy : T₀ y = 0 := by
    have he' : ∀ c : Fin n → ℂˣ, (χ * (degreeCharacter n 2 (-1))⁻¹)
        ((fun k => if k = 0 then c else 1, 1, 1), 1) = ∏ i, c i ^ e i := fun c => by
      simp [degreeCharacter, he]
    obtain ⟨E₂, J₂, Γ₂, N₂, data'⟩ := hψ.exists_inverseUpTo P he'
    refine data'.eq_zero_of_apply_eq_zero (isWeightForm_total P (valueForm_mem_cochains y) hyP)
      ((hQ0 _).2 ?_) (by rw [hLT, hyL, hTx])
    exact pull_totalEnd (ψ := ψ) P hyP ((hQ0 y).1 hyQ)
  have hyP' : IsWeightForm P.rep P.sign (χ * degreeCharacter n 2 (-1))
      (γ.contract (valueForm S P.carrier y)) := γ.isWeightForm_contract hyP
  refine ⟨valueForm S P.carrier (K y), valueForm_mem_cochains _, ?_, ?_, ?_⟩
  · rwa [γ.valueForm_contractForms]
  · rw [γ.valueForm_contractForms, hψ.pull_contract]
  rw [← valueForm_totalEnd, show totalEnd P (K y) = x by
    rw [← hyL]
    simp only [anticommutator, LinearMap.add_apply, Module.End.mul_apply]
    rw [show totalEnd P y = 0 from hTy, map_zero, add_zero]]
  rfl

end MatrixFactorization.BorelSpace.FreeSlice
