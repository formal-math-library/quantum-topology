import Canon.AlgebraicGeometry.Shimura.Siegel.HodgeStructure
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section

open CategoryTheory Limits TensorProduct TopologicalSpace Opposite HodgeStructure
open scoped Manifold
open LinearMap (BilinForm)

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace NT.Witnesses.AlgebraicGeometry.Shimura.Siegel.HodgeStructure

section Helpers

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ × ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
  have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [he]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
  simp [Units.smul_def]

/-- `h(z)` acts on `V^{p,q}` by `z^{-p} z̄^{-q}`. -/
theorem hodgeAction_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z : ℂ) ^ (-p) * (starRingEnd ℂ z) ^ (-q)) • x := by
  rw [show h.hodgeAction z = h.hodgeActionC (z, Units.map (starRingEnd ℂ : ℂ →* ℂ) z) from rfl,
    hodgeActionC_apply_of_mem h _ hx]
  rfl

/-- The components of the structure pure of type `(k, k)`. -/
theorem pureOfType_component (k : ℤ) (pq : ℤ × ℤ) :
    (pureOfType R V k).component pq = if pq = (k, k) then ⊤ else ⊥ := rfl

/-- The Weil operator `C = h(i)` of the structure pure of type `(k, k)` is the identity. -/
theorem pureOfType_hodgeAction_I (k : ℤ) (x : ℂ ⊗[R] V) :
    ((pureOfType R V k).hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
      Module.End ℂ (ℂ ⊗[R] V)) x = x := by
  rw [hodgeAction_apply_of_mem _ _ (p := k) (q := k)
    (by rw [pureOfType_component, if_pos rfl]; exact Submodule.mem_top)]
  have h1 : (Complex.I : ℂ) ^ (-k) * (starRingEnd ℂ Complex.I) ^ (-k) = 1 := by
    rw [← mul_zpow, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_zpow]
  rw [Units.val_mk0, h1, one_smul]

/-- `F^p` of the structure pure of type `(k, k)`: everything for `p ≤ k`, zero above. -/
theorem filtration_pureOfType (k p : ℤ) :
    (pureOfType R V k).filtration p = if p ≤ k then ⊤ else ⊥ := by
  split_ifs with hp
  · exact eq_top_iff.2 (le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : p ≤ pq.1) =>
      (pureOfType R V k).component pq) (k, k) hp (by rw [pureOfType_component, if_pos rfl]))
  · refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
    have h' : pq ≠ (k, k) := by rintro rfl; exact hp hpq
    rw [pureOfType_component, if_neg h']

/-- The structure pure of type `(k, k)` has weight `2k`. -/
theorem isOfWeight_pureOfType (k : ℤ) : (pureOfType R V k).IsOfWeight (2 * k) := by
  refine eq_top_iff.2 fun v _ => ?_
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
    Submodule.restrictScalars_mem, TensorProduct.mk_apply]
  exact Submodule.mem_iSup_of_mem (k, k) (Submodule.mem_iSup_of_mem (show k + k = 2 * k by omega)
    (by rw [pureOfType_component, if_pos rfl]; exact Submodule.mem_top))

end Helpers

/-- `ℂ ⊗_ℚ ℚ² ≅ ℂ²`. -/
abbrev eC : ℂ ⊗[ℚ] (Fin 2 → ℚ) ≃ₗ[ℂ] (Fin 2 → ℂ) := TensorProduct.piScalarRight ℚ ℂ ℂ (Fin 2)

/-- `eC (z ⊗ v) = (v₀ z, v₁ z)`. -/
theorem eC_tmul (z : ℂ) (v : Fin 2 → ℚ) : eC (z ⊗ₜ v) = fun i => (v i : ℂ) * z := by
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  funext i; rw [Rat.smul_def]

/-- Under `eC`, conjugation on `ℂ ⊗_ℚ ℚ²` is coordinatewise complex conjugation. -/
theorem eC_complexConj (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) (i : Fin 2) :
    eC (TensorProduct.complexConj ℚ (Fin 2 → ℚ) x) i = starRingEnd ℂ (eC x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    simp only [TensorProduct.complexConj, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
      AlgEquiv.restrictScalars_apply, Complex.conjAe_coe, LinearMap.id_apply, eC_tmul,
      map_mul, map_ratCast]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- `eC (1 ⊗ v) = v`. -/
theorem eC_one_tmul (v : Fin 2 → ℚ) : eC ((1 : ℂ) ⊗ₜ v) = fun i => (v i : ℂ) := by
  rw [eC_tmul]; simp

/-- Two lines `ℂ(1, τ)`, `ℂ(1, σ)` with `τ ≠ σ` are complementary in `ℂ²`. -/
theorem isCompl_lines_of_ne {τ σ : ℂ} (hd : τ - σ ≠ 0) :
    IsCompl (ℂ ∙ ![(1 : ℂ), τ]) (ℂ ∙ ![1, σ]) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
    have h0 := congrFun hb 0
    have h1' := congrFun hb 1
    simp at h0 h1'
    subst h0
    have : b * (τ - σ) = 0 := by rw [mul_sub, h1', sub_self]
    rcases mul_eq_zero.1 this with ha | ha
    · rw [ha, zero_smul]
    · exact absurd ha hd
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    rw [Submodule.mem_sup]
    refine ⟨((y 1 - y 0 * σ) / (τ - σ)) • ![1, τ],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      ((y 0 * τ - y 1) / (τ - σ)) • ![1, σ],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    funext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp; ring

/-- The line `ℂ(1, i)`. -/
def holLine : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := (ℂ ∙ ![1, Complex.I]).comap eC.toLinearMap

/-- The line `ℂ(1, -i)`. -/
def antiLine : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := (ℂ ∙ ![1, -Complex.I]).comap eC.toLinearMap

/-- `ℂ(1, i)` and `ℂ(1, -i)` are complementary in `ℂ ⊗_ℚ ℚ²`. -/
theorem isCompl_holLine_antiLine : IsCompl holLine antiLine :=
  (OrderIso.isCompl_iff (Submodule.orderIsoMapComap eC).symm).1
    (isCompl_lines_of_ne (by rw [sub_neg_eq_add, ← two_mul]; simp))

/-- Membership in `ℂ(1, i)`. -/
theorem mem_holLine_iff (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x ∈ holLine ↔ ∃ c : ℂ, c • ![1, Complex.I] = eC x := by
  change eC x ∈ ℂ ∙ _ ↔ _; exact Submodule.mem_span_singleton

/-- Membership in `ℂ(1, -i)`. -/
theorem mem_antiLine_iff (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x ∈ antiLine ↔ ∃ c : ℂ, c • ![1, -Complex.I] = eC x := by
  change eC x ∈ ℂ ∙ _ ↔ _; exact Submodule.mem_span_singleton

/-- `ℂ(1, i) ≠ 0`. -/
theorem holLine_ne_bot : holLine ≠ ⊥ := by
  intro h
  have hm : eC.symm ![1, Complex.I] ∈ holLine :=
    (mem_holLine_iff _).2 ⟨1, by rw [LinearEquiv.apply_symm_apply, one_smul]⟩
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  simpa using congrFun hm 0

/-- `ℂ(1, -i) ≠ 0`. -/
theorem antiLine_ne_bot : antiLine ≠ ⊥ := by
  intro h
  have hm : eC.symm ![1, -Complex.I] ∈ antiLine :=
    (mem_antiLine_iff _).2 ⟨1, by rw [LinearEquiv.apply_symm_apply, one_smul]⟩
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  simpa using congrFun hm 0

/-- Conjugation carries `ℂ(1, i)` into `ℂ(1, -i)`. -/
theorem conj_mem_antiLine {x} (hx : x ∈ holLine) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) x ∈ antiLine := by
  obtain ⟨c, hc⟩ := (mem_holLine_iff x).1 hx
  refine (mem_antiLine_iff _).2 ⟨starRingEnd ℂ c, funext fun i => ?_⟩
  rw [eC_complexConj, ← hc]
  fin_cases i <;> simp

/-- Conjugation carries `ℂ(1, -i)` into `ℂ(1, i)`. -/
theorem conj_mem_holLine {x} (hx : x ∈ antiLine) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) x ∈ holLine := by
  obtain ⟨c, hc⟩ := (mem_antiLine_iff x).1 hx
  refine (mem_holLine_iff _).2 ⟨starRingEnd ℂ c, funext fun i => ?_⟩
  rw [eC_complexConj, ← hc]
  fin_cases i <;> simp

/-- The components of `H₁`: `V^{-1,0} = ℂ(1, -i)`, `V^{0,-1} = ℂ(1, i)`, zero elsewhere. -/
def h1Component (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  if pq = (-1, 0) then antiLine else if pq = (0, -1) then holLine else ⊥

/-- The components other than `(-1,0)` and `(0,-1)` vanish. -/
theorem h1Component_eq_bot {pq : ℤ × ℤ} (h1 : pq ≠ (-1, 0)) (h2 : pq ≠ (0, -1)) :
    h1Component pq = ⊥ := by
  rw [h1Component, if_neg h1, if_neg h2]

/-- `V^{-1,0} = ℂ(1, -i)`. -/
theorem h1Component_neg_one_zero : h1Component (-1, 0) = antiLine := by simp [h1Component]

/-- `V^{0,-1} = ℂ(1, i)`. -/
theorem h1Component_zero_neg_one : h1Component (0, -1) = holLine := by simp [h1Component]

/-- `ℂ ⊗_ℚ ℚ² = ℂ(1, -i) ⊕ ℂ(1, i)`. -/
theorem isInternal_h1Component : DirectSum.IsInternal h1Component := by
  rw [← DirectSum.isInternal_ne_bot_iff]
  have hi : h1Component (-1, 0) ≠ ⊥ := by rw [h1Component_neg_one_zero]; exact antiLine_ne_bot
  have hj : h1Component (0, -1) ≠ ⊥ := by rw [h1Component_zero_neg_one]; exact holLine_ne_bot
  refine (DirectSum.isInternal_submodule_iff_isCompl _ (i := ⟨(-1, 0), hi⟩) (j := ⟨(0, -1), hj⟩)
    (by simp) ?_).2 ?_
  · ext ⟨k, hk⟩
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq,
      true_iff]
    by_contra hne
    push Not at hne
    exact hk (h1Component_eq_bot hne.1 hne.2)
  · rw [h1Component_neg_one_zero, h1Component_zero_neg_one]
    exact isCompl_holLine_antiLine.symm

/-- The Hodge structure of `H₁(ℂ/ℤ[i], ℚ) = ℚ²`: `V^{-1,0} = ℂ(1, -i)`, `V^{0,-1} = ℂ(1, i)`. -/
def h1Hodge : HodgeStructure ℚ (Fin 2 → ℚ) where
  component := h1Component
  isInternal := isInternal_h1Component
  conj_mem p q x hx := by
    by_cases h1 : (p, q) = ((-1 : ℤ), (0 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [h1Component_neg_one_zero] at hx
      rw [h1Component_zero_neg_one]
      exact conj_mem_holLine hx
    by_cases h2 : (p, q) = ((0 : ℤ), (-1 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rw [h1Component_zero_neg_one] at hx
      rw [h1Component_neg_one_zero]
      exact conj_mem_antiLine hx
    rw [h1Component_eq_bot h1 h2, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _

/-- Every vector lies in the weight-`(-1)` part. -/
theorem top_le_h1WeightNegOne :
    (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) ≤
      ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1), h1Hodge.component pq := by
  rw [← isCompl_holLine_antiLine.sup_eq_top]
  refine sup_le ?_ ?_
  · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1) => h1Hodge.component pq)
      (0, -1) (by norm_num) h1Component_zero_neg_one.ge
  · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1) => h1Hodge.component pq)
      (-1, 0) (by norm_num) h1Component_neg_one_zero.ge

/-- The weight gradation: `ℚ²` in weight `-1`, zero elsewhere. -/
theorem weightComponent_h1Hodge (n : ℤ) :
    h1Hodge.weightComponent n = if n = -1 then ⊤ else ⊥ := by
  split_ifs with hn
  · subst hn
    refine eq_top_iff.2 fun v _ => ?_
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, TensorProduct.mk_apply]
    exact top_le_h1WeightNegOne Submodule.mem_top
  · refine eq_bot_iff.2 fun v hv => ?_
    have hbot : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), h1Hodge.component pq) = ⊥ := by
      refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
      have h1 : pq ≠ (-1, 0) := by rintro rfl; exact hn (by simpa using hpq.symm)
      have h2 : pq ≠ (0, -1) := by rintro rfl; exact hn (by simpa using hpq.symm)
      exact (h1Component_eq_bot h1 h2).le
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, hbot, Submodule.mem_bot, TensorProduct.mk_apply] at hv
    rw [Submodule.mem_bot]
    funext i
    have := congrFun (eC_one_tmul v) i
    rw [hv, map_zero, Pi.zero_apply] at this
    rw [Pi.zero_apply]; exact_mod_cast this.symm

/-- The weight gradation of `h1Hodge` is defined over `ℚ`. -/
theorem isInternal_weightComponent_h1Hodge :
    DirectSum.IsInternal h1Hodge.weightComponent := by
  rw [show h1Hodge.weightComponent = fun j => if j = -1 then ⊤ else ⊥ from
      funext weightComponent_h1Hodge,
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le (-1) (by simp))⟩
  by_cases hi : i = -1
  · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hi ▸ hj])
  · simp [hi]

/-- The Weil operator `C = h(i)` of `h1Hodge` is the rotation `(a, b) ↦ (-b, a)`: it is `i` on
`V^{-1,0} = ℂ(1, -i)` and `-i` on `V^{0,-1} = ℂ(1, i)`. -/
theorem eC_hodgeAction_I_h1Hodge (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    eC ((h1Hodge.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
      Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) x) = ![-(eC x 1), eC x 0] := by
  have hx : x ∈ holLine ⊔ antiLine := by
    rw [isCompl_holLine_antiLine.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have hy' : y ∈ h1Hodge.component (0, -1) := by rwa [← h1Component_zero_neg_one] at hy
  have hz' : z ∈ h1Hodge.component (-1, 0) := by rwa [← h1Component_neg_one_zero] at hz
  obtain ⟨c, hc⟩ := (mem_holLine_iff y).1 hy
  obtain ⟨d, hd⟩ := (mem_antiLine_iff z).1 hz
  rw [map_add, hodgeAction_apply_of_mem _ _ hy', hodgeAction_apply_of_mem _ _ hz']
  simp only [map_add, map_smul, ← hc, ← hd, Units.val_mk0, Complex.conj_I]
  funext i
  fin_cases i
  · simp; ring_nf
  · simp; ring_nf; simp [Complex.I_sq]

/-- The symplectic form `s(x, y) = x₀ y₁ - x₁ y₀` on `ℚ²`. -/
def sympForm : BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- The complexified symplectic form in coordinates. -/
theorem sympForm_baseChange (x y : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    sympForm.baseChange ℂ x y = eC x 0 * eC y 1 - eC x 1 * eC y 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', Pi.add_apply]; ring
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', Pi.add_apply]; ring
    | tmul b w =>
      rw [LinearMap.BilinForm.baseChange_tmul, eC_tmul, eC_tmul]
      simp [sympForm, Rat.smul_def]; ring

/-- Elements of the components of `h1Hodge`. -/
theorem mem_h1Component {pq : ℤ × ℤ} {x : ℂ ⊗[ℚ] (Fin 2 → ℚ)}
    (hx : x ∈ h1Hodge.component pq) :
    (pq = (0, -1) ∧ ∃ c : ℂ, c • ![1, Complex.I] = eC x) ∨
      (pq = (-1, 0) ∧ ∃ c : ℂ, c • ![1, -Complex.I] = eC x) ∨ x = 0 := by
  by_cases h1 : pq = (0, -1)
  · subst h1
    exact Or.inl ⟨rfl, (mem_holLine_iff x).1 (by rwa [← h1Component_zero_neg_one])⟩
  by_cases h2 : pq = (-1, 0)
  · subst h2
    exact Or.inr (Or.inl ⟨rfl, (mem_antiLine_iff x).1 (by rwa [← h1Component_neg_one_zero])⟩)
  change x ∈ h1Component pq at hx
  rw [h1Component_eq_bot h2 h1, Submodule.mem_bot] at hx
  exact Or.inr (Or.inr hx)

/-- `s(x, y) = x₀ y₁ - x₁ y₀` polarizes `H₁(ℂ/ℤ[i], ℚ)` in weight `-1`: `s(x, Cx) = x₀² + x₁²`. -/
theorem isPolarization_h1Hodge : h1Hodge.IsPolarization (-1) sympForm := by
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    rw [sympForm_baseChange]
    rcases mem_h1Component hx with ⟨h1, c, hc⟩ | ⟨h1, c, hc⟩ | rfl
    · rcases mem_h1Component hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · rw [← hc, ← hd]; simp; ring
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · simp
    · rcases mem_h1Component hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · rw [← hc, ← hd]; simp; ring
      · simp
    · simp
  · intro x _ y _
    rw [sympForm_baseChange, sympForm_baseChange, eC_hodgeAction_I_h1Hodge,
      eC_hodgeAction_I_h1Hodge]
    simp; ring
  · intro x _ hconj hx0
    rw [sympForm_baseChange, eC_hodgeAction_I_h1Hodge]
    have hr : ∀ i, starRingEnd ℂ (eC x i) = eC x i := fun i => by
      rw [← eC_complexConj, hconj]
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (a : ℂ) = eC x 0 := ⟨_, Complex.conj_eq_iff_re.1 (hr 0)⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, (b : ℂ) = eC x 1 := ⟨_, Complex.conj_eq_iff_re.1 (hr 1)⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      apply hx0
      apply eC.injective
      funext i
      fin_cases i
      · simp [← ha, h.1]
      · simp [← hb, h.2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← ha, ← hb]
    refine ⟨by simp [Complex.mul_im], ?_⟩
    have : ((a : ℂ) * a - b * -b).re = a * a + b * b := by simp [Complex.mul_re]
    rw [this]
    rcases hab with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg b]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg a]

/-- `H₁(ℂ/ℤ[i], ℚ)` has type `{(-1, 0), (0, -1)}`. -/
theorem h1Hodge_type_subset : h1Hodge.type ⊆ {(-1, 0), (0, -1)} := by
  intro pq hpq
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hpq (h1Component_eq_bot h.1 h.2)

/-- `H₁(ℂ/ℤ[i], ℚ)`, the rational Hodge structure `ℚ²` of type `{(-1,0), (0,-1)}`. -/
abbrev h1Rational : RationalHodgeStructure.{0} :=
  { carrier := Fin 2 → ℚ, hodge := h1Hodge,
    isInternal_weight := isInternal_weightComponent_h1Hodge }

/-- The full level `K = GSp(ψ)(𝔸_f)` for `(V, ψ) = (ℚ², s)`. -/
abbrev fullLevel : Subgroup (LinearMap.BilinForm.similitudeGroup (sympForm.baseChange 𝔸f)) := ⊤

/-- A point of `H_K` (Milne, *Introduction to Shimura varieties*, p. 70) for `(V, ψ) = (ℚ², s)`
and `K = GSp(ψ)(𝔸_f)`: `H₁(E, ℚ)` of the elliptic curve `E = ℂ/ℤ[i]` (type `{(-1,0),(0,-1)}`,
`V^{-1,0} = ℂ(1, -i)`), polarized by `s`, with the level `η K`, `η = id : V(𝔸_f) → H₁(E, 𝔸_f)`. -/
def gaussianHodgeTriple : SiegelModularVariety.HodgeTriple sympForm fullLevel where
  W := h1Rational
  type_subset := h1Hodge_type_subset
  s := sympForm
  isPolarization := Or.inl isPolarization_h1Hodge
  level := {η' | ∃ k ∈ fullLevel,
    η' = (k : LinearMap.BilinForm.similitudeGroup _).1.1.toLinearEquiv.trans
      (LinearEquiv.refl 𝔸f (𝔸f ⊗[ℚ] (Fin 2 → ℚ)))}
  level_eq := ⟨LinearEquiv.refl 𝔸f _, ⟨1, fun x y => by simp⟩, rfl⟩

/-- The complex plane `ℂ`, as a topological space. -/
abbrev planeC : TopCat.{0} := TopCat.of ℂ

/-- `ℂ`, charted by itself. -/
instance chartedSpaceComplex : ChartedSpace ℂ planeC := inferInstanceAs (ChartedSpace ℂ ℂ)

/-- `ℂ` is a complex manifold. -/
instance isManifoldComplex : IsManifold 𝓘(ℂ, ℂ) ⊤ planeC := inferInstanceAs (IsManifold 𝓘(ℂ, ℂ) ⊤ ℂ)

/-- `ℤ` as a `ℤ`-module. -/
abbrev intZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The constant presheaf `ℤ` on `ℂ`. -/
abbrev constPresheaf : planeC.Presheaf (ModuleCat.{0} ℤ) := (Functor.const _).obj intZ

/-- The sheafification of the constant presheaf `ℤ`, as a presheaf. -/
abbrev sheafZ : planeC.Presheaf (ModuleCat.{0} ℤ) :=
  sheafify (Opens.grothendieckTopology planeC) constPresheaf

/-- The constant sheaf `ℤ_ℂ`. -/
abbrev constZ : planeC.Sheaf (ModuleCat.{0} ℤ) :=
  (constantSheaf (Opens.grothendieckTopology planeC) (ModuleCat.{0} ℤ)).obj intZ

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of the constant sheaf `ℤ_ℂ` is `ℤ`: the stalk of a sheafification is the stalk of
the presheaf, the colimit of a constant diagram over a connected category. -/
def stalkIso (s : planeC) : sheafZ.stalk s ≅ intZ :=
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat.{0} ℤ) constPresheaf
  (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℤ) s).map
    (toSheafify (Opens.grothendieckTopology planeC) constPresheaf))).symm ≪≫
      colimit.isoColimitCocone ⟨constCocone _ intZ, isColimitConstCocone _ intZ⟩

/-- The germ at `t` of the constant section `m` is `m`, as morphisms. -/
theorem toSheafify_germ_stalkIso (W : Opens planeC) (t : planeC) (ht : t ∈ W) :
    (toSheafify (Opens.grothendieckTopology planeC) constPresheaf).app (op W) ≫ sheafZ.germ W t ht ≫
      (stalkIso t).hom = 𝟙 intZ := by
  rw [← Category.assoc, ← TopCat.Presheaf.stalkFunctor_map_germ]
  unfold stalkIso
  erw [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.hom_inv_id_assoc]
  exact colimit.isoColimitCocone_ι_hom _ _

/-- The germ at `t` of the constant section `m` is `m`. -/
theorem stalkIso_germ_toSheafify (W : Opens planeC) (t : planeC) (ht : t ∈ W) (m : ℤ) :
    (stalkIso t).hom (sheafZ.germ W t ht
      ((toSheafify (Opens.grothendieckTopology planeC) constPresheaf).app (op W) m)) = m := by
  have := ConcreteCategory.congr_hom (toSheafify_germ_stalkIso W t ht) m
  simp only [ConcreteCategory.comp_apply] at this
  exact this

/-- The germs `t ↦ φ_t(x_t) ∈ ℤ` of a section `x` of `ℤ_ℂ` over `U` form a locally constant
function on `U`. -/
theorem isLocallyConstant_stalkIso_germ (U : Opens planeC) (x : ToType (sheafZ.obj (op U))) :
    IsLocallyConstant fun t : U => (stalkIso t).hom (sheafZ.germ U t t.2 x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t₀
  have hg : sheafZ.germ U t₀ t₀.2 x = sheafZ.germ ⊤ t₀ (by simp)
      ((toSheafify (Opens.grothendieckTopology planeC) constPresheaf).app (op ⊤)
        ((stalkIso t₀).hom (sheafZ.germ U t₀ t₀.2 x))) := by
    apply (ConcreteCategory.bijective_of_isIso (stalkIso t₀.1).hom).1
    rw [stalkIso_germ_toSheafify]
  obtain ⟨W, hW, iU, iT, e⟩ := sheafZ.germ_eq t₀.1 t₀.2 (by simp) _ _ hg
  filter_upwards [(W.isOpen.preimage continuous_subtype_val).mem_nhds hW] with t ht
  change (stalkIso t).hom (sheafZ.germ U t t.2 x) = _
  rw [← sheafZ.germ_res_apply iU t ht x, e, sheafZ.germ_res_apply, stalkIso_germ_toSheafify]

/-- The restriction of a constant sheaf to an open is constant. -/
theorem isConstant_sheafRestrict_constantSheaf (U : Opens planeC) :
    (U.sheafRestrict.obj constZ).IsConstant (Opens.grothendieckTopology U) := by
  have hU : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := hU.functor_isContinuous
  have : hU.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology planeC) := by
    rw [hU.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := planeC)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((hU.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} ℤ)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology planeC)).app
        ((Functor.const _).obj intZ)).symm

/-- The constant variation `ℤ(0)` on the complex manifold `ℂ`: the constant sheaf `ℤ_ℂ`, every
stalk `ℤ` of type `(0, 0)`, weight `0`, constant frames. -/
def constVar : VariationOfIntegralHodgeStructure 𝓘(ℂ, ℂ) planeC where
  sheaf := constZ
  isLocallyConstant _ := ⟨⊤, trivial, isConstant_sheafRestrict_constantSheaf ⊤⟩
  free_stalk s := Module.Free.of_equiv (stalkIso s).toLinearEquiv.symm
  finite_stalk s := Module.Finite.equiv (stalkIso s).toLinearEquiv.symm
  hodge _ := pureOfType ℤ _ 0
  weight _ := 0
  isLocallyConstant_weight := IsLocallyConstant.const _
  isOfWeight _ := by simpa using isOfWeight_pureOfType (R := ℤ) (V := constZ.presheaf.stalk _) 0
  isVariation := by
    intro U hU p
    by_cases hp : p ≤ 0
    · by_cases hne : ∃ s₁, s₁ ∈ U
      · obtain ⟨s₁, hs₁⟩ := hne
        have : Module.Finite ℤ (constZ.presheaf.stalk s₁) :=
          Module.Finite.equiv (stalkIso s₁).toLinearEquiv.symm
        have : Module.Finite ℤ (constZ.presheaf.obj (op U)) :=
          Module.Finite.equiv (LinearEquiv.ofBijective _ (hU s₁ hs₁)).symm
        have : Module.Free ℂ (ℂ ⊗[ℤ] constZ.presheaf.obj (op U)) := Module.Free.of_divisionRing _ _
        have : Module.Finite ℂ (ℂ ⊗[ℤ] constZ.presheaf.obj (op U)) :=
          Module.Finite.base_change _ _ _
        let b := Module.finBasis ℂ (ℂ ⊗[ℤ] constZ.presheaf.obj (op U))
        refine ⟨Module.finrank ℂ (ℂ ⊗[ℤ] constZ.presheaf.obj (op U)), fun s₀ hs₀ =>
          ⟨fun j _ => b j, ?_⟩⟩
        filter_upwards [U.isOpen.mem_nhds hs₀] with s hs
        let g := LinearEquiv.ofBijective _ (hU s hs)
        have hg : (constZ.presheaf.germ U s hs).hom.baseChange ℂ =
            (g.baseChange ℤ ℂ _ _).toLinearMap := rfl
        refine ⟨hs, ?_, ?_, fun φ j => ⟨mdifferentiableAt_const, fun _ => mfderiv_const⟩⟩
        · rw [hg]
          exact b.linearIndependent.map' _ (LinearEquiv.ker _)
        · rw [filtration_pureOfType, if_pos hp, hg, Set.range_comp', Submodule.span_image,
            b.span_eq, Submodule.map_top, LinearEquiv.range]
      · exact ⟨0, fun s₀ hs₀ => absurd ⟨s₀, hs₀⟩ hne⟩
    · refine ⟨0, fun s₀ hs₀ => ⟨fun j => Fin.elim0 j, ?_⟩⟩
      filter_upwards [U.isOpen.mem_nhds hs₀] with s hs
      refine ⟨hs, linearIndependent_empty_type, ?_, fun _ j => Fin.elim0 j⟩
      rw [filtration_pureOfType, if_neg hp, Set.range_eq_empty, Submodule.span_empty]

/-- `φ_s : F_s ≅ ℤ`, as a linear map. -/
def stalkHom (s : planeC) : sheafZ.stalk s →ₗ[ℤ] ℤ := (stalkIso s).hom.hom

/-- `φ_s⁻¹ : ℤ ≅ F_s`, as a linear map. -/
def stalkInv (s : planeC) : ℤ →ₗ[ℤ] sheafZ.stalk s := (stalkIso s).inv.hom

/-- `φ_s⁻¹ ∘ φ_s = id`. -/
theorem stalkInv_stalkHom (s : planeC) (v : sheafZ.stalk s) : stalkInv s (stalkHom s v) = v :=
  (stalkIso s).hom_inv_id_apply v

/-- The pairing `ψ_s(a, b) = ab` on the stalk `F_s ≅ ℤ`. -/
def stalkForm (s : planeC) : LinearMap.BilinForm ℤ (sheafZ.stalk s) :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (stalkHom s) (stalkHom s)

/-- `ℂ ⊗ F_s → ℂ`, `a ⊗ v ↦ φ_s(v) a`. -/
def stalkC (s : planeC) : ℂ ⊗[ℤ] sheafZ.stalk s →ₗ[ℤ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun (a : ℂ) (v : sheafZ.stalk s) => (stalkHom s v : ℂ) * a)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => by rw [zsmul_eq_mul, zsmul_eq_mul]; ring)
    (fun _ _ _ => by rw [map_add, Int.cast_add, add_mul])
    (fun c v a => by
      erw [LinearMap.map_smul]
      rw [smul_eq_mul, Int.cast_mul, zsmul_eq_mul, mul_assoc]))

/-- `a ⊗ v ↦ φ_s(v) a`. -/
theorem stalkC_tmul (s : planeC) (a : ℂ) (v : sheafZ.stalk s) :
    stalkC s (a ⊗ₜ v) = (stalkHom s v : ℂ) * a := rfl

/-- `ℂ ⊗ F_s → ℂ` is injective (it is `ℂ ⊗ F_s ≅ ℂ ⊗ ℤ ≅ ℂ`). -/
theorem stalkC_injective (s : planeC) : Function.Injective (stalkC s) := by
  have h : ∀ x, stalkC s x = TensorProduct.rid ℤ ℂ
      (TensorProduct.congr (LinearEquiv.refl ℤ ℂ) (stalkIso s).toLinearEquiv x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [TensorProduct.congr_tmul, TensorProduct.rid_tmul, stalkC_tmul, zsmul_eq_mul]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  intro x y hxy
  rw [h, h] at hxy
  exact (TensorProduct.congr _ _).injective ((TensorProduct.rid ℤ ℂ).injective hxy)

/-- The complexified pairing: `ψ_ℂ(x, y) = x y` under `ℂ ⊗ F_s ≅ ℂ`. -/
theorem stalkForm_baseChange (s : planeC) (x y : ℂ ⊗[ℤ] sheafZ.stalk s) :
    (stalkForm s).baseChange ℂ x y = stalkC s x * stalkC s y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']; ring
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']; ring
    | tmul b w =>
      rw [LinearMap.BilinForm.baseChange_tmul, stalkC_tmul, stalkC_tmul]
      simp [stalkForm, zsmul_eq_mul]; ring

/-- `ℂ ⊗ F_s ≅ ℂ` commutes with complex conjugation. -/
theorem stalkC_complexConj (s : planeC) (x : ℂ ⊗[ℤ] sheafZ.stalk s) :
    stalkC s (TensorProduct.complexConj ℤ _ x) = starRingEnd ℂ (stalkC s x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    simp only [TensorProduct.complexConj, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
      AlgEquiv.restrictScalars_apply, Complex.conjAe_coe, LinearMap.id_apply, stalkC_tmul]
    simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `ψ_s(a, b) = ab` polarizes `F_s = ℤ(0)` (type `(0, 0)`, `C = 1`, `ψ(x, x) = x² > 0`). -/
theorem isPolarization_stalkForm (s : planeC) :
    (pureOfType ℤ (sheafZ.stalk s) 0).IsPolarization 0 (stalkForm s) := by
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    by_cases h1 : (p, q) = ((0 : ℤ), (0 : ℤ))
    · by_cases h2 : (p', q') = ((0 : ℤ), (0 : ℤ))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact absurd rfl hne
      · rw [pureOfType_component, if_neg h2, Submodule.mem_bot] at hy
        rw [hy, map_zero]
    · rw [pureOfType_component, if_neg h1, Submodule.mem_bot] at hx
      rw [hx, map_zero, LinearMap.zero_apply]
  · intro x _ y _
    rw [pureOfType_hodgeAction_I, pureOfType_hodgeAction_I, stalkForm_baseChange,
      stalkForm_baseChange, mul_comm]
  · intro x _ hconj hx0
    rw [pureOfType_hodgeAction_I, stalkForm_baseChange]
    have hr : starRingEnd ℂ (stalkC s x) = stalkC s x := by rw [← stalkC_complexConj, hconj]
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (a : ℂ) = stalkC s x := ⟨_, Complex.conj_eq_iff_re.1 hr⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx0 (stalkC_injective s (by rw [← ha, map_zero, Complex.ofReal_zero]))
    rw [← ha, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_self_pos.2 ha0⟩

/-- The polarization `ψ_s(a, b) = ab` of the constant variation `ℤ(0)` on `ℂ` (Milne,
*Introduction to Shimura varieties*, p. 122): `s ↦ ψ_s(x_s, y_s) = x_s y_s` is locally constant
and each `ψ_s` polarizes `ℤ(0)`. -/
def constPolarization : VariationOfIntegralHodgeStructure.Polarization constVar where
  form := stalkForm
  isLocallyConstant U x y := by
    have := (isLocallyConstant_stalkIso_germ U x).mul (isLocallyConstant_stalkIso_germ U y)
    exact this
  isPolarization := isPolarization_stalkForm

end NT.Witnesses.AlgebraicGeometry.Shimura.Siegel.HodgeStructure
