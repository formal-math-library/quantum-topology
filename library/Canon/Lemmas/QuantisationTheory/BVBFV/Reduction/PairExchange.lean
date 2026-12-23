/-
Exchanging acyclic pairs of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.SplittingKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.ResidualDifferential

/-!
# Exchanging acyclic pairs of `A`-fields and of `B`-fields

A space of residual fields is the sum of a smaller one and of acyclic pairs, each with the pair of
its duals.  The `A`-fields of a pair in the form degrees `p` and `p + 1` have the degrees of the
`B`-fields that are dual to a pair in the form degrees `2 - p` and `3 - p`.  So the odd symplectic
spaces of residual fields are isomorphic, with their actions, if the two spaces differ only in the
form degrees of their pairs, `p` in the one and `p` or `2 - p` in the other.

## Main results

* `QuantisationTheory.BVBFV.exists_equiv_of_pairs`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]

section Conjugates

variable {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- A closed vector has no action with another one. -/
theorem actionValue_eq_zero_of_closed {g h : ℤ} {v w : Bool × ι × W.Res → ℝ}
    (hv : ∀ y, coordinateDegree W.deg y ≠ g → v y = 0)
    (hw : ∀ y, coordinateDegree W.deg y ≠ h → w y = 0)
    (hA : ∀ i, differentialA W (fun r => v (true, i, r)) = 0)
    (hB : ∀ i, differentialB W (fun r => v (false, i, r)) = 0) :
    actionValue W v w = 0 ∧ actionValue W w v = 0 := by
  have h0 : fieldDifferential W ι g ⟨v, hv⟩ = 0 := Subtype.ext (funext fun ⟨k, i, s⟩ => by
    rw [fieldDifferential_apply]
    cases k <;> simp [hA, hB])
  have h1 := residualForm_fieldDifferential ⟨v, hv⟩ (⟨w, hw⟩ : residualPart W ι h)
  rw [h0, map_zero, LinearMap.zero_apply, eq_comm, mul_eq_zero] at h1
  have h2 : actionValue W v w = 0 := h1.resolve_left (by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    exact_mod_cast (Int.negOnePow g).ne_zero)
  exact ⟨h2, by rw [actionValue_symm W w v hw hv, h2, mul_zero]⟩

namespace Splitting

variable (S : Splitting W W' M) (hM : IsResidualReduction W W' M)

include hM

/-- The conjugates of the lines are isotropic. -/
theorem coordinatePairing_conjugate (l l' : Bool × ι × S.Index) :
    coordinatePairing n W.deg (S.conjugate l) (S.conjugate l') = 0 := by
  rw [← pairingForm_apply]
  obtain ⟨k, i, u⟩ := l
  obtain ⟨k', j, v⟩ := l'
  cases k <;> cases k' <;> simp only [conjugate, map_smul, LinearMap.smul_apply, pairingForm_apply,
    coordinatePairing_componentVector]
  · simp
  · rw [sum_pairingSign_mul (S.isHomogeneous_basis hM _), S.sum_basis_mul_dual]
    simp
  · rw [sum_pairingSign_mul (S.isHomogeneous_dual hM _), S.sum_dual_mul_basis]
    simp
  · simp

/-- The images of the smaller coordinates, the lines and their conjugates are a basis. -/
theorem exists_basis_frame :
    (∃ B : Basis ((Bool × ι × W'.Res) ⊕ (Bool × ι × S.Index) ⊕ (Bool × ι × S.Index)) ℝ
      (Bool × ι × W.Res → ℝ), ⇑B = Sum.elim (componentMatrix ι M) (Sum.elim S.line S.conjugate)) ∧
    (∀ l y, (coordinateDegree W.deg y ≠ S.lineDegree l → S.line (ι := ι) l y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - S.lineDegree l → S.conjugate l y = 0)) ∧
    (∀ l x, coordinatePairing n W.deg (S.line l) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n W.deg (S.conjugate l) (componentMatrix ι M x) = 0) ∧
    (∀ l l', coordinatePairing n W.deg (S.line (ι := ι) l) (S.line l') = 0 ∧
      coordinatePairing n W.deg (S.line (ι := ι) l) (S.conjugate l') = if l = l' then 1 else 0) ∧
    ∀ l x, actionValue W (componentMatrix ι M x) (S.line l) = 0 ∧
      actionValue W (S.line l) (componentMatrix ι M x) = 0 := by
  obtain ⟨σ, hd, ho, hp, hs, -, -, -, ha⟩ := S.exists_frame (ι := ι) hM
  refine ⟨⟨basisOfTopLeSpanOfCardEqFinrank _ ?_ ?_, coe_basisOfTopLeSpanOfCardEqFinrank _ _ _⟩,
    fun l y => ?_, fun l x => ?_, fun l l' => ?_, fun l x => ?_⟩
  · rw [← hs, Set.Sum.elim_range, Set.Sum.elim_range, Set.union_assoc]
    have e (f : Bool × ι × S.Index → Bool × ι × W.Res → ℝ) :
        Set.range (fun r => f (S.lineEquiv r)) = Set.range f :=
      S.lineEquiv.surjective.range_comp f
    rw [e, e]
  · rw [finrank_fintype_fun_eq_card, ← Fintype.card_congr σ]
    simp
  · simpa using hd (S.lineEquiv.symm l) y
  · simpa using ho (S.lineEquiv.symm l) x
  · simpa using hp (S.lineEquiv.symm l) (S.lineEquiv.symm l')
  · simpa using ha (S.lineEquiv.symm l) x

/-- The conjugates of the lines have no action. -/
theorem actionValue_conjugate {h : ℤ} {w : Bool × ι × W.Res → ℝ}
    (hw : ∀ y, coordinateDegree W.deg y ≠ h → w y = 0) (l : Bool × ι × S.Index) :
    actionValue W (S.conjugate l) w = 0 ∧ actionValue W w (S.conjugate l) = 0 := by
  refine actionValue_eq_zero_of_closed (fun y => ((S.exists_basis_frame hM).2.1 l y).2) hw
    (fun i => ?_) fun i => ?_ <;>
    obtain ⟨k, j, u⟩ := l <;> cases k
  · have e : (fun r => S.conjugate (false, j, u) (true, i, r)) =
        (if i = j then pairingSign n (S.degree u + 1) else 0) • S.basis (Sum.inr (Sum.inr u)) :=
      funext fun r => by by_cases h : i = j <;> simp [conjugate, componentVector_apply, h]
    rw [e, map_smul, ← S.differential_basis, differentialA_differentialA, smul_zero]
  · have e : (fun r => S.conjugate (true, j, u) (true, i, r)) = 0 :=
      funext fun r => by simp [conjugate, componentVector_apply]
    rw [e, map_zero]
  · have e : (fun r => S.conjugate (false, j, u) (false, i, r)) = 0 :=
      funext fun r => by simp [conjugate, componentVector_apply]
    rw [e, map_zero]
  · have e : (fun r => S.conjugate (true, j, u) (false, i, r)) =
        (if i = j then pairingSign n (S.degree u) else 0) • S.dual (Sum.inr (Sum.inl u)) :=
      funext fun r => by by_cases h : i = j <;> simp [conjugate, componentVector_apply, h]
    have e' : differentialB W (S.dual (Sum.inr (Sum.inl u))) = 0 := by
      rw [← S.differentialB_dual hM]
      funext r
      simp only [differentialB_apply, Finset.mul_sum, ← mul_assoc, Pi.zero_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun t _ => by rw [← Finset.sum_mul, differential_comp, zero_mul]
    rw [e, map_smul, e', smul_zero]

end Splitting

end Conjugates

omit [Fintype ι] in
/-- An injective map that keeps the degrees of a basis keeps all degrees. -/
theorem map_mem_residualPart_iff {W₁ W₂ : ResidualSpace P} {X : Type}
    (B : Basis X ℝ (Bool × ι × W₁.Res → ℝ))
    {Φ : (Bool × ι × W₁.Res → ℝ) →ₗ[ℝ] Bool × ι × W₂.Res → ℝ} (hΦ : Function.Injective Φ)
    {δ : X → ℤ} (h₁ : ∀ a y, coordinateDegree W₁.deg y ≠ δ a → B a y = 0)
    (h₂ : ∀ a y, coordinateDegree W₂.deg y ≠ δ a → Φ (B a) y = 0) (g : ℤ)
    (v : Bool × ι × W₁.Res → ℝ) : Φ v ∈ residualPart W₂ ι g ↔ v ∈ residualPart W₁ ι g := by
  let D (W : ResidualSpace P) : (Bool × ι × W.Res → ℝ) →ₗ[ℝ] Bool × ι × W.Res → ℝ :=
    LinearMap.pi fun y => if coordinateDegree W.deg y = g then LinearMap.proj y else 0
  have hD (W : ResidualSpace P) (v y) :
      D W v y = if coordinateDegree W.deg y = g then v y else 0 := by
    by_cases h : coordinateDegree W.deg y = g <;> simp [D, h]
  have hmem (W : ResidualSpace P) (v) : v ∈ residualPart W ι g ↔ D W v = v := by
    refine ⟨fun h => funext fun y => ?_, fun h y hy => ?_⟩
    · by_cases hy : coordinateDegree W.deg y = g
      · rw [hD, if_pos hy]
      · rw [hD, if_neg hy, h y hy]
    · rw [← h, hD, if_neg hy]
  have hB (W : ResidualSpace P) {d : ℤ} {v} (hv : ∀ y, coordinateDegree W.deg y ≠ d → v y = 0) :
      D W v = if d = g then v else 0 := by
    funext y
    by_cases hy : coordinateDegree W.deg y = d
    · rw [hD, hy]
      split_ifs <;> rfl
    · split_ifs <;> simp [hD, hv y hy]
  have e : Φ ∘ₗ D W₁ = D W₂ ∘ₗ Φ := B.ext fun a => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hB W₁ (h₁ a), hB W₂ (h₂ a), apply_ite Φ,
      map_zero]
  rw [hmem, hmem, ← LinearMap.comp_apply, ← e, LinearMap.comp_apply, hΦ.eq_iff]

/-- **Acyclic pairs can be exchanged with their duals.**  Let `W₁` and `W₂` be sums of one smaller
space of residual fields and of acyclic pairs, each pair in the form degrees `p` and `p + 1` of the
one with a pair in the form degrees `p` and `p + 1`, or `2 - p` and `3 - p`, of the other.  Then the
odd symplectic spaces of residual fields of `W₁` and `W₂` are isomorphic, with their actions. -/
theorem exists_equiv_of_pairs {W₀ W₁ W₂ : ResidualSpace P} {M₁ : Bool → W₀.Res → W₁.Res → ℝ}
    {M₂ : Bool → W₀.Res → W₂.Res → ℝ} (h₁ : IsResidualReduction W₁ W₀ M₁)
    (h₂ : IsResidualReduction W₂ W₀ M₂) (S₁ : Splitting W₁ W₀ M₁) (S₂ : Splitting W₂ W₀ M₂)
    (τ : S₁.Index ≃ S₂.Index)
    (hτ : ∀ u, S₂.degree (τ u) = S₁.degree u ∨ S₂.degree (τ u) + S₁.degree u = 2) :
    ∃ φ : ∀ g, residualPart W₁ ι g ≃ₗ[ℝ] residualPart W₂ ι g,
      (∀ g h x y, residualForm W₂ ι g h (φ g x) (φ h y) = residualForm W₁ ι g h x y) ∧
        ∀ g h (x : residualPart W₁ ι g) (y : residualPart W₁ ι h),
          actionValue W₂ (φ g x).1 (φ h y).1 = actionValue W₁ x.1 y.1 := by
  let L := Bool × ι × S₁.Index
  let swap (u : S₁.Index) : Bool := decide (S₂.degree (τ u) ≠ S₁.degree u)
  let θ (l : L) : Bool × ι × S₂.Index := (xor l.1 (swap l.2.2), l.2.1, τ l.2.2)
  let c (l : L) : ℝ := if l.1 = false ∧ swap l.2.2 = true then (-1) ^ (S₁.degree l.2.2 + 1) *
    (actionSign n (S₁.degree l.2.2) * actionSign n (S₂.degree (τ l.2.2))) else 1
  have hswap (u : S₁.Index) : swap u = false ∧ S₂.degree (τ u) = S₁.degree u ∨
      swap u = true ∧ S₂.degree (τ u) + S₁.degree u = 2 := by
    by_cases h : S₂.degree (τ u) = S₁.degree u
    · exact Or.inl ⟨by simp [swap, h], h⟩
    · exact Or.inr ⟨by simp [swap, h], (hτ u).resolve_left h⟩
  have hθ {l l' : L} : (θ l).2 = (θ l').2 ↔ l.2 = l'.2 := by
    simp only [θ, τ.injective.eq_iff, Prod.ext_iff]
  have hθ' {l l' : L} (h : l.2 = l'.2) : (θ l).1 = (θ l').1 ↔ l.1 = l'.1 := by
    simp only [θ, h, Bool.xor_left_inj]
  have hθi : Function.Injective θ := fun l l' h =>
    have h2 : l.2 = l'.2 := hθ.1 (congrArg Prod.snd h)
    Prod.ext ((hθ' h2).1 (congrArg Prod.fst h)) h2
  have hc (l : L) : c l * c l = 1 := by
    simp only [c]
    split_ifs
    · rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
        mul_mul_mul_comm, actionSign_mul_self, actionSign_mul_self, one_mul]
    · exact one_mul 1
  have hdeg (l : L) : S₂.lineDegree (θ l) = S₁.lineDegree l := by
    obtain ⟨k, i, u⟩ := l
    obtain ⟨hs, hd⟩ | ⟨hs, hd⟩ := hswap u <;> cases k <;> simp [θ, hs, Splitting.lineDegree] <;>
      omega
  have hact (l l' : L) : c l * (c l' * actionValue W₂ (S₂.line (θ l)) (S₂.line (θ l'))) =
      actionValue W₁ (S₁.line l) (S₁.line l') := by
    rw [S₂.actionValue_line h₂, S₁.actionValue_line h₁]
    by_cases h : l.2 = l'.2
    · obtain ⟨k, i, u⟩ := l
      obtain ⟨k', j, v⟩ := l'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨hs, hd⟩ | ⟨hs, hd⟩ := hswap u
      · cases k <;> cases k' <;> simp [θ, c, hs, hd]
      · have e : ((-1 : ℝ) ^ (S₁.degree u + 1)) * (-1) ^ (S₂.degree (τ u) + 1) = 1 := by
          rw [← pow_add, show S₁.degree u + 1 + (S₂.degree (τ u) + 1) = 2 * 2 by omega, pow_mul,
            neg_one_sq, one_pow]
        have e₂ := actionSign_mul_self n (S₂.degree (τ u))
        cases k <;> cases k' <;> simp [θ, c, hs]
        · linear_combination actionSign n (S₁.degree u) * e₂ +
            actionSign n (S₁.degree u) * actionSign n (S₂.degree (τ u)) ^ 2 * e
        · linear_combination ((-1) ^ (S₁.degree u + 1) * actionSign n (S₁.degree u)) * e₂
    · rw [if_neg fun e => h (hθ.1 e.2), if_neg fun e => h e.2, mul_zero, mul_zero]
  obtain ⟨⟨B₁, hB₁⟩, hd₁, ho₁, hp₁, ha₁⟩ := S₁.exists_basis_frame (ι := ι) h₁
  obtain ⟨⟨B₂, -⟩, hd₂, ho₂, hp₂, ha₂⟩ := S₂.exists_basis_frame (ι := ι) h₂
  let f : (Bool × ι × W₀.Res) ⊕ L ⊕ L → Bool × ι × W₂.Res → ℝ := Sum.elim (componentMatrix ι M₂)
    (Sum.elim (fun l => c l • S₂.line (θ l)) fun l => c l • S₂.conjugate (θ l))
  let δ : (Bool × ι × W₀.Res) ⊕ L ⊕ L → ℤ := Sum.elim (coordinateDegree W₀.deg)
    (Sum.elim S₁.lineDegree fun l => -1 - S₁.lineDegree l)
  let Φ := B₁.constr ℝ f
  have hΦ (a) : Φ (B₁ a) = f a := B₁.constr_basis ℝ f a
  have hδM {W : ResidualSpace P} {M : Bool → W₀.Res → W.Res → ℝ} (hM : IsResidualReduction W W₀ M)
      (x : Bool × ι × W₀.Res) (y) (hy : coordinateDegree W.deg y ≠ coordinateDegree W₀.deg x) :
      componentMatrix ι M x y = 0 := by
    rw [componentMatrix_eq]
    exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y hy
  have hδ₁ (a y) (hy : coordinateDegree W₁.deg y ≠ δ a) : B₁ a y = 0 := by
    rw [hB₁]
    rcases a with x | l | l
    exacts [hδM h₁ x y hy, (hd₁ l y).1 hy, (hd₁ l y).2 hy]
  have hδ₂ (a y) (hy : coordinateDegree W₂.deg y ≠ δ a) : f a y = 0 := by
    rcases a with x | l | l
    · exact hδM h₂ x y hy
    · exact mul_eq_zero_of_right _ ((hd₂ (θ l) y).1 (hdeg l ▸ hy))
    · exact mul_eq_zero_of_right _ ((hd₂ (θ l) y).2 (hdeg l ▸ hy))
  have hform (v w) : coordinatePairing n W₂.deg (Φ v) (Φ w) = coordinatePairing n W₁.deg v w := by
    have e : (pairingForm W₂.deg n).compl₁₂ Φ Φ = pairingForm W₁.deg n :=
      LinearMap.ext_basis B₁ B₁ fun a b => by
        rw [LinearMap.compl₁₂_apply, hΦ, hΦ, hB₁]
        rcases a with x | l | l <;> rcases b with y | l' | l' <;>
          simp only [f, Sum.elim_inl, Sum.elim_inr, map_smul, LinearMap.smul_apply, smul_eq_mul]
        · exact (coordinatePairing_reduction h₂ x y).trans (coordinatePairing_reduction h₁ x y).symm
        all_goals simp only [pairingForm_apply]
        · rw [coordinatePairing_symm, (ho₂ _ x).1, coordinatePairing_symm, (ho₁ _ x).1, mul_zero]
        · rw [coordinatePairing_symm, (ho₂ _ x).2, coordinatePairing_symm, (ho₁ _ x).2, mul_zero]
        · rw [(ho₂ _ y).1, (ho₁ _ y).1, mul_zero]
        · rw [(hp₂ _ _).1, (hp₁ _ _).1, mul_zero, mul_zero]
        · rw [(hp₂ _ _).2, (hp₁ _ _).2]
          by_cases h : l = l' <;> simp [h, hc, hθi.eq_iff]
        · rw [(ho₂ _ y).2, (ho₁ _ y).2, mul_zero]
        · rw [coordinatePairing_symm, (hp₂ _ _).2, coordinatePairing_symm, (hp₁ _ _).2]
          by_cases h : l' = l <;> simp [h, hc, hθi.eq_iff]
        · rw [S₂.coordinatePairing_conjugate h₂, S₁.coordinatePairing_conjugate h₁, mul_zero,
            mul_zero]
    exact congr($e v w)
  have hval (v w) : actionValue W₂ (Φ v) (Φ w) = actionValue W₁ v w := by
    have e : (actionForm W₂).compl₁₂ Φ Φ = actionForm W₁ :=
      LinearMap.ext_basis B₁ B₁ fun a b => by
        rw [LinearMap.compl₁₂_apply, hΦ, hΦ, hB₁]
        rcases a with x | l | l <;> rcases b with y | l' | l' <;>
          simp only [f, Sum.elim_inl, Sum.elim_inr, map_smul, LinearMap.smul_apply, smul_eq_mul]
        · exact (actionValue_matrix h₂ x y).trans (actionValue_matrix h₁ x y).symm
        all_goals simp only [actionForm_apply]
        · rw [(ha₂ _ x).1, (ha₁ _ x).1, mul_zero]
        · rw [(S₂.actionValue_conjugate h₂ (hδM h₂ x) _).2,
            (S₁.actionValue_conjugate h₁ (hδM h₁ x) _).2, mul_zero]
        · rw [(ha₂ _ y).2, (ha₁ _ y).2, mul_zero]
        · exact (mul_left_comm _ _ _).trans (hact l l')
        · rw [(S₂.actionValue_conjugate h₂ (fun y => (hd₂ _ y).1) _).2,
            (S₁.actionValue_conjugate h₁ (fun y => (hd₁ _ y).1) _).2, mul_zero, mul_zero]
        · rw [(S₂.actionValue_conjugate h₂ (hδM h₂ y) _).1,
            (S₁.actionValue_conjugate h₁ (hδM h₁ y) _).1, mul_zero]
        · rw [(S₂.actionValue_conjugate h₂ (fun y => (hd₂ _ y).1) _).1,
            (S₁.actionValue_conjugate h₁ (fun y => (hd₁ _ y).1) _).1, mul_zero, mul_zero]
        · rw [(S₂.actionValue_conjugate h₂ (fun y => (hd₂ _ y).2) _).1,
            (S₁.actionValue_conjugate h₁ (fun y => (hd₁ _ y).2) _).1, mul_zero, mul_zero]
    exact congr($e v w)
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun v hv =>
    eq_zero_of_coordinatePairing_eq_zero (n := n) W₁.deg fun w => by
      rw [← hform, hv, ← pairingForm_apply, map_zero, LinearMap.zero_apply]
  have hcard : finrank ℝ (Bool × ι × W₁.Res → ℝ) = finrank ℝ (Bool × ι × W₂.Res → ℝ) := by
    rw [finrank_eq_card_basis B₁, finrank_eq_card_basis B₂]
    have e : L ≃ Bool × ι × S₂.Index := (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr τ)
    exact Fintype.card_congr ((Equiv.refl _).sumCongr (e.sumCongr e))
  have hpart := map_mem_residualPart_iff B₁ hinj hδ₁ fun a y => hΦ a ▸ hδ₂ a y
  let e := Φ.linearEquivOfInjective hinj hcard
  have he (g) : (residualPart W₁ ι g).map (e : (Bool × ι × W₁.Res → ℝ) →ₗ[ℝ] _) =
      residualPart W₂ ι g := Submodule.ext fun w => ⟨fun ⟨v, hv, h⟩ => h ▸ (hpart g v).2 hv,
    fun hw => ⟨e.symm w, (hpart g _).1 ((e.apply_symm_apply w).symm ▸ hw), e.apply_symm_apply w⟩⟩
  exact ⟨fun g => e.ofSubmodules _ _ (he g), fun g h x y => hform x.1 y.1,
    fun g h x y => hval x.1 y.1⟩

end QuantisationTheory.BVBFV
