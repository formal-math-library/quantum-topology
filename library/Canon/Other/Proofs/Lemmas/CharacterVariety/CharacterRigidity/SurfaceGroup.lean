import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.Handles
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Endomorphisms of a surface group that fix every character

An endomorphism of the fundamental group of a closed surface of genus at least two that keeps
the trace of every representation in `SL(2, ℂ)` is a conjugation, composed in genus two possibly
with the hyperelliptic involution. Bending along the curve that cuts off one handle carries the
two sides to themselves after a conjugation, and on each side the statement is that for a free
group.

## Main results

* `Canon.CharacterVariety.CharacterRigidity.exists_conj_of_fixesCharacters`
-/

open Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.CharacterRigidity

variable {g m : ℕ}

/-- The images of the generators under the hyperelliptic involution of genus two: the inverses,
conjugated on either handle so that the separating curve stays fixed. -/
def hyperellipticImage (p : Fin g × Fin 2) : SurfaceGroup g :=
  let u := if (p.1 : ℕ) = 0 then PresentedGroup.of (p.1, 1) * PresentedGroup.of (p.1, 0)
    else PresentedGroup.of (p.1, 0) * PresentedGroup.of (p.1, 1)
  u * (PresentedGroup.of p)⁻¹ * u⁻¹

/-- An endomorphism carrying the image of a free group into itself lifts to the free group. -/
private lemma exists_restrict {ι G : Type*} [Group G] (f : FreeGroup ι →* G) (ψ : G →* G)
    (h : ∀ i, ψ (f (.of i)) ∈ f.range) :
    ∃ θ : FreeGroup ι →* FreeGroup ι, ∀ w, f (θ w) = ψ (f w) := by
  choose t ht using h
  exact ⟨FreeGroup.lift t, DFunLike.congr_fun (f := f.comp (FreeGroup.lift t))
    (g := ψ.comp f) (FreeGroup.ext_hom _ _ fun i => by simp [ht])⟩

/-- The abelian representation with the marked generators `diag 2` and the others `1`. -/
private lemma exists_mark (S : Finset (Fin (m + 1) × Fin 2)) :
    ∃ χ : SurfaceGroup (m + 1) →* SL(2, ℂ), χ (firstHandle m handleCommutator) = 1 ∧
      (∀ p, χ (.of p) = diag (if p ∈ S then twoUnit else 1)) ∧
        ∀ v w, χ (v * w * v⁻¹) = χ w := by
  let f : SurfaceGroup (m + 1) →* ℂˣ :=
    PresentedGroup.toGroup (f := fun q => if q ∈ S then twoUnit else 1) fun r hr => by
      rw [Set.mem_singleton_iff.1 hr, orientableWord, map_list_prod, List.map_ofFn]
      refine List.prod_eq_one fun z hz => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
      simp [map_commutatorElement, commutatorElement_eq_one_iff_commute, Commute.all]
  refine ⟨diag.comp f, ?_, fun p => by simp [f], fun v w => ?_⟩
  · simp [handleCommutator, map_commutatorElement, commutatorElement_eq_one_iff_commute,
      Commute.all]
  · simp only [MonoidHom.comp_apply, map_mul f, map_inv f, mul_inv_cancel_comm]

private lemma sTr_one_ne : sTr (1 : SL(2, ℂ)) ≠ sTr (diag twoUnit) := by
  simp [sTr_eq, coe_diag]
  norm_num

/-- After a conjugation both sides go to themselves. -/
private lemma exists_conj_mapsTo (hm : 1 ≤ m)
    {φ : SurfaceGroup (m + 1) →* SurfaceGroup (m + 1)} (hφ : FixesCharacters φ) :
    ∃ v, ∀ p, v⁻¹ * φ (.of p) * v ∈ handleSide m (sideOf p) := by
  obtain ⟨B, hB, hcore⟩ := exists_bending_handles hm
  have hgen : ∀ p, ∃ v a, φ (.of p) = v * a * v⁻¹ ∧ B.AvoidsCore (sideOf p) a := by
    intro p
    obtain ⟨χ, hχc, hχ, hconj⟩ := exists_mark {p}
    have hmem : PresentedGroup.of p ∈ B.side (sideOf p) := hB ▸ of_mem_handleSide p
    obtain ⟨v, e, a, ha, hv⟩ :=
      Bending.exists_conj_mem (hφ.hasDegreeLE (B.hasDegreeLE_zero hmem))
    have htr : sTr (χ a) = sTr (diag twoUnit) := by
      rw [← hconj v a, ← hv, hφ χ, hχ, if_pos (Finset.mem_singleton_self p)]
    obtain rfl : e = sideOf p := by
      by_contra he
      refine sTr_one_ne ?_
      rw [← htr, map_eq_one_of_mem_handleSide (f := χ) (fun q hq => ?_) (hB ▸ ha)]
      rw [hχ, if_neg, map_one]
      rintro h
      exact he ((Finset.mem_singleton.1 h) ▸ hq.symm)
    refine ⟨v, a, hv, ha, fun y _ hy => ?_⟩
    rw [hcore] at hy
    obtain ⟨n, hn⟩ := hy
    have := congrArg χ hn
    simp only [map_zpow, hχc, one_zpow, hconj] at this
    exact sTr_one_ne (by rw [this, htr])
  choose v a hv ha using hgen
  have hsame : ∀ p q, sideOf q = sideOf p → (v p)⁻¹ * v q ∈ B.side (sideOf p) := by
    intro p q hpq
    have hdeg := (hφ.hasDegreeLE (B.hasDegreeLE_zero (e := sideOf p) (mul_mem
      (hB ▸ of_mem_handleSide p) (hpq ▸ hB ▸ of_mem_handleSide q)))).succ.conj (v p)⁻¹
    obtain ⟨s, hs, t, ht, hst⟩ := Bending.exists_eq_mul (v := (v p)⁻¹ * v q) (ha p) (ha q)
      (by simpa [map_mul, hv, mul_assoc] using hdeg)
    exact hst ▸ mul_mem hs (hpq ▸ ht)
  let p₀ : Fin (m + 1) × Fin 2 := (0, 0)
  let q₀ : Fin (m + 1) × Fin 2 := (Fin.succ ⟨0, hm⟩, 0)
  have hp₀ : sideOf p₀ = false := rfl
  have hq₀ : sideOf q₀ = true := by simp [sideOf, q₀]
  obtain ⟨s, hs, t, ht, hst⟩ := Bending.exists_eq_mul (v := (v p₀)⁻¹ * v q₀) (ha p₀) (ha q₀)
    (by
      have hdeg := (hφ.hasDegreeLE (B.hasDegreeLE_one (hB ▸ of_mem_handleSide p₀)
        (hB ▸ of_mem_handleSide q₀))).conj (v p₀)⁻¹
      simpa [map_mul, hv, mul_assoc] using hdeg)
  refine ⟨v p₀ * s, fun p => ?_⟩
  have hV : (v p₀ * s)⁻¹ * v p ∈ B.side (sideOf p) := by
    cases h : sideOf p
    · rw [show (v p₀ * s)⁻¹ * v p = s⁻¹ * ((v p₀)⁻¹ * v p) by group]
      exact mul_mem (inv_mem (hp₀ ▸ hs)) (hp₀ ▸ hsame p₀ p (h.trans hp₀.symm))
    · rw [show (v p₀ * s)⁻¹ * v p = s⁻¹ * ((v p₀)⁻¹ * v q₀) * ((v q₀)⁻¹ * v p) by group, hst,
        inv_mul_cancel_left]
      exact mul_mem (hq₀ ▸ ht) (hq₀ ▸ hsame q₀ p (h.trans hq₀.symm))
  rw [← hB, hv p, show (v p₀ * s)⁻¹ * (v p * a p * (v p)⁻¹) * (v p₀ * s) =
    (v p₀ * s)⁻¹ * v p * a p * ((v p₀ * s)⁻¹ * v p)⁻¹ by group]
  exact mul_mem (mul_mem hV (ha p).1) (inv_mem hV)

/-- On the first handle such an endomorphism is, up to a conjugation that keeps the sides, the
identity or the inversion of the generators. -/
private lemma exists_conj_firstHandle (hm : 1 ≤ m)
    {φ : SurfaceGroup (m + 1) →* SurfaceGroup (m + 1)} (hφ : FixesCharacters φ)
    (hside : ∀ p, φ (.of p) ∈ handleSide m (sideOf p)) :
    ∃ v, let ψ := (MulAut.conj v).toMonoidHom.comp φ
      (∀ q, ψ (otherHandles m (.of q)) ∈ (otherHandles m).range) ∧
        ψ (firstHandle m handleCommutator) = firstHandle m handleCommutator ∧
          ((∀ i, ψ (firstHandle m (.of i)) = firstHandle m (.of i)) ∨
            ∀ i, ψ (firstHandle m (.of i)) =
              firstHandle m (.of 1 * .of 0 * (.of i)⁻¹ * (.of 1 * .of 0)⁻¹)) := by
  obtain ⟨r, hr, -⟩ := exists_retraction hm
  have hA := firstHandle_injective hm
  obtain ⟨θ, hθ⟩ := exists_restrict (firstHandle m) φ fun i => hside (0, i)
  have hB : ∀ q, φ (otherHandles m (.of q)) ∈ (otherHandles m).range := fun q => by
    simpa [handleSide, sideOf, Fin.succ_ne_zero] using hside (q.1.succ, q.2)
  have hθfix : FixesCharacters θ := fun σ w => by
    simpa [← hθ, hr] using hφ (σ.comp r) (firstHandle m w)
  obtain ⟨w, ε, hε, -, hw⟩ := exists_conj_freeGroup le_rfl hθfix
  set cA := handleCommutator with hcA
  have hcB : firstHandle m cA ∈ (otherHandles m).range :=
    ⟨(orientableWord m)⁻¹, by rw [map_inv, otherHandles_orientableWord, inv_inv]⟩
  obtain ⟨n, hn⟩ : θ cA ∈ Subgroup.zpowers cA := by
    obtain ⟨B, hB', hcore⟩ := exists_bending_handles hm
    have h : φ (firstHandle m cA) ∈ B.core := by
      refine ⟨hB' ▸ ⟨θ cA, hθ cA⟩, ?_⟩
      rw [hB']
      obtain ⟨θ', hθ'⟩ := exists_restrict (otherHandles m) φ hB
      obtain ⟨b, hb⟩ := hcB
      exact hb ▸ ⟨θ' b, hθ' b⟩
    rw [hcore, ← hθ] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, hA ((map_zpow (firstHandle m) cA n).trans hn)⟩
  simp only at hn
  -- `z` conjugates the commutator to itself, and removing it keeps the sides
  have key : ∀ z : FreeGroup (Fin 2), θ cA = z * cA * z⁻¹ → θ cA = cA ∧
      ∀ q, (MulAut.conj (firstHandle m z⁻¹)).toMonoidHom.comp φ (otherHandles m (.of q)) ∈
        (otherHandles m).range := by
    intro z hz
    obtain rfl := handleCommutator_centralizer.2 z n (hz ▸ hn.symm)
    rw [zpow_one] at hn
    refine ⟨hn.symm, fun q => ?_⟩
    obtain ⟨j, rfl⟩ := handleCommutator_centralizer.1 z
      (commute_iff_eq _ _ |>.2 (mul_inv_eq_iff_eq_mul.1 (hz ▸ hn.symm)))
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [map_inv, map_zpow, inv_inv]
    exact mul_mem (mul_mem (inv_mem (zpow_mem hcB j)) (hB q)) (zpow_mem hcB j)
  rcases hε with rfl | rfl
  · simp only [zpow_one] at hw
    have hz : θ cA = w * cA * w⁻¹ := by
      simp only [hcA, handleCommutator, map_commutatorElement, hw]
      rw [commutatorElement_def, commutatorElement_def]; group
    obtain ⟨hfix, hq⟩ := key w hz
    refine ⟨firstHandle m w⁻¹, hq, ?_, .inl fun i => ?_⟩
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hθ,
        ← map_inv, ← map_mul, inv_inv]
      rw [hz]; congr 1; group
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hθ,
        ← map_inv, ← map_mul, inv_inv, hw]
      congr 1; group
  · simp only [zpow_neg, zpow_one] at hw
    set z := w * (.of 1 * .of 0)⁻¹ with hzdef
    have hz : θ cA = z * cA * z⁻¹ := by
      simp only [hcA, handleCommutator, map_commutatorElement, hw, hzdef]
      rw [commutatorElement_def, commutatorElement_def]; group
    obtain ⟨hfix, hq⟩ := key z hz
    refine ⟨firstHandle m z⁻¹, hq, ?_, .inr fun i => ?_⟩
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hθ,
        ← map_inv, ← map_mul, inv_inv]
      rw [hz]; congr 1; group
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hθ,
        ← map_inv, ← map_mul, inv_inv, hw, hzdef]
      congr 1; group

/-- The twist by a power of the curve is seen by a character. -/
private lemma eq_zero_of_forall_sTr {k : ℤ}
    (h : ∀ σ : FreeGroup (Fin 2) →* SL(2, ℂ),
      sTr (σ (.of 0 * (handleCommutator ^ k * .of 0 * (handleCommutator ^ k)⁻¹))) =
        sTr (σ (.of 0 * .of 0))) : k = 0 := by
  obtain ⟨σ, hσ, hne⟩ := exists_rep_handleCommutator
  have h' := h σ
  simp only [map_mul, map_inv σ, map_zpow σ, hσ, ← map_zpow diag, ← map_inv diag] at h'
  simp only [sTr_eq, mul_entry, coe_diag] at h'
  simp [Units.val_zpow_eq_zpow_val] at h'
  have h4 : ((4 : ℂ) ^ k) ≠ 0 := zpow_ne_zero _ (by norm_num)
  field_simp at h'
  have e : ((4 : ℂ) ^ k * (4 : ℂ) ^ k - 1) ^ 2 = 0 :=
    (mul_eq_zero.1 (show (σ (.of 0)).1 0 1 * (σ (.of 0)).1 1 0 *
      ((4 : ℂ) ^ k * (4 : ℂ) ^ k - 1) ^ 2 = 0 by linear_combination h')).resolve_left hne
  rw [sq_eq_zero_iff, sub_eq_zero, ← zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0)] at e
  have := zpow_right_injective₀ (a := (4 : ℝ)) (by norm_num) (by norm_num) (a₁ := k + k) (a₂ := 0)
    (by simpa [norm_zpow] using congrArg norm e)
  omega

/-- The same, after the inversion of the generators. -/
private lemma eq_neg_one_of_forall_sTr {k : ℤ}
    (h : ∀ σ : FreeGroup (Fin 2) →* SL(2, ℂ),
      sTr (σ ((.of 0)⁻¹ * handleCommutator ^ (k + 2) * (.of 0)⁻¹ * (handleCommutator ^ k)⁻¹)) =
        sTr (σ (.of 0 * .of 0))) : k = -1 := by
  obtain ⟨σ, hσ, hne⟩ := exists_rep_handleCommutator
  have h' := h σ
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  -- conjugating by the curve exchanges the two diagonal entries of the generator
  have hd : (σ (.of 0)).1 0 0 = 4 * (σ (.of 0)).1 1 1 := by
    have := congrArg sTr (show σ handleCommutator⁻¹ * σ (.of 0) =
        σ (.of 1) * σ (.of 0) * (σ (.of 1))⁻¹ by
      rw [map_inv, handleCommutator, map_commutatorElement, commutatorElement_def]; group)
    rw [sTr_conj, map_inv, hσ, ← map_inv, sTr_diag_mul, sTr_eq] at this
    simp at this
    linear_combination (-4 / 3 : ℂ) * this
  simp only [map_mul, map_inv σ, map_zpow σ, hσ, ← map_zpow diag, ← map_inv diag] at h'
  simp only [sTr_eq, mul_entry, coe_diag, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two] at h'
  simp [Units.val_zpow_eq_zpow_val, zpow_add₀ h4, hd] at h'
  have hk : ((4 : ℂ) ^ k) ≠ 0 := zpow_ne_zero _ h4
  field_simp at h'
  have e : (4 * (4 : ℂ) ^ k * (4 * (4 : ℂ) ^ k) - 1) ^ 2 = 0 :=
    (mul_eq_zero.1 (show (σ (.of 0)).1 0 1 * (σ (.of 0)).1 1 0 *
      (4 * (4 : ℂ) ^ k * (4 * (4 : ℂ) ^ k) - 1) ^ 2 = 0 by linear_combination h')).resolve_left hne
  rw [sq_eq_zero_iff, sub_eq_zero, ← zpow_one_add₀ h4, ← zpow_add₀ h4] at e
  have := zpow_right_injective₀ (a := (4 : ℝ)) (by norm_num) (by norm_num)
    (a₁ := 1 + k + (1 + k)) (a₂ := 0) (by simpa [norm_zpow] using congrArg norm e)
  omega

/-- Endomorphisms fixing the characters, once the first handle is normalised. -/
private lemma eq_id_or_hyperelliptic (hm : 1 ≤ m)
    {φ : SurfaceGroup (m + 1) →* SurfaceGroup (m + 1)} (hφ : FixesCharacters φ)
    (hB : ∀ q, φ (otherHandles m (.of q)) ∈ (otherHandles m).range)
    (hc : φ (firstHandle m handleCommutator) = firstHandle m handleCommutator)
    (hA : (∀ i, φ (firstHandle m (.of i)) = firstHandle m (.of i)) ∨
      ∀ i, φ (firstHandle m (.of i)) =
        firstHandle m (.of 1 * .of 0 * (.of i)⁻¹ * (.of 1 * .of 0)⁻¹)) :
    (∀ x, φ x = x) ∨ (m = 1 ∧ ∀ p, φ (.of p) = hyperellipticImage p) := by
  obtain ⟨r, hr, hr'⟩ := exists_retraction hm
  obtain ⟨θ, hθ⟩ := exists_restrict (otherHandles m) φ hB
  set cA := handleCommutator with hcA
  set cB := orientableWord m with hcBdef
  have hfix : θ cB = cB := otherHandles_injective (by
    rw [hθ, hcBdef, otherHandles_orientableWord, map_inv, hc])
  have hθfix : FixesCharacters θ := fun σ w => by
    obtain ⟨σ', hσ'⟩ := exists_extend_otherHandles σ
    simpa [← hθ, hσ'] using hφ σ' (otherHandles m w)
  let e := FreeGroup.freeGroupCongr (finProdFinEquiv (m := m) (n := 2))
  obtain ⟨w₀, ε, hε, h3, hw₀⟩ := exists_conj_freeGroup (n := m * 2) (by omega)
    (θ := (e.toMonoidHom.comp θ).comp e.symm.toMonoidHom) fun σ u => by
      simpa using hθfix (σ.comp e.toMonoidHom) (e.symm u)
  set w := e.symm w₀
  have hw : ∀ q, θ (.of q) = w * .of q ^ ε * w⁻¹ := fun q => by
    have hof : ∀ i, e.symm (.of i) = .of (finProdFinEquiv.symm i) := fun i => by simp [e]
    have h := congrArg e.symm (hw₀ (finProdFinEquiv q))
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, map_mul,
      map_inv, map_zpow, hof, Equiv.symm_apply_apply] at h
    exact h
  have hrc : r (otherHandles m cB) = cA⁻¹ := by
    rw [hcBdef, otherHandles_orientableWord, map_inv, hr]
  let q₀ : Fin m × Fin 2 := (⟨0, hm⟩, 1)
  have hsign : ∀ ε₁ : ℤ, (∃ v, φ (.of (0, 0)) = v * .of (0, 0) ^ ε₁ * v⁻¹) →
      ε₁ = 1 ∨ ε₁ = -1 → ε = ε₁ := by
    rintro ε₁ ⟨v, hv⟩ hε₁
    let p : Fin (m + 1) × Fin 2 := (0, 0)
    let q : Fin (m + 1) × Fin 2 := (q₀.1.succ, q₀.2)
    obtain ⟨χ, -, hχ, hconj⟩ := exists_mark {p, q}
    have h := hφ χ (.of p * .of q)
    rw [map_mul φ, map_mul χ, map_mul χ, hv, hconj,
      show φ (.of q) = otherHandles m w * .of q ^ ε * (otherHandles m w)⁻¹ by
        rw [← otherHandles_of q₀, ← hθ, hw]; simp,
      hconj, map_zpow, map_zpow, hχ, hχ,
      if_pos (by simp [p]), if_pos (by simp)] at h
    simp only [← map_zpow, ← map_mul, sTr_diag] at h
    rcases hε with rfl | rfl <;> rcases hε₁ with rfl | rfl <;>
      simp at h ⊢ <;> norm_num at h
  rcases hA with hA | hA
  · obtain rfl : ε = 1 := hsign 1 ⟨1, by simpa using hA 0⟩ (.inl rfl)
    simp only [zpow_one] at hw
    have hθw : ∀ u, θ u = w * u * w⁻¹ := DFunLike.congr_fun (f := θ)
      (g := (MulAut.conj w).toMonoidHom) (FreeGroup.ext_hom _ _ fun q => by simp [hw])
    obtain ⟨n, hn⟩ := orientableWord_centralizer hm
      (commute_iff_eq w cB |>.2 (mul_inv_eq_iff_eq_mul.1 ((hθw cB).symm.trans hfix)))
    simp only at hn
    have hn0 : -n = 0 := eq_zero_of_forall_sTr fun σ => by
      have h := hφ (σ.comp r) (firstHandle m (.of 0) * otherHandles m (.of q₀))
      rw [map_mul, hA, ← hθ, hw, ← hn] at h
      simp only [hcBdef] at hrc
      simp only [MonoidHom.comp_apply, map_mul (otherHandles m), map_inv (otherHandles m),
        map_zpow (otherHandles m), map_mul r, map_inv r, map_zpow r, hr, hrc, inv_zpow',
        show r (otherHandles m (.of q₀)) = .of 0 from hr' 1] at h
      exact h
    left
    have hw1 : w = 1 := by rw [← hn, neg_eq_zero.1 hn0, zpow_zero]
    refine DFunLike.congr_fun (g := MonoidHom.id _) (handles_hom_ext (fun u => ?_) fun u => ?_)
    · exact DFunLike.congr_fun (f := φ.comp (firstHandle m)) (g := firstHandle m)
        (FreeGroup.ext_hom _ _ fun i => hA i) u
    · simp [← hθ, hθw, hw1]
  · obtain rfl : ε = -1 :=
      hsign (-1) ⟨firstHandle m (.of 1 * .of 0), by simpa using hA 0⟩ (.inr rfl)
    obtain rfl : m = 1 := by
      by_contra hm1
      simpa using h3 (by omega)
    right
    refine ⟨rfl, ?_⟩
    simp only [zpow_neg, zpow_one] at hw
    set x : FreeGroup (Fin 1 × Fin 2) := .of (0, 0) with hx
    set y : FreeGroup (Fin 1 × Fin 2) := .of (0, 1) with hy
    have hcB : cB = ⁅x, y⁆ := by simp [hcBdef, orientableWord, x, y]
    obtain ⟨n, hn⟩ := orientableWord_centralizer hm (w := w * (y * x)⁻¹) (by
      rw [← hcBdef, commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
      refine Eq.trans ?_ hfix
      rw [hcB, map_commutatorElement, hx, hy, hw, hw, commutatorElement_def,
        commutatorElement_def]
      group)
    simp only at hn
    have hwn : w = cB ^ n * (y * x) := by rw [hn, inv_mul_cancel_right]
    have hrx : r (otherHandles 1 x) = .of 1 := hr' 0
    have hry : r (otherHandles 1 y) = .of 0 := hr' 1
    have hn1 : -n = -1 := eq_neg_one_of_forall_sTr fun σ => by
      have h := hφ (σ.comp r) (firstHandle 1 (.of 0) * otherHandles 1 y)
      rw [map_mul, hA, ← hθ, hy, hw, hwn, ← hy] at h
      simp only [MonoidHom.comp_apply, map_mul r, map_inv (otherHandles 1),
        map_mul (otherHandles 1),
        map_inv r, hr, hrx, hry, map_zpow (otherHandles 1), map_zpow r, hrc, inv_zpow'] at h
      rw [hcA] at h
      rw [show (-n + 2 : ℤ) = 1 + -n + 1 by ring, zpow_add_one, zpow_one_add]
      convert h using 3
      generalize handleCommutator ^ (-n) = C
      rw [handleCommutator, commutatorElement_def]
      group
    have hwxy : w = x * y := by
      rw [hwn, neg_inj.1 hn1, zpow_one, hcB, commutatorElement_def]; group
    intro p
    obtain ⟨i, j⟩ := p
    cases i using Fin.cases with
    | zero =>
      rw [← firstHandle_of, hA]
      simp [hyperellipticImage]
    | succ i =>
      rw [← otherHandles_of (i, j), ← hθ, hw, hwxy]
      fin_cases i
      simp [hyperellipticImage, x, y]

/-- An endomorphism of a closed surface group of genus at least two that fixes every character
in `SL(2, ℂ)` is inner, or in genus two the hyperelliptic involution up to conjugation. -/
theorem exists_conj_of_fixesCharacters (hg : 2 ≤ g) {φ : SurfaceGroup g →* SurfaceGroup g}
    (hφ : FixesCharacters φ) :
    (∃ v, ∀ x, φ x = v * x * v⁻¹) ∨
      (g = 2 ∧ ∃ v, ∀ p, φ (.of p) = v * hyperellipticImage p * v⁻¹) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨v, hv⟩ := exists_conj_mapsTo hm hφ
  have h₁ : FixesCharacters ((MulAut.conj v⁻¹).toMonoidHom.comp φ) := hφ.conj _
  obtain ⟨u, hB, hc, hA⟩ := exists_conj_firstHandle hm h₁ fun p => by simpa using hv p
  rcases eq_id_or_hyperelliptic hm (h₁.conj u) hB hc hA with h | ⟨h, h'⟩
  · refine .inl ⟨v * u⁻¹, fun x => ?_⟩
    conv_rhs => rw [← h x]
    simp [mul_assoc]
  · refine .inr ⟨by omega, v * u⁻¹, fun p => ?_⟩
    rw [← h' p]
    simp [mul_assoc]

end Canon.CharacterVariety.CharacterRigidity
