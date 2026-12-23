import Canon.Other.Proofs.Manifold.Morse.GradientLike
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Uniqueness of the Morse index

The change between two Morse charts at a point is differentiable with invertible derivative at the
origin, and this derivative carries one diagonal form to the other, so the indices agree.
-/

open Filter Set Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {f : M → ℝ} {p : M} {i i' : ℕ}
  {φ φ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The diagonal form with the signs of index `i`. -/
noncomputable def morseForm (i : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ l, morseSign i l * y l ^ 2

theorem morseForm_smul (i : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    morseForm i (t • y) = t ^ 2 * morseForm i y := by
  simp only [morseForm, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem continuous_morseForm (i : ℕ) :
    Continuous (morseForm i : EuclideanSpace ℝ (Fin n) → ℝ) := by
  unfold morseForm; fun_prop

omit [IsManifold (𝓡 n) ∞ M] in
/-- The change between two Morse charts at a point has a derivative at the origin which is
injective and carries the one form to the other. -/
theorem exists_linearMap_morseForm (h : IsMorseChart f p i φ) (h' : IsMorseChart f p i' φ') :
    ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      Function.Injective A ∧ ∀ v, morseForm i' (A v) = morseForm i v := by
  obtain ⟨hφ, hp, h0, hf⟩ := h
  obtain ⟨hφ', hp', h0', hf'⟩ := h'
  have hs : p = φ.symm 0 := by rw [← h0, φ.left_inv hp]
  have hs' : p = φ'.symm 0 := by rw [← h0', φ'.left_inv hp']
  have ht : (0 : EuclideanSpace ℝ (Fin n)) ∈ φ.target := h0 ▸ φ.map_source hp
  have ht' : (0 : EuclideanSpace ℝ (Fin n)) ∈ φ'.target := h0' ▸ φ'.map_source hp'
  have aux : ∀ {ψ ψ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))},
      ψ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M → ψ' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M →
      (0 : EuclideanSpace ℝ (Fin n)) ∈ ψ.target → ψ.symm 0 ∈ ψ'.source →
      DifferentiableAt ℝ (ψ' ∘ ψ.symm) 0 := fun hψ hψ' h1 h2 =>
    (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas hψ' h2)
      (contMDiffAt_symm_of_mem_maximalAtlas hψ h1))).differentiableAt (by simp)
  have hd := aux hφ hφ' ht (hs ▸ hp')
  have hd' := aux hφ' hφ ht' (hs' ▸ hp)
  set g := φ' ∘ φ.symm with hg
  have hg0 : g 0 = 0 := by simp only [hg, Function.comp_apply, ← hs, h0']
  refine ⟨fderiv ℝ g 0, ?_, fun v => ?_⟩
  · have hev : (φ ∘ φ'.symm) ∘ g =ᶠ[𝓝 0] id := by
      filter_upwards [φ.open_target.mem_nhds ht,
        (φ.continuousAt_symm ht).preimage_mem_nhds
          (φ'.open_source.mem_nhds (hs ▸ hp'))] with y hy hy'
      simp only [hg, Function.comp_apply, φ'.left_inv hy', φ.right_inv hy, id]
    have hc := fderiv_comp (𝕜 := ℝ) 0 (hg0.symm ▸ hd') hd
    rw [hev.fderiv_eq, fderiv_id] at hc
    exact Function.LeftInverse.injective (g := fderiv ℝ (φ ∘ φ'.symm) (g 0)) fun v =>
      (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) hc).symm
  · have hl := hd.hasFDerivAt.lim_real v
    simp only [zero_add, hg0, sub_zero] at hl
    have hlim : Tendsto (fun c : ℝ => morseForm i' (c • g (c⁻¹ • v))) atTop
        (𝓝 (morseForm i' (fderiv ℝ g 0 v))) :=
      ((continuous_morseForm i').tendsto _).comp hl
    have hsmall : Tendsto (fun c : ℝ => c⁻¹ • v) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v)
    have he : (fun c : ℝ => morseForm i' (c • g (c⁻¹ • v))) =ᶠ[atTop] fun _ => morseForm i v := by
      filter_upwards [hsmall.eventually (φ.open_target.mem_nhds ht),
        hsmall.eventually ((φ.continuousAt_symm ht).preimage_mem_nhds
          (φ'.open_source.mem_nhds (hs ▸ hp'))), eventually_gt_atTop (0 : ℝ)] with c hc hc' hpos
      have e₁ := hf _ (φ.map_target hc)
      have e₂ := hf' _ hc'
      rw [φ.right_inv hc] at e₁
      have e : morseForm i' (g (c⁻¹ • v)) = morseForm i (c⁻¹ • v) := by
        simp only [morseForm, hg, Function.comp_apply] at e₁ e₂ ⊢
        linarith
      rw [morseForm_smul, e, morseForm_smul]
      field_simp
    exact tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds

/-- The coordinate subspace of the coordinates in `s`. -/
def coordSubspace (s : Set (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {y | ∀ l, l ∉ s → y l = 0}
  add_mem' ha hb l hl := by simp [ha l hl, hb l hl]
  zero_mem' l hl := by simp
  smul_mem' c a ha l hl := by simp [ha l hl]

theorem finrank_coordSubspace (s : Set (Fin n)) [Fintype s] :
    finrank ℝ (coordSubspace s) = Fintype.card s := by
  classical
  let e : coordSubspace s ≃ₗ[ℝ] (s → ℝ) :=
    { toFun := fun y l => y.1 l
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl
      invFun := fun z => ⟨WithLp.toLp 2 fun l => if h : l ∈ s then z ⟨l, h⟩ else 0,
        fun l hl => by simp [hl]⟩
      left_inv := fun y => Subtype.ext (PiLp.ext fun l => by
        by_cases h : l ∈ s
        · simp [h]
        · simp [h, y.2 l h])
      right_inv := fun z => funext fun l => by simp [l.2] }
  rw [e.finrank_eq, Module.finrank_pi]

/-- A form of index `i` pulled back injectively to one of index `i'` has `i ≤ i'`. -/
theorem index_le_of_morseForm {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : Function.Injective A) (h : ∀ v, morseForm i' (A v) = morseForm i v)
    (hi : i ≤ n) (hi' : i' ≤ n) : i ≤ i' := by
  classical
  by_contra hlt
  let N : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (coordSubspace {l : Fin n | (l : ℕ) < i}).map A.toLinearMap
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := coordSubspace {l : Fin n | i' ≤ (l : ℕ)}
  have hN : finrank ℝ N = i := by
    rw [← (Submodule.equivMapOfInjective A.toLinearMap hA _).finrank_eq, finrank_coordSubspace,
      Fintype.card_congr (β := Fin i) ⟨fun l => ⟨l.1, l.2⟩, fun l => ⟨⟨l, by omega⟩, l.2⟩,
        fun l => rfl, fun l => rfl⟩, Fintype.card_fin]
  have hP : finrank ℝ P = n - i' := by
    let e : {l : Fin n | i' ≤ (l : ℕ)} ≃ Fin (n - i') :=
      { toFun := fun l => ⟨(l.1 : ℕ) - i', by have : i' ≤ (l.1 : ℕ) := l.2; omega⟩
        invFun := fun l => ⟨⟨i' + l, by omega⟩, Nat.le_add_right i' l⟩
        left_inv := fun l => by
          have : i' ≤ (l.1 : ℕ) := l.2
          exact Subtype.ext (Fin.ext (show i' + ((l.1 : ℕ) - i') = l.1 by omega))
        right_inv := fun l => Fin.ext (show i' + (l : ℕ) - i' = l by omega) }
    rw [finrank_coordSubspace, Fintype.card_congr e, Fintype.card_fin]
  have hle := Submodule.finrank_sup_add_finrank_inf_eq N P
  have hsup := Submodule.finrank_le (N ⊔ P)
  rw [finrank_euclideanSpace_fin] at hsup
  have hne : N ⊓ P ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hle; omega
  obtain ⟨w, ⟨⟨v, hv, rfl⟩, hw⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  simp only [ContinuousLinearMap.coe_coe] at hw0 hw
  have hneg : morseForm i v < 0 := by
    have hv0 : v ≠ 0 := fun e => hw0 (by simp [e])
    obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hv0 (PiLp.ext hall)
    refine Finset.sum_neg' (fun j _ => ?_) ⟨l, Finset.mem_univ _, ?_⟩
    · rcases lt_or_ge (j : ℕ) i with hj | hj
      · simp [morseSign, hj, sq_nonneg]
      · simp [hv j (by simp [hj])]
    · have hl' : (l : ℕ) < i := by by_contra hh; exact hl (hv l (by simpa using hh))
      simp only [morseSign, if_pos hl']
      nlinarith [mul_self_pos.2 hl]
  have hpos : 0 ≤ morseForm i' (A v) := Finset.sum_nonneg fun j _ => by
    rcases lt_or_ge (j : ℕ) i' with hj | hj
    · simp [hw j (by simp [hj])]
    · simp [morseSign, not_lt.2 hj, sq_nonneg]
  linarith [h v]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The Morse index of a point is unique. -/
theorem HasMorseIndex.unique (h : HasMorseIndex n f p i) (h' : HasMorseIndex n f p i') :
    i = i' := by
  obtain ⟨hi, φ, hφ⟩ := h
  obtain ⟨hi', φ', hφ'⟩ := h'
  obtain ⟨A, hA, hAf⟩ := exists_linearMap_morseForm hφ hφ'
  obtain ⟨B, hB, hBf⟩ := exists_linearMap_morseForm hφ' hφ
  exact le_antisymm (index_le_of_morseForm hA hAf hi hi') (index_le_of_morseForm hB hBf hi' hi)

end Canon
