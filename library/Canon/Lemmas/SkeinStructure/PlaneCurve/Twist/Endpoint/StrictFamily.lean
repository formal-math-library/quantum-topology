/-
The family of the strict flags of the pairs with value one at a given pair.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.CutFlagsCoord
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.DualFamily
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.OrbitPieces

/-!
# Strict flags over the orbit pieces

The strict flags with a cut of the pairs of product `1` with `ξ₀` lie over nilpotent pairs, and a
change of coordinates carries them to those of the moved pair.  So over pieces of orbits their
Euler characteristic is that of the pieces times those of the flags of one pair in each.

## Main definitions

* `SkeinStructure.PlaneCurve.strictFamily`.

## Main results

* `SkeinStructure.PlaneCurve.chi_strictFamily_eq_sum`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n m : ℕ}

/-- The strict flags of the pairs of product `1` with `ξ₀`, with their pairs. -/
def strictFamily (d : Fin (m + 1) → ℕ) (r : Fin (m + 1))
    (ξ₀ : (Fin n × Fin n) ⊕ Fin n → ℂ) :
    Set ((Fin (m + 1) × Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin n) → ℂ) :=
  {z | ∃ (F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ)) (a : End ℂ (Fin n → ℂ))
      (η : Dual ℂ (Fin n → ℂ)), z ∘ Sum.inl = flagVec F ∧ z ∘ Sum.inr = pairVec a η ∧
      tupleSubspace F ∈ cutFlags true d r a η ∧ pairVec a η ⬝ᵥ ξ₀ = 1}

/-- A change of coordinates carries the flags with a cut to those of the moved pair. -/
theorem map_mem_cutFlags {ι : Type} {strict : Bool} {d : Fin (m + 1) → ℕ} {r : Fin (m + 1)}
    (e : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ) {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)}
    {F : Fin (m + 1) → Submodule ℂ (ι → ℂ)} (hF : tupleSubspace F ∈ cutFlags strict d r a η) :
    tupleSubspace (fun i => (F i).map e.toLinearMap) ∈
      cutFlags strict d r (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap)
        (η ∘ₗ e.symm.toLinearMap) := by
  obtain ⟨F', hP, hmono, hlast, hdim, hinv, hker⟩ := hF
  obtain rfl := tupleSubspace_injective hP
  refine ⟨_, rfl, fun i j hij => Submodule.map_mono (hmono hij),
    by rw [hlast, Submodule.map_top, LinearEquiv.range],
    fun i => (e.finrank_map_eq _).trans (hdim i), fun i => ?_, ?_⟩
  · have h : ((F i).map e.toLinearMap).map (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) =
        ((F i).map a).map e.toLinearMap := by
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
      ext v
      simp
    rw [h]
    refine (Submodule.map_mono (hinv i)).trans_eq ?_
    cases strict <;> simp [Submodule.map_iSup]
  · rintro _ ⟨v, hv, rfl⟩
    simpa using hker hv

/-- Invertible matrices carry members of the family to members. -/
theorem act_mem_strictFamily {d : Fin (m + 1) → ℕ} {r : Fin (m + 1)}
    {ξ₀ : (Fin n × Fin n) ⊕ Fin n → ℂ} {h : Matrix (Fin n) (Fin n) ℂ} (hh : IsUnit h.det)
    {z : (Fin (m + 1) × Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin n) → ℂ}
    (hz : z ∈ strictFamily d r ξ₀) (h1 : pairAct h (z ∘ Sum.inr) ⬝ᵥ ξ₀ = 1) :
    Sum.elim (flagAct h (z ∘ Sum.inl)) (pairAct h (z ∘ Sum.inr)) ∈ strictFamily d r ξ₀ := by
  obtain ⟨F, a, η, hF, hw, hP, -⟩ := hz
  let e : (Fin n → ℂ) ≃ₗ[ℂ] Fin n → ℂ := LinearEquiv.ofLinearMap h.toLin' h⁻¹.toLin'
    (by rw [← Matrix.toLin'_mul, mul_nonsing_inv h hh, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, nonsing_inv_mul h hh, Matrix.toLin'_one])
  have he : LinearMap.toMatrix' e.toLinearMap = h := LinearMap.toMatrix'_toLin' h
  have hvec := (pairVec_conj e a η).2
  rw [he] at hvec
  rw [hw] at h1 ⊢
  have hmap : (fun i => (F i).map h.toLin') = fun i => (F i).map e.toLinearMap := rfl
  rw [← hvec] at h1
  rw [hF, flagAct_flagVec hh, hmap, ← hvec]
  exact ⟨_, _, _, Sum.elim_comp_inl _ _, Sum.elim_comp_inr _ _, map_mem_cutFlags e hP, h1⟩

/-- **Strict flags over orbit pieces.** -/
theorem chi_strictFamily_eq_sum {d : Fin (m + 1) → ℕ} {ρ : Fin (m + 1)}
    {ξ₀ : (Fin n × Fin n) ⊕ Fin n → ℂ} {N : ℕ}
    {U : Fin N → Set ((Fin n × Fin n) ⊕ Fin n → ℂ)} {r : Fin N → (Fin n × Fin n) ⊕ Fin n → ℂ}
    {g : Fin N → ((Fin n × Fin n) ⊕ Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ k, IsConstructible (complexCoord ⁻¹' U k))
    (hd : Pairwise fun k m => Disjoint (U k) (U m))
    (hcov : {ξ | IsNilpotent (vecMatrix ξ) ∧ ξ ⬝ᵥ ξ₀ = 1} = ⋃ k, U k) (hr : ∀ k, r k ∈ U k)
    (hg : ∀ k i j, IsRationalOn (fun z => g k (complexCoord z) i j) (complexCoord ⁻¹' U k))
    (hgU : ∀ k, ∀ ξ ∈ U k, IsUnit (g k ξ).det ∧ pairAct (g k ξ) ξ = r k)
    (hE : IsConstructible (complexCoord ⁻¹' strictFamily d ρ ξ₀)) :
    chi (complexCoord ⁻¹' strictFamily d ρ ξ₀) =
      ∑ k, chi (complexCoord ⁻¹' U k) * subspaceChi (cutFlags true d ρ (vecMatrix (r k)).toLin'
        (dotProductEquiv ℂ (Fin n) (r k ∘ Sum.inr))) := by
  have h1 : ∀ k, ∀ ξ ∈ U k, ξ ⬝ᵥ ξ₀ = 1 := fun k ξ hξ =>
    (hcov.ge (mem_iUnion_of_mem k hξ)).2
  refine (chi_eq_sum_mul_fibres (r := r) hU hd hg (fun k ξ hξ => (hgU k ξ hξ).1) hE
    (fun z hz => ?_)
    flagAct (range flagVec) (fun z hz => ⟨_, hz.choose_spec.choose_spec.choose_spec.1.symm⟩)
    (fun X h u hh hdet hu hmem q => isRationalOn_flagAct hh hdet hu
      (fun x hx => let ⟨F, hF⟩ := hmem x hx; ⟨F, hF.symm⟩) q)
    (fun h u hh => ?_) (fun k z hz hzU => ?_) fun k u hu ξ hξ => ?_).2.trans
      (Finset.sum_congr rfl fun k _ => ?_)
  · obtain ⟨F, a, η, hF, hw, ⟨F', hP, hmono, hlast, hdim, hinv, hker⟩, hpair⟩ := hz
    refine hcov.le ⟨?_, by rw [hw]; exact hpair⟩
    -- a strict flag makes the operator nilpotent
    obtain rfl := tupleSubspace_injective hP
    have hlt : ∀ (j : ℕ) (i : Fin (m + 1)), (i : ℕ) < j → (F i).map (a ^ j) = ⊥ := by
      intro j
      induction j with
      | zero => intro i hi; simp at hi
      | succ j ih =>
        intro i hi
        rw [pow_succ, Module.End.mul_eq_comp, Submodule.map_comp, eq_bot_iff]
        refine (Submodule.map_mono (hinv i)).trans ?_
        simp only [Submodule.map_iSup, if_true]
        exact iSup₂_le fun i' hi' => (ih i' (by have : (i' : ℕ) < i := hi'; lia)).le
    have hnil : IsNilpotent a := ⟨m + 1, LinearMap.ext fun v => by
      have h := hlt (m + 1) (Fin.last m) (by simp)
      rw [hlast] at h
      simpa [h] using Submodule.mem_map_of_mem (f := a ^ (m + 1)) (Submodule.mem_top (x := v))⟩
    rw [hw, vecMatrix_pairVec]
    exact hnil.map LinearMap.toMatrixAlgEquiv'.toMonoidWithZeroHom
  · rintro ⟨F, rfl⟩
    rw [flagAct_flagVec hh, flagAct_flagVec (isUnit_nonsing_inv_det h hh)]
    simp [← Submodule.map_comp, ← Matrix.toLin'_mul, nonsing_inv_mul h hh]
  · obtain ⟨hdet, hrk⟩ := hgU k _ hzU
    rw [← hrk]
    exact act_mem_strictFamily hdet hz (hrk ▸ h1 k _ (hr k))
  · obtain ⟨hdet, hrk⟩ := hgU k ξ hξ
    have hback : pairAct (g k ξ)⁻¹ (r k) = ξ := by
      rw [← hrk, ← pairAct_mul, nonsing_inv_mul _ hdet, pairAct_one]
    have := act_mem_strictFamily (h := (g k ξ)⁻¹) (isUnit_nonsing_inv_det _ hdet) hu
      (by rw [Sum.elim_comp_inr, hback]; exact h1 k ξ hξ)
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, hback] at this
  · congr 1
    obtain ⟨-, h⟩ := subspaceChi_eq_chi_flagVec
      (isConstructible_cutFlags true d ρ (vecMatrix (r k)).toLin'
        (dotProductEquiv ℂ (Fin n) (r k ∘ Sum.inr)))
      fun P hP => ⟨_, hP.choose_spec.1⟩
    rw [← h]
    congr 1
    ext x
    constructor
    · rintro ⟨F, a, η, hF, hw, hP, -⟩
      rw [Sum.elim_comp_inl] at hF
      rw [Sum.elim_comp_inr, ← pairVec_vecMatrix (r k)] at hw
      obtain ⟨rfl, rfl⟩ := pairVec_injective hw
      exact ⟨F, hP, hF.symm⟩
    · rintro ⟨F, hP, hx⟩
      exact ⟨F, _, _, by rw [Sum.elim_comp_inl, hx], by
        rw [Sum.elim_comp_inr, pairVec_vecMatrix], hP, by
        rw [pairVec_vecMatrix]; exact h1 k _ (hr k)⟩

end SkeinStructure.PlaneCurve

end
