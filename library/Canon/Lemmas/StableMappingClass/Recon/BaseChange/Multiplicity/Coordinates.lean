/-
Linear coordinates at a transversal pair of subspaces.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinates at a transversal pair

Let a finite group act linearly on `E`, fix the intersection of the subspaces `A` and `B` and
have `A` transversal to every translate of `B`.  An average of a projection onto the intersection
is invariant, and the pairs in `A × B` with equal images under it are a complement both of the
diagonal of the intersection in `A × B` and of the graphs of the group on `B` in `E × B`.

## Main results

* `StableMappingClass.Recon.exists_invariant_retraction`: the invariant projection.
* `StableMappingClass.Recon.exists_transversal_coordinates`: the coordinates.
-/

open Set Module

noncomputable section

namespace StableMappingClass.Recon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {G : Type*} [Group G] [Finite G] (act : G →* (E ≃L[ℂ] E)) {m : ℕ}

/-- **An invariant projection** onto a subspace fixed by the group. -/
theorem exists_invariant_retraction {I : Submodule ℂ E} (hI : finrank ℂ I = m)
    (hfix : ∀ γ, ∀ v ∈ I, act γ v = v) :
    ∃ (ι : (Fin m → ℂ) →L[ℂ] E) (R : E →L[ℂ] (Fin m → ℂ)), (∀ i, ι i ∈ I) ∧
      (∀ i, R (ι i) = i) ∧ (∀ v ∈ I, ι (R v) = v) ∧ ∀ γ v, R (act γ v) = R v := by
  have := Fintype.ofFinite G
  let e : (Fin m → ℂ) ≃L[ℂ] I :=
    ((finBasisOfFinrankEq ℂ I hI).equivFun.symm).toContinuousLinearEquiv
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl I
  let R₀ : E →L[ℂ] (Fin m → ℂ) :=
    (e.symm : I →L[ℂ] (Fin m → ℂ)).comp (I.projectionOnto p hp).toContinuousLinearMap
  have hR₀ : ∀ v (hv : v ∈ I), R₀ v = e.symm ⟨v, hv⟩ := fun v hv =>
    congrArg e.symm (Submodule.projectionOnto_apply_left hp ⟨v, hv⟩)
  let R : E →L[ℂ] (Fin m → ℂ) :=
    (Fintype.card G : ℂ)⁻¹ • ∑ γ : G, R₀.comp (act γ : E →L[ℂ] E)
  have hR : ∀ v, R v = (Fintype.card G : ℂ)⁻¹ • ∑ γ : G, R₀ (act γ v) := fun v => by simp [R]
  have hRI : ∀ v (hv : v ∈ I), R v = e.symm ⟨v, hv⟩ := fun v hv => by
    rw [hR, Finset.sum_congr rfl fun γ _ => (congrArg R₀ (hfix γ v hv)).trans (hR₀ v hv),
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  refine ⟨I.subtypeL.comp (e : (Fin m → ℂ) →L[ℂ] I), R, fun i => (e i).2,
    fun i => (hRI _ (e i).2).trans (e.symm_apply_apply i), fun v hv => ?_, fun γ v => ?_⟩
  · rw [hRI v hv]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · rw [hR, hR]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun δ => congrArg R₀ ?_
    rw [Equiv.coe_mulRight, map_mul]
    rfl

/-- **Transversal coordinates**: a map `ν` into the pairs in `A × B` with first entry killed by
`R`, which meets each graph only at `0`. -/
theorem exists_transversal_coordinates {A B : Submodule ℂ E}
    (hm : finrank ℂ ↥(A ⊓ B) = m)
    (hsup : ∀ γ, A ⊔ B.map (act γ).toLinearEquiv.toLinearMap = ⊤)
    (hfix : ∀ γ, ∀ v ∈ A ⊓ B, act γ v = v) :
    ∃ (ι : (Fin m → ℂ) →L[ℂ] E) (R : E →L[ℂ] (Fin m → ℂ)) (ν : E →L[ℂ] E × B),
      (∀ i, ι i ∈ A ⊓ B) ∧ (∀ i, R (ι i) = i) ∧ (∀ γ v, R (act γ v) = R v) ∧
      (∀ n, (ν n).1 ∈ A ∧ R (ν n).1 = 0) ∧
      ∀ γ n, (ν n).1 = act γ (ν n).2 → n = 0 := by
  obtain ⟨ι, R, hι, hRι, hιR, hR⟩ := exists_invariant_retraction act hm hfix
  have h2 : A ⊔ B = ⊤ := by
    have h := hsup 1
    rwa [map_one, show (1 : E ≃L[ℂ] E).toLinearEquiv.toLinearMap = LinearMap.id from rfl,
      Submodule.map_id] at h
  let K : Submodule ℂ E := A ⊓ LinearMap.ker (R : E →ₗ[ℂ] (Fin m → ℂ))
  -- the pairs have the dimension of the space
  have hdim : finrank ℂ K + finrank ℂ B = finrank ℂ E := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [h2, finrank_top, hm] at h1
    let r : A →ₗ[ℂ] (Fin m → ℂ) := (R : E →ₗ[ℂ] (Fin m → ℂ)).comp A.subtype
    have hr : Function.Surjective r := fun i => ⟨⟨ι i, (hι i).1⟩, hRι i⟩
    have h3 := r.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hr, finrank_top, finrank_fin_fun] at h3
    have h4 : finrank ℂ (LinearMap.ker r) = finrank ℂ K :=
      LinearEquiv.finrank_eq ((Submodule.equivMapOfInjective A.subtype A.injective_subtype
        (LinearMap.ker r)).trans (LinearEquiv.ofEq _ _ (by
          ext v
          simp only [Submodule.mem_map, LinearMap.mem_ker, K, Submodule.mem_inf]
          exact ⟨fun ⟨w, hw, hwv⟩ => hwv ▸ ⟨w.2, hw⟩, fun h => ⟨⟨v, h.1⟩, h.2, rfl⟩⟩)))
    omega
  let e : E ≃ₗ[ℂ] K × B := LinearEquiv.ofFinrankEq E (K × B) (by rw [finrank_prod, hdim])
  let ν : E →L[ℂ] E × B :=
    ((K.subtype.prodMap (LinearMap.id : B →ₗ[ℂ] B)).comp e.toLinearMap).toContinuousLinearMap
  have hν : ∀ n, ν n = (((e n).1 : E), (e n).2) := fun n => rfl
  refine ⟨ι, R, ν, hι, hRι, hR, fun n => by rw [hν]; exact (e n).1.2, fun γ n hn => ?_⟩
  rw [hν] at hn
  -- a translate of a vector of `B` in `A` lies in the intersection
  have hle : A ⊓ B ≤ A ⊓ B.map (act γ).toLinearEquiv.toLinearMap := fun v hv =>
    ⟨hv.1, ⟨v, hv.2, hfix γ v hv⟩⟩
  have heq : A ⊓ B = A ⊓ B.map (act γ).toLinearEquiv.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
    have h1' := Submodule.finrank_sup_add_finrank_inf_eq A
      (B.map (act γ).toLinearEquiv.toLinearMap)
    rw [h2] at h1
    rw [hsup γ, LinearEquiv.finrank_map_eq] at h1'
    omega
  have ha : ((e n).1 : E) ∈ A ⊓ B := heq.ge ⟨(e n).1.2.1, ⟨_, (e n).2.2, hn.symm⟩⟩
  have ha0 : ((e n).1 : E) = 0 := by
    rw [← hιR _ ha, show R ((e n).1 : E) = 0 from (e n).1.2.2, map_zero]
  have hb0 : (e n).2 = 0 := Subtype.ext ((act γ).map_eq_zero_iff.1 (hn.symm.trans ha0))
  exact e.map_eq_zero_iff.1 (Prod.ext (Subtype.ext ha0) hb0)

end StableMappingClass.Recon
