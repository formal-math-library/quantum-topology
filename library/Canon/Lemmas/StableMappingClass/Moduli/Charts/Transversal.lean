/-
A linear slice transversal to the orbits of a holomorphic change of parameters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Transversal slices

A holomorphic `Λ (w, v)` near `0` with `Λ (w, 0) = w` and injective derivative in `v` at the
origin has a linear slice transversal to it: near `0` every `w` is `Λ (ι s, v)` for unique small
`(s, v)`, depending holomorphically on `w`.

## Main results

* `exists_transversal_slice`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {m r d : ℕ}

/-- **A transversal slice.** -/
theorem exists_transversal_slice {Λ : (Fin m → ℂ) × (Fin r → ℂ) → Fin m → ℂ}
    {U : Set ((Fin m → ℂ) × (Fin r → ℂ))} (hU : IsOpen U) (h0U : 0 ∈ U)
    (hΛ : DifferentiableOn ℂ Λ U) (hid : ∀ᶠ w in 𝓝 0, Λ (w, 0) = w)
    (hinj : ∀ v, fderiv ℂ Λ 0 (0, v) = 0 → v = 0) (hm : d + r = m) :
    ∃ (ι : (Fin d → ℂ) →L[ℂ] (Fin m → ℂ)) (Ω : Set (Fin m → ℂ))
      (N : Set ((Fin d → ℂ) × (Fin r → ℂ))) (π : (Fin m → ℂ) → Fin d → ℂ)
      (β : (Fin m → ℂ) → Fin r → ℂ),
      Function.Injective ι ∧ IsOpen Ω ∧ 0 ∈ Ω ∧ IsOpen N ∧ 0 ∈ N ∧
      DifferentiableOn ℂ π Ω ∧ DifferentiableOn ℂ β Ω ∧ π 0 = 0 ∧ β 0 = 0 ∧
      (∀ w ∈ Ω, (π w, β w) ∈ N ∧ (ι (π w), β w) ∈ U ∧ Λ (ι (π w), β w) = w) ∧
      (∀ p ∈ N, ∀ p' ∈ N, Λ (ι p.1, p.2) = Λ (ι p'.1, p'.2) → p = p') ∧
      (∀ s, ι s ∈ Ω → (s, (0 : Fin r → ℂ)) ∈ N → π (ι s) = s ∧ β (ι s) = 0) ∧
      ∀ l : (Fin m → ℂ) →ₗ[ℂ] ℂ, l ≠ 0 → (∀ v, l (fderiv ℂ Λ 0 (0, v)) = 0) →
        ∃ s, l (ι s) ≠ 0 := by
  obtain ⟨A, hA⟩ : ∃ A : (Fin r → ℂ) →L[ℂ] (Fin m → ℂ),
      A = (fderiv ℂ Λ 0).comp (ContinuousLinearMap.inr ℂ (Fin m → ℂ) (Fin r → ℂ)) := ⟨_, rfl⟩
  have hAinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => hinj v ?_
    rw [hA] at hv
    simpa using hv
  obtain ⟨Q, hQ⟩ := (LinearMap.range A.toLinearMap).exists_isCompl
  have hQd : Module.finrank ℂ Q = Module.finrank ℂ (Fin d → ℂ) := by
    have h := Submodule.finrank_add_eq_of_isCompl hQ
    rw [LinearMap.finrank_range_of_inj hAinj] at h
    simp only [Module.finrank_fin_fun] at h ⊢
    omega
  let eQ : (Fin d → ℂ) ≃ₗ[ℂ] Q := LinearEquiv.ofFinrankEq _ _ hQd.symm
  let ι : (Fin d → ℂ) →L[ℂ] (Fin m → ℂ) :=
    (Q.subtype.comp eQ.toLinearMap).toContinuousLinearMap
  have hι : ∀ s, ι s = eQ s := fun _ => rfl
  have hιinj : Function.Injective ι := fun s s' h => eQ.injective (Subtype.ext h)
  obtain ⟨B, hB⟩ : ∃ B : ((Fin d → ℂ) × (Fin r → ℂ)) →L[ℂ] (Fin m → ℂ), B = ι.coprod A :=
    ⟨_, rfl⟩
  have hBbij : Function.Bijective B := by
    refine ⟨(injective_iff_map_eq_zero B).2 fun p hp => ?_, fun w => ?_⟩
    · rw [hB, ContinuousLinearMap.coprod_apply] at hp
      have hmem : ι p.1 ∈ LinearMap.range A.toLinearMap ⊓ Q :=
        ⟨⟨-p.2, by
          show A (-p.2) = ι p.1
          rw [map_neg]
          exact neg_eq_of_add_eq_zero_left hp⟩, (eQ p.1).2⟩
      rw [hQ.disjoint.eq_bot, Submodule.mem_bot] at hmem
      have h1 : p.1 = 0 := hιinj (hmem.trans (map_zero ι).symm)
      rw [hmem, zero_add] at hp
      exact Prod.ext h1 (hAinj (hp.trans (map_zero A).symm))
    · have hw : w ∈ LinearMap.range A.toLinearMap ⊔ Q := hQ.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨_, ⟨v, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 hw
      exact ⟨(eQ.symm ⟨q, hq⟩, v), by simp [hB, hι, add_comm]⟩
  -- the map to be inverted
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin d → ℂ) × (Fin r → ℂ) → Fin m → ℂ,
      Ψ = fun p => Λ (ι p.1, p.2) := ⟨_, rfl⟩
  let j : ((Fin d → ℂ) × (Fin r → ℂ)) →L[ℂ] ((Fin m → ℂ) × (Fin r → ℂ)) :=
    ι.prodMap (ContinuousLinearMap.id ℂ (Fin r → ℂ))
  have hj : ∀ p, j p = (ι p.1, p.2) := fun _ => rfl
  obtain ⟨U', hU'⟩ : ∃ U', U' = j ⁻¹' U := ⟨_, rfl⟩
  have hU'o : IsOpen U' := hU' ▸ hU.preimage j.continuous
  have h0U' : 0 ∈ U' := by simpa [hU'] using h0U
  have hΨd : DifferentiableOn ℂ Ψ U' := by
    rw [hΨ, hU']
    exact hΛ.comp j.differentiable.differentiableOn fun p hp => hp
  have hΛ0 : HasFDerivAt Λ (fderiv ℂ Λ 0) 0 :=
    (hΛ.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
  have hderiv : HasFDerivAt Ψ B 0 := by
    have h : HasFDerivAt Ψ ((fderiv ℂ Λ 0).comp j) 0 := by
      rw [hΨ]
      exact (show HasFDerivAt Λ (fderiv ℂ Λ 0) (j 0) by rwa [map_zero]).comp 0 j.hasFDerivAt
    refine h.congr_fderiv ?_
    -- on the first factor the derivative is the identity
    have hfst : ∀ w, fderiv ℂ Λ 0 (w, 0) = w := fun w => by
      have h₁ : HasFDerivAt (fun w : Fin m → ℂ => Λ (w, 0))
          ((fderiv ℂ Λ 0).comp (ContinuousLinearMap.inl ℂ (Fin m → ℂ) (Fin r → ℂ))) 0 :=
        (show HasFDerivAt Λ (fderiv ℂ Λ 0)
          (ContinuousLinearMap.inl ℂ (Fin m → ℂ) (Fin r → ℂ) 0) by rwa [map_zero]).comp
          (0 : Fin m → ℂ) (ContinuousLinearMap.inl ℂ (Fin m → ℂ) (Fin r → ℂ)).hasFDerivAt
      have h₂ := h₁.congr_of_eventuallyEq (f₁ := id) (hid.mono fun w hw => hw.symm)
      exact DFunLike.congr_fun (h₂.unique (hasFDerivAt_id 0)) w
    refine ContinuousLinearMap.ext fun p => ?_
    rw [hB, ContinuousLinearMap.comp_apply, hj, ContinuousLinearMap.coprod_apply,
      show ((ι p.1, p.2) : (Fin m → ℂ) × (Fin r → ℂ)) = (ι p.1, 0) + (0, p.2) by simp, map_add,
      hfst, hA]
    rfl
  let eB : ((Fin d → ℂ) × (Fin r → ℂ)) ≃L[ℂ] (Fin m → ℂ) :=
    (LinearEquiv.ofBijective B.toLinearMap hBbij).toContinuousLinearEquiv
  have hderiv' : HasFDerivAt Ψ
      (eB : ((Fin d → ℂ) × (Fin r → ℂ)) →L[ℂ] (Fin m → ℂ)) 0 :=
    hderiv.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hsmooth : ContDiffAt ℂ ∞ Ψ 0 :=
    (contDiffOn_of_differentiableOn hU'o hΨd).contDiffAt (hU'o.mem_nhds h0U')
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨e, he⟩ : ∃ e, e = hsmooth.toOpenPartialHomeomorph Ψ hderiv' hn := ⟨_, rfl⟩
  have hecoe : ⇑e = Ψ := by rw [he]; rfl
  have he0 : (0 : (Fin d → ℂ) × (Fin r → ℂ)) ∈ e.source :=
    he ▸ hsmooth.mem_toOpenPartialHomeomorph_source hderiv' hn
  have hΨ0 : Ψ 0 = 0 := by simpa [hΨ] using hid.self_of_nhds
  have hsymm : ContDiffAt ℂ ∞ e.symm 0 := by
    have h := hsmooth.to_localInverse hderiv' hn
    rw [hΨ0] at h
    rw [he]
    exact h
  obtain ⟨T, hT, hTd⟩ := hsymm.contDiffOn (m := 1) (by simp) (by simp)
  have h0t : (0 : Fin m → ℂ) ∈ e.target := by
    have := e.map_source he0
    rwa [hecoe, hΨ0] at this
  have hs0 : e.symm 0 = 0 := by
    have := e.left_inv he0
    rwa [hecoe, hΨ0] at this
  have hpre : e.symm ⁻¹' U' ∈ 𝓝 (0 : Fin m → ℂ) :=
    (e.continuousAt_symm h0t).preimage_mem_nhds (by rw [hs0]; exact hU'o.mem_nhds h0U')
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.mem_nhds_iff.1
    (inter_mem hT (inter_mem (e.open_target.mem_nhds h0t) (inter_mem hpre hid)))
  obtain ⟨N, hN⟩ : ∃ N, N = e.source ∩ U' ∩ e ⁻¹' O := ⟨_, rfl⟩
  have hNo : IsOpen N := by
    rw [hN, inter_right_comm]
    exact (e.isOpen_inter_preimage hOo).inter hU'o
  have h0N : 0 ∈ N := hN ▸ ⟨⟨he0, h0U'⟩, by rwa [mem_preimage, hecoe, hΨ0]⟩
  refine ⟨ι, O, N, fun w => (e.symm w).1, fun w => (e.symm w).2, hιinj, hOo, h0O, hNo, h0N,
    (hTd.differentiableOn one_ne_zero).fst.mono fun w hw => (hO hw).1,
    (hTd.differentiableOn one_ne_zero).snd.mono fun w hw => (hO hw).1,
    by simp [hs0], by simp [hs0], fun w hw => ?_, fun p hp p' hp' h => ?_, fun s hs hsN => ?_,
    fun l hl hlA => ?_⟩
  · obtain ⟨-, ht, hU'', -⟩ := hO hw
    refine ⟨hN ▸ ⟨⟨e.map_target ht, hU''⟩, by rwa [mem_preimage, e.right_inv ht]⟩, ?_, ?_⟩
    · rw [mem_preimage, hU', mem_preimage, hj] at hU''
      exact hU''
    · have := e.right_inv ht
      rwa [hecoe, hΨ] at this
  · rw [hN] at hp hp'
    exact e.injOn hp.1.1 hp'.1.1 (by rw [hecoe, hΨ]; exact h)
  · have hsU : (ι s, (0 : Fin r → ℂ)) ∈ U := by
      rw [hN] at hsN
      simpa [hU', hj] using hsN.1.2
    obtain ⟨-, -, -, hids⟩ := hO hs
    rw [hN] at hsN
    have hval : e (s, 0) = ι s := by
      rw [hecoe, hΨ]
      exact hids
    have := e.left_inv hsN.1.1
    rw [hval] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · by_contra! h
    refine hl (LinearMap.ext fun w => ?_)
    obtain ⟨p, rfl⟩ := hBbij.2 w
    rw [hB, ContinuousLinearMap.coprod_apply, map_add, h, zero_add, hA]
    exact hlA p.2

end StableMappingClass.Moduli
