/-
The value of a knot does not depend on its parameters and does not change in smooth families.
-/
import Canon.Lemmas.Skein.FrameSign.Presentation
import Canon.Lemmas.Skein.RogerYang.Classical.Reparam
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroup

/-!
# Invariance of the value of a knot

The sign of the loop of frames of a band only depends on the set of the band and is constant in a
smooth family, and so is the trace of the element of a spin group that moves a lift of its core:
the band lifts to the upper half-plane as a whole.

## Main statements

* `Skein.RogerYang.Classical.knotValue_eq_of_reparam`: changes of parameters.
* `Skein.RogerYang.Classical.knotValue_eq_of_family`: smooth families.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- A continuous family of closed curves of the punctured surface lifts to the upper half-plane,
and one element of the group advances every curve of the lift by one period. -/
theorem exists_lift_periodic (h : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι)
    {f : ℝ × ℝ → Sbar} (hf : Continuous f) (hper : ∀ r s, f (r, s + 1) = f (r, s))
    (hmem : ∀ q, f q ∈ range ι) :
    ∃ (L : C(ℝ × ℝ, ℍ)) (M : SL(2, ℝ)), M ∈ Γ ∧ (∀ q, ι (p (L q)) = f q) ∧
      ∀ r s, M • L (r, s) = L (r, s + 1) := by
  choose F hF using hmem
  have hFc : Continuous F := hι.continuous_iff.2 (by rwa [show ι ∘ F = f from funext hF])
  have hu := h.isUniformization
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  obtain ⟨z, hz⟩ := hu.2.1.surjective (F (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨F, hFc⟩ (0, 0) z hz
  have hL' : ∀ q, ι (p (L q)) = f q := fun q => by
    rw [show p (L q) = F q from congrFun hL q, hF]
  have hp : ∀ r s, p (L (r, s)) = p (L (r, s + 1)) := fun r s =>
    hι.injective (by rw [hL', hL', hper])
  obtain ⟨M, hM, hM0⟩ := (hu.2.2.2 _ _).1 (hp 0 0)
  refine ⟨L, M, hM, hL', fun r s => (congrFun (cov.eq_of_comp_eq
    (g₁ := fun q : ℝ × ℝ => L (q.1, q.2 + 1)) (g₂ := fun q => M • L q)
    (L.continuous.comp (by fun_prop)) ((continuous_const_smul M).comp L.continuous)
    (funext fun q => ?_) (0, 0) hM0.symm) (r, s)).symm⟩
  simp only [Function.comp_apply]
  rw [hu.apply_smul hM, ← hp]

/-- The band of a knot lifts as a whole: the element that moves a lift of the core moves, up to
conjugation, the lift of every level. -/
theorem exists_level_lift (h : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (hc : IsLinkParam (range ι)ᶜ c a) (i : Fin n) :
    ∃ (L : C(ℝ × ℝ, ℍ)) (M : SL(2, ℝ)), M ∈ Γ ∧
      (∀ r s, |r| ≤ 1 → ι (p (L (r, s))) = (c i (s, r)).1) ∧
      (∀ r s, M • L (r, s) = L (r, s + 1)) ∧
      knotValue ι j N p Γ (c i) =
        (((bandLoop ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) (c i) : ℤˣ) :
          ℤ) : ℂ) * ((M 0 0 + M 1 1 : ℝ) : ℂ) := by
  obtain ⟨hfam, hV, -⟩ := hc
  have hclamp : ∀ r : ℝ, |max (-1) (min 1 r)| ≤ 1 := fun r =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨L, M, hM, hL, hLM⟩ := exists_lift_periodic h hι
    (f := fun q => (c i (q.2, max (-1) (min 1 q.1))).1)
    (continuous_fst.comp ((hfam.1 i).continuous.comp (by fun_prop)))
    (fun r s => by simp only [hfam.2.1 i])
    (fun q => not_not.1 (hV _ ⟨i, _, _, hclamp q.1, rfl⟩))
  have hL' : ∀ r s, |r| ≤ 1 → ι (p (L (r, s))) = (c i (s, r)).1 := fun r s hr => by
    rw [hL, min_eq_right (abs_le.1 hr).2, max_eq_right (abs_le.1 hr).1]
  refine ⟨L, M, hM, hL', hLM, knotValue_eq h hι.injective
    (l := L.comp ⟨fun s => (0, s), by fun_prop⟩) (fun s => hL' 0 s (by simp)) hM ?_⟩
  simpa using hLM 0 0

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **The value of a knot does not depend on the parameters of its band.** -/
theorem knotValue_eq_of_reparam (h : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (β β' : ℝ × ℝ → Sbar × ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (hβ : IsLinkParam (range ι)ᶜ (fun _ : Fin 1 => β) Fin.elim0)
    (hβ' : IsLinkParam (range ι)ᶜ (fun _ : Fin 1 => β') Fin.elim0) (hΦ : IsAnnulusReparam Φ)
    (he : ∀ s t, |t| ≤ 1 → β' (Φ (s, t)) = β (s, t)) :
    knotValue ι j N p Γ β = knotValue ι j N p Γ β' := by
  have hset : bandSet (fun _ : Fin 1 => β) = bandSet (fun _ : Fin 1 => β') := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, s, t, ht, rfl⟩
      exact ⟨0, _, _, hΦ.abs_snd_le s t ht, he s t ht⟩
    · rintro _ ⟨_, s', t', ht', rfl⟩
      obtain ⟨s, t, ht, k, hk⟩ := hΦ.exists_eq s' t' ht'
      refine ⟨0, s, t, ht, ?_⟩
      change β (s, t) = β' (s', t')
      rw [← he s t ht, hk]
      exact apply_add_int_of_periodic (hβ'.1.2.1 0) k s' t'
  obtain ⟨σ, hσ⟩ := bandLoop_eq_of_bandSet_eq hτ hβ.1 hβ'.1 hset
  obtain ⟨L, M, hM, hL, hLM, hv⟩ := exists_level_lift h hι hβ 0
  obtain ⟨L', M', hM', hL', hLM', hv'⟩ := exists_level_lift h hι hβ' 0
  obtain ⟨σ', hedge⟩ := hβ.1.exists_edge_eq hβ'.1 hset
  obtain ⟨κ, e, φ, _, _, _, hκ, he', hφ, hφ1, -, -, hlow⟩ := hedge 0
  have he1 : |(-e)| ≤ 1 := by rcases he' with rfl | rfl <;> simp
  have hu := h.isUniformization
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  have hp : ∀ t, p (L' (-e, κ * φ t)) = p (L (-1, t)) := fun t => hι.injective (by
    rw [hL' _ _ he1, hL _ _ (by simp)]
    exact congrArg Prod.fst (hlow t).1.symm)
  obtain ⟨T, hT, hT0⟩ := (hu.2.2.2 _ _).1 (hp 0)
  have heq : ∀ t, L (-1, t) = T • L' (-e, κ * φ t) := congrFun (cov.eq_of_comp_eq
    (g₁ := fun t => L (-1, t)) (g₂ := fun t => T • L' (-e, κ * φ t))
    (L.continuous.comp (by fun_prop))
    ((continuous_const_smul T).comp (L'.continuous.comp
      (continuous_const.prodMk (continuous_const.mul hφ))))
    (funext fun t => by
      simp only [Function.comp_apply]
      rw [hu.apply_smul hT, hp t]) 0 hT0.symm)
  -- the element of the first band is conjugate to the one of the second or to its inverse
  obtain ⟨M₁, hM₁, hM₁L, htr⟩ : ∃ M₁ ∈ Γ, M₁ • L' (-e, κ * φ 0) = L' (-e, κ * φ 1) ∧
      M₁ 0 0 + M₁ 1 1 = M' 0 0 + M' 1 1 := by
    rw [show φ 1 = φ 0 + 1 by simpa using hφ1 0]
    rcases hκ with rfl | rfl
    · exact ⟨M', hM', by rw [one_mul, one_mul, hLM'], rfl⟩
    · refine ⟨M'⁻¹, Γ.inv_mem hM', inv_smul_eq_iff.2 ?_, ?_⟩
      · rw [hLM']
        congr 2
        ring
      · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, add_comm]
  have hconj : M = T * M₁ * T⁻¹ := h.eq_of_smul_eq hM
    (Γ.mul_mem (Γ.mul_mem hT hM₁) (Γ.inv_mem hT)) (z := L (-1, 0))
    (by rw [show M • L (-1, 0) = L (-1, 1) by simpa using hLM (-1) 0, heq 0, mul_smul, mul_smul,
      inv_smul_smul, hM₁L, heq 1])
  have etr : ((T * M₁ * T⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (M₁ : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, ← hconj, htr] at etr
  rw [hv, hv', hσ 0, etr]

omit [T2Space Sbar] in
/-- **The value of a knot is constant in a smooth family.** -/
theorem knotValue_eq_of_family (h : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (B : ℝ → ℝ × ℝ → Sbar × ℝ)
    (hB : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => B q.1 q.2)
    (hlink : ∀ r ∈ Icc (0 : ℝ) 1, IsLinkParam (range ι)ᶜ (fun _ : Fin 1 => B r) Fin.elim0) :
    knotValue ι j N p Γ (B 0) = knotValue ι j N p Γ (B 1) := by
  have hclamp : ∀ r : ℝ, max 0 (min 1 r) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨L, M, hM, hL, hLM⟩ := exists_lift_periodic h hι
    (f := fun q => (B (max 0 (min 1 q.1)) (q.2, 0)).1)
    (continuous_fst.comp (hB.continuous.comp
      (f := fun q : ℝ × ℝ => ((max 0 (min 1 q.1), q.2, (0 : ℝ)) : ℝ × ℝ × ℝ)) (by fun_prop)))
    (fun r s => congrArg Prod.fst ((hlink _ (hclamp r)).1.2.1 0 s 0))
    (fun q => not_not.1 ((hlink _ (hclamp q.1)).2.1 _ ⟨0, _, 0, by simp, rfl⟩))
  have hr : ∀ r ∈ Icc (0 : ℝ) 1, knotValue ι j N p Γ (B r) =
      (((bandLoop ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) (B r) : ℤˣ) : ℤ) :
        ℂ) * ((M 0 0 + M 1 1 : ℝ) : ℂ) := fun r hr => by
    let l : C(ℝ, ℍ) := L.comp ⟨fun s => (r, s), by fun_prop⟩
    have hl : ∀ s, ι (p (l s)) = ((B r) (s, 0)).1 := fun s => by
      have e := hL (r, s)
      simp only at e
      rw [min_eq_right hr.2, max_eq_right hr.1] at e
      exact e
    have hMl : M • l 0 = l 1 := by simpa [l] using hLM r 0
    exact knotValue_eq (β := B r) h hι.injective hl hM hMl
  have hloop := bandLoop_eq_of_family (Φ := fun q : ℝ × ℝ × ℝ => B q.1 q.2) hτ hB
    (fun r hr s t => (hlink r hr).1.2.1 0 s t)
    fun r hr s => (hlink r hr).1.2.2.1 0 s 0 (by simp)
  rw [show (fun q : ℝ × ℝ => B ((0 : ℝ), q).1 ((0 : ℝ), q).2) = B 0 from funext fun _ => rfl,
    show (fun q : ℝ × ℝ => B ((1 : ℝ), q).1 ((1 : ℝ), q).2) = B 1 from funext fun _ => rfl]
    at hloop
  rw [hr 0 (by simp), hr 1 (by simp), hloop]

end Skein.RogerYang.Classical
