/-
Retracting slices and test points of automorphisms from the data of a chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.SliceData
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Transversal

/-!
# Retracting slices

The data of a chart give, without any group action, a linear slice of the parameters with a
holomorphic retraction onto it by isomorphisms near the identity, on which isomorphisms tending to
the identity are eventually identities; and for every automorphism of the centre test points whose
images near those of the automorphism force it as a limit.

## Main results

* `IsSliceData.exists_tests`, `IsSliceData.exists_retractingSlice`.
-/

open Set Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli

variable {g n d m r : ℕ} {κ : Type} {C : StableNodalCurve g n}
  {D : (Fin m → ℂ) → StableNodalCurve g n} {h : ∀ w, C.carrier → (D w).carrier}
  {E : Set C.carrier} {Λ : (Fin m → ℂ) × (Fin r → ℂ) → Fin m → ℂ}
  {l : κ → (Fin m → ℂ) →L[ℂ] ℂ} {U : Set (Fin m → ℂ)}

/-- **Test points of an automorphism**: isomorphisms between curves tending to the centre which
carry them near their images tend to the automorphism along a subsequence. -/
theorem IsSliceData.exists_tests (H : IsSliceData d C D h E Λ l U) {γ : Equiv.Perm C.carrier}
    (hγ : γ ∈ automorphisms C) :
    ∃ T : Finset (C.carrier × Set C.carrier), (∀ t ∈ T, t.1 ∈ E ∧ t.2 ∈ 𝓝 (γ t.1)) ∧
      ∀ (p p' : ℕ → Fin m → ℂ) (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier
          (D (p' k)).carrier), Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) →
        (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) →
        (∀ k, ∀ t ∈ T, Carries h (e k) t.1 t.2) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            TendsToIso atTop h (p := p ∘ φ) (p' := p' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv) ⇑γ := by
  classical
  have := H.finite_automorphisms
  cases nonempty_fintype (automorphisms C)
  have hsep : ∀ δ : {δ : automorphisms C // γ ≠ δ}, ∃ (x : C.carrier) (A B : Set C.carrier),
      x ∈ E ∧ x ∉ C.branchSet ∪ range C.mark ∧ A ∈ 𝓝 (γ x) ∧
        B ∈ 𝓝 ((δ.1 : Equiv.Perm C.carrier) x) ∧ Disjoint A B ∧ IsCompact (A ∪ B) ∧
        Disjoint (A ∪ B) (C.branchSet ∪ range C.mark) := fun δ => by
    obtain ⟨x, hx, -, hne⟩ := H.separate γ hγ _ δ.1.2 δ.2
    have hxs : x ∉ C.branchSet ∪ range C.mark := disjoint_left.1 H.test_subset hx
    obtain ⟨A, B, hA, hB, hAB, hc, hs⟩ := exists_disjoint_compact_nhds
      (notMem_special_of_mem_automorphisms hγ hxs)
      (notMem_special_of_mem_automorphisms δ.1.2 hxs) hne
    exact ⟨x, A, B, hx, hxs, hA, hB, hAB, hc, hs⟩
  choose x A B hx hxs hA hB hAB hc hs using hsep
  refine ⟨Finset.univ.image fun δ => (x δ, A δ), fun t ht => ?_, fun p p' e hp hp' he hT => ?_⟩
  · obtain ⟨δ, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨hx δ, hA δ⟩
  obtain ⟨φ, hφ, δ, hδ, hl⟩ := H.limit p p' e hp hp' he
  refine ⟨φ, hφ, ?_⟩
  suffices hδγ : δ = γ by rwa [← hδγ]
  by_contra hne
  obtain ⟨q, hq⟩ : ∃ q : {q : automorphisms C // γ ≠ q}, (q.1 : Equiv.Perm C.carrier) = δ :=
    ⟨⟨⟨δ, hδ⟩, Ne.symm hne⟩, rfl⟩
  obtain ⟨N, hN, hev⟩ := hl (x q) (hxs q) (B q) (hq ▸ hB q)
  obtain ⟨k, hk, hinj⟩ :=
    (hev.and ((hp'.comp hφ.tendsto_atTop).eventually (H.injOn _ (hc q) (hs q)))).exists
  obtain ⟨a, ha, hea⟩ := hT (φ k) (x q, A q) (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  obtain ⟨b, hb, heb⟩ := hk (mem_of_mem_nhds hN)
  exact disjoint_left.1 (hAB q) ha (hinj (Or.inl ha) (Or.inr hb) (hea.trans heb.symm) ▸ hb)

/-- **A retracting slice**: a linear slice with a holomorphic retraction onto it by isomorphisms
near the identity, on which isomorphisms tending to the identity are eventually identities. -/
theorem IsSliceData.exists_retractingSlice (H : IsSliceData d C D h E Λ l U) :
    ∃ (ι : (Fin d → ℂ) →L[ℂ] (Fin m → ℂ)) (π : (Fin m → ℂ) → Fin d → ℂ) (Ω : Set (Fin m → ℂ)),
      Injective ι ∧ IsOpen Ω ∧ 0 ∈ Ω ∧ DifferentiableOn ℂ π Ω ∧ π 0 = 0 ∧
      (∀ᶠ s in 𝓝 0, π (ι s) = s) ∧
      (∀ T : Finset (C.carrier × Set C.carrier), (∀ t ∈ T, t.1 ∈ E ∧ t.2 ∈ 𝓝 t.1) →
        ∀ᶠ w in 𝓝 0, ∃ e, IsNodalIso (D w) (D (ι (π w))) e ∧ ∀ t ∈ T, Carries h e t.1 t.2) ∧
      ∀ (s s' : ℕ → Fin d → ℂ) (e : ∀ k, RiemannSurface.Biholomorph (D (ι (s k))).carrier
          (D (ι (s' k))).carrier), Tendsto s atTop (𝓝 0) → Tendsto s' atTop (𝓝 0) →
        (∀ k, IsNodalIso (D (ι (s k))) (D (ι (s' k))) (e k)) →
        TendsToIso atTop h (p := fun k => ι (s k)) (p' := fun k => ι (s' k))
          (fun k => ⇑(e k).toEquiv) id →
        ∀ᶠ k in atTop, s k = s' k ∧ ∀ x, HEq ((e k).toEquiv x) x := by
  obtain ⟨WΛ, hWΛ, h0WΛ, hΛ⟩ := H.differentiable
  obtain ⟨ι, Ω, N, π, β, hιinj, hΩ, h0Ω, hN, h0N, hπd, hβd, hπ0, hβ0, hΩ', hinj, hπι, -⟩ :=
    exists_transversal_slice hWΛ h0WΛ hΛ H.apply_zero H.injective_deriv H.finrank
  have hι : Tendsto ι (𝓝 0) (𝓝 0) := ι.continuous.tendsto' 0 0 (map_zero ι)
  refine ⟨ι, π, Ω, hιinj, hΩ, h0Ω, hπd, hπ0, ?_, fun T hT => ?_, fun s s' e hs hs' he hl => ?_⟩
  · filter_upwards [hι.eventually (hΩ.eventually_mem h0Ω),
      ((continuous_id.prodMk continuous_const).tendsto' 0 0 rfl).eventually
        (hN.eventually_mem h0N)] with s h₁ h₂
    exact (hπι s h₁ h₂).1
  · have hq : Tendsto (fun w => (ι (π w), β w)) (𝓝 0) (𝓝 0) := by
      have h₁ : Tendsto π (𝓝 0) (𝓝 0) := by
        have := hπd.continuousOn.continuousAt (hΩ.mem_nhds h0Ω)
        rwa [ContinuousAt, hπ0] at this
      have h₂ : Tendsto β (𝓝 0) (𝓝 0) := by
        have := hβd.continuousOn.continuousAt (hΩ.mem_nhds h0Ω)
        rwa [ContinuousAt, hβ0] at this
      exact (hι.comp h₁).prodMk_nhds h₂
    filter_upwards [hq.eventually (H.retract T hT), hΩ.eventually_mem h0Ω] with w hw hwΩ
    obtain ⟨-, -, hΛw⟩ := hΩ' w hwΩ
    replace hw : ∃ e, IsNodalIso (D (Λ (ι (π w), β w))) (D (ι (π w))) e ∧
        ∀ t ∈ T, Carries h e t.1 t.2 := hw
    rwa [hΛw] at hw
  · obtain ⟨v, hv, hev⟩ := H.rigid _ _ e (hι.comp hs) (hι.comp hs') he hl
    have hid : ∀ᶠ k in atTop, Λ (ι (s' k), 0) = ι (s' k) :=
      (hι.comp hs').eventually H.apply_zero
    filter_upwards [hev, hid, (hs.prodMk_nhds hv).eventually (hN.mem_nhds h0N),
      (hs'.prodMk_nhds tendsto_const_nhds).eventually (hN.mem_nhds h0N)] with k ⟨hΛk, hfix⟩ hidk
      hk₁ hk₂
    have heq := hinj _ hk₁ _ hk₂ (hΛk.trans hidk.symm)
    have hss : s k = s' k := congrArg Prod.fst heq
    exact ⟨hss, hfix (congrArg Prod.snd heq) (congrArg ι hss)⟩

end StableMappingClass.Moduli
