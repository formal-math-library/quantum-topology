/-
Finiteness of the automorphisms from a family and a change of parameters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoClasses
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Transversal

/-!
# Finitely many automorphisms

In a family of curves through `C` an automorphism of `C` is an isomorphism of the curve at `0`
with itself.  If isomorphisms near `0` have limits along subsequences and those tending to the
identity move the parameter by a change of parameters injective in the new variable, then
sequences of automorphisms tending to the identity are eventually trivial, so there are finitely
many automorphisms.  No test points enter, so this may be used to choose them.

## Main results

* `StableMappingClass.Moduli.finite_automorphisms_of_family`.
-/

open Set Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli

variable {g n d m r : ℕ} {C : StableNodalCurve g n} {D : (Fin m → ℂ) → StableNodalCurve g n}
  {h : ∀ w, C.carrier → (D w).carrier} {Λ : (Fin m → ℂ) × (Fin r → ℂ) → Fin m → ℂ}

/-- **Finitely many automorphisms** of a curve with such a family. -/
theorem finite_automorphisms_of_family
    (hbase : ∃ e : RiemannSurface.Biholomorph C.carrier (D 0).carrier,
      IsNodalIso C (D 0) e ∧ ∀ x, h 0 x = e.toEquiv x)
    (hlimit : ∀ (p p' : ℕ → Fin m → ℂ) (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier
        (D (p' k)).carrier), Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) →
      (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ automorphisms C,
        TendsToIso atTop h (p := p ∘ φ) (p' := p' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv) ⇑γ)
    (hdiff : ∃ W : Set ((Fin m → ℂ) × (Fin r → ℂ)), IsOpen W ∧ 0 ∈ W ∧ DifferentiableOn ℂ Λ W)
    (hzero : ∀ᶠ w in 𝓝 (0 : Fin m → ℂ), Λ (w, 0) = w)
    (hinjd : ∀ v, fderiv ℂ Λ 0 (0, v) = 0 → v = 0) (hdim : d + r = m)
    (hrigid : ∀ (p p' : ℕ → Fin m → ℂ) (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier
        (D (p' k)).carrier), Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) →
      (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) →
      TendsToIso atTop h (p := p) (p' := p') (fun k => ⇑(e k).toEquiv) id →
      ∃ v : ℕ → Fin r → ℂ, Tendsto v atTop (𝓝 0) ∧ ∀ᶠ k in atTop, Λ (p k, v k) = p' k ∧
        (v k = 0 → p k = p' k → ∀ x, HEq ((e k).toEquiv x) x)) :
    Finite (automorphisms C) := by
  obtain ⟨e₀, he₀, hh₀⟩ := hbase
  -- an automorphism as an isomorphism of `D 0`
  have hconj : ∀ γ : automorphisms C, ∃ e, IsNodalIso (D 0) (D 0) e ∧
      ∀ x, e.toEquiv (h 0 x) = h 0 ((γ : Equiv.Perm C.carrier) x) := fun γ => by
    obtain ⟨a, ha, ha'⟩ := γ.2
    exact ⟨_, he₀.symm.trans (ha.trans he₀), fun x => by
      simp [biholTrans, biholSymm, hh₀, ha']⟩
  choose conj hconj hconj' using hconj
  have hmaps : ∀ (γ : automorphisms C) (N V : Set C.carrier),
      MapsTo (fun y => (conj γ).toEquiv (h 0 y)) N (h 0 '' V) →
        MapsTo (γ : Equiv.Perm C.carrier) N V := by
    intro γ N V hN y hy
    obtain ⟨v, hv, hvy⟩ := hN hy
    have hvy' : h 0 v = h 0 ((γ : Equiv.Perm C.carrier) y) := hvy.trans (hconj' γ y)
    rw [hh₀, hh₀, e₀.toEquiv.injective.eq_iff] at hvy'
    rwa [← hvy']
  refine finite_automorphisms_of_rigid (fun γ => ?_) fun γ hγ => ?_
  · obtain ⟨φ, hφ, δ, hδ, hl⟩ := hlimit (fun _ => 0) (fun _ => 0) (fun k => conj (γ k))
      tendsto_const_nhds tendsto_const_nhds fun k => hconj _
    exact ⟨φ, hφ, ⟨δ, hδ⟩, fun x hx V hV => (hl x hx V hV).imp fun N ⟨hN, hev⟩ =>
      ⟨hN, hev.mono fun k hk => hmaps _ _ _ hk⟩⟩
  · have hl : TendsToIso atTop h (p := fun _ => 0) (p' := fun _ => 0)
        (fun k => ⇑(conj (γ k)).toEquiv) id := fun x hx V hV =>
      (hγ x hx V hV).imp fun N ⟨hN, hev⟩ => ⟨hN, hev.mono fun k hk y hy =>
        ⟨_, hk hy, (hconj' _ _).symm⟩⟩
    obtain ⟨v, hv, hev⟩ := hrigid (fun _ => 0) (fun _ => 0) (fun k => conj (γ k))
      tendsto_const_nhds tendsto_const_nhds (fun k => hconj _) hl
    obtain ⟨W, hW, h0W, hΛ⟩ := hdiff
    obtain ⟨ι, Ω, N, π, β, -, -, -, hN, h0N, -, -, -, -, -, hinj, -⟩ :=
      exists_transversal_slice hW h0W hΛ hzero hinjd hdim
    have hvN : ∀ᶠ k in atTop, ((0 : Fin d → ℂ), v k) ∈ N :=
      ((continuous_const.prodMk continuous_id).tendsto' 0 0 rfl |>.comp hv).eventually
        (hN.mem_nhds h0N)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hev.and hvN)
    refine ⟨k₀, fun k hk => Subtype.ext (Equiv.ext fun x => ?_)⟩
    obtain ⟨⟨hΛk, hid⟩, hkN⟩ := hk₀ k hk
    have hv0 : v k = 0 := congrArg Prod.snd (hinj _ hkN 0 h0N (by
      simp only [map_zero, Prod.fst_zero, Prod.snd_zero]
      exact hΛk.trans hzero.self_of_nhds.symm))
    have := eq_of_heq (hid hv0 rfl (h 0 x))
    rw [hconj', hh₀, hh₀] at this
    exact e₀.toEquiv.injective this

end StableMappingClass.Moduli
