/-
Classes with finitely generated kernel are fibred.
-/
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.FibredOverCircle
import Canon.Manifold3.SmoothlyFibred
import Canon.Manifold3.Stallings.Proofs
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Classes with finitely generated kernel are fibred

By Stallings' theorem a surjective class of a compact irreducible 3-manifold with finitely
generated kernel, not of order two, is smoothly fibred with connected fibre.

* `Manifold3.isSmoothlyFibred_and_isFibredOverCircle_of_fg_ker`
-/

open Bundle Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The inverse of a smoothly fibred class is smoothly fibred. -/
theorem IsSmoothlyFibred.inv_class {x₀ : M} {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (h : IsSmoothlyFibred φ) : IsSmoothlyFibred φ⁻¹ := by
  obtain ⟨f, hf, hφ⟩ := h
  refine ⟨f⁻¹, fun b => ?_, fun γ => ?_⟩
  · obtain ⟨F, i₁, i₂, i₃, e, hb, he, he'⟩ := hf b⁻¹
    refine ⟨F, i₁, i₂, i₃, e.homeomorphComp (Homeomorph.inv Circle), hb, ?_, ?_⟩
    · exact (ContMDiff.prodMk ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst) contMDiff_snd
        ).comp_contMDiffOn he
    · exact he'.comp (ContMDiff.prodMk ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst)
        contMDiff_snd).contMDiffOn fun p hp => hp
  · rw [MonoidHom.inv_apply, ← hφ γ]
    have hwind : ∀ (z : Circle) (δ : FundamentalGroup Circle z),
        Circle.windingNumber z δ = Circle.fundamentalGroupEquiv z δ :=
      fun z δ => Circle.ofAdd_round_monodromy_exp z δ
    rw [hwind, hwind]
    exact Circle.fundamentalGroupEquiv_map_inv' f x₀ γ

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]

/-- A surjective class of a compact irreducible 3-manifold with finitely generated kernel without
elements of order two is smoothly fibred, and the manifold fibres over the circle with connected
fibre. -/
theorem isSmoothlyFibred_and_isFibredOverCircle_of_fg_ker (hM : IsIrreducible M) {x₀ : M}
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hfg : φ.ker.FG) (h2 : ∀ γ : FundamentalGroup M x₀, γ * γ = 1 → γ = 1) :
    IsSmoothlyFibred φ ∧ IsFibredOverCircle M := by
  obtain ⟨p, hp, ⟨hK, hC, ⟨cs⟩⟩, ⟨e, he⟩, -, -, -⟩ :=
    exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved hM x₀ φ hφ hfg (by
      rintro ⟨ε⟩
      let g := ε.symm (Multiplicative.ofAdd 1)
      have hsq : g * g = 1 := by
        rw [← map_mul, ← map_one ε.symm]
        rfl
      have hg : g = 1 := Subtype.ext (h2 g (congrArg Subtype.val hsq))
      have := congrArg ε hg
      simp [g] at this)
  refine ⟨?_, ?_⟩
  · -- the identification of `π₁(S¹)` with `ℤ` is the winding number or its negative
    let w := Circle.windingNumber (p x₀)
    have hw : Function.Bijective w := by
      have e' : ⇑w = ⇑(Circle.fundamentalGroupEquiv (p x₀)) :=
        funext fun γ => Circle.ofAdd_round_monodromy_exp _ _
      rw [e']
      exact (Circle.fundamentalGroupEquiv _).bijective
    let a : Multiplicative ℤ ≃* Multiplicative ℤ := (MulEquiv.ofBijective w hw).symm.trans e
    have hae : ∀ δ, a (w δ) = e δ := fun δ => by
      show e ((MulEquiv.ofBijective w hw).symm (MulEquiv.ofBijective w hw δ)) = e δ
      rw [MulEquiv.symm_apply_apply]
    have hpow : ∀ x : Multiplicative ℤ, a x = a (Multiplicative.ofAdd 1) ^ x.toAdd := fun x => by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    obtain ⟨x, hx⟩ := a.surjective (Multiplicative.ofAdd 1)
    have hunit : (a (Multiplicative.ofAdd 1)).toAdd = 1 ∨
        (a (Multiplicative.ofAdd 1)).toAdd = -1 := by
      have h1 := congrArg Multiplicative.toAdd ((hpow x).symm.trans hx)
      simp only [toAdd_zpow, smul_eq_mul, toAdd_ofAdd] at h1
      exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans h1)
    have hf0 : IsSmoothlyFibred (w.comp (FundamentalGroup.map p x₀)) := ⟨p, hp, fun _ => rfl⟩
    rcases hunit with h | h
    · convert hf0 using 1
      refine MonoidHom.ext fun γ => ?_
      rw [← he γ, ← hae, hpow]
      refine Multiplicative.toAdd.injective ?_
      simp [h, w]
    · convert hf0.inv_class using 1
      refine MonoidHom.ext fun γ => ?_
      rw [← he γ, ← hae, hpow]
      refine Multiplicative.toAdd.injective ?_
      simp [h, w]
  · have := isCompact_iff_compactSpace.1 hK
    have := isConnected_iff_connectedSpace.1 hC
    refine ⟨p, p ⁻¹' {p x₀}, inferInstance, inferInstance,
      TopManifold.isTopologicalManifold_of_compactSpace
        fun x => ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩, inferInstance, ?_⟩
    have htriv : ∀ b : Circle, ∃ t : Trivialization (p ⁻¹' {b}) p, b ∈ t.baseSet := fun b => by
      obtain ⟨F, _, _, _, t, hb, -, -⟩ := hp b
      obtain ⟨t', ht'⟩ := t.exists_preimage_singleton hb
      exact ⟨t', ht' ▸ hb⟩
    intro b
    obtain ⟨t, ht⟩ := htriv b
    obtain ⟨θ⟩ := Bundle.Trivialization.nonempty_homeomorph_fiber htriv b (p x₀)
    exact ⟨t.transFiberHomeomorph θ, ht⟩

end Manifold3
