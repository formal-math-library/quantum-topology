/-
Diffeomorphisms of a vector space with compact support, implanted into a manifold.
-/
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Implanted diffeomorphisms

A diffeomorphism of a vector space which is the identity off a compact set, read through a
parametrisation of an open set of a manifold, is a diffeomorphism of the manifold.

## Main result

* `Manifold.exists_diffeomorph_extend_of_injOn`
-/

open scoped Manifold ContDiff
open Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : V → M} {W C : Set V}

/-- **The implanted diffeomorphism.** -/
theorem exists_diffeomorph_extend_of_injOn (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q z) (hinj : InjOn q W) (hC : IsCompact C)
    (hCW : C ⊆ W) (φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V) (hφ : ∀ z ∉ C, φ z = z) :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M, (∀ x ∉ q '' C, Φ x = x) ∧ ∀ z ∈ W, Φ (q z) = q (φ z) := by
  have hφ' : ∀ z ∉ C, φ.symm z = z := fun z hz => by
    rw [← hφ z hz, φ.symm_apply_apply, hφ z hz]
  have hmaps {θ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V} (hθ : ∀ z ∉ C, θ z = z) (z) (hz : z ∈ W) :
      θ z ∈ W := by
    by_cases h : θ z ∈ C
    · exact hCW h
    · have h1 : θ z = z := θ.injective (hθ _ h)
      rwa [h1]
  have hs {θ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V} (hθ : ∀ z ∉ C, θ z = z) :
      ContMDiff I I ∞ (implantOn q W θ) :=
    (contMDiff_implantOn (V := ℝ) hW hq hinj hC hCW (h := fun p => θ p.2)
      (θ.contDiff.comp contDiff_snd) (fun _ => hθ) fun _ => hmaps hθ).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hinv {θ η : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V} (hθ : ∀ z ∉ C, θ z = z)
      (h : ∀ z, η (θ z) = z) (x : M) : implantOn q W η (implantOn q W θ x) = x := by
    by_cases hx : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (hmaps hθ z hz), h]
    · rw [implantOn_of_notMem _ hx, implantOn_of_notMem _ hx]
  exact ⟨{
    toFun := implantOn q W φ
    invFun := implantOn q W φ.symm
    left_inv := hinv hφ φ.symm_apply_apply
    right_inv := hinv hφ' φ.apply_symm_apply
    contMDiff_toFun := hs hφ
    contMDiff_invFun := hs hφ' }, fun x hx => implantOn_of_notMem_image hinj hφ hx,
    fun z hz => implantOn_apply hinj _ hz⟩

end Manifold
