/-
A diffeomorphism with compact support carried along an injective local diffeomorphism.
-/
import Canon.Lemmas.Manifold.ImplantDiffeotopy

/-!
# Transport of diffeomorphisms with compact support

An injective local diffeomorphism `q : N → M` into a Hausdorff manifold carries every
diffeomorphism of `N` with compact support to one of `M`.

## Main results

* `Manifold.exists_diffeomorph_comp_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [Nonempty N] {q : N → M}

/-- An injective local diffeomorphism carries a diffeomorphism with compact support to one of the
manifold into which it maps, which is the identity off the image. -/
theorem exists_diffeomorph_comp_eq [T2Space M] (hinj : Injective q)
    (hq : IsLocalDiffeomorph J I ∞ q) {C : Set N} (hC : IsCompact C) (Γ : N ≃ₘ^∞⟮J, J⟯ N)
    (hfix : ∀ z ∉ C, Γ z = z) : ∃ T : M ≃ₘ⟮I, I⟯ M, (∀ z, T (q z) = q (Γ z)) ∧ ∀ x ∉ range q, T x = x := by
  have hinj' : ∀ _ : Unit, InjOn q univ := fun _ => hinj.injOn
  have hdisj : Pairwise fun _ _ : Unit => Disjoint (q '' univ) (q '' univ) :=
    fun _ _ h => absurd rfl h
  have hfix' : ∀ z ∉ C, Γ.symm z = z := fun z hz => by
    conv_lhs => rw [← hfix z hz]
    exact Γ.symm_apply_apply z
  set K : (N → N) → M → M := implantFamily (fun _ : Unit => q) univ with hK
  have hKq : ∀ (k : N → N) z, K k (q z) = q (k z) := fun k z =>
    implantFamily_apply (q := fun _ : Unit => q) hinj' hdisj _ () (mem_univ z)
  have hKK : ∀ k l : N → N, (∀ z, k (l z) = z) → ∀ x, K k (K l x) = x := fun k l hkl x => by
    by_cases hx : x ∈ q '' univ
    · obtain ⟨z, -, rfl⟩ := hx
      rw [hKq, hKq, hkl]
    · rw [hK, implantFamily_of_notMem l fun _ => hx, implantFamily_of_notMem k fun _ => hx]
  have hsm : ∀ k : N → N, ContMDiff J J ∞ k → (∀ z ∉ C, k z = z) → ContMDiff I I ∞ (K k) :=
    fun k hk hkfix =>
      (contMDiff_implantFamily_family (I := I) hinj hq hC (k := fun _ => k)
        (hk.comp contMDiff_snd) fun _ => hkfix).comp
          (contMDiff_const (c := (0 : ℝ))|>.prodMk contMDiff_id)
  refine ⟨{ toFun := K Γ
            invFun := K Γ.symm
            left_inv := hKK _ _ Γ.symm_apply_apply
            right_inv := hKK _ _ Γ.apply_symm_apply
            contMDiff_toFun := hsm _ Γ.contMDiff hfix
            contMDiff_invFun := hsm _ Γ.symm.contMDiff hfix' }, fun z => hKq Γ z, fun x hx => ?_⟩
  exact implantFamily_of_notMem (q := fun _ : Unit => q) (W := univ) (Γ : N → N)
    fun _ ⟨z, _, hz⟩ => hx ⟨z, hz⟩

end Manifold

end
